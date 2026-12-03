import OMAStatements.S_mo_316985
namespace OMA.S_mo_316985_Proof
open OMA.S_mo_316985 (SquareMatrix)
section Core
open Matrix Complex
lemma a3 {n:ℕ} (A B:SquareMatrix n) :
    trace (A*B.conjTranspose)=∑ i:Fin n,∑ j:Fin n,A i j*star (B i j):=by
  simp only [trace,diag_apply,mul_apply,conjTranspose_apply]
lemma t4 {n:ℕ} {U:SquareMatrix n}
    (hU:U ∈ unitaryGroup (Fin n) ℂ):trace (U*U.conjTranspose)=(n:ℂ):=by
  have h1:U*U.conjTranspose=1:=by
    rw [mem_unitaryGroup_iff] at hU;simpa [star_eq_conjTranspose] using hU
  rw [h1,trace_one,Fintype.card_fin]
def I5 (n:ℕ):Submodule ℂ (SquareMatrix n) where
  carrier:={ A | A.IsSymm }
  add_mem':=fun {A B} hA hB=>by change (A+B)ᵀ=A+B;rw [transpose_add,hA.eq,hB.eq]
  zero_mem':=isSymm_zero
  smul_mem':=fun c {A} hA=>by change (c • A)ᵀ=c • A;rw [transpose_smul,hA.eq]
abbrev V9 (n:ℕ):={ p:Fin n×Fin n // p.1≤ p.2 }
lemma X7 (n:ℕ):Fintype.card (V9 n)=(n+1).choose 2:=by
  have h1:Fintype.card (V9 n)=∑ i:Fin n,(Finset.univ.filter fun j:Fin n=>i≤ j).card:=by
    rw [Fintype.card_subtype]
    let f:((_:Fin n)×Fin n) ↪ Fin n×Fin n :=
      ⟨fun x=>(x.1,x.2),fun ⟨_,_⟩ ⟨_,_⟩ h=>by cases h;rfl⟩
    have hfilt:(Finset.univ.filter fun p:Fin n×Fin n=>p.1≤ p.2) =
        (Finset.univ.sigma fun i:Fin n=>Finset.univ.filter fun j:Fin n=>i≤ j).map f:=by
      ext ⟨i,j⟩
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Finset.mem_sigma,f]
      exact ⟨fun h=>⟨⟨i,j⟩,h,rfl⟩,by rintro ⟨⟨a,b⟩,hab,h⟩;cases h;exact hab⟩
    rw [hfilt,Finset.card_map,Finset.card_sigma]
  have h2:∀ i:Fin n,(Finset.univ.filter fun j:Fin n=>i≤ j).card=n - i.1:=fun i=>by
    rw [<-Nat.card_Ico i.1 n]
    refine Finset.card_bij (fun j _=>j.1)
      (fun j hj=>Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2,j.2⟩)
      (fun _ _ _ _ h=>Fin.ext h)
      (fun m hm=>let ⟨ha,hb⟩:=Finset.mem_Ico.mp hm;⟨⟨m,hb⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩)
  rw [h1];simp_rw [h2];clear h1 h2
  induction n with
  | zero=>simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub]
    rw [ih,Nat.choose_succ_succ (k+1) 1,Nat.choose_one_right]
def P7 (n:ℕ):I5 n ≃ₗ[ℂ] (V9 n->ℂ) where
  toFun A p:=A.1 p.1.1 p.1.2
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
  invFun f:=⟨of fun i j=>if h:i≤ j then f ⟨(i,j),h⟩ else f ⟨(j,i),le_of_not_ge h⟩,by
    ext i j;simp only [transpose_apply,of_apply]
    by_cases h1:j≤ i
    . by_cases h2:i≤ j
      . have hij:i=j:=le_antisymm h2 h1;subst hij;simp
      . simp [h1,h2]
    . simp [h1,le_of_not_ge h1]⟩
  left_inv A:=by
    ext i j;simp only [of_apply]
    split_ifs with h
    . rfl
    . exact (A.2.apply j i).symm
  right_inv f:=by ext ⟨⟨i,j⟩,h⟩;simp [h]
lemma K2 (n:ℕ):Module.finrank ℂ (I5 n)=(n+1).choose 2:=by
  rw [(P7 n).finrank_eq,Module.finrank_pi,X7]
def HasOBSU (n:ℕ):Prop :=
  ∃ (ι:Type) (_:Fintype ι) (_:Fintype.card ι=(n+1).choose 2) (U:ι->SquareMatrix n),
    (∀ i,(U i).IsSymm)/\(∀ i,U i ∈ unitaryGroup (Fin n) ℂ) /\
    (∀ i j,i≠j->trace (U i*(U j).conjTranspose)=0)
lemma K3 (n:ℕ) (hn:0 < n) (h:HasOBSU n) :
    ∃ U:Fin ((n+1).choose 2)->SquareMatrix n,
      (∀ i,U i ∈ unitaryGroup (Fin n) ℂ) /\
      LinearIndependent ℂ U /\
      (∀ A:SquareMatrix n,A.IsSymm↔A ∈ Submodule.span ℂ (Set.range U)) /\
      ∀ i j,i≠j->trace (U i*(U j).conjTranspose)=0:=by
  rcases h with ⟨ι,_,hcard,V,hsym,huni,horth⟩
  let e:Fin ((n+1).choose 2) ≃ ι:=(Fintype.equivFinOfCardEq hcard).symm
  let U:=V ∘ e
  have hUsym:∀ i,(U i).IsSymm:=fun i=>hsym (e i)
  have hUuni:∀ i,U i ∈ unitaryGroup (Fin n) ℂ:=fun i=>huni (e i)
  have hUorth:∀ i j,i≠j->trace (U i*(U j).conjTranspose)=0 :=
    fun i j hij=>horth (e i) (e j) fun heq=>hij (e.injective heq)
  have hUli:LinearIndependent ℂ U:=by
    rw [Fintype.linearIndependent_iff];intro c hc i
    have htr:trace ((∑ j,c j • U j)*(U i).conjTranspose)=0:=by rw [hc,zero_mul,trace_zero]
    rw [Finset.sum_mul,trace_sum] at htr
    have hterm:∀ j,trace ((c j • U j)*(U i).conjTranspose)=if j=i then c i*(n:ℂ) else 0:=fun j=>by
      rw [smul_mul,trace_smul,smul_eq_mul]
      by_cases hji:j=i
      . subst hji;simp [t4 (hUuni j)]
      . simp [hji,hUorth j i hji]
    simp_rw [hterm] at htr
    simp only [Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] at htr
    exact (mul_eq_zero.mp htr).resolve_right (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
  have hspan:Submodule.span ℂ (Set.range U)=I5 n:=by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    . rintro _ ⟨i,rfl⟩;exact hUsym i
    . rw [finrank_span_eq_card hUli,Fintype.card_fin,K2]
  exact ⟨U,hUuni,hUli,fun A=>by rw [hspan];rfl,hUorth⟩
lemma aa4 {n:ℕ} (e:Fin n ≃ Fin n) {A:SquareMatrix n}
    (hA:A.IsSymm):(A.submatrix e e).IsSymm:=by
  ext i j;exact hA.apply (e i) (e j)
lemma o8 {n:ℕ} (e:Fin n ≃ Fin n) {A:SquareMatrix n}
    (hA:A ∈ unitaryGroup (Fin n) ℂ):A.submatrix e e ∈ unitaryGroup (Fin n) ℂ:=by
  rw [mem_unitaryGroup_iff] at hA ⊢;ext i j
  have h1:=congrFun (congrFun hA (e i)) (e j)
  simp only [star_eq_conjTranspose,mul_apply,submatrix_apply,conjTranspose_apply,one_apply] at h1 ⊢
  rw [<-e.sum_comp fun k=>A (e i) k*star (A (e j) k)] at h1
  simpa [e.injective.eq_iff] using h1
lemma K4 {n:ℕ} (e:Fin n ≃ Fin n) (A B:SquareMatrix n) :
    trace ((A.submatrix e e)*(B.submatrix e e).conjTranspose)=trace (A*B.conjTranspose):=by
  simp only [a3,submatrix_apply]
  exact Fintype.sum_equiv e _ (fun i=>∑ j:Fin n,A i j*star (B i j)) fun i =>
    Fintype.sum_equiv e _ (fun j=>A (e i) j*star (B (e i) j)) fun _=>rfl
lemma w3 {n:ℕ} (A B:SquareMatrix n)
    (hdisj:∀ i j,A i j=0\/B i j=0):trace (A*B.conjTranspose)=0:=by
  rw [a3]
  refine Finset.sum_eq_zero fun i _=>Finset.sum_eq_zero fun j _=>?_
  rcases hdisj i j with h | h <;> simp [h]
structure SupportBlock (n:ℕ) where
  supp:Fin n->Fin n->Prop
  supp_symm:∀ i j,supp i j->supp j i
  idx:Type
  fintypeIdx:Fintype idx
  mat:idx->SquareMatrix n
  isSymm:∀ k,(mat k).IsSymm
  isUnitary:∀ k,mat k ∈ unitaryGroup (Fin n) ℂ
  orth:∀ k l,k≠l->trace (mat k*(mat l).conjTranspose)=0
  supported:∀ k i j,¬ supp i j->mat k i j=0
instance {n : ℕ} (b : SupportBlock n) : Fintype b.idx := b.fintypeIdx
lemma k4 {n:ℕ} {B:Type} [Fintype B]
    (blocks:B->SupportBlock n)
    (hdisj:∀ b1 b2,b1≠b2->∀ i j,¬ ((blocks b1).supp i j/\(blocks b2).supp i j))
    (hcard:(∑ b:B,Fintype.card (blocks b).idx)=(n+1).choose 2):HasOBSU n:=by
  refine ⟨Σ b:B,(blocks b).idx,inferInstance,by simpa [Fintype.card_sigma] using hcard,
    fun x=>(blocks x.1).mat x.2,fun x=>(blocks x.1).isSymm x.2,fun x=>(blocks x.1).isUnitary x.2,?_⟩
  rintro ⟨b1,k1⟩ ⟨b2,k2⟩ hne
  by_cases hb:b1=b2
  . subst hb;exact (blocks b1).orth k1 k2 fun h=>hne (by subst h;rfl)
  . refine w3 _ _ fun i j=>?_
    by_cases h1:(blocks b1).supp i j
    . exact Or.inr ((blocks b2).supported k2 i j fun h2=>hdisj b1 b2 hb i j ⟨h1,h2⟩)
    . exact Or.inl ((blocks b1).supported k1 i j h1)
end Core
section RootsOfUnity
open Complex
noncomputable def a4 (n:ℕ) (k:ℤ):ℂ:=exp (2*Real.pi*I*(k:ℂ)/(n:ℂ))
lemma j4 (n:ℕ):a4 n 0=1:=by simp [a4]
lemma t6 (n:ℕ) (a b:ℤ):a4 n (a+b)=a4 n a*a4 n b:=by
  simp only [a4,<-exp_add];congr 1;push_cast;ring
lemma H2 (n:ℕ) (a:ℤ):star (a4 n a)=a4 n (-a):=by
  simp only [a4,Complex.star_def,<-exp_conj];congr 1
  simp only [map_div₀,map_mul,map_ofNat,conj_ofReal,conj_I,map_intCast,map_natCast,Int.cast_neg];ring
lemma R6 (n:ℕ) (a:ℤ):(starRingEnd ℂ) (a4 n a)=a4 n (-a):=H2 n a
lemma o9 (n:ℕ) (a:ℤ):a4 n a*star (a4 n a)=1:=by
  rw [H2,<-t6,add_neg_cancel,j4]
lemma u9 (n:ℕ) (a:ℤ):a4 n a*(starRingEnd ℂ) (a4 n a)=1:=o9 n a
lemma t7 (n:ℕ) (a b:ℤ):a4 n a*star (a4 n b)=a4 n (a - b):=by
  rw [H2,<-t6,sub_eq_add_neg]
lemma P8 (n:ℕ) (a:ℤ) (m:ℕ):(a4 n a) ^ m=a4 n (a*m):=by
  induction m with
  | zero=>simp [j4]
  | succ k ih=>rw [pow_succ,ih,<-t6];congr 1;push_cast;ring
lemma B3 {n:ℕ} (hn:0 < n) (d:ℤ):a4 n d=1↔(n:ℤ) ∣ d:=by
  unfold a4;rw [exp_eq_one_iff]
  have hnC:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  constructor
  . rintro ⟨m,hm⟩
    have hpi:(2*Real.pi*I:ℂ)≠0:=by simp [Real.pi_ne_zero,I_ne_zero]
    have h1:(d:ℂ)=(m:ℂ)*(n:ℂ):=mul_left_cancel₀ hpi (by
      have hmul:2*Real.pi*I*(d:ℂ)=(m:ℂ)*(2*Real.pi*I)*(n:ℂ):=by
        rw [<-div_mul_cancel₀ (2*Real.pi*I*(d:ℂ)) hnC,hm]
      linear_combination hmul)
    have h2:d=m*(n:ℤ):=by exact_mod_cast h1
    exact ⟨m,by linarith⟩
  . rintro ⟨m,rfl⟩;refine ⟨m,?_⟩;push_cast;field_simp [hnC]
lemma y8 {n:ℕ} (hn:0 < n) (d:ℤ) (hd:¬ ((n:ℤ) ∣ d)) :
    (∑ t:Fin n,a4 n (d*t.1))=0:=by
  have hne:a4 n d≠1:=fun h=>hd ((B3 hn d).mp h)
  have hsum:(∑ t:Fin n,(a4 n d) ^ t.1)=0:=by
    rw [Fin.sum_univ_eq_sum_range (fun k=>(a4 n d) ^ k) n,geom_sum_eq hne,P8,
      (B3 hn _).mpr (dvd_mul_left (n:ℤ) d),sub_self,zero_div]
  convert hsum using 1;exact Finset.sum_congr rfl fun t _=>(P8 n d t.1).symm
lemma B4 {n:ℕ} (k l:Fin n) (hkl:k≠l):¬ ((n:ℤ) ∣ (k.1:ℤ) - (l.1:ℤ)):=by
  rintro ⟨q,hq⟩
  have hk:(k.1:ℤ) < n:=Int.ofNat_lt.mpr k.2
  have hl:(l.1:ℤ) < n:=Int.ofNat_lt.mpr l.2
  have hq0:q=0:=by nlinarith
  subst hq0;exact hkl (Fin.ext (by omega))
end RootsOfUnity
section EvenCase
open Matrix Complex
noncomputable def ag2 (n:ℕ) (hn:0 < n):SupportBlock n where
  supp i j:=i=j
  supp_symm _ _ h:=h.symm
  idx:=Fin n
  fintypeIdx:=inferInstance
  mat k:=diagonal fun i:Fin n=>a4 n ((k.1:ℤ)*(i.1:ℤ))
  isSymm _:=isSymm_diagonal _
  isUnitary k:=by
    rw [mem_unitaryGroup_iff];ext i j
    simp only [star_eq_conjTranspose,mul_apply,diagonal_apply,conjTranspose_apply,one_apply]
    by_cases hij:i=j
    . subst hij;simp [u9]
    . simp [hij,Ne.symm hij]
  orth k l hkl:=by
    rw [a3]
    have h1:∀ i:Fin n,(∑ j:Fin n,
        diagonal (fun x:Fin n=>a4 n ((k.1:ℤ)*(x.1:ℤ))) i j *
        star (diagonal (fun x:Fin n=>a4 n ((l.1:ℤ)*(x.1:ℤ))) i j)) =
        a4 n (((k.1:ℤ) - (l.1:ℤ))*(i.1:ℤ)):=fun i=>by
      rw [Finset.sum_eq_single i]
      . simp only [diagonal_apply_eq,t7];congr 1;ring
      . intro j _ hji;simp [diagonal_apply_ne _ hji.symm]
      . exact fun h=>absurd (Finset.mem_univ i) h
    simp_rw [h1];exact y8 hn _ (B4 k l hkl)
  supported _ _ _ h:=diagonal_apply_ne _ h
private lemma P9 (b:Fin 2):1 - b≠b:=by fin_cases b <;> decide
private lemma H3 {a b c:Fin 2} (h1:a≠c) (h2:b≠c):a=b:=by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
private lemma o0 {m:ℕ} (e:Fin (2*m) ≃ Fin m×Fin 2) (i x:Fin (2*m)) :
    ((e i).1=(e x).1/\(e i).2≠(e x).2)↔x=e.symm ((e i).1,1 - (e i).2):=by
  constructor
  . intro hx;apply e.injective;rw [Equiv.apply_symm_apply]
    exact Prod.ext hx.1.symm (H3 hx.2.symm (P9 (e i).2))
  . rintro rfl;simp only [Equiv.apply_symm_apply];exact ⟨trivial,(P9 _).symm⟩
noncomputable def X8 (m:ℕ) (hm:0 < m)
    (e:Fin (2*m) ≃ Fin m×Fin 2):SupportBlock (2*m) where
  supp i j:=(e i).1=(e j).1/\(e i).2≠(e j).2
  supp_symm _ _ h:=⟨h.1.symm,h.2.symm⟩
  idx:=Fin m
  fintypeIdx:=inferInstance
  mat k:=of fun i j =>
    if (e i).1=(e j).1/\(e i).2≠(e j).2 then a4 m ((k.1:ℤ)*((e i).1.1:ℤ)) else 0
  isSymm k:=by
    ext i j;simp only [transpose_apply,of_apply]
    by_cases h:(e j).1=(e i).1/\(e j).2≠(e i).2
    . rw [if_pos h,if_pos ⟨h.1.symm,h.2.symm⟩,h.1]
    . rw [if_neg h,if_neg fun x=>h ⟨x.1.symm,x.2.symm⟩]
  isUnitary k:=by
    rw [mem_unitaryGroup_iff];ext i j
    simp only [star_eq_conjTranspose,mul_apply,of_apply,conjTranspose_apply,one_apply]
    let p:=e.symm ((e i).1,1 - (e i).2)
    rw [Finset.sum_eq_single p]
    . rw [if_pos ((o0 e i p).mpr rfl)]
      by_cases hij:i=j
      . subst hij;rw [if_pos ((o0 e i p).mpr rfl),if_pos rfl];exact u9 m _
      . have hne:¬ ((e j).1=(e p).1/\(e j).2≠(e p).2):=fun hj=>by
          have hp:=(o0 e i p).mpr rfl
          exact hij (e.injective (Prod.ext (hp.1.trans hj.1.symm) (H3 hp.2 hj.2)))
        rw [if_neg hne,if_neg hij,star_zero,mul_zero]
    . intro x _ hxp;rw [if_neg (mt (o0 e i x).mp hxp),zero_mul]
    . exact fun h=>absurd (Finset.mem_univ p) h
  orth k l hkl:=by
    rw [a3]
    have hinner:∀ i:Fin (2*m),(∑ j:Fin (2*m),
        (if (e i).1=(e j).1/\(e i).2≠(e j).2 then a4 m ((k.1:ℤ)*((e i).1.1:ℤ)) else 0) *
        star (if (e i).1=(e j).1/\(e i).2≠(e j).2 then a4 m ((l.1:ℤ)*((e i).1.1:ℤ)) else 0)) =
        a4 m (((k.1:ℤ) - (l.1:ℤ))*((e i).1.1:ℤ)):=fun i=>by
      let p:=e.symm ((e i).1,1 - (e i).2)
      rw [Finset.sum_eq_single p]
      . rw [if_pos ((o0 e i p).mpr rfl),if_pos ((o0 e i p).mpr rfl),t7]
        congr 1;ring
      . intro x _ hxp;rw [if_neg (mt (o0 e i x).mp hxp),zero_mul]
      . exact fun h=>absurd (Finset.mem_univ p) h
    simp_rw [of_apply,hinner]
    rw [Fintype.sum_equiv e _ (fun ab:Fin m×Fin 2 =>
      a4 m (((k.1:ℤ) - (l.1:ℤ))*(ab.1.1:ℤ))) fun _=>rfl,Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [<-Finset.mul_sum,y8 hm _ (B4 k l hkl),mul_zero]
  supported _ _ _ h:=by simp [h]
def d4 (m:ℕ) (hm:0 < m) (r:Fin (2*m - 1)) (v:Fin (2*m)):Fin (2*m) :=
  if hv:v.1=2*m - 1 then ⟨r.1,by omega⟩
  else if v.1=r.1 then ⟨2*m - 1,by omega⟩
  else ⟨(2*r.1+(2*m - 1) - v.1) % (2*m - 1),
    Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩
private lemma j7 {M a b:ℕ} (hodd:M % 2=1) (ha:a < M) (hb:b < M)
    (h:(2*a) % M=(2*b) % M):a=b:=by
  have h1:=Nat.div_add_mod (2*a) M;have h2:=Nat.div_add_mod (2*b) M
  have hqa:(2*a)/M≤1:=Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
  have hqb:(2*b)/M≤1:=Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hqa with ha' | ha' <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hqb with hb' | hb' <;>
  (rw [ha'] at h1;rw [hb'] at h2;omega)
private lemma D7 {M a b c:ℕ} (ha:a < M) (hb:b < M)
    (h:(a+c) % M=(b+c) % M):a=b:=by
  have h1:(a:ℤ) ≡ (b:ℤ) [ZMOD (M:ℤ)] :=
    Int.ModEq.add_right_cancel' (c:ℤ) (by simpa [Nat.cast_add] using (show ((a+c:ℕ):ℤ) ≡ ((b+c:ℕ):ℤ) [ZMOD (M:ℤ)] by exact_mod_cast h))
  have hnat:a % M=b % M:=by exact_mod_cast h1
  rwa [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hnat
private lemma e7 {M r v:ℕ} (hv:v < M) :
    ((2*r+M - v) % M+v) % M=(2*r) % M:=by
  rw [Nat.mod_add_mod,Nat.sub_add_cancel (by omega),Nat.add_mod_right]
private lemma l9 {m h x:ℕ} (hh:h < m) (hx:x < m) :
    (h+(x+m - h) % m) % m=x:=by
  by_cases hle:h≤ x
  . have h1:(x+m - h) % m=x - h:=by
      rw [show x+m - h=(x - h)+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [h1,show h+(x - h)=x by omega,Nat.mod_eq_of_lt hx]
  . have h1:(x+m - h) % m=x+m - h:=Nat.mod_eq_of_lt (by omega)
    rw [h1,show h+(x+m - h)=x+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hx]
private lemma D8 {m h x:ℕ} (hh:h < m) (hx:x < m) (hne:x≠h) :
    (h+m - (m - (x+m - h) % m)) % m=x:=by
  have hd:0 < (x+m - h) % m/\(x+m - h) % m < m:=by
    refine ⟨?_,Nat.mod_lt _ (by omega)⟩
    by_cases hle:h≤ x
    . rw [show x+m - h=(x - h)+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)];omega
    . rw [Nat.mod_eq_of_lt (by omega)];omega
  rw [show h+m - (m - (x+m - h) % m)=h+(x+m - h) % m by omega]
  exact l9 hh hx
private lemma d6 {m h k:ℕ} (hh:h < m) (hk:k < m) :
    ((h+k) % m+m - h) % m=k:=by
  by_cases hle:h+k < m
  . rw [Nat.mod_eq_of_lt hle,show h+k+m - h=k+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hk]
  . rw [show h+k=(h+k - m)+m by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega:h+k - m < m),show h+k - m+m - h=k by omega,Nat.mod_eq_of_lt hk]
private lemma i7 {m h k:ℕ} (hh:h < m) (hk0:0 < k) (hk:k < m) :
    ((h+m - k) % m+m - h) % m=m - k:=by
  rw [show h+m - k=h+(m - k) by omega];exact d6 hh (by omega)
lemma m7 (m:ℕ) (hm:0 < m) (r:Fin (2*m - 1)) (v:Fin (2*m)) :
    d4 m hm r v≠v:=by
  unfold d4;split_ifs with h1 h2
  . intro heq;have:=congrArg Fin.val heq;dsimp at this;have:=r.2;omega
  . intro heq;have:=congrArg Fin.val heq;dsimp at this;have:=r.2;omega
  . intro heq
    have hval:(2*r.1+(2*m - 1) - v.1) % (2*m - 1)=v.1:=congrArg Fin.val heq
    have hlt_v:v.1 < 2*m - 1:=by omega
    have h3:=e7 (M:=2*m - 1) (r:=r.1) (v:=v.1) hlt_v
    rw [hval,<-two_mul] at h3
    exact h2 (j7 (by omega) hlt_v r.2 h3)
lemma H0 (m:ℕ) (hm:0 < m) (r:Fin (2*m - 1)) (v:Fin (2*m)) :
    d4 m hm r (d4 m hm r v)=v:=by
  have hMpos:0 < 2*m - 1:=by omega
  by_cases h1:v.1=2*m - 1
  . have hstep:d4 m hm r v=⟨r.1,by omega⟩:=by unfold d4;rw [dif_pos h1]
    rw [hstep];unfold d4;rw [dif_neg (Nat.ne_of_lt r.2),if_pos rfl];exact Fin.ext h1.symm
  . by_cases h2:v.1=r.1
    . have hstep:d4 m hm r v=⟨2*m - 1,by omega⟩:=by
        unfold d4;rw [dif_neg h1,if_pos h2]
      rw [hstep];unfold d4;rw [dif_pos rfl];exact Fin.ext h2.symm
    . have hlt_v:v.1 < 2*m - 1:=by omega
      set w:=(2*r.1+(2*m - 1) - v.1) % (2*m - 1)
      have hw_lt:w < 2*m - 1:=Nat.mod_lt _ hMpos
      have hw_ne_r:w≠r.1:=fun hwr=>by
        have hsum:=e7 (M:=2*m - 1) (r:=r.1) (v:=v.1) hlt_v
        change (w+v.1) % (2*m - 1)=(2*r.1) % (2*m - 1) at hsum
        rw [hwr] at hsum
        exact h2 (D7 hlt_v r.2 (by simpa [two_mul,add_comm] using hsum))
      have hstep:d4 m hm r v=⟨w,by omega⟩:=by
        unfold d4;rw [dif_neg h1,if_neg h2]
      rw [hstep];unfold d4;rw [dif_neg (Nat.ne_of_lt hw_lt),if_neg hw_ne_r]
      ext;dsimp
      exact D7 (Nat.mod_lt _ hMpos) hlt_v
        (by rw [e7 hw_lt,<-e7 hlt_v,add_comm])
lemma C7 (m:ℕ) (hm:0 < m) {i j:Fin (2*m)} (_hij:i≠j)
    {r1 r2:Fin (2*m - 1)}
    (h1:d4 m hm r1 i=j) (h2:d4 m hm r2 i=j):r1=r2:=by
  have hMpos:0 < 2*m - 1:=by omega
  unfold d4 at h1 h2
  by_cases hi:i.1=2*m - 1
  . rw [dif_pos hi] at h1 h2;have hval:=congrArg Fin.val (h1.trans h2.symm);exact Fin.ext hval
  . have hlt_i:i.1 < 2*m - 1:=by omega
    rw [dif_neg hi] at h1 h2
    by_cases hr1:i.1=r1.1 <;> by_cases hr2:i.1=r2.1
    . exact Fin.ext (hr1.symm.trans hr2)
    . rw [if_pos hr1] at h1;rw [if_neg hr2] at h2
      have:=congrArg Fin.val (h1.trans h2.symm);dsimp at this
      have:=Nat.mod_lt (2*r2.1+(2*m - 1) - i.1) hMpos;omega
    . rw [if_neg hr1] at h1;rw [if_pos hr2] at h2
      have:=congrArg Fin.val (h2.trans h1.symm);dsimp at this
      have:=Nat.mod_lt (2*r1.1+(2*m - 1) - i.1) hMpos;omega
    . rw [if_neg hr1] at h1;rw [if_neg hr2] at h2
      have c1:=e7 (M:=2*m - 1) (r:=r1.1) (v:=i.1) hlt_i
      have c2:=e7 (M:=2*m - 1) (r:=r2.1) (v:=i.1) hlt_i
      rw [show (2*r1.1+(2*m - 1) - i.1) % (2*m - 1)=j.1 from congrArg Fin.val h1] at c1
      rw [show (2*r2.1+(2*m - 1) - i.1) % (2*m - 1)=j.1 from congrArg Fin.val h2] at c2
      exact Fin.ext (j7 (by omega) r1.2 r2.2 (c1.symm.trans c2))
noncomputable def Q0 (m:ℕ) (f:Fin (2*m)->Fin (2*m))
    (hinv:Function.Involutive f) (hne:∀ x,f x≠x) :
    { e:Fin (2*m) ≃ Fin m×Fin 2 //
      ∀ i j,((e i).1=(e j).1/\(e i).2≠(e j).2)↔f i=j }:=by
  let S:Finset (Fin (2*m)):=Finset.univ.filter fun x=>x < f x
  have hdisj:Disjoint S (S.image f):=Finset.disjoint_left.mpr fun x hx hx'=>by
    rcases Finset.mem_image.mp hx' with ⟨y,hy,rfl⟩
    have h1:=(Finset.mem_filter.mp hx).2;rw [hinv y] at h1
    exact lt_asymm (Finset.mem_filter.mp hy).2 h1
  have hunion:S ∪ S.image f=Finset.univ:=by
    ext x;simp only [Finset.mem_union,Finset.mem_image,Finset.mem_univ,iff_true]
    rcases lt_trichotomy x (f x) with h | h | h
    . exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    . exact absurd h.symm (hne x)
    . exact Or.inr ⟨f x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hinv x];exact h⟩,hinv x⟩
  have hcardS:S.card=m:=by
    have htot:=congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj,Finset.card_image_of_injective S hinv.injective,
      Finset.card_univ,Fintype.card_fin] at htot;omega
  let eS:S ≃ Fin m:=Fintype.equivFinOfCardEq (by simp [hcardS])
  have hf_mem:∀ x,x ∉ S->f x ∈ S:=fun x hx=>by
    rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ x) with h1 | h2
    . exact absurd h1 hx
    . rcases Finset.mem_image.mp h2 with ⟨y,hy,rfl⟩;rwa [hinv y]
  have hf_not_mem:∀ x,x ∈ S->f x ∉ S:=fun x hx hfx =>
    Finset.disjoint_left.mp hdisj hfx (Finset.mem_image_of_mem f hx)
  let toF:Fin (2*m)->Fin m×Fin 2:=fun x =>
    if h:x ∈ S then (eS ⟨x,h⟩,0) else (eS ⟨f x,hf_mem x h⟩,1)
  let invF:Fin m×Fin 2->Fin (2*m):=fun p =>
    if p.2=0 then (eS.symm p.1).1 else f (eS.symm p.1).1
  let e:Fin (2*m) ≃ Fin m×Fin 2:=⟨toF,invF,
    fun x=>by
      dsimp [toF,invF];by_cases h:x ∈ S
      . simp [h]
      . simp only [dif_neg h];rw [if_neg (by decide:(1:Fin 2)≠0),Equiv.symm_apply_apply];exact hinv x,
    fun ⟨a,b⟩=>by
      dsimp [toF,invF];fin_cases b
      . simp
      . have hnot:f (eS.symm a).1 ∉ S:=hf_not_mem _ (eS.symm a).2
        change toF (invF (a,1))=(a,1);dsimp [toF,invF];rw [dif_neg hnot]
        refine Prod.ext ?_ rfl
        rw [show (⟨f (f (eS.symm a).1),hf_mem _ hnot⟩:S)=eS.symm a from Subtype.ext (hinv _),
          Equiv.apply_symm_apply]⟩
  refine ⟨e,fun i j=>⟨?_,?_⟩⟩
  . rintro ⟨h1,h2⟩;dsimp [e,toF] at h1 h2
    split_ifs at h1 h2 with hi hj
    . exact absurd rfl h2
    . have hval:=congrArg Subtype.val (eS.injective h1);dsimp at hval;rw [hval,hinv]
    . exact congrArg Subtype.val (eS.injective h1)
    . exact absurd rfl h2
  . rintro rfl;dsimp [e,toF]
    by_cases hi:i ∈ S
    . simp only [dif_pos hi,dif_neg (hf_not_mem i hi)]
      exact ⟨congrArg eS (Subtype.ext (hinv i).symm),by decide⟩
    . simp only [dif_neg hi,dif_pos (hf_mem i hi)];exact ⟨trivial,by decide⟩
theorem Z2 (m:ℕ) (hm:0 < m):HasOBSU (2*m):=by
  let ev (r:Fin (2*m - 1)) :=
    Q0 m (d4 m hm r) (H0 m hm r) (m7 m hm r)
  let blocks:Option (Fin (2*m - 1))->SupportBlock (2*m)
    | none=>ag2 (2*m) (by omega)
    | some r=>X8 m hm (ev r).1
  refine k4 blocks ?_ ?_
  . rintro (rfl | r1) (rfl | r2) hne i j ⟨h1,h2⟩
    . exact hne rfl
    . change i=j at h1;subst h1;exact m7 m hm r2 i ((ev r2).2 i i |>.mp h2)
    . change i=j at h2;subst h2;exact m7 m hm r1 i ((ev r1).2 i i |>.mp h1)
    . have hp1:=(ev r1).2 i j |>.mp h1;have hp2:=(ev r2).2 i j |>.mp h2
      have hij:i≠j:=fun heq=>m7 m hm r1 i (heq ▸ hp1)
      exact (fun h=>hne (congrArg some h)) (C7 m hm hij hp1 hp2)
  . rw [Fintype.sum_option]
    change Fintype.card (Fin (2*m))+(∑ _:Fin (2*m - 1),Fintype.card (Fin m))=(2*m+1).choose 2
    simp only [Fintype.card_fin,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.choose_two_right]
    rw [show 2*m+1 - 1=2*m by omega,
      show (2*m+1)*(2*m)=2*(m*(2*m+1)) by ring,
      Nat.mul_div_cancel_left _ (by decide:0 < 2)]
    zify [show 1≤2*m by omega];ring
end EvenCase
section SkewHadamard
open Matrix Complex
structure SkewCore (n:ℕ) where
  S:Fin n->Fin n->ℝ
  diag_zero:∀ i,S i i=0
  skew:∀ i j,S j i=-S i j
  sq_eq_one:∀ i j,i≠j->S i j*S i j=1
  row_sum:∀ i,(∑ j:Fin n,S i j)=0
  row_dot:∀ i j,i≠j->(∑ k:Fin n,S i k*S j k)=-1
structure NormHadamard (m:ℕ) where
  H:Fin m->Fin m->ℝ
  sq_eq_one:∀ k r,H k r*H k r=1
  col_zero:∀ k (h0:0 < m),H k ⟨0,h0⟩=1
  row_orth:∀ k l,k≠l->(∑ r:Fin m,H k r*H l r)=0
def b6 (n:ℕ) (v j:Fin n):Fin n :=
  ⟨(2*v.1+n - j.1) % n,Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0=>by subst h0;exact Fin.elim0 v)⟩
private lemma s9 {n:ℕ} (v:Fin n):b6 n v v=v:=by
  ext;simp only [b6];have:=v.2
  rw [show 2*v.1+n - v.1=v.1+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt v.2]
private lemma d9 {n:ℕ} (v j:Fin n) :
    b6 n v (b6 n v j)=j:=by
  ext;simp only [b6]
  have hpos:0 < n:=Nat.pos_of_ne_zero fun h0=>by subst h0;exact Fin.elim0 v
  have hw:(2*v.1+n - j.1) % n < n:=Nat.mod_lt _ hpos
  exact D7 (Nat.mod_lt _ hpos) j.2
    (by rw [e7 hw,<-e7 j.2,add_comm])
private lemma C3 {n:ℕ} (hodd:n % 2=1) {v j:Fin n} (hjv:j≠v) :
    b6 n v j≠j:=fun heq=>by
  have h1:=e7 (M:=n) (r:=v.1) (v:=j.1) j.2
  rw [show (2*v.1+n - j.1) % n=j.1 from congrArg Fin.val heq,<-two_mul] at h1
  exact hjv (Fin.ext (j7 hodd j.2 v.2 h1))
private lemma F6 {n:ℕ} (hodd:n % 2=1) {v w j:Fin n}
    (h1:b6 n v j=b6 n w j):v=w:=by
  have c1:=e7 (M:=n) (r:=v.1) (v:=j.1) j.2
  have c2:=e7 (M:=n) (r:=w.1) (v:=j.1) j.2
  rw [show (2*v.1+n - j.1) % n=(2*w.1+n - j.1) % n from congrArg Fin.val h1] at c1
  exact Fin.ext (j7 hodd v.2 w.2 (c1.symm.trans c2))
def b8 (m:ℕ) (hm:0 < m) (v j:Fin (2*m - 1)):Fin m :=
  let n:=2*m - 1
  let d:=(j.1+n - v.1) % n
  ⟨if d < m then d else n - d,by
    have hd:d < n:=Nat.mod_lt _ (by omega)
    split_ifs <;> omega⟩
private lemma H4 (m:ℕ) (hm:0 < m) (v j:Fin (2*m - 1)) :
    b8 m hm v (b6 (2*m - 1) v j)=b8 m hm v j:=by
  let n:=2*m - 1
  have hpos:0 < n:=by omega
  ext
  let d:=(j.1+n - v.1) % n
  let w:=(b6 n v j).1
  let d':=(w+n - v.1) % n
  change (if d' < m then d' else n - d')=(if d < m then d else n - d)
  have hd:d < n:=Nat.mod_lt _ hpos
  have hd':d' < n:=Nat.mod_lt _ hpos
  have hsum:(d+d') % n=0:=by
    have hwj:(w+j.1) % n=(2*v.1) % n:=e7 j.2
    dsimp [d,d']
    rw [<-Nat.add_mod,show (j.1+n - v.1)+(w+n - v.1)=(w+j.1)+2*(n - v.1) by have:=v.2;omega,
      Nat.add_mod,hwj,<-Nat.add_mod,
      show 2*v.1+2*(n - v.1)=2*n by have:=v.2;omega,Nat.mul_mod_left]
  by_cases hd0:d=0
  . have hd'0:d'=0:=by rwa [hd0,zero_add,Nat.mod_eq_of_lt hd'] at hsum
    simp [hd0,hd'0]
  . have hdiv:=Nat.div_add_mod (d+d') n
    rw [hsum,add_zero] at hdiv
    have hq:(d+d')/n≤1:=Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr (by omega))
    have hd'_eq:d'=n - d:=by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with hq' | hq' <;> (rw [hq'] at hdiv;omega)
    rw [hd'_eq];split_ifs <;> omega
private lemma v9 (m:ℕ) (hm:0 < m) (v j:Fin (2*m - 1)) :
    (b8 m hm v j).1=0↔j=v:=by
  let n:=2*m - 1
  let d:=(j.1+n - v.1) % n
  change (if d < m then d else n - d)=0↔j=v
  have hd:d < n:=Nat.mod_lt _ (by omega)
  have hd0:d=0↔j=v:=by
    constructor
    . intro h
      have h2:=l9 v.2 j.2
      change (v.1+d) % n=j.1 at h2
      rw [h,add_zero,Nat.mod_eq_of_lt v.2] at h2
      exact Fin.ext h2.symm
    . rintro rfl;simp [d,show j.1+n - j.1=n by omega]
  split_ifs with h
  . exact hd0
  . exact ⟨fun h0=>by omega,fun hjv=>by have:=hd0.mpr hjv;omega⟩
private lemma F7 (m:ℕ) (hm:0 < m) (v:Fin (2*m - 1))
    (r:Fin m) (hr:0 < r.1) :
    (Finset.univ.filter fun j:Fin (2*m - 1)=>b8 m hm v j=r).card=2:=by
  let n:=2*m - 1
  have hpos:0 < n:=by omega
  have hrn:r.1 < n:=by have:=r.2;omega
  let j1:Fin (2*m - 1):=⟨(v.1+r.1) % n,Nat.mod_lt _ hpos⟩
  let j2:Fin (2*m - 1):=⟨(v.1+n - r.1) % n,Nat.mod_lt _ hpos⟩
  have hd1:(j1.1+n - v.1) % n=r.1:=d6 v.2 hrn
  have hd2:(j2.1+n - v.1) % n=n - r.1:=i7 v.2 hr hrn
  have hj1_ne_j2:j1≠j2:=fun heq=>by
    have hv:j1.1=j2.1:=congrArg Fin.val heq
    rw [hv,hd2] at hd1;omega
  have hset:Finset.univ.filter (fun j:Fin (2*m - 1)=>b8 m hm v j=r)={j1,j2}:=by
    ext j;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    let d:=(j.1+n - v.1) % n
    have hj_of_d:j.1=(v.1+d) % n:=(l9 v.2 j.2).symm
    constructor
    . intro h
      have hval:(if d < m then d else n - d)=r.1:=congrArg Fin.val h
      by_cases hdm:d < m
      . rw [if_pos hdm] at hval;exact Or.inl (Fin.ext (by rw [hj_of_d,hval]))
      . rw [if_neg hdm] at hval
        have hd_eq:d=n - r.1:=by have:=Nat.mod_lt (j.1+n - v.1) hpos;omega
        exact Or.inr (Fin.ext (by rw [hj_of_d,hd_eq];dsimp [j2];congr 1;omega))
    . rintro (rfl | rfl)
      . ext;change (if (j1.1+n - v.1) % n < m then (j1.1+n - v.1) % n
          else n - (j1.1+n - v.1) % n)=r.1;rw [hd1,if_pos r.2]
      . ext;change (if (j2.1+n - v.1) % n < m then (j2.1+n - v.1) % n
          else n - (j2.1+n - v.1) % n)=r.1;rw [hd2,if_neg (by have:=r.2;omega)];omega
  rw [hset,Finset.card_pair hj1_ne_j2]
theorem d7 (m:ℕ) (hm:2≤ m)
    (sc:SkewCore (2*m - 1)) (nh:NormHadamard m):HasOBSU (2*m - 1):=by
  set n:=2*m - 1
  have hm_pos:0 < m:=by omega
  have hn_odd:n % 2=1:=by omega
  have hnp1:(n:ℂ)+1≠0:=by exact_mod_cast (by positivity:(0:ℝ) < (n:ℝ)+1).ne'
  let rn:ℝ:=Real.sqrt (n:ℝ)
  let rnp1:ℝ:=Real.sqrt ((n:ℝ)+1)
  let rdisc:ℝ:=Real.sqrt ((n:ℝ) ^ 2+2*(n:ℝ))
  have hrn_sq:(rn:ℂ)*(rn:ℂ)=(n:ℂ):=by norm_cast;exact Real.mul_self_sqrt (by positivity)
  have hrnp1_sq:(rnp1:ℂ)*(rnp1:ℂ)=(n:ℂ)+1:=by
    have:rnp1*rnp1=(n:ℝ)+1:=Real.mul_self_sqrt (by positivity);exact_mod_cast this
  have hrdisc_sq:(rdisc:ℂ)*(rdisc:ℂ)=(n:ℂ) ^ 2+2*(n:ℂ):=by
    have:rdisc*rdisc=(n:ℝ) ^ 2+2*(n:ℝ):=Real.mul_self_sqrt (by positivity);exact_mod_cast this
  let a:ℂ:=(1+I*(rdisc:ℂ))/((n:ℂ)+1) ^ 2
  have ha_star:star a=(1 - I*(rdisc:ℂ))/((n:ℂ)+1) ^ 2:=by
    simp only [a,Complex.star_def,map_div₀,map_add,map_one,map_mul,conj_I,conj_ofReal,map_pow,map_natCast];ring
  have ha_norm:a*star a=1/((n:ℂ)+1) ^ 2:=by
    rw [ha_star];dsimp [a];field_simp [hnp1]
    calc (1+I*(rdisc:ℂ))*(1 - I*(rdisc:ℂ))
        = 1 - I ^ 2*((rdisc:ℂ)*(rdisc:ℂ)):=by ring
      _=1 - (-1)*((n:ℂ) ^ 2+2*(n:ℂ)):=by rw [I_sq,hrdisc_sq]
      _=((n:ℂ)+1) ^ 2:=by ring
  have ha_add_star:a+star a=2/((n:ℂ)+1) ^ 2:=by
    rw [ha_star];dsimp [a];field_simp [hnp1];ring
  let W:Fin n->Fin n->ℂ:=fun v j=>if j=v then 1 else a*(1+I*(rn:ℂ)*(sc.S v j:ℂ))
  have hW_norm:∀ v j,j≠v->W v j*star (W v j)=1/((n:ℂ)+1):=fun v j hjv=>by
    simp only [W,if_neg hjv,star_mul,star_add,star_one,Complex.star_def,conj_I,conj_ofReal]
    have hS:(sc.S v j:ℂ)*(sc.S v j:ℂ)=1:=by exact_mod_cast sc.sq_eq_one v j hjv.symm
    have hprod:(1+I*(rn:ℂ)*(sc.S v j:ℂ))*(1 + -I*(rn:ℂ)*(sc.S v j:ℂ))=(n:ℂ)+1:=by
      calc _=1 - I ^ 2*((rn:ℂ)*(rn:ℂ))*((sc.S v j:ℂ)*(sc.S v j:ℂ)):=by ring
        _=1 - (-1)*(n:ℂ)*1:=by rw [I_sq,hrn_sq,hS]
        _=(n:ℂ)+1:=by ring
    calc a*(1+I*(rn:ℂ)*(sc.S v j:ℂ))*((1+(sc.S v j:ℂ)*((rn:ℂ) * -I))*(starRingEnd ℂ) a)
        = (a*star a)*((1+I*(rn:ℂ)*(sc.S v j:ℂ))*(1 + -I*(rn:ℂ)*(sc.S v j:ℂ))):=by
          simp only [Complex.star_def];ring
      _=(1/((n:ℂ)+1) ^ 2)*((n:ℂ)+1):=by rw [ha_norm,hprod]
      _=1/((n:ℂ)+1):=by field_simp [hnp1]
  have hW_orth:∀ v w,v≠w->(∑ j:Fin n,W v j*star (W w j))=0:=fun v w hvw=>by
    let T:=(Finset.univ.erase w).erase v
    have hvw_mem:v ∈ Finset.univ.erase w:=Finset.mem_erase.mpr ⟨hvw,Finset.mem_univ v⟩
    rw [<-Finset.add_sum_erase _ _ (Finset.mem_univ w),<-Finset.add_sum_erase _ _ hvw_mem]
    have hskew:(sc.S w v:ℂ)=-(sc.S v w:ℂ):=by exact_mod_cast sc.skew v w
    have hdiag_pair:W v w*star (W w w)+W v v*star (W w v) =
        (2/((n:ℂ)+1) ^ 2)*(1+I*(rn:ℂ)*(sc.S v w:ℂ)):=by
      simp only [W,if_pos rfl,if_neg hvw,if_neg hvw.symm,star_one,mul_one,one_mul,
        star_mul,star_add,Complex.star_def,conj_I,conj_ofReal]
      rw [hskew]
      calc _=(a+star a)*(1+I*(rn:ℂ)*(sc.S v w:ℂ)):=by simp only [Complex.star_def];ring
        _=_:=by rw [ha_add_star]
    have hrest:(∑ j ∈ T,W v j*star (W w j)) =
        -(2/((n:ℂ)+1) ^ 2)*(1+I*(rn:ℂ)*(sc.S v w:ℂ)):=by
      have hterm:∀ j ∈ T,W v j*star (W w j)=(1/((n:ℂ)+1) ^ 2) *
          (1+I*(rn:ℂ)*((sc.S v j:ℂ) - (sc.S w j:ℂ))+(n:ℂ)*((sc.S v j:ℂ)*(sc.S w j:ℂ))):=by
        intro j hj
        have hjv:j≠v:=(Finset.mem_erase.mp hj).1
        have hjw:j≠w:=(Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp only [W,if_neg hjv,if_neg hjw,star_mul,star_add,star_one,Complex.star_def,conj_I,conj_ofReal]
        calc _=(a*star a)*(1+I*(rn:ℂ)*((sc.S v j:ℂ) - (sc.S w j:ℂ)) -
              I ^ 2*((rn:ℂ)*(rn:ℂ))*((sc.S v j:ℂ)*(sc.S w j:ℂ))):=by simp only [Complex.star_def];ring
          _=_:=by rw [ha_norm,I_sq,hrn_sq];ring
      rw [Finset.sum_congr rfl hterm,<-Finset.mul_sum]
      have hcardT:(T.card:ℂ)=(n:ℂ) - 2:=by
        have hc:T.card=n - 2:=by
          simp only [T,Finset.card_erase_of_mem hvw_mem,Finset.card_erase_of_mem (Finset.mem_univ w),
            Finset.card_univ,Fintype.card_fin];omega
        rw [hc];exact Nat.cast_sub (by omega:2≤ n)
      have hvv:(sc.S v v:ℂ)=0:=by exact_mod_cast sc.diag_zero v
      have hww:(sc.S w w:ℂ)=0:=by exact_mod_cast sc.diag_zero w
      have hsumSv:(∑ j ∈ T,(sc.S v j:ℂ))=-(sc.S v w:ℂ):=by
        have htot:(∑ j:Fin n,(sc.S v j:ℂ))=0:=by exact_mod_cast sc.row_sum v
        rw [<-Finset.add_sum_erase _ _ (Finset.mem_univ w),<-Finset.add_sum_erase _ _ hvw_mem,hvv,zero_add] at htot
        linear_combination htot
      have hsumSw:(∑ j ∈ T,(sc.S w j:ℂ))=(sc.S v w:ℂ):=by
        have htot:(∑ j:Fin n,(sc.S w j:ℂ))=0:=by exact_mod_cast sc.row_sum w
        rw [<-Finset.add_sum_erase _ _ (Finset.mem_univ w),<-Finset.add_sum_erase _ _ hvw_mem,
          hww,zero_add,hskew] at htot
        linear_combination htot
      have hsumDot:(∑ j ∈ T,(sc.S v j:ℂ)*(sc.S w j:ℂ))=-1:=by
        have htot:(∑ j:Fin n,(sc.S v j:ℂ)*(sc.S w j:ℂ))=-1:=by exact_mod_cast sc.row_dot v w hvw
        rw [<-Finset.add_sum_erase _ _ (Finset.mem_univ w),<-Finset.add_sum_erase _ _ hvw_mem,
          hvv,hww,zero_mul,mul_zero,zero_add,zero_add] at htot;exact htot
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
        hcardT,<-Finset.mul_sum,Finset.sum_sub_distrib,hsumSv,hsumSw,<-Finset.mul_sum,hsumDot];ring
    linear_combination hdiag_pair+hrest
  let beta:Fin n->Fin n->Fin n->ℂ:=fun v p q=>if sc.S v p=sc.S v q then W v p else a*(rnp1:ℂ)
  have hbeta_symm:∀ v p q,beta v p q=beta v q p:=fun v p q=>by
    dsimp [beta];by_cases h:sc.S v p=sc.S v q
    . rw [if_pos h,if_pos h.symm]
      by_cases hpv:p=v
      . subst hpv;have hqv:q=p:=by
          by_contra hne;have h1:=sc.sq_eq_one p q (Ne.symm hne);rw [<-h,sc.diag_zero p,zero_mul] at h1;norm_num at h1
        rw [hqv]
      . have hqv:q≠v:=fun hq=>by
          subst hq;have h1:=sc.sq_eq_one q p (Ne.symm hpv);rw [h,sc.diag_zero q,zero_mul] at h1;norm_num at h1
        simp [W,hpv,hqv,h]
    . rw [if_neg h,if_neg (Ne.symm h)]
  have hbeta_norm:∀ v p q,p≠v->q≠v->beta v p q*star (beta v p q)=1/((n:ℂ)+1):=by
    intro v p q hpv hqv;dsimp [beta];by_cases h:sc.S v p=sc.S v q
    . rw [if_pos h];exact hW_norm v p hpv
    . rw [if_neg h];simp only [map_mul,conj_ofReal]
      calc _=(a*star a)*((rnp1:ℂ)*(rnp1:ℂ)):=by simp only [Complex.star_def];ring
        _=(1/((n:ℂ)+1) ^ 2)*((n:ℂ)+1):=by rw [ha_norm,hrnp1_sq]
        _=1/((n:ℂ)+1):=by field_simp [hnp1]
  have hsum2:∀ (i p:Fin n),p≠i->∀ g:Fin n->ℂ,(∀ x,x≠i->x≠p->g x=0) ->
      (∑ x:Fin n,g x)=g i+g p:=fun i p hpi g hg=>by
    rw [<-Finset.add_sum_erase _ _ (Finset.mem_univ i),
      <-Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpi,Finset.mem_univ p⟩),
      Finset.sum_eq_zero fun x hx =>
        hg x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1,add_zero]
  have hnp_ne_v:∀ {v i:Fin n},i≠v->b6 n v i≠v:=fun {v i} hiv h =>
    hiv (by have:=congrArg (b6 n v) h;rwa [d9,s9] at this)
  let off (v:Fin n) (k:Fin m) (i j:Fin n):ℂ :=
    I*(rn:ℂ)*(nh.H k (b8 m hm_pos v i):ℂ)*beta v i j
  have hoff_prod:∀ v k l i,i≠v ->
      off v k i (b6 n v i)*star (off v l i (b6 n v i)) =
        ((n:ℂ)/((n:ℂ)+1)) *
          ((nh.H k (b8 m hm_pos v i):ℂ)*(nh.H l (b8 m hm_pos v i):ℂ)):=by
    intro v k l i hiv
    simp only [off,Complex.star_def,map_mul,conj_I,conj_ofReal]
    have hb:=hbeta_norm v i (b6 n v i) hiv (hnp_ne_v hiv)
    simp only [Complex.star_def] at hb
    calc _=(-I ^ 2)*((rn:ℂ)*(rn:ℂ)) *
          (beta v i (b6 n v i)*(starRingEnd ℂ) (beta v i (b6 n v i))) *
          ((nh.H k (b8 m hm_pos v i):ℂ)*(nh.H l (b8 m hm_pos v i):ℂ)):=by ring
      _=(-(-1))*(n:ℂ)*(1/((n:ℂ)+1)) *
          ((nh.H k (b8 m hm_pos v i):ℂ)*(nh.H l (b8 m hm_pos v i):ℂ)):=by
          rw [I_sq,hrn_sq,hb]
      _=_:=by ring
  let U:Fin n×Fin m->SquareMatrix n:=fun vk =>
    of fun i j=>if i=j then W vk.1 i else if j=b6 n vk.1 i then off vk.1 vk.2 i j else 0
  refine ⟨Fin n×Fin m,inferInstance,?_,U,?_,?_,?_⟩
  . simp only [Fintype.card_prod,Fintype.card_fin,Nat.choose_two_right]
    rw [show n+1 - 1=n by omega,show n+1=2*m by omega,show 2*m*n=2*(n*m) by ring,
      Nat.mul_div_cancel_left _ (by decide:0 < 2)]
  . rintro ⟨v,k⟩;ext i j;simp only [U,transpose_apply,of_apply]
    by_cases hij:j=i
    . subst hij;simp
    . rw [if_neg hij,if_neg (Ne.symm hij)]
      by_cases hp:i=b6 n v j
      . have hp':j=b6 n v i:=by rw [hp,d9]
        rw [if_pos hp,if_pos hp'];simp only [off,hbeta_symm v j i]
        congr 2;rw [hp,H4]
      . rw [if_neg hp,if_neg fun h=>hp (by rw [h,d9])]
  . rintro ⟨v,k⟩;rw [mem_unitaryGroup_iff];ext i j
    simp only [U,star_eq_conjTranspose,mul_apply,of_apply,conjTranspose_apply,one_apply]
    by_cases hiv:i=v
    . subst hiv;rw [Finset.sum_eq_single i]
      . rw [if_pos rfl];by_cases hij:i=j
        . subst hij;simp [W]
        . have hjne:i≠b6 n i j:=fun h=>hij (by
            have:=congrArg (b6 n i) h;rwa [s9,d9] at this)
          rw [if_neg (Ne.symm hij),if_neg hjne,if_neg hij,star_zero,mul_zero]
      . intro x _ hxi;rw [if_neg (Ne.symm hxi),if_neg (by rw [s9];exact hxi),zero_mul]
      . exact fun h=>absurd (Finset.mem_univ i) h
    . set p:=b6 n v i
      have hpv:p≠v:=hnp_ne_v hiv
      have hpi:p≠i:=C3 hn_odd hiv
      rw [hsum2 i p hpi _ fun x hxi hxp=>by rw [if_neg (Ne.symm hxi),if_neg hxp,zero_mul]]
      rw [if_pos rfl,if_neg (Ne.symm hpi),if_pos rfl]
      by_cases hij:i=j
      . subst hij;rw [if_pos rfl,if_neg (Ne.symm hpi),if_pos rfl,if_pos rfl]
        have hHsq:(nh.H k (b8 m hm_pos v i):ℂ)*(nh.H k (b8 m hm_pos v i):ℂ)=1:=by
          exact_mod_cast nh.sq_eq_one k _
        rw [hW_norm v i hiv,hoff_prod v k k i hiv,hHsq];field_simp [hnp1];ring
      . rw [if_neg (Ne.symm hij),if_neg hij]
        by_cases hjp:j=p
        . subst hjp
          have hip:i=b6 n v p:=(d9 v i).symm
          rw [if_pos hip,if_pos rfl]
          have hnp_idx:b8 m hm_pos v p=b8 m hm_pos v i:=H4 m hm_pos v i
          simp only [off,hnp_idx,hbeta_symm v p i]
          by_cases hS:sc.S v i=sc.S v p
          . have hWp:W v p=W v i:=by simp [W,hiv,hpv,hS]
            have hbi:beta v i p=W v i:=by simp [beta,hS]
            rw [hWp,hbi];simp only [star_mul,Complex.star_def,conj_I,conj_ofReal];ring
          . have hbi:beta v i p=a*(rnp1:ℂ):=by simp [beta,hS]
            have hSopp:sc.S v p=-sc.S v i:=by
              have h1:=sc.sq_eq_one v i (Ne.symm hiv);have h2:=sc.sq_eq_one v p (Ne.symm hpv)
              rcases mul_eq_zero.mp (by nlinarith:(sc.S v p - sc.S v i)*(sc.S v p+sc.S v i)=0) with h | h
              . exact absurd (by linarith) hS
              . linarith
            rw [hbi];simp only [W,if_neg hiv,if_neg hpv,hSopp,Complex.star_def,map_mul,map_add,
              map_one,map_neg,conj_I,conj_ofReal,ofReal_neg];ring
        . have h1:i≠b6 n v j:=fun h=>hjp (by
            have:=congrArg (b6 n v) h;rw [d9] at this;exact this.symm)
          have h2:p≠b6 n v j:=fun h=>hij (by
            have:=congrArg (b6 n v) h;rwa [d9,d9] at this)
          rw [if_neg h1,if_neg hjp,if_neg h2,star_zero,mul_zero,zero_add,mul_zero]
  . rintro ⟨v,k⟩ ⟨w,l⟩ hne;rw [a3]
    by_cases hvw:v=w
    . subst hvw;have hkl:k≠l:=fun h=>hne (by subst h;rfl)
      have hrow:∀ i:Fin n,(∑ j:Fin n,U (v,k) i j*star (U (v,l) i j)) =
          if i=v then 1 else (1/((n:ℂ)+1))+((n:ℂ)/((n:ℂ)+1)) *
            ((nh.H k (b8 m hm_pos v i):ℂ)*(nh.H l (b8 m hm_pos v i):ℂ)):=fun i=>by
        by_cases hiv:i=v
        . subst hiv;rw [if_pos rfl,Finset.sum_eq_single i]
          . simp [U,W]
          . intro j _ hji;simp [U,Ne.symm hji,show j≠b6 n i i by rw [s9];exact hji]
          . exact fun h=>absurd (Finset.mem_univ i) h
        . rw [if_neg hiv];set p:=b6 n v i;have hpi:p≠i:=C3 hn_odd hiv
          rw [hsum2 i p hpi _ fun j hji hjp=>by
            have hjp':j≠b6 n v i:=hjp
            simp only [U,of_apply,if_neg (Ne.symm hji),if_neg hjp',zero_mul]]
          have hd:U (v,k) i i*star (U (v,l) i i)=1/((n:ℂ)+1):=by simpa [U] using hW_norm v i hiv
          have ho:U (v,k) i p*star (U (v,l) i p)=((n:ℂ)/((n:ℂ)+1)) *
              ((nh.H k (b8 m hm_pos v i):ℂ)*(nh.H l (b8 m hm_pos v i):ℂ)):=by
            have hp_eq:p=b6 n v i:=rfl
            simp only [U,of_apply,if_neg (Ne.symm hpi),if_pos hp_eq]
            change off v k i (b6 n v i)*star (off v l i (b6 n v i))=_
            exact hoff_prod v k l i hiv
          rw [hd,ho]
      simp_rw [hrow];rw [<-Finset.add_sum_erase _ _ (Finset.mem_univ v),if_pos rfl]
      have hcongr:∀ i ∈ Finset.univ.erase v,
          (if i=v then (1:ℂ) else (1/((n:ℂ)+1))+((n:ℂ)/((n:ℂ)+1)) *
            ((nh.H k (b8 m hm_pos v i):ℂ)*(nh.H l (b8 m hm_pos v i):ℂ))) =
          (1/((n:ℂ)+1))+((n:ℂ)/((n:ℂ)+1)) *
            ((nh.H k (b8 m hm_pos v i):ℂ)*(nh.H l (b8 m hm_pos v i):ℂ)) :=
        fun i hi=>if_neg (Finset.mem_erase.mp hi).1
      rw [Finset.sum_congr rfl hcongr,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,<-Finset.mul_sum]
      have hc:((Finset.univ.erase v).card:ℂ)=(n:ℂ) - 1:=by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ,Fintype.card_fin]
        simpa using Nat.cast_sub (R:=ℂ) (by omega:1≤ n)
      have hHsum:(∑ i ∈ Finset.univ.erase v,
          (nh.H k (b8 m hm_pos v i):ℂ)*(nh.H l (b8 m hm_pos v i):ℂ))=-2:=by
        rw [<-Finset.sum_fiberwise_of_maps_to (g:=fun i=>b8 m hm_pos v i)
          (t:=Finset.univ.erase (⟨0,hm_pos⟩:Fin m))]
        . have hcard2:∀ r ∈ Finset.univ.erase (⟨0,hm_pos⟩:Fin m),
              (∑ i ∈ (Finset.univ.erase v).filter (fun i=>b8 m hm_pos v i=r),
                (nh.H k (b8 m hm_pos v i):ℂ)*(nh.H l (b8 m hm_pos v i):ℂ)) =
              2*((nh.H k r:ℂ)*(nh.H l r:ℂ)):=fun r hr=>by
            have hr_pos:0 < r.1:=Nat.pos_of_ne_zero fun h0=>(Finset.mem_erase.mp hr).1 (Fin.ext h0)
            rw [Finset.sum_congr rfl fun i hi=>by rw [(Finset.mem_filter.mp hi).2]]
            have hfeq:(Finset.univ.erase v).filter (fun i=>b8 m hm_pos v i=r) =
                Finset.univ.filter (fun i=>b8 m hm_pos v i=r):=by
              ext i;simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,true_and]
              exact ⟨fun h=>h.2,fun h=>⟨fun hiv=>by
                have:=(v9 m hm_pos v i).mpr hiv;rw [h] at this;omega,h⟩⟩
            rw [hfeq,Finset.sum_const,F7 m hm_pos v r hr_pos];simp [nsmul_eq_mul]
          rw [Finset.sum_congr rfl hcard2,<-Finset.mul_sum]
          have htot:(∑ r:Fin m,(nh.H k r:ℂ)*(nh.H l r:ℂ))=0:=by exact_mod_cast nh.row_orth k l hkl
          rw [<-Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0,hm_pos⟩:Fin m)),
            show (nh.H k ⟨0,hm_pos⟩:ℂ)=1 by exact_mod_cast nh.col_zero k hm_pos,
            show (nh.H l ⟨0,hm_pos⟩:ℂ)=1 by exact_mod_cast nh.col_zero l hm_pos,one_mul] at htot
          linear_combination 2*htot
        . intro i hi;exact Finset.mem_erase.mpr ⟨fun hr0 =>
            (Finset.mem_erase.mp hi).1 ((v9 m hm_pos v i).mp (congrArg Fin.val hr0)),Finset.mem_univ _⟩
      rw [hc,hHsum];field_simp [hnp1];ring
    . have hrow:∀ i:Fin n,(∑ j:Fin n,U (v,k) i j*star (U (w,l) i j))=W v i*star (W w i):=fun i=>by
        rw [Finset.sum_eq_single i]
        . simp [U]
        . intro j _ hji
          by_cases h1:j=b6 n v i
          . simp [U,Ne.symm hji,show j≠b6 n w i from fun h2=>hvw (F6 hn_odd (h1.symm.trans h2))]
          . simp [U,Ne.symm hji,h1]
        . exact fun h=>absurd (Finset.mem_univ i) h
      simp_rw [hrow];exact hW_orth v w hvw
private def F9 (m:ℕ):Fin m⊕Fin m ≃ Fin (2*m) where
  toFun
    | Sum.inl j=>⟨j.1,by omega⟩
    | Sum.inr j=>⟨m+j.1,by omega⟩
  invFun r:=if h:r.1 < m then Sum.inl ⟨r.1,h⟩ else Sum.inr ⟨r.1 - m,by omega⟩
  left_inv
    | Sum.inl j=>by dsimp;simp [j.2]
    | Sum.inr j=>by
        dsimp
        have h:¬ (m+j.1 < m):=by omega
        simp [h]
  right_inv r:=by dsimp;by_cases h:r.1 < m <;> simp [h] <;> (ext;dsimp;omega)
def R7:NormHadamard 1 where
  H _ _:=1
  sq_eq_one _ _:=by norm_num
  col_zero _ _:=rfl
  row_orth k l hkl:=absurd (Subsingleton.elim k l) hkl
def M7 (m:ℕ) (hm:0 < m) (nh:NormHadamard m):NormHadamard (2*m) where
  H k r:=(if k.1/m=1/\r.1/m=1 then (-1:ℝ) else 1) *
    nh.H ⟨k.1 % m,Nat.mod_lt _ hm⟩ ⟨r.1 % m,Nat.mod_lt _ hm⟩
  sq_eq_one k r:=by
    have:=nh.sq_eq_one ⟨k.1 % m,Nat.mod_lt _ hm⟩ ⟨r.1 % m,Nat.mod_lt _ hm⟩;split_ifs <;> nlinarith
  col_zero k _:=by
    simp only [Nat.zero_div,Nat.zero_mod,zero_ne_one,and_false,↓reduceIte,one_mul]
    exact nh.col_zero _ hm
  row_orth k l hkl:=by
    rw [<-Equiv.sum_comp (F9 m),Fintype.sum_sum_type]
    have hdiv0:∀ j:Fin m,j.1/m=0:=fun j=>Nat.div_eq_of_lt j.2
    have hmod0:∀ j:Fin m,j.1 % m=j.1:=fun j=>Nat.mod_eq_of_lt j.2
    have hdiv1:∀ j:Fin m,(m+j.1)/m=1:=fun j=>by rw [Nat.add_div_left _ hm,Nat.div_eq_of_lt j.2]
    have hmod1:∀ j:Fin m,(m+j.1) % m=j.1:=fun j=>by rw [Nat.add_mod_left,Nat.mod_eq_of_lt j.2]
    dsimp only [F9,Equiv.coe_fn_mk]
    simp only [hdiv0,hmod0,hdiv1,hmod1,zero_ne_one,and_false,and_true,↓reduceIte,one_mul]
    have hkq:k.1/m=0\/k.1/m=1:=by
      have h1:k.1/m < 2:=(Nat.div_lt_iff_lt_mul hm).mpr (by have:=k.2;omega)
      have h0:0≤ k.1/m:=Nat.zero_le _;omega
    have hlq:l.1/m=0\/l.1/m=1:=by
      have h1:l.1/m < 2:=(Nat.div_lt_iff_lt_mul hm).mpr (by have:=l.2;omega)
      have h0:0≤ l.1/m:=Nat.zero_le _;omega
    have hne_of:k.1/m=l.1/m->(⟨k.1 % m,Nat.mod_lt _ hm⟩:Fin m)≠⟨l.1 % m,Nat.mod_lt _ hm⟩:=fun hq heq=>by
      have h1:=Nat.div_add_mod k.1 m;have h2:=Nat.div_add_mod l.1 m
      have hmod:k.1 % m=l.1 % m:=by simpa using congrArg Fin.val heq
      rw [hq] at h1;exact hkl (Fin.ext (by omega))
    rcases hkq with hk' | hk' <;> rcases hlq with hl' | hl'
    . simp only [hk',hl',zero_ne_one,↓reduceIte,one_mul];rw [nh.row_orth _ _ (hne_of (hk'.trans hl'.symm)),add_zero]
    . simp only [hk',hl',zero_ne_one,↓reduceIte,one_mul,neg_one_mul,mul_neg,Finset.sum_neg_distrib,add_neg_cancel]
    . simp only [hk',hl',zero_ne_one,↓reduceIte,one_mul,neg_one_mul,neg_mul,Finset.sum_neg_distrib,add_neg_cancel]
    . simp only [hk',hl',↓reduceIte,neg_one_mul,neg_mul_neg];rw [nh.row_orth _ _ (hne_of (hk'.trans hl'.symm)),add_zero]
def G0:∀ k:ℕ,NormHadamard (2 ^ k)
  | 0=>R7
  | k+1=>by rw [show 2 ^ (k+1)=2*2 ^ k by ring];exact M7 (2 ^ k) (by positivity) (G0 k)
def Z3:SkewCore 1 where
  S _ _:=0
  diag_zero _:=rfl
  skew _ _:=by norm_num
  sq_eq_one i j hij:=absurd (Subsingleton.elim i j) hij
  row_sum _:=by simp
  row_dot i j hij:=absurd (Subsingleton.elim i j) hij
def d5 (n:ℕ) (sc:SkewCore n):NormHadamard (n+1) where
  H k r:=if hk:k.1=0 then 1 else if hr:r.1=0 then 1 else if k=r then -1
    else -sc.S ⟨k.1 - 1,by omega⟩ ⟨r.1 - 1,by omega⟩
  sq_eq_one k r:=by
    by_cases hk:k.1=0;· simp [hk]
    by_cases hr:r.1=0;· simp [hk,hr]
    by_cases hkr:k=r;· simp [hr,hkr]
    simp only [hk,hr,hkr,↓reduceDIte,↓reduceIte,neg_mul_neg]
    exact sc.sq_eq_one _ _ fun heq=>hkr (Fin.ext (by have:=congrArg Fin.val heq;dsimp at this;omega))
  col_zero k _:=by by_cases hk:k.1=0 <;> simp [hk]
  row_orth k l hkl:=by
    rw [Fin.sum_univ_succ]
    have hsucc_ne:∀ j:Fin n,(j.succ:Fin (n+1)).1≠0:=fun j=>Nat.succ_ne_zero j.1
    have hsucc_sub:∀ j:Fin n,(⟨(j.succ:Fin (n+1)).1 - 1,by omega⟩:Fin n)=j:=fun j=>by ext;simp
    have hrow0:∀ a:Fin n,(1:ℝ) + ∑ j:Fin n,(if a.succ=j.succ then (-1:ℝ) else -sc.S a j)=0:=fun a=>by
      have hterm:∀ j:Fin n,(if a.succ=j.succ then (-1:ℝ) else -sc.S a j) =
          (if j=a then (-1:ℝ) else 0)+(-sc.S a j):=fun j=>by
        by_cases hj:j=a
        . subst hj;rw [if_pos rfl,if_pos rfl,sc.diag_zero];ring
        . rw [if_neg fun h=>hj (Fin.succ_injective _ h).symm,if_neg hj,zero_add]
      simp_rw [hterm];rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _),
        Finset.sum_neg_distrib,sc.row_sum];ring
    by_cases hk:k.1=0
    . have hl:l.1≠0:=fun h0=>hkl (Fin.ext (by omega))
      let l':Fin n:=⟨l.1 - 1,by omega⟩
      have hl_eq:l=l'.succ:=Fin.ext (by change l.1=l'.1+1;dsimp [l'];omega)
      simp only [hk,hl,Fin.val_zero,↓reduceDIte,one_mul,hsucc_ne,hsucc_sub]
      have:=hrow0 l';rwa [<-hl_eq] at this
    . by_cases hl:l.1=0
      . let k':Fin n:=⟨k.1 - 1,by omega⟩
        have hk_eq:k=k'.succ:=Fin.ext (by change k.1=k'.1+1;dsimp [k'];omega)
        simp only [hk,hl,Fin.val_zero,↓reduceDIte,mul_one,hsucc_ne,hsucc_sub]
        have:=hrow0 k';rwa [<-hk_eq] at this
      . let k':Fin n:=⟨k.1 - 1,by omega⟩;let l':Fin n:=⟨l.1 - 1,by omega⟩
        have hk_eq:k=k'.succ:=Fin.ext (by change k.1=k'.1+1;dsimp [k'];omega)
        have hl_eq:l=l'.succ:=Fin.ext (by change l.1=l'.1+1;dsimp [l'];omega)
        have hkl':k'≠l':=fun h=>hkl (by rw [hk_eq,hl_eq,h])
        simp only [hk,hl,Fin.val_zero,↓reduceDIte,one_mul,hsucc_ne,hsucc_sub]
        have hterm:∀ j:Fin n,(if k=j.succ then (-1:ℝ) else -sc.S k' j) *
            (if l=j.succ then (-1:ℝ) else -sc.S l' j) =
            sc.S k' j*sc.S l' j+(if j=k' then sc.S l' k' else 0)+(if j=l' then sc.S k' l' else 0):=fun j=>by
          by_cases hjk:j=k'
          . subst hjk;rw [if_pos hk_eq,if_neg (by rw [hl_eq];exact fun h=>hkl' (Fin.succ_injective _ h).symm),
              if_pos rfl,if_neg hkl',sc.diag_zero];ring
          . by_cases hjl:j=l'
            . subst hjl;rw [if_neg (by rw [hk_eq];exact fun h=>hkl' (Fin.succ_injective _ h)),if_pos hl_eq,
                if_neg (Ne.symm hkl'),if_pos rfl,sc.diag_zero];ring
            . rw [if_neg (by rw [hk_eq];exact fun h=>hjk (Fin.succ_injective _ h).symm),
                if_neg (by rw [hl_eq];exact fun h=>hjl (Fin.succ_injective _ h).symm),if_neg hjk,if_neg hjl];ring
        rw [Finset.sum_congr rfl fun j _=>hterm j,Finset.sum_add_distrib,Finset.sum_add_distrib,
          Finset.sum_ite_eq',Finset.sum_ite_eq',if_pos (Finset.mem_univ _),if_pos (Finset.mem_univ _),
          sc.row_dot k' l' hkl',sc.skew k' l'];ring
private def g7 (n:ℕ) (sc:SkewCore n) (i j:Fin (n+1)):ℝ :=
  if i=j then 1 else if hi:i.1=0 then 1 else if hj:j.1=0 then -1
  else sc.S ⟨i.1 - 1,by omega⟩ ⟨j.1 - 1,by omega⟩
private lemma I6 (n:ℕ) (sc:SkewCore n) (i:Fin (n+1)):g7 n sc i i=1:=by simp [g7]
private lemma p3 (n:ℕ) (sc:SkewCore n) {i j:Fin (n+1)} (hij:i≠j) :
    g7 n sc j i=-g7 n sc i j:=by
  simp only [g7,hij,Ne.symm hij,↓reduceIte]
  by_cases hi:i.1=0
  . simp [hi,show j.1≠0 from fun h0=>hij (Fin.ext (by omega))]
  . by_cases hj:j.1=0
    . simp [hi,hj]
    . simp only [hi,hj,↓reduceDIte];exact sc.skew _ _
private lemma ac6 (n:ℕ) (sc:SkewCore n) (i j:Fin (n+1)) :
    g7 n sc i j*g7 n sc i j=1:=by
  by_cases hij:i=j;· simp [g7,hij]
  simp only [g7,hij,↓reduceIte]
  by_cases hi:i.1=0;· simp [hi]
  by_cases hj:j.1=0;· simp [hi,hj]
  simp only [hi,hj,↓reduceDIte]
  exact sc.sq_eq_one _ _ fun heq=>hij (Fin.ext (by have:=congrArg Fin.val heq;dsimp at this;omega))
private lemma J5 (n:ℕ) (sc:SkewCore n) {i j:Fin (n+1)} (hij:i≠j) :
    (∑ k:Fin (n+1),g7 n sc i k*g7 n sc j k)=0:=by
  let nh:=d5 n sc
  have hrel:∀ a b:Fin (n+1),g7 n sc a b=(if a.1=0 then (1:ℝ) else -1)*nh.H a b:=fun a b=>by
    dsimp [g7,nh,d5]
    by_cases ha:a.1=0
    . by_cases hab:a=b
      . rw [if_pos hab,if_pos ha,if_pos ha,one_mul]
      . rw [if_neg hab,if_pos ha,if_pos ha,if_pos ha,one_mul]
    . by_cases hb:b.1=0
      . have hab:a≠b:=fun h=>ha (by rw [h,hb])
        rw [if_neg hab,if_neg ha,dif_pos hb,if_neg ha,if_neg ha,dif_pos hb];norm_num
      . by_cases hab:a=b
        . rw [if_pos hab,if_neg ha,if_neg ha,dif_neg hb,if_pos hab];norm_num
        . rw [if_neg hab,if_neg ha,dif_neg hb,if_neg ha,if_neg ha,dif_neg hb,if_neg hab];ring
  simp_rw [hrel]
  have hfact:(∑ k:Fin (n+1),((if i.1=0 then (1:ℝ) else -1)*nh.H i k) *
      ((if j.1=0 then (1:ℝ) else -1)*nh.H j k)) =
      (if i.1=0 then (1:ℝ) else -1)*(if j.1=0 then (1:ℝ) else -1) *
      (∑ k:Fin (n+1),nh.H i k*nh.H j k):=by
    rw [Finset.mul_sum];exact Finset.sum_congr rfl fun _ _=>by ring
  rw [hfact,nh.row_orth i j hij,mul_zero]
private lemma U5 (n:ℕ) (sc:SkewCore n) {i j:Fin (n+1)} (hij:i≠j) :
    (∑ k:Fin (n+1),g7 n sc k i*g7 n sc k j)=0:=by
  have hterm:∀ k:Fin (n+1),g7 n sc k i*g7 n sc k j =
      g7 n sc i k*g7 n sc j k+(if k=i then -2*g7 n sc j i else 0) +
      (if k=j then -2*g7 n sc i j else 0):=fun k=>by
    by_cases hki:k=i
    . subst hki;rw [if_pos rfl,if_neg hij,I6,one_mul,p3 n sc (Ne.symm hij)];ring
    . by_cases hkj:k=j
      . subst hkj;rw [if_neg (Ne.symm hij),if_pos rfl,I6,mul_one,p3 n sc hij];ring
      . rw [if_neg hki,if_neg hkj,p3 n sc (Ne.symm hki),p3 n sc (Ne.symm hkj)];ring
  simp_rw [hterm];rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _),if_pos (Finset.mem_univ _),J5 n sc hij,p3 n sc hij];ring
def p9 (n:ℕ) (sc:SkewCore n):SkewCore (2*n+1) :=
  let N:=n+1
  let M':Fin (2*N)->Fin (2*N)->ℝ:=fun a b =>
    if ha:a.1 < N then
      if hb:b.1 < N then g7 n sc ⟨a.1,ha⟩ ⟨b.1,hb⟩ else g7 n sc ⟨a.1,ha⟩ ⟨b.1 - N,by omega⟩
    else
      if hb:b.1 < N then -g7 n sc ⟨b.1,hb⟩ ⟨a.1 - N,by omega⟩ else g7 n sc ⟨b.1 - N,by omega⟩ ⟨a.1 - N,by omega⟩
  have hM'_diag:∀ a,M' a a=1:=fun a=>by dsimp [M'];by_cases ha:a.1 < N <;> simp [ha,I6]
  have hM'_skew:∀ a b,a≠b->M' b a=-M' a b:=fun a b hab=>by
    dsimp [M'];by_cases ha:a.1 < N <;> by_cases hb:b.1 < N
    . simp only [ha,hb,↓reduceDIte]
      exact p3 n sc fun h=>hab (Fin.ext (by simpa using congrArg Fin.val h))
    . simp [ha,hb]
    . simp [ha,hb]
    . simp only [ha,hb,↓reduceDIte]
      exact p3 n sc fun h=>hab (Fin.ext (by have:=congrArg Fin.val h;dsimp at this;omega))
  have hM'_sq:∀ a b,M' a b*M' a b=1:=fun a b=>by
    dsimp [M'];by_cases ha:a.1 < N <;> by_cases hb:b.1 < N <;> simp [ha,hb,ac6]
  have hM'_row0:∀ b,M' ⟨0,by omega⟩ b=1:=fun b=>by
    dsimp [M'];have h0N:(0:ℕ) < N:=by omega
    by_cases hb:b.1 < N
    . simp only [h0N,hb,↓reduceDIte];by_cases h0:(⟨0,h0N⟩:Fin N)=⟨b.1,hb⟩ <;> simp [g7]
    . simp only [h0N,hb,↓reduceDIte];by_cases h0:(⟨0,h0N⟩:Fin N)=⟨b.1 - N,by omega⟩ <;> simp [g7]
  have hM'_dot:∀ a b,a≠b->(∑ c:Fin (2*N),M' a c*M' b c)=0:=fun a b hab=>by
    rw [<-Equiv.sum_comp (F9 N),Fintype.sum_sum_type]
    have hlt:∀ k:Fin N,k.1 < N:=fun k=>k.2
    have hge:∀ k:Fin N,¬ (N+k.1 < N):=fun k=>by omega
    have hsub:∀ k:Fin N,N+k.1 - N=k.1:=fun k=>by omega
    dsimp only [M',F9,Equiv.coe_fn_mk]
    by_cases ha:a.1 < N <;> by_cases hb:b.1 < N
    . simp only [ha,hb,hlt,hge,hsub,↓reduceDIte]
      rw [J5 n sc fun h=>hab (Fin.ext (by simpa using congrArg Fin.val h)),add_zero]
    . simp only [ha,hb,hlt,hge,hsub,↓reduceDIte,mul_neg,Finset.sum_neg_distrib,neg_add_cancel]
    . simp only [ha,hb,hlt,hge,hsub,↓reduceDIte,neg_mul,Finset.sum_neg_distrib,neg_add_cancel]
    . simp only [ha,hb,hlt,hge,hsub,↓reduceDIte,neg_mul_neg]
      have hne:(⟨a.1 - N,by omega⟩:Fin N)≠⟨b.1 - N,by omega⟩:=fun h=>by
        have hv:a.1 - N=b.1 - N:=by simpa using congrArg Fin.val h
        exact hab (Fin.ext (by omega))
      rw [U5 n sc hne,add_zero]
  let lift:Fin (2*n+1)->Fin (2*N):=fun i=>⟨i.1+1,by omega⟩
  have hlift_inj:Function.Injective lift:=fun i j h=>Fin.ext (by have:=congrArg Fin.val h;dsimp [lift] at this;omega)
  have hlift_ne0:∀ i:Fin (2*n+1),lift i≠⟨0,by omega⟩:=fun i h=>by
    have:=congrArg Fin.val h;dsimp [lift] at this;omega
  have hsum_2N:∀ f:Fin (2*N)->ℝ,(∑ c:Fin (2*N),f c)=f ⟨0,by omega⟩ + ∑ j:Fin (2*n+1),f (lift j):=fun f=>by
    rw [<-Equiv.sum_comp (finCongr (by dsimp [N];omega):Fin (2*n+1+1) ≃ Fin (2*N)),Fin.sum_univ_succ];rfl
  { S:=fun i j=>if i=j then 0 else M' (lift i) (lift j)
    diag_zero:=fun _=>by simp
    skew:=fun i j=>by
      by_cases hij:i=j
      . subst hij;simp
      . rw [if_neg (Ne.symm hij),if_neg hij];exact hM'_skew _ _ fun h=>hij (hlift_inj h)
    sq_eq_one:=fun i j hij=>by rw [if_neg hij];exact hM'_sq _ _
    row_sum:=fun i=>by
      have hdot:=hM'_dot (lift i) ⟨0,by omega⟩ (hlift_ne0 i)
      simp_rw [hM'_row0,mul_one] at hdot
      rw [hsum_2N,hM'_skew _ _ (Ne.symm (hlift_ne0 i)),hM'_row0] at hdot
      have hterm:∀ j:Fin (2*n+1),(if i=j then (0:ℝ) else M' (lift i) (lift j)) =
          M' (lift i) (lift j) - (if j=i then 1 else 0):=fun j=>by
        by_cases hji:j=i
        . subst hji;rw [if_pos rfl,if_pos rfl,hM'_diag];ring
        . rw [if_neg (Ne.symm hji),if_neg hji];ring
      simp_rw [hterm];rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _)];linarith
    row_dot:=fun i j hij=>by
      have hne:lift i≠lift j:=fun h=>hij (hlift_inj h)
      have hdot:=hM'_dot (lift i) (lift j) hne
      rw [hsum_2N,hM'_skew _ _ (Ne.symm (hlift_ne0 i)),hM'_skew _ _ (Ne.symm (hlift_ne0 j)),
        hM'_row0,hM'_row0] at hdot
      have hterm:∀ k:Fin (2*n+1),(if i=k then (0:ℝ) else M' (lift i) (lift k)) *
          (if j=k then (0:ℝ) else M' (lift j) (lift k)) =
          M' (lift i) (lift k)*M' (lift j) (lift k) - (if k=i then M' (lift j) (lift i) else 0) -
          (if k=j then M' (lift i) (lift j) else 0):=fun k=>by
        by_cases hki:k=i
        . subst hki;rw [if_pos rfl,if_neg (Ne.symm hij),if_pos rfl,if_neg hij,hM'_diag];ring
        . by_cases hkj:k=j
          . subst hkj;rw [if_neg hij,if_pos rfl,if_neg (Ne.symm hij),if_pos rfl,hM'_diag];ring
          . rw [if_neg (Ne.symm hki),if_neg (Ne.symm hkj),if_neg hki,if_neg hkj];ring
      simp_rw [hterm];rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq',
        if_pos (Finset.mem_univ _),if_pos (Finset.mem_univ _),hM'_skew _ _ hne];linarith }
def x8:∀ k:ℕ,SkewCore (2 ^ (k+1) - 1)
  | 0=>Z3
  | k+1=>by
      rw [show 2 ^ (k+2) - 1=2*(2 ^ (k+1) - 1)+1 by
        have h1:1≤2 ^ (k+1):=Nat.one_le_two_pow
        have h2:2 ^ (k+2)=2*2 ^ (k+1):=by ring
        omega]
      exact p9 _ (x8 k)
theorem k6 (k:ℕ) (hk:2≤ k):HasOBSU (2 ^ k - 1):=by
  have h2:2≤2 ^ (k - 1):=by
    calc 2=2 ^ 1:=by norm_num
      _≤2 ^ (k - 1):=Nat.pow_le_pow_right (by norm_num) (by omega)
  have heq:2 ^ k - 1=2*2 ^ (k - 1) - 1:=by
    have:2 ^ k=2*2 ^ (k - 1):=by conv_lhs=>rw [show k=(k - 1)+1 by omega,pow_succ,mul_comm]
    omega
  rw [heq];refine d7 (2 ^ (k - 1)) h2 ?_ (G0 (k - 1))
  rw [show 2*2 ^ (k - 1) - 1=2 ^ ((k - 1)+1) - 1 by rw [pow_succ,mul_comm]]
  exact x8 (k - 1)
noncomputable def f9 (p:ℕ) [Fact p.Prime] (hp:p % 4=3):SkewCore p :=
  let χ:=quadraticChar (ZMod p)
  have hp_ne2:ringChar (ZMod p)≠2:=by rw [ZMod.ringChar_zmod_n];omega
  have hneg1:χ (-1)=-1:=by
    rw [quadraticChar_neg_one hp_ne2,ZMod.card,
      show ((p:ℕ):ZMod 4)=3 by rw [<-ZMod.natCast_mod p 4,hp];norm_num];decide
  have hsum_zero:(∑ x:ZMod p,(χ x:ℝ))=0:=by
    exact_mod_cast MulChar.sum_eq_zero_of_ne_one (quadraticChar_ne_one hp_ne2)
  let eFZ:Fin p ≃ ZMod p:=⟨fun x=>(x.1:ZMod p),fun x=>⟨x.val,x.val_lt⟩,
    fun x=>Fin.ext (by dsimp;rw [ZMod.val_natCast,Nat.mod_eq_of_lt x.2]),ZMod.natCast_zmod_val⟩
  have hcast_ne:∀ {i j:Fin p},i≠j->((i.1:ZMod p) - (j.1:ZMod p))≠0:=fun {i j} hij h=>by
    have hmod:i.1 % p=j.1 % p:=by simpa [ZMod.val_natCast] using congrArg ZMod.val (sub_eq_zero.mp h)
    rw [Nat.mod_eq_of_lt i.2,Nat.mod_eq_of_lt j.2] at hmod;exact hij (Fin.ext hmod)
  { S:=fun i j=>(χ ((i.1:ZMod p) - (j.1:ZMod p)):ℝ)
    diag_zero:=fun _=>by simp [χ]
    skew:=fun i j=>by
      rw [show (j.1:ZMod p) - (i.1:ZMod p)=(-1:ZMod p)*((i.1:ZMod p) - (j.1:ZMod p)) by ring,
        map_mul,hneg1];push_cast;ring
    sq_eq_one:=fun i j hij=>by
      have:χ ((i.1:ZMod p) - (j.1:ZMod p)) * χ ((i.1:ZMod p) - (j.1:ZMod p))=1:=by
        rw [<-sq];exact quadraticChar_sq_one (hcast_ne hij)
      exact_mod_cast this
    row_sum:=fun i=>by
      have hbi:(∑ j:Fin p,(χ ((i.1:ZMod p) - (j.1:ZMod p)):ℝ)) =
          ∑ x:ZMod p,(χ ((i.1:ZMod p) - x):ℝ):=Fintype.sum_equiv eFZ _ _ fun _=>rfl
      have hshift:(∑ x:ZMod p,(χ ((i.1:ZMod p) - x):ℝ))=∑ y:ZMod p,(χ y:ℝ) :=
        Fintype.sum_equiv (Equiv.subLeft (i.1:ZMod p)) _ _ fun _=>rfl
      rw [hbi,hshift,hsum_zero]
    row_dot:=fun i j hij=>by
      have hne:((j.1:ZMod p) - (i.1:ZMod p))≠0:=hcast_ne hij.symm
      have hbi:(∑ k:Fin p,(χ ((i.1:ZMod p) - (k.1:ZMod p)):ℝ)*(χ ((j.1:ZMod p) - (k.1:ZMod p)):ℝ)) =
          ∑ x:ZMod p,(χ ((i.1:ZMod p) - x):ℝ)*(χ ((j.1:ZMod p) - x):ℝ) :=
        Fintype.sum_equiv eFZ _ _ fun _=>rfl
      rw [hbi]
      let d:ZMod p:=(j.1:ZMod p) - (i.1:ZMod p)
      have hshift:(∑ x:ZMod p,(χ ((i.1:ZMod p) - x):ℝ)*(χ ((j.1:ZMod p) - x):ℝ)) =
          ∑ y:ZMod p,(χ y:ℝ)*(χ (y+d):ℝ) :=
        Fintype.sum_equiv (Equiv.subLeft (i.1:ZMod p)) _ _ fun x=>by
          rw [Equiv.subLeft_apply,show (i.1:ZMod p) - x+d=(j.1:ZMod p) - x by dsimp [d];ring]
      rw [hshift]
      rw [<-Finset.add_sum_erase _ _ (Finset.mem_univ (0:ZMod p))]
      simp only [χ,quadraticChar_zero,Int.cast_zero,zero_mul,zero_add]
      have hterm:∀ y ∈ Finset.univ.erase (0:ZMod p),
          (χ y:ℝ)*(χ (y+d):ℝ)=(χ (1+d*y⁻¹):ℝ):=fun y hy=>by
        have hy0:y≠0:=Finset.ne_of_mem_erase hy
        rw [show y+d=y*(1+d*y⁻¹) by field_simp [hy0],map_mul];push_cast
        have hsq:(χ y:ℝ)*(χ y:ℝ)=1:=by
          have:=quadraticChar_sq_one hy0;rw [sq] at this;exact_mod_cast this
        linear_combination (χ (1+d*y⁻¹):ℝ)*hsq
      rw [Finset.sum_congr rfl hterm]
      have hbij:(∑ y ∈ Finset.univ.erase (0:ZMod p),(χ (1+d*y⁻¹):ℝ)) =
          ∑ z ∈ Finset.univ.erase (1:ZMod p),(χ z:ℝ) :=
        Finset.sum_bij (fun y _=>1+d*y⁻¹)
          (fun y hy=>Finset.mem_erase.mpr ⟨fun h1=>by
            have h0:d*y⁻¹=0:=by linear_combination h1
            rcases mul_eq_zero.mp h0 with hd0 | hyi
            . exact hne hd0
            . exact Finset.ne_of_mem_erase hy (inv_eq_zero.mp hyi),Finset.mem_univ _⟩)
          (fun _ _ _ _ heq=>inv_injective (mul_left_cancel₀ hne (add_left_cancel heq)))
          (fun z hz=>⟨d*(z - 1)⁻¹,
            Finset.mem_erase.mpr ⟨mul_ne_zero hne (inv_ne_zero (sub_ne_zero.mpr (Finset.ne_of_mem_erase hz))),Finset.mem_univ _⟩,
            by rw [mul_inv,inv_inv,<-mul_assoc,mul_inv_cancel₀ hne,one_mul];ring⟩)
          (fun _ _=>rfl)
      rw [hbij]
      have htot:=hsum_zero
      rw [<-Finset.add_sum_erase _ _ (Finset.mem_univ (1:ZMod p)),show (χ (1:ZMod p):ℝ)=1 by simp [χ]] at htot
      linarith }
private def H1 (k:ℕ) [NeZero k] (a:Fin 4->ZMod k->ℤ) (i j:Fin (4*k)):ℤ :=
  let d:ZMod k:=(j.1 % k:ℕ) - (i.1 % k:ℕ)
  match i.1/k,j.1/k with
  | 0,0=>a 0 d  | 0,1=>a 1 d  | 0,2=>a 2 d  | 0,_=>a 3 d
  | 1,0=>-a 1 d | 1,1=>a 0 d  | 1,2=>-a 3 d | 1,_=>a 2 d
  | 2,0=>-a 2 d | 2,1=>a 3 d  | 2,2=>a 0 d  | 2,_=>-a 1 d
  | _,0=>-a 3 d | _,1=>-a 2 d | _,2=>a 1 d  | _,_=>a 0 d
private def D9 (k:ℕ) [NeZero k] (a:Fin 4->ZMod k->ℤ)
    (hpm:∀ q t,a q t*a q t=1) (hsym:∀ q t,a q (-t)=a q t)
    (hpaf:∀ s:ZMod k,s≠0->(∑ q:Fin 4,∑ t:ZMod k,a q t*a q (t+s))=0) :
    NormHadamard (4*k) :=
  have hk:0 < k:=NeZero.pos k
  let raw:=H1 k a
  let h0:Fin (4*k):=⟨0,by omega⟩
  have hraw_sq:∀ x y:Fin (4*k),raw x y*raw x y=1:=fun x y=>by
    dsimp only [raw,H1]
    have hx:x.1/k < 4:=(Nat.div_lt_iff_lt_mul hk).mpr (by have:=x.2;omega)
    have hy:y.1/k < 4:=(Nat.div_lt_iff_lt_mul hk).mpr (by have:=y.2;omega)
    interval_cases (x.1/k) <;> interval_cases (y.1/k) <;> simp only [neg_mul,mul_neg,neg_neg,hpm]
  { H:=fun i j=>((raw i h0*raw i j:ℤ):ℝ)
    sq_eq_one:=fun i j=>by
      have:(raw i h0*raw i j)*(raw i h0*raw i j)=1:=by
        calc _=(raw i h0*raw i h0)*(raw i j*raw i j):=by ring
          _=1:=by rw [hraw_sq,hraw_sq,mul_one]
      exact_mod_cast this
    col_zero:=fun i _=>by exact_mod_cast hraw_sq i h0
    row_orth:=fun i j hij=>by
      have hraw_orth:(∑ c:Fin (4*k),raw i c*raw j c)=0:=by
        let e:Fin 4×ZMod k ≃ Fin (4*k) :=
          ⟨fun p=>⟨p.1.1*k+p.2.val,by
              have h1:(p.1.1+1)*k≤4*k:=Nat.mul_le_mul_right k (Nat.succ_le_of_lt p.1.2)
              nlinarith [ZMod.val_lt p.2]⟩,
           fun x=>(⟨x.1/k,(Nat.div_lt_iff_lt_mul hk).mpr (by have:=x.2;omega)⟩,((x.1 % k:ℕ):ZMod k)),
           fun ⟨p,q⟩=>by
             have hq:=ZMod.val_lt q;ext <;> dsimp
             . rw [mul_comm p.1 k,Nat.mul_add_div hk,Nat.div_eq_of_lt hq,add_zero]
             . rw [mul_comm p.1 k,Nat.mul_add_mod,Nat.mod_eq_of_lt hq,ZMod.natCast_zmod_val],
           fun x=>Fin.ext (by
             dsimp;rw [ZMod.val_natCast,Nat.mod_eq_of_lt (Nat.mod_lt _ hk),mul_comm];exact Nat.div_add_mod x.1 k)⟩
        rw [<-Equiv.sum_comp e,Fintype.sum_prod_type]
        have hdiv:∀ (p:Fin 4) (q:ZMod k),(e (p,q)).1/k=p.1:=fun p q=>by
          change (p.1*k+q.val)/k=p.1
          rw [mul_comm p.1 k,Nat.mul_add_div hk,Nat.div_eq_of_lt (ZMod.val_lt q),add_zero]
        have hmod:∀ (p:Fin 4) (q:ZMod k),(((e (p,q)).1 % k:ℕ):ZMod k)=q:=fun p q=>by
          change (((p.1*k+q.val) % k:ℕ):ZMod k)=q
          rw [mul_comm p.1 k,Nat.mul_add_mod,Nat.mod_eq_of_lt (ZMod.val_lt q),ZMod.natCast_zmod_val]
        have hsym_circ:∀ (p q:Fin 4) (r1 r2:ZMod k),
            (∑ c:ZMod k,a p (c - r1)*a q (c - r2))=∑ c:ZMod k,a q (c - r1)*a p (c - r2):=fun p q r1 r2 =>
          Fintype.sum_equiv (Equiv.subLeft (r1+r2)) _ _ fun c=>by
            change a p (c - r1)*a q (c - r2)=a q ((r1+r2 - c) - r1)*a p ((r1+r2 - c) - r2)
            rw [show (r1+r2 - c) - r2=-(c - r1) by ring,show (r1+r2 - c) - r1=-(c - r2) by ring,hsym,hsym,mul_comm]
        have hi_lt:i.1/k < 4:=(Nat.div_lt_iff_lt_mul hk).mpr (by have:=i.2;omega)
        have hj_lt:j.1/k < 4:=(Nat.div_lt_iff_lt_mul hk).mpr (by have:=j.2;omega)
        simp only [Fin.sum_univ_four,raw,H1,hdiv,hmod,Fin.val_zero,Fin.val_one,
          Fin.val_two,show (3:Fin 4).1=3 from rfl]
        set ri:ZMod k:=↑(i.1 % k);set rj:ZMod k:=↑(j.1 % k)
        by_cases hq:i.1/k=j.1/k
        . have hsne:ri - rj≠0:=fun h=>by
            have hmod_eq:i.1 % k=j.1 % k:=by
              simpa [ri,rj,ZMod.val_natCast,Nat.mod_eq_of_lt (Nat.mod_lt _ hk)] using congrArg ZMod.val (sub_eq_zero.mp h)
            have h1:=Nat.div_add_mod i.1 k;have h2:=Nat.div_add_mod j.1 k
            have hmul:k*(i.1/k)=k*(j.1/k):=congrArg (k * ·) hq
            exact hij (Fin.ext (by omega))
          have hsh:∀ q:Fin 4,(∑ c:ZMod k,a q (c - ri)*a q (c - rj)) =
              ∑ t:ZMod k,a q t*a q (t+(ri - rj)):=fun q =>
            Fintype.sum_equiv (Equiv.subRight ri) _ _ fun c=>by
              change a q (c - ri)*a q (c - rj)=a q (c - ri)*a q ((c - ri)+(ri - rj));congr 2;ring
          have hp0:=hpaf (ri - rj) hsne;simp only [Fin.sum_univ_four] at hp0
          rw [hq];interval_cases (j.1/k) <;> simp only [neg_mul,mul_neg,neg_neg,hsh] <;> linarith
        . interval_cases hbi:(i.1/k) <;> interval_cases hbj:(j.1/k)
          all_goals try exact absurd rfl hq
          all_goals
            simp only [neg_mul,mul_neg,neg_neg,Finset.sum_neg_distrib]
            linarith [hsym_circ 0 1 ri rj,hsym_circ 0 2 ri rj,hsym_circ 0 3 ri rj,
              hsym_circ 1 2 ri rj,hsym_circ 1 3 ri rj,hsym_circ 2 3 ri rj]
      have hfac:(∑ c:Fin (4*k),((raw i h0*raw i c:ℤ):ℝ)*((raw j h0*raw j c:ℤ):ℝ)) =
          ((raw i h0*raw j h0:ℤ):ℝ)*(((∑ c:Fin (4*k),raw i c*raw j c:ℤ)):ℝ):=by
        push_cast;rw [Finset.mul_sum];exact Finset.sum_congr rfl fun _ _=>by ring
      rw [hfac,hraw_orth,Int.cast_zero,mul_zero] }
def U6:NormHadamard 36 :=
  D9 9
    (fun q t=>match q.1 with
      | 0=>if t.val=4\/t.val=5 then 1 else -1
      | 1 | 2=>if t.val=2\/t.val=4\/t.val=5\/t.val=7 then 1 else -1
      | _=>if t.val=0\/t.val=4\/t.val=5 then -1 else 1)
    (by decide) (by decide) (by decide)
private def i0 (x:Fin 27):ℤ :=
  match x.1 with
  | 0=>0 | 1 | 4 | 6 | 7 | 9 | 13 | 14 | 15 | 16 | 17 | 19 | 20 | 24=>1 | _=>-1
private def o3 (i j:Fin 27):Fin 27 :=
  ⟨9*((i.1/9+3 - j.1/9) % 3)+3*(((i.1/3) % 3+3 - (j.1/3) % 3) % 3) +
    (i.1 % 3+3 - j.1 % 3) % 3,by omega⟩
private lemma Y6 (j:Fin 27):Function.Bijective (fun k:Fin 27=>o3 k j) :=
  Finite.injective_iff_bijective.mp fun k1 k2 h=>by
    have hv:=congrArg Fin.val h;dsimp only [o3] at hv
    have h1:∀ a b c:ℕ,a < 3->b < 3->c < 3->(a+3 - c) % 3=(b+3 - c) % 3->a=b:=by omega
    have ha:=h1 (k1.1/9) (k2.1/9) (j.1/9) (by omega) (by omega) (by omega) (by omega)
    have hb:=h1 ((k1.1/3) % 3) ((k2.1/3) % 3) ((j.1/3) % 3) (by omega) (by omega) (by omega) (by omega)
    have hc:=h1 (k1.1 % 3) (k2.1 % 3) (j.1 % 3) (by omega) (by omega) (by omega) (by omega)
    exact Fin.ext (by omega)
private lemma w4:∀ a b:Fin 27,i0 (o3 a b)=-i0 (o3 b a):=by decide
private lemma W0 (d:Fin 27) (hd:d≠0) :
    (∑ k:Fin 27,i0 k*i0 (o3 k d))=-1:=by revert d hd;decide
private lemma aa5 (i j k:Fin 27):o3 (o3 k i) (o3 j i)=o3 k j:=by
  have hd:∀ a b c:ℕ,a < 3->b < 3->c < 3->((a+3 - c) % 3+3 - (b+3 - c) % 3) % 3=(a+3 - b) % 3:=by omega
  have hdiv:∀ a b c:ℕ,a < 3->b < 3->c < 3->(9*a+3*b+c)/9=a/\((9*a+3*b+c)/3) % 3=b/\(9*a+3*b+c) % 3=c:=by omega
  have hk:=hdiv ((k.1/9+3 - i.1/9) % 3) (((k.1/3) % 3+3 - (i.1/3) % 3) % 3) ((k.1 % 3+3 - i.1 % 3) % 3) (by omega) (by omega) (by omega)
  have hj:=hdiv ((j.1/9+3 - i.1/9) % 3) (((j.1/3) % 3+3 - (i.1/3) % 3) % 3) ((j.1 % 3+3 - i.1 % 3) % 3) (by omega) (by omega) (by omega)
  apply Fin.ext;dsimp only [o3]
  rw [hk.1,hk.2.1,hk.2.2,hj.1,hj.2.1,hj.2.2,
    hd (k.1/9) (j.1/9) (i.1/9) (by omega) (by omega) (by omega),
    hd ((k.1/3) % 3) ((j.1/3) % 3) ((i.1/3) % 3) (by omega) (by omega) (by omega),
    hd (k.1 % 3) (j.1 % 3) (i.1 % 3) (by omega) (by omega) (by omega)]
def T1:SkewCore 27 where
  S i j:=(i0 (o3 i j):ℝ)
  diag_zero i:=by exact_mod_cast (by revert i;decide:i0 (o3 i i)=0)
  skew i j:=by exact_mod_cast w4 j i
  sq_eq_one i j hij:=by exact_mod_cast (by revert i j hij;decide:i0 (o3 i j)*i0 (o3 i j)=1)
  row_sum i:=by
    have hbij:=Fintype.sum_equiv (Equiv.ofBijective _ (Y6 i)) (fun k=>i0 (o3 k i)) i0 fun _=>rfl
    have hneg:(∑ j:Fin 27,i0 (o3 i j))=-(∑ k:Fin 27,i0 (o3 k i)):=by
      rw [<-Finset.sum_neg_distrib];exact Finset.sum_congr rfl fun j _=>w4 i j
    have h0:(∑ j:Fin 27,i0 (o3 i j))=0:=by rw [hneg,hbij,(by decide:(∑ k:Fin 27,i0 k)=0),neg_zero]
    exact_mod_cast h0
  row_dot i j hij:=by
    have hdot:(∑ k:Fin 27,i0 (o3 i k)*i0 (o3 j k))=-1:=by
      simp_rw [show ∀ k:Fin 27,i0 (o3 i k)*i0 (o3 j k) =
        i0 (o3 k i)*i0 (o3 k j) from fun k=>by rw [w4 i k,w4 j k,neg_mul_neg]]
      rw [Fintype.sum_equiv (Equiv.ofBijective _ (Y6 i)) _ (fun u=>i0 u*i0 (o3 u (o3 j i)))
        (fun k=>by simp only [Equiv.ofBijective_apply,aa5]),
        W0 _ (by intro h;apply hij;have hv:=congrArg Fin.val h;dsimp only [o3] at hv;exact Fin.ext (by omega))]
    exact_mod_cast hdot
private lemma X9:Fact (Nat.Prime 11):=⟨by norm_num⟩
private lemma Y0:Fact (Nat.Prime 19):=⟨by norm_num⟩
private lemma N6:Fact (Nat.Prime 23):=⟨by norm_num⟩
private lemma Y1:Fact (Nat.Prime 43):=⟨by norm_num⟩
private lemma N7:Fact (Nat.Prime 47):=⟨by norm_num⟩
private lemma Y2:Fact (Nat.Prime 71):=⟨by norm_num⟩
theorem ag3:HasOBSU 3:=k6 2 (by norm_num)
theorem ag4:HasOBSU 7:=k6 3 (by norm_num)
theorem ac7:HasOBSU 15:=k6 4 (by norm_num)
theorem ac8:HasOBSU 31:=k6 5 (by norm_num)
theorem ac9:HasOBSU 63:=k6 6 (by norm_num)
theorem ad0:HasOBSU 23:=haveI:=X9;haveI:=N6
  d7 12 (by norm_num) (f9 23 rfl) (d5 11 (f9 11 rfl))
theorem ad1:HasOBSU 39:=haveI:=Y0
  d7 20 (by norm_num) (p9 19 (f9 19 rfl)) (d5 19 (f9 19 rfl))
theorem ad2:HasOBSU 47:=haveI:=N6;haveI:=N7
  d7 24 (by norm_num) (f9 47 rfl) (d5 23 (f9 23 rfl))
theorem ad3:HasOBSU 55 :=
  d7 28 (by norm_num) (p9 27 T1) (d5 27 T1)
theorem ad4:HasOBSU 71:=haveI:=Y2
  d7 36 (by norm_num) (f9 71 rfl) U6
theorem ad5:HasOBSU 87:=haveI:=Y1
  d7 44 (by norm_num) (p9 43 (f9 43 rfl)) (d5 43 (f9 43 rfl))
theorem ad6:HasOBSU 95:=haveI:=N7
  d7 48 (by norm_num) (p9 47 (f9 47 rfl)) (d5 47 (f9 47 rfl))
end SkewHadamard
section FourierSimplex
open Matrix Complex
lemma I7 {n:ℕ} (hn:0 < n) (f:Fin n->ℤ)
    (hbij:Function.Bijective (fun k:Fin n=>(f k:ZMod n)))
    (d:ℤ) (hd:¬ ((n:ℤ) ∣ d)):(∑ k:Fin n,a4 n (d*f k))=0:=by
  have:NeZero n:=⟨Nat.ne_of_gt hn⟩
  have hmod:∀ k:Fin n,a4 n (d*f k)=a4 n (d*((f k:ZMod n).val:ℤ)):=fun k=>by
    have hdiv:(n:ℤ) ∣ (f k - ((f k:ZMod n).val:ℤ)):=by
      rw [<-ZMod.intCast_zmod_eq_zero_iff_dvd];push_cast;simp
    have h1:a4 n (d*f k - d*((f k:ZMod n).val:ℤ))=1 :=
      (B3 hn _).mpr (by rw [<-mul_sub];exact dvd_mul_of_dvd_right hdiv d)
    calc a4 n (d*f k)
        = a4 n ((d*f k - d*((f k:ZMod n).val:ℤ))+d*((f k:ZMod n).val:ℤ)):=by ring_nf
      _=a4 n (d*f k - d*((f k:ZMod n).val:ℤ))*a4 n (d*((f k:ZMod n).val:ℤ)):=t6 _ _ _
      _=a4 n (d*((f k:ZMod n).val:ℤ)):=by rw [h1,one_mul]
  simp_rw [hmod]
  let e2:ZMod n ≃ Fin n:=⟨fun x=>⟨x.val,x.val_lt⟩,fun x=>(x.1:ZMod n),
    ZMod.natCast_zmod_val,fun x=>Fin.ext (by dsimp;rw [ZMod.val_natCast,Nat.mod_eq_of_lt x.2])⟩
  have hsum:(∑ k:Fin n,a4 n (d*((f k:ZMod n).val:ℤ)))=∑ t:Fin n,a4 n (d*(t.1:ℤ)) :=
    Fintype.sum_equiv ((Equiv.ofBijective _ hbij).trans e2) _ _ fun _=>rfl
  rw [hsum];exact y8 hn d hd
noncomputable def C4 (n:ℕ) (a b:ℤ) (t:Fin n):SquareMatrix 4 :=
  let s:ℂ:=((Real.sqrt 2:ℝ):ℂ)⁻¹
  let z1:ℂ:=a4 n ((t.1:ℤ)*a)
  let z2:ℂ:=a4 n ((t.1:ℤ)*b)
  of fun i j=>match i.1,j.1 with
    | 0,2 | 2,0=>s*z1
    | 0,3 | 3,0=>s*z2
    | 1,2 | 2,1=>-(s*star z2)
    | 1,3 | 3,1=>s*star z1
    | _,_=>0
def m8 (i j:Fin 4):Prop:=(i.1 < 2/\2≤ j.1)\/(2≤ i.1/\j.1 < 2)
lemma U7 (n:ℕ) (a b:ℤ) (t:Fin n) (i j:Fin 4) (h:¬ m8 i j) :
    C4 n a b t i j=0:=by
  fin_cases i <;> fin_cases j <;> simp [m8,C4] at h ⊢
lemma Z4 (n:ℕ) (a b:ℤ) (t:Fin n):(C4 n a b t).IsSymm:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [C4]
private lemma m3 :
    (((Real.sqrt 2:ℝ):ℂ)⁻¹)*star (((Real.sqrt 2:ℝ):ℂ)⁻¹)=(2:ℂ)⁻¹:=by
  have hsq:((Real.sqrt 2:ℝ):ℂ)*((Real.sqrt 2:ℝ):ℂ)=2:=by
    exact_mod_cast Real.mul_self_sqrt (by norm_num:(0:ℝ)≤2)
  rw [show star (((Real.sqrt 2:ℝ):ℂ)⁻¹)=((Real.sqrt 2:ℝ):ℂ)⁻¹ by simp,<-mul_inv,hsq]
lemma Y3 (n:ℕ) (a b:ℤ) (t:Fin n):C4 n a b t ∈ unitaryGroup (Fin 4) ℂ:=by
  rw [mem_unitaryGroup_iff];ext i j
  simp only [star_eq_conjTranspose,mul_apply,conjTranspose_apply,one_apply,Fin.sum_univ_four]
  set s:ℂ:=((Real.sqrt 2:ℝ):ℂ)⁻¹
  set z1:ℂ:=a4 n ((t.1:ℤ)*a);set z2:ℂ:=a4 n ((t.1:ℤ)*b)
  have hs:s*star s=(2:ℂ)⁻¹:=m3
  have hz1:z1*star z1=1:=o9 _ _
  have hz2:z2*star z2=1:=o9 _ _
  fin_cases i <;> fin_cases j <;>
    simp only [C4,of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 4).1=3 from rfl,
      zero_mul,mul_zero,add_zero,zero_add,star_zero,star_neg,star_mul',star_star,neg_mul,
      mul_neg,neg_neg,neg_zero,Fin.mk.injEq,Nat.zero_ne_one,Nat.one_ne_zero,OfNat.zero_ne_ofNat,
      OfNat.ofNat_ne_zero,OfNat.one_ne_ofNat,OfNat.ofNat_ne_one,Nat.reduceEqDiff,↓reduceIte] <;>
    (try ring) <;>
    (have h1:s*z1*(star z1*star s)+s*z2*(star z2*star s)=1:=by
        calc _=(s*star s)*(z1*star z1+z2*star z2):=by ring
          _=(2:ℂ)⁻¹ * (1+1):=by rw [hs,hz1,hz2]
          _=1:=by norm_num
     linear_combination h1)
lemma aa6 (n:ℕ) (a b:ℤ) (t s:Fin n) :
    trace (C4 n a b t*(C4 n a b s).conjTranspose) =
      a4 n (((t.1:ℤ) - (s.1:ℤ))*a)+a4 n (((t.1:ℤ) - (s.1:ℤ))*(-a)) +
      a4 n (((t.1:ℤ) - (s.1:ℤ))*b)+a4 n (((t.1:ℤ) - (s.1:ℤ))*(-b)):=by
  rw [a3]
  simp only [Fin.sum_univ_four,C4,of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3:Fin 4).1=3 from rfl,mul_zero,add_zero,zero_add,
    star_zero,star_neg,star_mul',star_star,neg_mul,mul_neg,neg_neg]
  set r2:ℂ:=((Real.sqrt 2:ℝ):ℂ)⁻¹
  have hs:r2*star r2=(2:ℂ)⁻¹:=m3
  have ha1:∀ c:ℤ,a4 n ((t.1:ℤ)*c)*star (a4 n ((s.1:ℤ)*c)) =
      a4 n (((t.1:ℤ) - (s.1:ℤ))*c):=fun c=>by rw [t7];congr 1;ring
  have ha2:∀ c:ℤ,star (a4 n ((t.1:ℤ)*c))*a4 n ((s.1:ℤ)*c) =
      a4 n (((t.1:ℤ) - (s.1:ℤ))*(-c)):=fun c=>by rw [H2,<-t6];congr 1;ring
  have h1:r2*a4 n (↑t*a)*(star (a4 n (↑s*a))*star r2) +
      r2*a4 n (↑t*b)*(star (a4 n (↑s*b))*star r2) +
      (r2*star (a4 n (↑t*b))*(a4 n (↑s*b)*star r2) +
       r2*star (a4 n (↑t*a))*(a4 n (↑s*a)*star r2)) +
      (r2*a4 n (↑t*a)*(star (a4 n (↑s*a))*star r2) +
       r2*star (a4 n (↑t*b))*(a4 n (↑s*b)*star r2)) +
      (r2*a4 n (↑t*b)*(star (a4 n (↑s*b))*star r2) +
       r2*star (a4 n (↑t*a))*(a4 n (↑s*a)*star r2)) =
      2*(r2*star r2) *
        (a4 n (↑t*a)*star (a4 n (↑s*a))+star (a4 n (↑t*a))*a4 n (↑s*a) +
         a4 n (↑t*b)*star (a4 n (↑s*b))+star (a4 n (↑t*b))*a4 n (↑s*b)):=by ring
  calc _=2*(r2*star r2) *
        (a4 n (↑t*a)*star (a4 n (↑s*a))+star (a4 n (↑t*a))*a4 n (↑s*a) +
         a4 n (↑t*b)*star (a4 n (↑s*b))+star (a4 n (↑t*b))*a4 n (↑s*b)):=by linear_combination h1
    _=2*(2:ℂ)⁻¹ *
        (a4 n (((t.1:ℤ) - (s.1:ℤ))*a)+a4 n (((t.1:ℤ) - (s.1:ℤ))*(-a)) +
         a4 n (((t.1:ℤ) - (s.1:ℤ))*b)+a4 n (((t.1:ℤ) - (s.1:ℤ))*(-b))):=by
        rw [hs,ha1 a,ha2 a,ha1 b,ha2 b]
    _=_:=by ring
structure OneLayerGadget (n v:ℕ) where
  supp:Fin v->Fin v->Prop
  supp_symm:∀ i j,supp i j->supp j i
  freq:Fin v->ℤ
  mat:Fin n->SquareMatrix v
  isSymm:∀ t,(mat t).IsSymm
  isUnitary:∀ t,mat t ∈ unitaryGroup (Fin v) ℂ
  supported:∀ t i j,¬ supp i j->mat t i j=0
  trace_eq:∀ t s:Fin n,trace (mat t*(mat s).conjTranspose) =
    ∑ k:Fin v,a4 n (((t.1:ℤ) - (s.1:ℤ))*freq k)
structure TwoLayerGadget (n v:ℕ) where
  suppA:Fin v->Fin v->Prop
  suppB:Fin v->Fin v->Prop
  suppA_symm:∀ i j,suppA i j->suppA j i
  suppB_symm:∀ i j,suppB i j->suppB j i
  freqA:Fin v->ℤ
  freqB:Fin v->ℤ
  matA:Fin n->SquareMatrix v
  matB:Fin n->SquareMatrix v
  isSymmA:∀ t,(matA t).IsSymm
  isSymmB:∀ t,(matB t).IsSymm
  isUnitaryA:∀ t,matA t ∈ unitaryGroup (Fin v) ℂ
  isUnitaryB:∀ t,matB t ∈ unitaryGroup (Fin v) ℂ
  supportedA:∀ t i j,¬ suppA i j->matA t i j=0
  supportedB:∀ t i j,¬ suppB i j->matB t i j=0
  traceAA:∀ t s:Fin n,trace (matA t*(matA s).conjTranspose) =
    ∑ k:Fin v,a4 n (((t.1:ℤ) - (s.1:ℤ))*freqA k)
  traceBB:∀ t s:Fin n,trace (matB t*(matB s).conjTranspose) =
    ∑ k:Fin v,a4 n (((t.1:ℤ) - (s.1:ℤ))*freqB k)
  traceAB:∀ t s:Fin n,trace (matA t*(matB s).conjTranspose)=0
noncomputable def a9 {n v r:ℕ} (M:SquareMatrix v) (c4f:Fin r->ℤ×ℤ) (t:Fin n) :
    Matrix (Fin v⊕(Fin r×Fin 4)) (Fin v⊕(Fin r×Fin 4)) ℂ :=
  of fun x y=>match x,y with
    | Sum.inl i,Sum.inl j=>M i j
    | Sum.inr (p,i),Sum.inr (q,j)=>if p=q then C4 n (c4f p).1 (c4f p).2 t i j else 0
    | _,_=>0
def a8 {v r:ℕ} (S:Fin v->Fin v->Prop) :
    (Fin v⊕(Fin r×Fin 4))->(Fin v⊕(Fin r×Fin 4))->Prop
  | Sum.inl i,Sum.inl j=>S i j
  | Sum.inr (p,i),Sum.inr (q,j)=>p=q/\m8 i j
  | _,_=>False
lemma Q1 {v r:ℕ} {S:Fin v->Fin v->Prop} (hS:∀ i j,S i j->S j i) :
    ∀ x y,a8 (r:=r) S x y->a8 (r:=r) S y x:=by
  rintro (i | ⟨p,i⟩) (j | ⟨q,j⟩) h
  . exact hS i j h
  . exact h.elim
  . exact h.elim
  . rcases h with ⟨rfl,hc⟩
    exact ⟨rfl,hc.elim (fun h1=>Or.inr ⟨h1.2,h1.1⟩) (fun h2=>Or.inl ⟨h2.2,h2.1⟩)⟩
lemma q6 {n v r:ℕ} {M:SquareMatrix v} {S:Fin v->Fin v->Prop}
    (hM:∀ i j,¬ S i j->M i j=0) (c4f:Fin r->ℤ×ℤ) (t:Fin n)
    (x y:Fin v⊕(Fin r×Fin 4)) (h:¬ a8 S x y) :
    a9 M c4f t x y=0:=by
  rcases x with i | ⟨p,i⟩ <;> rcases y with j | ⟨q,j⟩
  . exact hM i j h
  . rfl
  . rfl
  . dsimp [a9,a8] at h ⊢
    by_cases hpq:p=q
    . subst hpq;rw [if_pos rfl];exact U7 n (c4f p).1 (c4f p).2 t i j fun hc=>h ⟨rfl,hc⟩
    . rw [if_neg hpq]
lemma O7 {n v r:ℕ} {M:SquareMatrix v} (hM:M.IsSymm)
    (c4f:Fin r->ℤ×ℤ) (t:Fin n):(a9 M c4f t).IsSymm:=by
  ext x y
  rcases x with i | ⟨p,i⟩ <;> rcases y with j | ⟨q,j⟩
  . exact congrFun (congrFun hM.eq i) j
  . rfl
  . rfl
  . dsimp [a9]
    by_cases hpq:p=q
    . subst hpq;simp only [↓reduceIte];exact congrFun (congrFun (Z4 n (c4f p).1 (c4f p).2 t).eq i) j
    . rw [if_neg hpq,if_neg (Ne.symm hpq)]
lemma M8 {n v r:ℕ} {M:SquareMatrix v} (hM:M ∈ unitaryGroup (Fin v) ℂ)
    (c4f:Fin r->ℤ×ℤ) (t:Fin n) :
    a9 M c4f t ∈ unitaryGroup (Fin v⊕(Fin r×Fin 4)) ℂ:=by
  rw [mem_unitaryGroup_iff] at hM ⊢;ext x y
  simp only [star_eq_conjTranspose,mul_apply,conjTranspose_apply,one_apply,
    Fintype.sum_sum_type,Fintype.sum_prod_type]
  rcases x with i | ⟨p,i⟩ <;> rcases y with j | ⟨q,j⟩
  . have h1:=congrFun (congrFun hM i) j
    simp only [star_eq_conjTranspose,mul_apply,conjTranspose_apply,one_apply] at h1
    simpa [a9] using h1
  . simp [a9]
  . simp [a9]
  . by_cases hpq:p=q
    . subst hpq
      have hu:=Y3 n (c4f p).1 (c4f p).2 t;rw [mem_unitaryGroup_iff] at hu
      have h1:=congrFun (congrFun hu i) j
      simp only [star_eq_conjTranspose,mul_apply,conjTranspose_apply,one_apply] at h1
      have hsum:(∑ a:Fin r,∑ b:Fin 4,(if p=a then C4 n (c4f p).1 (c4f p).2 t i b else 0) *
          star (if p=a then C4 n (c4f p).1 (c4f p).2 t j b else 0)) =
          ∑ b:Fin 4,C4 n (c4f p).1 (c4f p).2 t i b*star (C4 n (c4f p).1 (c4f p).2 t j b):=by
        rw [Finset.sum_eq_single p]
        . simp
        . intro a _ hap;simp [Ne.symm hap]
        . exact fun h=>absurd (Finset.mem_univ p) h
      simpa [a9,hsum] using h1
    . have hne:(Sum.inr (p,i):Fin v⊕(Fin r×Fin 4))≠Sum.inr (q,j) :=
        fun h=>hpq (congrArg Prod.fst (Sum.inr.inj h))
      simp [a9,hne,Ne.symm hpq]
lemma Q2 {n v r:ℕ} (M1 M2:SquareMatrix v)
    (c4f:Fin r->ℤ×ℤ) (t s:Fin n) :
    trace (a9 M1 c4f t*(a9 M2 c4f s).conjTranspose) =
      trace (M1*M2.conjTranspose) + ∑ p:Fin r,
        (a4 n (((t.1:ℤ) - (s.1:ℤ))*(c4f p).1)+a4 n (((t.1:ℤ) - (s.1:ℤ)) * -(c4f p).1) +
         a4 n (((t.1:ℤ) - (s.1:ℤ))*(c4f p).2)+a4 n (((t.1:ℤ) - (s.1:ℤ)) * -(c4f p).2)):=by
  simp only [trace,diag_apply,mul_apply,conjTranspose_apply,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have hL:(∑ i:Fin v,((∑ j:Fin v,a9 M1 c4f t (Sum.inl i) (Sum.inl j) *
        star (a9 M2 c4f s (Sum.inl i) (Sum.inl j))) +
      ∑ a:Fin r,∑ b:Fin 4,a9 M1 c4f t (Sum.inl i) (Sum.inr (a,b)) *
        star (a9 M2 c4f s (Sum.inl i) (Sum.inr (a,b))))) =
      ∑ i:Fin v,∑ j:Fin v,M1 i j*star (M2 i j) :=
    Finset.sum_congr rfl fun _ _=>by simp [a9]
  have hR:∀ p:Fin r,(∑ i:Fin 4,((∑ j:Fin v,a9 M1 c4f t (Sum.inr (p,i)) (Sum.inl j) *
        star (a9 M2 c4f s (Sum.inr (p,i)) (Sum.inl j))) +
      ∑ a:Fin r,∑ b:Fin 4,a9 M1 c4f t (Sum.inr (p,i)) (Sum.inr (a,b)) *
        star (a9 M2 c4f s (Sum.inr (p,i)) (Sum.inr (a,b))))) =
      trace (C4 n (c4f p).1 (c4f p).2 t*(C4 n (c4f p).1 (c4f p).2 s).conjTranspose):=fun p=>by
    rw [a3]
    refine Finset.sum_congr rfl fun i _=>?_
    simp only [a9,of_apply];rw [Finset.sum_eq_single p]
    . simp
    . intro a _ hap;simp [Ne.symm hap]
    . exact fun h=>absurd (Finset.mem_univ p) h
  rw [hL];simp_rw [hR,aa6]
def a5 {v r:ℕ} (gfreq:Fin v->ℤ) (c4f:Fin r->ℤ×ℤ) :
    (Fin v⊕(Fin r×Fin 4))->ℤ
  | Sum.inl k=>gfreq k
  | Sum.inr (p,i)=>match i.1 with | 0=>(c4f p).1 | 1=>-(c4f p).1 | 2=>(c4f p).2 | _=>-(c4f p).2
noncomputable def OneLayerGadget.toSupportBlock {n v r:ℕ} (hn:0 < n)
    (G:OneLayerGadget n v) (c4f:Fin r->ℤ×ℤ)
    (e:Fin n ≃ Fin v⊕(Fin r×Fin 4))
    (hfreq:Function.Bijective (fun x:Fin n=>(a5 G.freq c4f (e x):ZMod n))) :
    SupportBlock n where
  supp i j:=a8 G.supp (e i) (e j)
  supp_symm i j h:=Q1 G.supp_symm (e i) (e j) h
  idx:=Fin n
  fintypeIdx:=inferInstance
  mat t:=(a9 (G.mat t) c4f t).submatrix e e
  isSymm t:=by ext i j;exact congrFun (congrFun (O7 (G.isSymm t) c4f t).eq (e i)) (e j)
  isUnitary t:=by
    have hu:=M8 (G.isUnitary t) c4f t;rw [mem_unitaryGroup_iff] at hu ⊢
    ext i j;have h1:=congrFun (congrFun hu (e i)) (e j)
    simp only [star_eq_conjTranspose,mul_apply,submatrix_apply,conjTranspose_apply,one_apply] at h1 ⊢
    rw [<-e.sum_comp fun k=>a9 (G.mat t) c4f t (e i) k*star (a9 (G.mat t) c4f t (e j) k)] at h1
    simpa [e.injective.eq_iff] using h1
  orth t s hts:=by
    have htr:trace ((a9 (G.mat t) c4f t).submatrix e e *
        ((a9 (G.mat s) c4f s).submatrix e e).conjTranspose) =
        trace (a9 (G.mat t) c4f t*(a9 (G.mat s) c4f s).conjTranspose):=by
      simp only [trace,diag_apply,mul_apply,submatrix_apply,conjTranspose_apply]
      exact Fintype.sum_equiv e _ (fun a=>∑ b,a9 (G.mat t) c4f t a b*star (a9 (G.mat s) c4f s a b))
        fun i=>Fintype.sum_equiv e _ (fun b=>a9 (G.mat t) c4f t (e i) b*star (a9 (G.mat s) c4f s (e i) b)) fun _=>rfl
    rw [htr,Q2,G.trace_eq]
    have hcomb:(∑ k:Fin v,a4 n (((t.1:ℤ) - (s.1:ℤ))*G.freq k)) +
        (∑ p:Fin r,(a4 n (((t.1:ℤ) - (s.1:ℤ))*(c4f p).1)+a4 n (((t.1:ℤ) - (s.1:ℤ)) * -(c4f p).1) +
          a4 n (((t.1:ℤ) - (s.1:ℤ))*(c4f p).2)+a4 n (((t.1:ℤ) - (s.1:ℤ)) * -(c4f p).2))) =
        ∑ x:Fin n,a4 n (((t.1:ℤ) - (s.1:ℤ))*a5 G.freq c4f (e x)):=by
      rw [Fintype.sum_equiv e _ (fun y=>a4 n (((t.1:ℤ) - (s.1:ℤ))*a5 G.freq c4f y)) fun _=>rfl,
        Fintype.sum_sum_type,Fintype.sum_prod_type]
      congr 1;exact Finset.sum_congr rfl fun p _=>by
        simp only [Fin.sum_univ_four,a5,Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 4).1=3 from rfl]
    rw [hcomb];exact I7 hn _ hfreq _ (B4 t s hts)
  supported t i j h:=q6 (G.supported t) c4f t (e i) (e j) h
noncomputable def TwoLayerGadget.toSupportBlock {n v r:ℕ} (hn:0 < n)
    (G:TwoLayerGadget n v) (c4fA c4fB:Fin r->ℤ×ℤ)
    (eA eB:Fin n ≃ Fin v⊕(Fin r×Fin 4))
    (he_core:∀ k:Fin v,eA.symm (Sum.inl k)=eB.symm (Sum.inl k))
    (hdisj_c4:∀ i j:Fin n,
      (match eA i,eA j with | Sum.inr (p,a),Sum.inr (q,b)=>p=q/\m8 a b | _,_=>False) ->
      ¬ (match eB i,eB j with | Sum.inr (p,a),Sum.inr (q,b)=>p=q/\m8 a b | _,_=>False))
    (hfreqA:Function.Bijective (fun x:Fin n=>(a5 G.freqA c4fA (eA x):ZMod n)))
    (hfreqB:Function.Bijective (fun x:Fin n=>(a5 G.freqB c4fB (eB x):ZMod n))) :
    SupportBlock n :=
  let blkA:=(OneLayerGadget.mk G.suppA G.suppA_symm G.freqA G.matA G.isSymmA G.isUnitaryA G.supportedA G.traceAA).toSupportBlock hn c4fA eA hfreqA
  let blkB:=(OneLayerGadget.mk G.suppB G.suppB_symm G.freqB G.matB G.isSymmB G.isUnitaryB G.supportedB G.traceBB).toSupportBlock hn c4fB eB hfreqB
  { supp:=fun i j=>blkA.supp i j\/blkB.supp i j
    supp_symm:=fun i j h=>h.elim (fun ha=>Or.inl (blkA.supp_symm i j ha)) (fun hb=>Or.inr (blkB.supp_symm i j hb))
    idx:=Bool×Fin n
    fintypeIdx:=inferInstance
    mat:=fun p=>if p.1 then blkA.mat p.2 else blkB.mat p.2
    isSymm:=fun ⟨b,t⟩=>by cases b <;> dsimp <;> [exact blkB.isSymm t;exact blkA.isSymm t]
    isUnitary:=fun ⟨b,t⟩=>by cases b <;> dsimp <;> [exact blkB.isUnitary t;exact blkA.isUnitary t]
    supported:=fun ⟨b,t⟩ i j h=>by
      cases b <;> dsimp
      . exact blkB.supported t i j fun hb=>h (Or.inr hb)
      . exact blkA.supported t i j fun ha=>h (Or.inl ha)
    orth:=fun ⟨b1,t1⟩ ⟨b2,t2⟩ hne=>by
      have hAB:∀ t s:Fin n,trace (blkA.mat t*(blkB.mat s).conjTranspose)=0:=fun t s=>by
        rw [a3]
        have hcore_iff:∀ i:Fin n,(∃ k:Fin v,eA i=Sum.inl k)↔(∃ k:Fin v,eB i=Sum.inl k):=fun i =>
          ⟨fun ⟨k,hk⟩=>⟨k,by rw [eA.eq_symm_apply.mpr hk,he_core k,eB.apply_symm_apply]⟩,
           fun ⟨k,hk⟩=>⟨k,by rw [eB.eq_symm_apply.mpr hk,<-he_core k,eA.apply_symm_apply]⟩⟩
        rw [<-Equiv.sum_comp eA.symm];simp_rw [<-Equiv.sum_comp eA.symm];rw [Fintype.sum_sum_type]
        have hsum_L:(∑ k:Fin v,∑ y:Fin v⊕(Fin r×Fin 4),
            blkA.mat t (eA.symm (Sum.inl k)) (eA.symm y)*star (blkB.mat s (eA.symm (Sum.inl k)) (eA.symm y)))=0:=by
          have hinner:∀ k:Fin v,(∑ y:Fin v⊕(Fin r×Fin 4),
              blkA.mat t (eA.symm (Sum.inl k)) (eA.symm y)*star (blkB.mat s (eA.symm (Sum.inl k)) (eA.symm y))) =
              ∑ l:Fin v,G.matA t k l*star (G.matB s k l):=fun k=>by
            rw [Fintype.sum_sum_type]
            have hR0:(∑ q:Fin r×Fin 4,blkA.mat t (eA.symm (Sum.inl k)) (eA.symm (Sum.inr q)) *
                star (blkB.mat s (eA.symm (Sum.inl k)) (eA.symm (Sum.inr q))))=0 :=
              Finset.sum_eq_zero fun q _=>by
                have h0:blkA.mat t (eA.symm (Sum.inl k)) (eA.symm (Sum.inr q))=0:=by
                  change a9 (G.matA t) c4fA t (eA (eA.symm (Sum.inl k))) (eA (eA.symm (Sum.inr q)))=0
                  simp [a9]
                rw [h0,zero_mul]
            rw [hR0,add_zero]
            refine Finset.sum_congr rfl fun l _=>?_
            have hA:blkA.mat t (eA.symm (Sum.inl k)) (eA.symm (Sum.inl l))=G.matA t k l:=by
              change a9 (G.matA t) c4fA t (eA (eA.symm (Sum.inl k))) (eA (eA.symm (Sum.inl l)))=_
              simp [a9]
            have hB:blkB.mat s (eA.symm (Sum.inl k)) (eA.symm (Sum.inl l))=G.matB s k l:=by
              change a9 (G.matB s) c4fB s (eB (eA.symm (Sum.inl k))) (eB (eA.symm (Sum.inl l)))=_
              rw [he_core k,he_core l];simp [a9]
            rw [hA,hB]
          simp_rw [hinner];rw [<-a3];exact G.traceAB t s
        have hsum_R:(∑ p:Fin r×Fin 4,∑ y:Fin v⊕(Fin r×Fin 4),
            blkA.mat t (eA.symm (Sum.inr p)) (eA.symm y)*star (blkB.mat s (eA.symm (Sum.inr p)) (eA.symm y)))=0:=by
          refine Finset.sum_eq_zero fun p _=>Finset.sum_eq_zero fun y _=>?_
          rcases y with l | q
          . have h0:blkA.mat t (eA.symm (Sum.inr p)) (eA.symm (Sum.inl l))=0:=by
              change a9 (G.matA t) c4fA t (eA (eA.symm (Sum.inr p))) (eA (eA.symm (Sum.inl l)))=0
              simp [a9]
            rw [h0,zero_mul]
          . let i:=eA.symm (Sum.inr p);let j:=eA.symm (Sum.inr q)
            by_cases hsupA:p.1=q.1/\m8 p.2 q.2
            . have hnd:=hdisj_c4 i j (by simp [i,j,hsupA])
              have hB0:blkB.mat s i j=0:=by
                change a9 (G.matB s) c4fB s (eB i) (eB j)=0
                cases hbi:eB i with
                | inl k=>rcases (hcore_iff i).mpr ⟨k,hbi⟩ with ⟨k',hk'⟩;simp [i] at hk'
                | inr p'=>cases hbj:eB j with
                  | inl l=>rcases (hcore_iff j).mpr ⟨l,hbj⟩ with ⟨l',hl'⟩;simp [j] at hl'
                  | inr q'=>rw [hbi,hbj] at hnd;exact q6 (G.supportedB s) c4fB s _ _ hnd
              rw [show blkB.mat s (eA.symm (Sum.inr p)) (eA.symm (Sum.inr q))=0 from hB0];simp
            . have hA0:blkA.mat t i j=0:=by
                change a9 (G.matA t) c4fA t (eA i) (eA j)=0
                simp only [i,j,Equiv.apply_symm_apply]
                exact q6 (G.supportedA t) c4fA t _ _ hsupA
              rw [show blkA.mat t (eA.symm (Sum.inr p)) (eA.symm (Sum.inr q))=0 from hA0,zero_mul]
        rw [hsum_L,hsum_R,add_zero]
      cases b1 <;> cases b2 <;> dsimp
      . exact blkB.orth t1 t2 fun h=>hne (by subst h;rfl)
      . have hconj:trace (blkB.mat t1*(blkA.mat t2).conjTranspose) =
            star (trace (blkA.mat t2*(blkB.mat t1).conjTranspose)):=by
          simp only [a3,star_sum,star_mul',star_star]
          exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>mul_comm _ _
        rw [hconj,hAB t2 t1,star_zero]
      . exact hAB t1 t2
      . exact blkA.orth t1 t2 fun h=>hne (by subst h;rfl) }
noncomputable def r6 (n:ℕ):OneLayerGadget n 1 where
  supp _ _:=True
  supp_symm _ _ _:=trivial
  freq _:=0
  mat _:=of fun _ _=>(1:ℂ)
  isSymm _:=by ext;rfl
  isUnitary _:=by rw [mem_unitaryGroup_iff];ext i j;fin_cases i;fin_cases j;simp [mul_apply]
  supported _ _ _ h:=absurd trivial h
  trace_eq _ _:=by rw [a3];simp [j4]
noncomputable def G1 (n k:ℕ) (f:Fin k->ℤ):OneLayerGadget n k where
  supp i j:=i=j
  supp_symm _ _ h:=h.symm
  freq:=f
  mat t:=diagonal fun i=>a4 n ((t.1:ℤ)*f i)
  isSymm _:=isSymm_diagonal _
  isUnitary _:=by
    rw [mem_unitaryGroup_iff];ext i j
    simp only [star_eq_conjTranspose,mul_apply,diagonal_apply,conjTranspose_apply,one_apply]
    by_cases hij:i=j
    . subst hij;simp [u9]
    . simp [hij,Ne.symm hij]
  supported _ _ _ h:=diagonal_apply_ne _ h
  trace_eq t s:=by
    rw [a3]
    refine Finset.sum_congr rfl fun i _=>?_
    rw [Finset.sum_eq_single i]
    . simp only [diagonal_apply_eq,t7];congr 1;ring
    . intro j _ hji;simp [diagonal_apply_ne _ hji.symm]
    . exact fun h=>absurd (Finset.mem_univ i) h
private lemma e5:star (I:ℂ)=-I:=conj_I
noncomputable def k7 (n:ℕ) (t:Fin n):SquareMatrix 5 :=
  let s2:ℂ:=((Real.sqrt 2:ℝ):ℂ)⁻¹;let s3:ℂ:=((Real.sqrt 3:ℝ):ℂ)
  let w:ℂ:=a4 n (t.1:ℤ);let w2:ℂ:=a4 n (2*(t.1:ℤ))
  of fun i j=>match i.1,j.1 with
    | 0,1 | 1,0=>s2*w
    | 0,3 | 3,0=>s2*star w
    | 1,1=>(2:ℂ)⁻¹ * w2
    | 1,3 | 3,1=>-((2:ℂ)⁻¹)
    | 3,3=>(2:ℂ)⁻¹ * star w2
    | 2,2=>(2:ℂ)⁻¹ * s3*w2
    | 2,4 | 4,2=>-((2:ℂ)⁻¹ * I)
    | 4,4=>(2:ℂ)⁻¹ * s3*star w2
    | _,_=>0
noncomputable def t8 (n:ℕ) (t:Fin n):SquareMatrix 5 :=
  let s2:ℂ:=((Real.sqrt 2:ℝ):ℂ)⁻¹;let s3:ℂ:=((Real.sqrt 3:ℝ):ℂ)
  let w:ℂ:=a4 n (t.1:ℤ);let w2:ℂ:=a4 n (2*(t.1:ℤ))
  of fun i j=>match i.1,j.1 with
    | 0,2 | 2,0=>s2*w
    | 0,4 | 4,0=>s2*star w
    | 2,2=>(2:ℂ)⁻¹ * w2
    | 2,4 | 4,2=>-((2:ℂ)⁻¹)
    | 4,4=>(2:ℂ)⁻¹ * star w2
    | 1,1=>-((2:ℂ)⁻¹ * s3*w2)
    | 1,3 | 3,1=>-((2:ℂ)⁻¹ * I)
    | 3,3=>-((2:ℂ)⁻¹ * s3*star w2)
    | _,_=>0
def q1 (i j:Fin 5):Prop :=
  (i.1=0/\j.1≠0)\/(j.1=0/\i.1≠0) \/
  ((i.1=1\/i.1=3)/\(j.1=1\/j.1=3)) \/
  ((i.1=2\/i.1=4)/\(j.1=2\/j.1=4))
private lemma W1:((Real.sqrt 3:ℝ):ℂ)*star ((Real.sqrt 3:ℝ):ℂ)=3:=by
  rw [show star ((Real.sqrt 3:ℝ):ℂ)=((Real.sqrt 3:ℝ):ℂ) by simp]
  exact_mod_cast Real.mul_self_sqrt (by norm_num:(0:ℝ)≤3)
private lemma O8 (n:ℕ) (a:ℤ):a4 n (2*a)=a4 n a*a4 n a:=by
  rw [<-t6];congr 1;ring
private noncomputable def C8 (s2 s3 w:ℂ):SquareMatrix 5 :=
  of fun i j=>match i.1,j.1 with
    | 0,1 | 1,0=>s2*w
    | 0,3 | 3,0=>s2*star w
    | 1,1=>(2:ℂ)⁻¹ * (w*w)
    | 1,3 | 3,1=>-((2:ℂ)⁻¹)
    | 3,3=>(2:ℂ)⁻¹ * (star w*star w)
    | 2,2=>(2:ℂ)⁻¹ * s3*(w*w)
    | 2,4 | 4,2=>-((2:ℂ)⁻¹ * I)
    | 4,4=>(2:ℂ)⁻¹ * s3*(star w*star w)
    | _,_=>0
private lemma K5 (s2 s3 w:ℂ)
    (hs2:s2*s2=(2:ℂ)⁻¹) (hs3:s3*s3=3)
    (hst2:star s2=s2) (hst3:star s3=s3) (hw:w*star w=1) :
    C8 s2 s3 w ∈ unitaryGroup (Fin 5) ℂ:=by
  rw [mem_unitaryGroup_iff];ext i j
  simp only [star_eq_conjTranspose,mul_apply,conjTranspose_apply,one_apply,Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;>
    simp only [C8,of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
      show (3:Fin 5).1=3 from rfl,show (4:Fin 5).1=4 from rfl,
      zero_mul,mul_zero,add_zero,zero_add,star_zero,star_neg,star_mul',star_star,
      neg_mul,mul_neg,neg_neg,neg_zero,star_inv₀,star_ofNat,hst2,hst3,e5,
      Fin.mk.injEq,Nat.zero_ne_one,Nat.one_ne_zero,OfNat.zero_ne_ofNat,
      OfNat.ofNat_ne_zero,OfNat.one_ne_ofNat,OfNat.ofNat_ne_one,Nat.reduceEqDiff,↓reduceIte] <;>
    first
    | ring1
    | linear_combination (2*w*star w)*hs2+hw
    | linear_combination (w*star w)*hs2+((2:ℂ)⁻¹ + (4:ℂ)⁻¹ * (w*star w+1))*hw
    | linear_combination (s2*(2:ℂ)⁻¹ * star w)*hw
    | linear_combination -(s2*(2:ℂ)⁻¹ * star w)*hw
    | linear_combination (s2*(2:ℂ)⁻¹ * w)*hw
    | linear_combination -(s2*(2:ℂ)⁻¹ * w)*hw
    | linear_combination (w*w)*hs2
    | linear_combination (star w*star w)*hs2
    | linear_combination ((4:ℂ)⁻¹ * (w*w*(star w*star w)))*hs3 +
        ((3/4:ℂ)*(w*star w+1))*hw - (4:ℂ)⁻¹ * I_mul_I
private lemma E0 (n:ℕ) (t:Fin n):k7 n t ∈ unitaryGroup (Fin 5) ℂ:=by
  have hst2:star (((Real.sqrt 2:ℝ):ℂ)⁻¹)=((Real.sqrt 2:ℝ):ℂ)⁻¹:=by simp
  have hst3:star ((Real.sqrt 3:ℝ):ℂ)=((Real.sqrt 3:ℝ):ℂ):=by simp
  have hs2:((Real.sqrt 2:ℝ):ℂ)⁻¹ * ((Real.sqrt 2:ℝ):ℂ)⁻¹=(2:ℂ)⁻¹:=by
    have h:=m3;simpa [hst2] using h
  have hs3:((Real.sqrt 3:ℝ):ℂ)*((Real.sqrt 3:ℝ):ℂ)=3:=by
    have h:=W1;simpa [hst3] using h
  have hmat:k7 n t=C8 (((Real.sqrt 2:ℝ):ℂ)⁻¹) ((Real.sqrt 3:ℝ):ℂ) (a4 n (t.1:ℤ)):=by
    ext i j;fin_cases i <;> fin_cases j <;> simp only [k7,C8,of_apply,O8,star_mul']
  rw [hmat];exact K5 _ _ _ hs2 hs3 hst2 hst3 (o9 _ _)
private def w5:Fin 5 ≃ Fin 5 where
  toFun i:=match i.1 with | 0=>0 | 1=>2 | 2=>1 | 3=>4 | _=>3
  invFun i:=match i.1 with | 0=>0 | 1=>2 | 2=>1 | 3=>4 | _=>3
  left_inv i:=by fin_cases i <;> rfl
  right_inv i:=by fin_cases i <;> rfl
private def E1:SquareMatrix 5 :=
  diagonal fun i:Fin 5=>match i.1 with | 1=>I | 3=>-I | _=>1
private lemma H5:E1 ∈ unitaryGroup (Fin 5) ℂ:=by
  rw [mem_unitaryGroup_iff];ext i j
  simp only [star_eq_conjTranspose,mul_apply,conjTranspose_apply,one_apply,E1,diagonal_apply,Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp [e5,I_mul_I]
private lemma H6 (A:SquareMatrix 5) (i j:Fin 5) :
    (E1*A*E1) i j =
      (match i.1 with | 1=>(I:ℂ) | 3=>-I | _=>1)*A i j *
      (match j.1 with | 1=>(I:ℂ) | 3=>-I | _=>1):=by
  simp only [mul_apply,E1,diagonal_apply,Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp <;> ring
private lemma K6 (n:ℕ) (t:Fin n) :
    t8 n t=E1*(k7 n t).submatrix w5 w5*E1:=by
  have hI3:(I:ℂ) ^ 3=-I:=by rw [pow_succ,I_sq];ring
  ext i j;rw [H6]
  fin_cases i <;> fin_cases j <;> simp [k7,t8,w5] <;> ring_nf <;> simp [I_sq,hI3] <;> ring
private lemma O9 (n:ℕ) (t:Fin n):t8 n t ∈ unitaryGroup (Fin 5) ℂ:=by
  rw [K6]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ H5 (o8 w5 (E0 n t))) H5
private lemma H7 (n:ℕ) (t s:Fin n) :
    trace (k7 n t*(k7 n s).conjTranspose) =
      ∑ k:Fin 5,a4 n (((t.1:ℤ) - (s.1:ℤ))*match k.1 with | 0=>0 | 1=>1 | 2=>-1 | 3=>2 | _=>-2):=by
  rw [a3]
  simp only [Fin.sum_univ_five,k7,of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3:Fin 5).1=3 from rfl,show (4:Fin 5).1=4 from rfl,zero_mul,mul_zero,add_zero,zero_add,
    neg_mul,mul_neg,neg_neg,Complex.star_def,map_mul,map_neg,map_inv₀,map_ofNat,conj_I,conj_ofReal,conj_conj,j4]
  have h2:(((Real.sqrt 2:ℝ):ℂ)⁻¹) ^ 2=(2:ℂ)⁻¹:=by rw [sq];simpa using m3
  have h3:((Real.sqrt 3:ℝ):ℂ) ^ 2=3:=by rw [sq];exact_mod_cast Real.mul_self_sqrt (by norm_num:(0:ℝ)≤3)
  have h1p:a4 n (t.1:ℤ)*(starRingEnd ℂ) (a4 n (s.1:ℤ))=a4 n (((t.1:ℤ) - (s.1:ℤ))*1):=by
    rw [mul_one];exact t7 _ _ _
  have h1m:(starRingEnd ℂ) (a4 n (t.1:ℤ))*a4 n (s.1:ℤ)=a4 n (-(((t.1:ℤ) - (s.1:ℤ))*1)):=by
    rw [R6,<-t6];congr 1;ring
  have h2p:a4 n (2*(t.1:ℤ))*(starRingEnd ℂ) (a4 n (2*(s.1:ℤ)))=a4 n (((t.1:ℤ) - (s.1:ℤ))*2):=by
    rw [R6,<-t6];congr 1;ring
  have h2m:(starRingEnd ℂ) (a4 n (2*(t.1:ℤ)))*a4 n (2*(s.1:ℤ))=a4 n (-(((t.1:ℤ) - (s.1:ℤ))*2)):=by
    rw [R6,<-t6];congr 1;ring
  linear_combination
    2*a4 n (t.1:ℤ)*(starRingEnd ℂ) (a4 n (s.1:ℤ))*h2 +
    2*(starRingEnd ℂ) (a4 n (t.1:ℤ))*a4 n (s.1:ℤ)*h2 +
    (4:ℂ)⁻¹ * a4 n (2*(t.1:ℤ))*(starRingEnd ℂ) (a4 n (2*(s.1:ℤ)))*h3 +
    (4:ℂ)⁻¹ * (starRingEnd ℂ) (a4 n (2*(t.1:ℤ)))*a4 n (2*(s.1:ℤ))*h3 -
    (2:ℂ)⁻¹ * I_sq+h1p+h1m+h2p+h2m
private lemma R8 (n:ℕ) (t s:Fin n) :
    trace (t8 n t*(t8 n s).conjTranspose) =
      ∑ k:Fin 5,a4 n (((t.1:ℤ) - (s.1:ℤ))*match k.1 with | 0=>0 | 1=>1 | 2=>-1 | 3=>2 | _=>-2):=by
  rw [K6,K6,<-H7,<-K4 w5 (k7 n t) (k7 n s)]
  simp only [a3]
  have hd:∀ i:Fin 5,(match i.1 with | 1=>(I:ℂ) | 3=>-I | _=>1) *
      star (match i.1 with | 1=>(I:ℂ) | 3=>-I | _=>1)=1:=fun i=>by fin_cases i <;> simp [e5,I_mul_I]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  simp only [H6,star_mul']
  calc _=((match i.1 with | 1=>(I:ℂ) | 3=>-I | _=>1)*star (match i.1 with | 1=>(I:ℂ) | 3=>-I | _=>1)) *
        ((match j.1 with | 1=>(I:ℂ) | 3=>-I | _=>1)*star (match j.1 with | 1=>(I:ℂ) | 3=>-I | _=>1)) *
        ((k7 n t).submatrix w5 w5 i j*star ((k7 n s).submatrix w5 w5 i j)):=by ring
    _=_:=by rw [hd i,hd j];ring
private lemma Q3 (n:ℕ) (t s:Fin n) :
    trace (k7 n t*(t8 n s).conjTranspose)=0:=by
  rw [a3]
  simp only [Fin.sum_univ_five,k7,t8,of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3:Fin 5).1=3 from rfl,show (4:Fin 5).1=4 from rfl,zero_mul,mul_zero,add_zero,zero_add,
    neg_mul,mul_neg,neg_neg,Complex.star_def,map_zero,map_mul,map_neg,map_inv₀,map_ofNat,conj_I,conj_ofReal,conj_conj]
  ring
private lemma N8 (i j:Fin 5) (h:q1 i j):q1 j i:=by
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  . exact Or.inr (Or.inl ⟨h1,h2⟩)
  . exact Or.inl ⟨h1,h2⟩
  . exact Or.inr (Or.inr (Or.inl ⟨h2,h1⟩))
  . exact Or.inr (Or.inr (Or.inr ⟨h2,h1⟩))
noncomputable def p4 (n:ℕ):TwoLayerGadget n 5 where
  suppA:=q1
  suppB:=q1
  suppA_symm:=N8
  suppB_symm:=N8
  freqA k:=match k.1 with | 0=>0 | 1=>1 | 2=>-1 | 3=>2 | _=>-2
  freqB k:=match k.1 with | 0=>0 | 1=>1 | 2=>-1 | 3=>2 | _=>-2
  matA:=k7 n
  matB:=t8 n
  isSymmA _:=by ext i j;fin_cases i <;> fin_cases j <;> simp [k7]
  isSymmB _:=by ext i j;fin_cases i <;> fin_cases j <;> simp [t8]
  supportedA _ i j h:=by fin_cases i <;> fin_cases j <;> simp [q1,k7] at h ⊢
  supportedB _ i j h:=by fin_cases i <;> fin_cases j <;> simp [q1,t8] at h ⊢
  isUnitaryA:=E0 n
  isUnitaryB:=O9 n
  traceAA:=H7 n
  traceBB:=R8 n
  traceAB:=Q3 n
private noncomputable def gR2:ℂ:=((Real.sqrt 2:ℝ):ℂ)⁻¹
private noncomputable def gR7:ℂ:=((Real.sqrt 7:ℝ):ℂ)
private noncomputable def J6:ℂ:=(-1+I*gR7)*(2:ℂ)⁻¹ * gR2
private noncomputable def gCd:ℂ:=(-gR2+J6)*(2:ℂ)⁻¹
private noncomputable def gCo:ℂ:=(-gR2 - J6)*(2:ℂ)⁻¹
private noncomputable def gS1:ℂ:=(1 - I)*gR2
private noncomputable def gP1:ℂ:=(1+I)*(2:ℂ)⁻¹
private lemma c4:star gR2=gR2:=by simp [gR2]
private lemma ah4:star gR7=gR7:=by simp [gR7]
private lemma g8:gR2*gR2=(2:ℂ)⁻¹:=by have h:=m3;simpa [gR2,c4] using h
private lemma al9:gR7*gR7=7:=by dsimp only [gR7];norm_cast;exact Real.mul_self_sqrt (by norm_num)
private lemma W2:star J6=(-1 - I*gR7)*(2:ℂ)⁻¹ * gR2:=by
  dsimp only [J6];simp only [star_mul',star_add,star_neg,star_one,star_inv₀,star_ofNat,e5,c4,ah4];ring
private lemma E2:J6*star J6=1:=by
  rw [W2];dsimp only [J6]
  linear_combination ((4:ℂ)⁻¹ * (1 - I*I*(gR7*gR7)))*g8 - ((8:ℂ)⁻¹ * (I*I))*al9 - (7/8:ℂ)*I_mul_I
private lemma K7:J6+star J6=-gR2:=by rw [W2];dsimp only [J6];ring
private lemma aa7:star gCd=(-gR2+star J6)*(2:ℂ)⁻¹:=by
  dsimp only [gCd];simp only [star_mul',star_add,star_neg,star_inv₀,star_ofNat,c4]
private lemma aa8:star gCo=(-gR2 - star J6)*(2:ℂ)⁻¹:=by
  dsimp only [gCo];simp only [star_mul',star_sub,star_neg,star_inv₀,star_ofNat,c4]
private lemma n7:gCd*star gCd=(2:ℂ)⁻¹:=by
  rw [aa7];dsimp only [gCd]
  linear_combination (4:ℂ)⁻¹ * E2 - ((4:ℂ)⁻¹ * gR2)*K7+(2:ℂ)⁻¹ * g8
private lemma w6:gCo*star gCo=(4:ℂ)⁻¹:=by
  rw [aa8];dsimp only [gCo]
  linear_combination (4:ℂ)⁻¹ * E2+((4:ℂ)⁻¹ * gR2)*K7
private lemma K8:gCd+gCo=-gR2:=by dsimp only [gCd,gCo];ring
private lemma H8:gCd*star gCo+gCo*star gCd=-(4:ℂ)⁻¹:=by
  rw [aa7,aa8];dsimp only [gCd,gCo];linear_combination (2:ℂ)⁻¹ * g8 - (2:ℂ)⁻¹ * E2
private lemma aa9:star gS1=(1+I)*gR2:=by
  dsimp only [gS1];simp only [star_mul',star_sub,star_one,e5,c4];ring
private lemma t3:gS1*star gS1=1:=by
  rw [aa9];dsimp only [gS1];linear_combination (1 - I*I)*g8 - (2:ℂ)⁻¹ * I_mul_I
private lemma W3:star gP1=(1 - I)*(2:ℂ)⁻¹:=by
  dsimp only [gP1];simp only [star_mul',star_add,star_one,star_inv₀,star_ofNat,e5];ring
private lemma I8:gP1*star gP1=(2:ℂ)⁻¹:=by
  rw [W3];dsimp only [gP1];linear_combination -(4:ℂ)⁻¹ * I_mul_I
private lemma d3 (n:ℕ) (c1 c2:ℂ) (a b:ℤ) :
    (c1*a4 n a)*star (c2*a4 n b)=(c1*star c2)*a4 n (a - b):=by
  rw [star_mul',H2,sub_eq_add_neg,t6];ring
private lemma d0 (n:ℕ) (c1 c2:ℂ) (k:ℤ) (t s:Fin n) :
    (c1*a4 n (k*(t.1:ℤ)))*star (c2*a4 n (k*(s.1:ℤ))) =
      (c1*star c2)*a4 n (k*((t.1:ℤ) - (s.1:ℤ))):=by
  rw [d3];congr 2;ring
private lemma b5 (n:ℕ) (c1 c2:ℂ) (a:ℤ) :
    (c1*a4 n a)*star (c2*a4 n a)=c1*star c2:=by
  rw [d3,sub_self,j4,mul_one]
private noncomputable def l4 (n:ℕ) (t:Fin n):SquareMatrix 3 :=
  of fun i j=>match i.1,j.1 with
    | 0,0=>gR2*a4 n (0*(t.1:ℤ))
    | 0,1 | 1,0=>(2:ℂ)⁻¹ * a4 n (2*(t.1:ℤ))
    | 0,2 | 2,0=>(2:ℂ)⁻¹ * a4 n (-2*(t.1:ℤ))
    | 1,1=>gCd*a4 n (4*(t.1:ℤ))
    | 1,2 | 2,1=>gCo*a4 n (0*(t.1:ℤ))
    | 2,2=>gCd*a4 n (-4*(t.1:ℤ))
    | _,_=>0
private noncomputable def m4 (n:ℕ) (t:Fin n):SquareMatrix 3 :=
  of fun i j=>match i.1,j.1 with
    | 0,0=>gR2*a4 n (0*(t.1:ℤ))
    | 0,1 | 1,0=>(I*(2:ℂ)⁻¹)*a4 n (2*(t.1:ℤ))
    | 0,2 | 2,0=>(I*(2:ℂ)⁻¹)*a4 n (-2*(t.1:ℤ))
    | 1,1=>(-gCd)*a4 n (4*(t.1:ℤ))
    | 1,2 | 2,1=>(-gCo)*a4 n (0*(t.1:ℤ))
    | 2,2=>(-gCd)*a4 n (-4*(t.1:ℤ))
    | _,_=>0
private lemma m5 (n:ℕ) (t:Fin n):l4 n t ∈ unitaryGroup (Fin 3) ℂ:=by
  rw [mem_unitaryGroup_iff];ext i j
  simp only [star_eq_conjTranspose,mul_apply,conjTranspose_apply,one_apply,Fin.sum_univ_three]
  have hstCdCo:star gCd+star gCo=-gR2:=by simpa [c4] using congrArg star K8
  fin_cases i <;> fin_cases j <;>
    simp only [l4,of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,b5,
      d3,star_inv₀,star_ofNat,c4,Fin.mk.injEq,Nat.reduceEqDiff,↓reduceIte]
  . linear_combination g8
  . rw [show 0*(t.1:ℤ) - 2*(t.1:ℤ)=-2*(t.1:ℤ) by ring,show 2*(t.1:ℤ) - 4*(t.1:ℤ)=-2*(t.1:ℤ) by ring,
      show -2*(t.1:ℤ) - 0*(t.1:ℤ)=-2*(t.1:ℤ) by ring]
    linear_combination (2:ℂ)⁻¹ * a4 n (-2*(t.1:ℤ))*hstCdCo
  . rw [show 0*(t.1:ℤ) - -2*(t.1:ℤ)=2*(t.1:ℤ) by ring,show 2*(t.1:ℤ) - 0*(t.1:ℤ)=2*(t.1:ℤ) by ring,
      show -2*(t.1:ℤ) - -4*(t.1:ℤ)=2*(t.1:ℤ) by ring]
    linear_combination (2:ℂ)⁻¹ * a4 n (2*(t.1:ℤ))*hstCdCo
  . rw [show 2*(t.1:ℤ) - 0*(t.1:ℤ)=2*(t.1:ℤ) by ring,show 4*(t.1:ℤ) - 2*(t.1:ℤ)=2*(t.1:ℤ) by ring,
      show 0*(t.1:ℤ) - -2*(t.1:ℤ)=2*(t.1:ℤ) by ring]
    linear_combination (2:ℂ)⁻¹ * a4 n (2*(t.1:ℤ))*K8
  . linear_combination n7+w6
  . rw [show 2*(t.1:ℤ) - -2*(t.1:ℤ)=4*(t.1:ℤ) by ring,show 4*(t.1:ℤ) - 0*(t.1:ℤ)=4*(t.1:ℤ) by ring,
      show 0*(t.1:ℤ) - -4*(t.1:ℤ)=4*(t.1:ℤ) by ring]
    linear_combination a4 n (4*(t.1:ℤ))*H8
  . rw [show -2*(t.1:ℤ) - 0*(t.1:ℤ)=-2*(t.1:ℤ) by ring,show 0*(t.1:ℤ) - 2*(t.1:ℤ)=-2*(t.1:ℤ) by ring,
      show -4*(t.1:ℤ) - -2*(t.1:ℤ)=-2*(t.1:ℤ) by ring]
    linear_combination (2:ℂ)⁻¹ * a4 n (-2*(t.1:ℤ))*K8
  . rw [show -2*(t.1:ℤ) - 2*(t.1:ℤ)=-4*(t.1:ℤ) by ring,show 0*(t.1:ℤ) - 4*(t.1:ℤ)=-4*(t.1:ℤ) by ring,
      show -4*(t.1:ℤ) - 0*(t.1:ℤ)=-4*(t.1:ℤ) by ring]
    linear_combination a4 n (-4*(t.1:ℤ))*H8
  . linear_combination n7+w6
private lemma p5 (n:ℕ) (t:Fin n):m4 n t ∈ unitaryGroup (Fin 3) ℂ:=by
  let D:SquareMatrix 3:=diagonal fun i:Fin 3=>if i.1=0 then (1:ℂ) else I
  have hD:D ∈ unitaryGroup (Fin 3) ℂ:=by
    rw [mem_unitaryGroup_iff];ext i j
    simp only [star_eq_conjTranspose,mul_apply,conjTranspose_apply,one_apply,D,diagonal_apply,Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [e5,I_mul_I]
  have hEq:m4 n t=D*l4 n t*D:=by
    ext i j;simp only [mul_apply,D,diagonal_apply,Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [l4,m4] <;> ring_nf <;> simp [I_sq]
  rw [hEq];exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hD (m5 n t)) hD
private lemma w7 (n:ℕ) (t s:Fin n) :
    trace (l4 n t*(l4 n s).conjTranspose) =
      1+(2:ℂ)⁻¹ * (a4 n (2*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-2*((t.1:ℤ) - (s.1:ℤ))) +
        a4 n (4*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-4*((t.1:ℤ) - (s.1:ℤ)))):=by
  rw [a3]
  simp only [Fin.sum_univ_three,l4,of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
    d0,zero_mul,j4,mul_one,star_inv₀,star_ofNat,c4]
  linear_combination g8+2*w6 +
    a4 n (4*((t.1:ℤ) - (s.1:ℤ)))*n7+a4 n (-4*((t.1:ℤ) - (s.1:ℤ)))*n7
private lemma w8 (n:ℕ) (t s:Fin n) :
    trace (m4 n t*(m4 n s).conjTranspose) =
      1+(2:ℂ)⁻¹ * (a4 n (2*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-2*((t.1:ℤ) - (s.1:ℤ))) +
        a4 n (4*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-4*((t.1:ℤ) - (s.1:ℤ)))):=by
  rw [a3]
  simp only [Fin.sum_univ_three,m4,of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,d0]
  simp only [zero_mul,j4,mul_one,star_mul',star_neg,star_inv₀,star_ofNat,e5,c4]
  linear_combination g8+2*w6 -
    (2:ℂ)⁻¹ * (a4 n (2*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-2*((t.1:ℤ) - (s.1:ℤ))))*I_mul_I +
    a4 n (4*((t.1:ℤ) - (s.1:ℤ)))*n7+a4 n (-4*((t.1:ℤ) - (s.1:ℤ)))*n7
private lemma u6 (n:ℕ) (t s:Fin n) :
    trace (l4 n t*(m4 n s).conjTranspose) =
      -(I*(2:ℂ)⁻¹)*(a4 n (2*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-2*((t.1:ℤ) - (s.1:ℤ)))) -
      (2:ℂ)⁻¹ * (a4 n (4*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-4*((t.1:ℤ) - (s.1:ℤ)))):=by
  rw [a3]
  simp only [Fin.sum_univ_three,l4,m4,of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,d0]
  simp only [zero_mul,j4,mul_one,star_mul',star_neg,star_inv₀,star_ofNat,e5,c4]
  linear_combination g8 - 2*w6 -
    a4 n (4*((t.1:ℤ) - (s.1:ℤ)))*n7 - a4 n (-4*((t.1:ℤ) - (s.1:ℤ)))*n7
private lemma r7 (a b c:ℂ)
    (ha:a*star a=(2:ℂ)⁻¹) (hb:b*star b=(2:ℂ)⁻¹) (hc:c*star c=(2:ℂ)⁻¹)
    (habc:a*star b+b*star c=0) :
    (of fun (i j:Fin 2)=>match i.1,j.1 with | 0,0=>a | 0,1=>b | 1,0=>b | _,_=>c) ∈
      unitaryGroup (Fin 2) ℂ:=by
  rw [mem_unitaryGroup_iff];ext i j
  simp only [star_eq_conjTranspose,mul_apply,conjTranspose_apply,one_apply,Fin.sum_univ_two]
  have habc':b*star a+c*star b=0:=by simpa [star_add,star_mul',mul_comm] using congrArg star habc
  fin_cases i <;> fin_cases j <;> simp only [of_apply,Fin.val_zero,Fin.val_one,Fin.mk.injEq,
    Nat.zero_ne_one,Nat.one_ne_zero,↓reduceIte]
  . linear_combination ha+hb
  . exact habc
  . exact habc'
  . linear_combination hb+hc
private def a6 {a b:ℕ} (M:SquareMatrix a) (N:SquareMatrix b):SquareMatrix (a+b) :=
  of fun i j =>
    if hi:i.1 < a then if hj:j.1 < a then M ⟨i.1,hi⟩ ⟨j.1,hj⟩ else 0
    else if hj:j.1 < a then 0 else N ⟨i.1 - a,by omega⟩ ⟨j.1 - a,by omega⟩
private lemma c5 {a b:ℕ} {M:SquareMatrix a} {N:SquareMatrix b}
    (hM:M.IsSymm) (hN:N.IsSymm):(a6 M N).IsSymm:=by
  ext i j;simp only [a6,transpose_apply,of_apply]
  by_cases hi:i.1 < a <;> by_cases hj:j.1 < a <;> simp only [hi,hj,↓reduceDIte]
  . exact congrFun (congrFun hM.eq ⟨i.1,hi⟩) ⟨j.1,hj⟩
  . exact congrFun (congrFun hN.eq ⟨i.1 - a,by omega⟩) ⟨j.1 - a,by omega⟩
private lemma b7 {a b:ℕ} {M:SquareMatrix a} {N:SquareMatrix b}
    {SM:Fin a->Fin a->Prop} {SN:Fin b->Fin b->Prop} {S:Fin (a+b)->Fin (a+b)->Prop}
    (hM:∀ i j,¬ SM i j->M i j=0) (hN:∀ i j,¬ SN i j->N i j=0)
    (h1:∀ (i j:Fin (a+b)) (hi:i.1 < a) (hj:j.1 < a),SM ⟨i.1,hi⟩ ⟨j.1,hj⟩->S i j)
    (h2:∀ (i j:Fin (a+b)) (hi:¬ i.1 < a) (hj:¬ j.1 < a),SN ⟨i.1 - a,by omega⟩ ⟨j.1 - a,by omega⟩->S i j) :
    ∀ i j,¬ S i j->a6 M N i j=0:=fun i j hS=>by
  simp only [a6,of_apply]
  by_cases hi:i.1 < a <;> by_cases hj:j.1 < a <;> simp only [hi,hj,↓reduceDIte]
  . exact hM _ _ fun hm=>hS (h1 i j hi hj hm)
  . exact hN _ _ fun hn=>hS (h2 i j hi hj hn)
private lemma b3 {a b:ℕ} {M:SquareMatrix a} {N:SquareMatrix b}
    (hM:M ∈ unitaryGroup (Fin a) ℂ) (hN:N ∈ unitaryGroup (Fin b) ℂ) :
    a6 M N ∈ unitaryGroup (Fin (a+b)) ℂ:=by
  rw [mem_unitaryGroup_iff] at hM hN ⊢;ext i j
  simp only [star_eq_conjTranspose,mul_apply,conjTranspose_apply,one_apply,Fin.sum_univ_add]
  have hL0:∀ u v:Fin (a+b),(¬ u.1 < a\/¬ v.1 < a) ->
      (∑ k:Fin a,a6 M N u (Fin.castAdd b k)*star (a6 M N v (Fin.castAdd b k)))=0:=fun u v h =>
    Finset.sum_eq_zero fun k _=>by have hca:(Fin.castAdd b k).1 < a:=k.2;rcases h with h | h <;> simp [a6,h,hca]
  have hR0:∀ u v:Fin (a+b),(u.1 < a\/v.1 < a) ->
      (∑ k:Fin b,a6 M N u (Fin.natAdd a k)*star (a6 M N v (Fin.natAdd a k)))=0:=fun u v h =>
    Finset.sum_eq_zero fun k _=>by have hna:¬ (Fin.natAdd a k).1 < a:=by simp
                                   rcases h with h | h <;> simp [a6,h,hna]
  by_cases hi:i.1 < a <;> by_cases hj:j.1 < a
  . rw [hR0 i j (Or.inl hi),add_zero]
    have h1:=congrFun (congrFun hM ⟨i.1,hi⟩) ⟨j.1,hj⟩
    simp only [star_eq_conjTranspose,mul_apply,conjTranspose_apply,one_apply] at h1
    have hsum1:(∑ k:Fin a,a6 M N i (Fin.castAdd b k)*star (a6 M N j (Fin.castAdd b k))) =
        ∑ k:Fin a,M ⟨i.1,hi⟩ k*star (M ⟨j.1,hj⟩ k):=Finset.sum_congr rfl fun k _=>by
      have hca:(Fin.castAdd b k).1 < a:=k.2;simp [a6,hi,hj,hca]
    rw [hsum1,h1];simp [show (⟨i.1,hi⟩:Fin a)=⟨j.1,hj⟩↔i=j by simp [Fin.ext_iff]]
  . have hne:i≠j:=fun h=>hj (h ▸ hi)
    rw [hL0 i j (Or.inr hj),hR0 i j (Or.inl hi),add_zero,if_neg hne]
  . have hne:i≠j:=fun h=>hi (h.symm ▸ hj)
    rw [hL0 i j (Or.inl hi),hR0 i j (Or.inr hj),add_zero,if_neg hne]
  . rw [hL0 i j (Or.inl hi),zero_add]
    have h1:=congrFun (congrFun hN ⟨i.1 - a,by omega⟩) ⟨j.1 - a,by omega⟩
    simp only [star_eq_conjTranspose,mul_apply,conjTranspose_apply,one_apply] at h1
    have hsum2:(∑ k:Fin b,a6 M N i (Fin.natAdd a k)*star (a6 M N j (Fin.natAdd a k))) =
        ∑ k:Fin b,N ⟨i.1 - a,by omega⟩ k*star (N ⟨j.1 - a,by omega⟩ k):=Finset.sum_congr rfl fun k _=>by
      have hna:¬ (Fin.natAdd a k).1 < a:=by simp
      have hsub:(Fin.natAdd a k).1 - a=k.1:=by simp
      simp [a6,hi,hj,hna,hsub]
    rw [hsum2,h1];simp [show (⟨i.1 - a,by omega⟩:Fin b)=⟨j.1 - a,by omega⟩↔i=j by simp only [Fin.ext_iff];omega]
private lemma b4 {a b:ℕ} (M1 M2:SquareMatrix a) (N1 N2:SquareMatrix b) :
    trace (a6 M1 N1*(a6 M2 N2).conjTranspose) =
      trace (M1*M2.conjTranspose)+trace (N1*N2.conjTranspose):=by
  simp only [a3];rw [Fin.sum_univ_add];congr 1
  . refine Finset.sum_congr rfl fun i _=>?_
    rw [Fin.sum_univ_add]
    have hca1:(Fin.castAdd b i).1 < a:=i.2
    have h2:(∑ j:Fin b,a6 M1 N1 (Fin.castAdd b i) (Fin.natAdd a j) *
        star (a6 M2 N2 (Fin.castAdd b i) (Fin.natAdd a j)))=0:=Finset.sum_eq_zero fun j _=>by
      have hna:¬ (Fin.natAdd a j).1 < a:=by simp
      simp [a6,hca1,hna]
    rw [h2,add_zero]
    exact Finset.sum_congr rfl fun j _=>by have hca2:(Fin.castAdd b j).1 < a:=j.2;simp [a6,hca1,hca2]
  . refine Finset.sum_congr rfl fun i _=>?_
    rw [Fin.sum_univ_add]
    have hni:¬ (Fin.natAdd a i).1 < a:=by simp
    have hsi:(Fin.natAdd a i).1 - a=i.1:=by simp
    have h1:(∑ j:Fin a,a6 M1 N1 (Fin.natAdd a i) (Fin.castAdd b j) *
        star (a6 M2 N2 (Fin.natAdd a i) (Fin.castAdd b j)))=0:=Finset.sum_eq_zero fun j _=>by
      have hca:(Fin.castAdd b j).1 < a:=j.2;simp [a6,hni,hca]
    rw [h1,zero_add]
    exact Finset.sum_congr rfl fun j _=>by
      have hnj:¬ (Fin.natAdd a j).1 < a:=by simp
      have hsj:(Fin.natAdd a j).1 - a=j.1:=by simp
      simp [a6,hni,hnj,hsi,hsj]
private noncomputable def K9 (n:ℕ) (t:Fin n):SquareMatrix 8 :=
  of fun i j=>match i.1 with
    | 0=>match j.1 with | 1=>(2:ℂ)⁻¹ * a4 n (2*(t.1:ℤ)) | 3=>(2:ℂ)⁻¹ * a4 n (3*(t.1:ℤ)) | 7=>gR2*a4 n (-7*(t.1:ℤ)) | _=>0
    | 1=>match j.1 with | 0=>(2:ℂ)⁻¹ * a4 n (2*(t.1:ℤ)) | 2=>(-(2:ℂ)⁻¹)*a4 n (3*(t.1:ℤ)) | 6=>(-gR2)*a4 n (5*(t.1:ℤ)) | _=>0
    | 2=>match j.1 with | 1=>(-(2:ℂ)⁻¹)*a4 n (3*(t.1:ℤ)) | 3=>(2:ℂ)⁻¹ * a4 n (4*(t.1:ℤ)) | 5=>gR2*a4 n (-5*(t.1:ℤ)) | _=>0
    | 3=>match j.1 with | 0=>(2:ℂ)⁻¹ * a4 n (3*(t.1:ℤ)) | 2=>(2:ℂ)⁻¹ * a4 n (4*(t.1:ℤ)) | 4=>(-gR2)*a4 n (7*(t.1:ℤ)) | _=>0
    | 4=>match j.1 with | 3=>(-gR2)*a4 n (7*(t.1:ℤ)) | 5=>(2:ℂ)⁻¹ * a4 n (-2*(t.1:ℤ)) | 7=>(2:ℂ)⁻¹ * a4 n (-3*(t.1:ℤ)) | _=>0
    | 5=>match j.1 with | 2=>gR2*a4 n (-5*(t.1:ℤ)) | 4=>(2:ℂ)⁻¹ * a4 n (-2*(t.1:ℤ)) | 6=>(-(2:ℂ)⁻¹)*a4 n (-3*(t.1:ℤ)) | _=>0
    | 6=>match j.1 with | 1=>(-gR2)*a4 n (5*(t.1:ℤ)) | 5=>(-(2:ℂ)⁻¹)*a4 n (-3*(t.1:ℤ)) | 7=>(2:ℂ)⁻¹ * a4 n (-4*(t.1:ℤ)) | _=>0
    | _=>match j.1 with | 0=>gR2*a4 n (-7*(t.1:ℤ)) | 4=>(2:ℂ)⁻¹ * a4 n (-3*(t.1:ℤ)) | 6=>(2:ℂ)⁻¹ * a4 n (-4*(t.1:ℤ)) | _=>0
private noncomputable def L1 (n:ℕ) (t:Fin n):SquareMatrix 8 :=
  of fun i j=>match i.1 with
    | 0=>match j.1 with | 1=>(-(I*(2:ℂ)⁻¹))*a4 n (2*(t.1:ℤ)) | 3=>(I*(2:ℂ)⁻¹ * gS1)*a4 n (3*(t.1:ℤ)) | 6=>(-(I*gR2))*a4 n (-7*(t.1:ℤ)) | _=>0
    | 1=>match j.1 with | 0=>(-(I*(2:ℂ)⁻¹))*a4 n (2*(t.1:ℤ)) | 2=>(I*(2:ℂ)⁻¹ * gS1)*a4 n (3*(t.1:ℤ)) | 7=>(-gR2)*a4 n (5*(t.1:ℤ)) | _=>0
    | 2=>match j.1 with | 1=>(I*(2:ℂ)⁻¹ * gS1)*a4 n (3*(t.1:ℤ)) | 3=>(2:ℂ)⁻¹ * a4 n (4*(t.1:ℤ)) | 4=>(I*gR2)*a4 n (-5*(t.1:ℤ)) | _=>0
    | 3=>match j.1 with | 0=>(I*(2:ℂ)⁻¹ * gS1)*a4 n (3*(t.1:ℤ)) | 2=>(2:ℂ)⁻¹ * a4 n (4*(t.1:ℤ)) | 5=>gR2*a4 n (7*(t.1:ℤ)) | _=>0
    | 4=>match j.1 with | 2=>(I*gR2)*a4 n (-5*(t.1:ℤ)) | 5=>(-(I*(2:ℂ)⁻¹))*a4 n (-2*(t.1:ℤ)) | 7=>(I*(2:ℂ)⁻¹ * gS1)*a4 n (-3*(t.1:ℤ)) | _=>0
    | 5=>match j.1 with | 3=>gR2*a4 n (7*(t.1:ℤ)) | 4=>(-(I*(2:ℂ)⁻¹))*a4 n (-2*(t.1:ℤ)) | 6=>(I*(2:ℂ)⁻¹ * gS1)*a4 n (-3*(t.1:ℤ)) | _=>0
    | 6=>match j.1 with | 0=>(-(I*gR2))*a4 n (-7*(t.1:ℤ)) | 5=>(I*(2:ℂ)⁻¹ * gS1)*a4 n (-3*(t.1:ℤ)) | 7=>(2:ℂ)⁻¹ * a4 n (-4*(t.1:ℤ)) | _=>0
    | _=>match j.1 with | 1=>(-gR2)*a4 n (5*(t.1:ℤ)) | 4=>(I*(2:ℂ)⁻¹ * gS1)*a4 n (-3*(t.1:ℤ)) | 6=>(2:ℂ)⁻¹ * a4 n (-4*(t.1:ℤ)) | _=>0
private lemma ab0 (f:Fin 7->ℂ) :
    ∑ k:Fin 7,f k=f ⟨0,by decide⟩+f ⟨1,by decide⟩+f ⟨2,by decide⟩ +
      f ⟨3,by decide⟩+f ⟨4,by decide⟩+f ⟨5,by decide⟩+f ⟨6,by decide⟩:=by
  rw [show (Finset.univ:Finset (Fin 7)) =
    {⟨0,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨6,by decide⟩} by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton];ring
private lemma M6 (f:Fin 11->ℂ) :
    ∑ k:Fin 11,f k=f ⟨0,by decide⟩+f ⟨1,by decide⟩+f ⟨2,by decide⟩ +
      f ⟨3,by decide⟩+f ⟨4,by decide⟩+f ⟨5,by decide⟩+f ⟨6,by decide⟩ +
      f ⟨7,by decide⟩+f ⟨8,by decide⟩+f ⟨9,by decide⟩+f ⟨10,by decide⟩:=by
  rw [show (Finset.univ:Finset (Fin 11)) =
    {⟨0,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨3,by decide⟩,⟨4,by decide⟩,
     ⟨5,by decide⟩,⟨6,by decide⟩,⟨7,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨10,by decide⟩} by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton];ring
set_option maxHeartbeats 400000 in
private lemma R9 (n:ℕ) (t:Fin n):K9 n t ∈ unitaryGroup (Fin 8) ℂ:=by
  rw [mem_unitaryGroup_iff];ext i j
  simp only [star_eq_conjTranspose,mul_apply,conjTranspose_apply,one_apply,Fin.sum_univ_eight]
  have hzsub:∀ a b:ℤ,a*(t.1:ℤ) - b*(t.1:ℤ)=(a - b)*(t.1:ℤ):=fun a b=>by ring
  fin_cases i <;> fin_cases j <;>
    simp only [K9,of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
      show (3:Fin 8).1=3 from rfl,show (4:Fin 8).1=4 from rfl,show (5:Fin 8).1=5 from rfl,
      show (6:Fin 8).1=6 from rfl,show (7:Fin 8).1=7 from rfl,
      zero_mul,mul_zero,add_zero,zero_add,star_zero,Fin.mk.injEq,Nat.reduceEqDiff,↓reduceIte]
  all_goals try rfl
  all_goals
    simp only [b5,d3,hzsub,star_neg,star_inv₀,star_ofNat,c4]
    have h23:(2:ℤ) - 3=-1:=rfl;have h32:(3:ℤ) - 2=1:=rfl
    have h34:(3:ℤ) - 4=-1:=rfl;have h43:(4:ℤ) - 3=1:=rfl
    have hm23:(-2:ℤ) - (-3)=1:=rfl;have hm32:(-3:ℤ) - (-2)=-1:=rfl
    have hm34:(-3:ℤ) - (-4)=1:=rfl;have hm43:(-4:ℤ) - (-3)=-1:=rfl
    try simp only [h23,h32,h34,h43,hm23,hm32,hm34,hm43]
    first | linear_combination g8 | ring
set_option maxHeartbeats 400000 in
private lemma S3 (n:ℕ) (t:Fin n):L1 n t ∈ unitaryGroup (Fin 8) ℂ:=by
  rw [mem_unitaryGroup_iff];ext i j
  simp only [star_eq_conjTranspose,mul_apply,conjTranspose_apply,one_apply,Fin.sum_univ_eight]
  have hzsub:∀ a b:ℤ,a*(t.1:ℤ) - b*(t.1:ℤ)=(a - b)*(t.1:ℤ):=fun a b=>by ring
  have hS1a:I*gS1 - star gS1=0:=by rw [aa9];dsimp only [gS1];linear_combination -gR2*I_mul_I
  have hdiag1:(-(I*(2:ℂ)⁻¹))*star (-(I*(2:ℂ)⁻¹))+(I*(2:ℂ)⁻¹ * gS1)*star (I*(2:ℂ)⁻¹ * gS1) +
      (-(I*gR2))*star (-(I*gR2))=1:=by
    simp only [star_neg,star_mul',star_inv₀,star_ofNat,e5,c4]
    linear_combination -((4:ℂ)⁻¹ + (4:ℂ)⁻¹ * (gS1*star gS1)+gR2*gR2)*I_mul_I+(4:ℂ)⁻¹ * t3+g8
  have hdiag2:(-(I*(2:ℂ)⁻¹))*star (-(I*(2:ℂ)⁻¹))+(I*(2:ℂ)⁻¹ * gS1)*star (I*(2:ℂ)⁻¹ * gS1) +
      (-gR2)*star (-gR2)=1:=by
    simp only [star_neg,star_mul',star_inv₀,star_ofNat,e5,c4]
    linear_combination -((4:ℂ)⁻¹ + (4:ℂ)⁻¹ * (gS1*star gS1))*I_mul_I+(4:ℂ)⁻¹ * t3+g8
  have hdiag3:(I*(2:ℂ)⁻¹ * gS1)*star (I*(2:ℂ)⁻¹ * gS1)+(2:ℂ)⁻¹ * star (2:ℂ)⁻¹ +
      (I*gR2)*star (I*gR2)=1:=by
    simp only [star_mul',star_inv₀,star_ofNat,e5,c4]
    linear_combination -((4:ℂ)⁻¹ * (gS1*star gS1)+gR2*gR2)*I_mul_I+(4:ℂ)⁻¹ * t3+g8
  have hdiag4:(I*(2:ℂ)⁻¹ * gS1)*star (I*(2:ℂ)⁻¹ * gS1)+(2:ℂ)⁻¹ * star (2:ℂ)⁻¹ + gR2*star gR2=1:=by
    simp only [star_mul',star_inv₀,star_ofNat,e5,c4]
    linear_combination -((4:ℂ)⁻¹ * (gS1*star gS1))*I_mul_I+(4:ℂ)⁻¹ * t3+g8
  have hS1s:star gS1=I*gS1:=(sub_eq_zero.mp hS1a).symm
  have hR2s:star gR2=gR2:=c4
  have hI3:(I:ℂ) ^ 3=-I:=by rw [pow_succ,I_sq];ring
  have hR2_sq:gR2 ^ 2=(2:ℂ)⁻¹:=by rw [sq];exact g8
  have hS1_sq:I*gS1 ^ 2=1:=by have h:=t3;rw [hS1s] at h;linear_combination h
  fin_cases i <;> fin_cases j <;>
    simp only [L1,of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
      show (3:Fin 8).1=3 from rfl,show (4:Fin 8).1=4 from rfl,show (5:Fin 8).1=5 from rfl,
      show (6:Fin 8).1=6 from rfl,show (7:Fin 8).1=7 from rfl,
      zero_mul,mul_zero,add_zero,zero_add,star_zero,Fin.mk.injEq,Nat.reduceEqDiff,↓reduceIte]
  all_goals try rfl
  all_goals
    simp only [b5,d3,hzsub]
    first
      | linear_combination hdiag1
      | linear_combination hdiag2
      | linear_combination hdiag3
      | linear_combination hdiag4
      | (simp only [star_neg,star_mul',star_inv₀,star_ofNat,e5,hS1s,hR2s]
         norm_num only
         ring_nf
         try simp only [I_sq,hI3,hR2_sq,hS1_sq]
         try linear_combination (1/4:ℂ)*hS1_sq
         try ring)
private lemma Z5 (n:ℕ) (t s:Fin n) :
    trace (K9 n t*(K9 n s).conjTranspose) =
      (2:ℂ)⁻¹ * (a4 n (2*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-2*((t.1:ℤ) - (s.1:ℤ))) +
        a4 n (4*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-4*((t.1:ℤ) - (s.1:ℤ)))) +
      a4 n (3*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-3*((t.1:ℤ) - (s.1:ℤ))) +
      a4 n (5*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-5*((t.1:ℤ) - (s.1:ℤ))) +
      a4 n (7*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-7*((t.1:ℤ) - (s.1:ℤ))):=by
  rw [a3]
  simp only [Fin.sum_univ_eight,K9,of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3:Fin 8).1=3 from rfl,show (4:Fin 8).1=4 from rfl,show (5:Fin 8).1=5 from rfl,
    show (6:Fin 8).1=6 from rfl,show (7:Fin 8).1=7 from rfl,
    zero_mul,mul_zero,add_zero,zero_add,star_zero,d0,star_neg,star_inv₀,star_ofNat,c4]
  linear_combination (2*a4 n (5*((t.1:ℤ) - (s.1:ℤ)))+2*a4 n (-5*((t.1:ℤ) - (s.1:ℤ))) +
    2*a4 n (7*((t.1:ℤ) - (s.1:ℤ)))+2*a4 n (-7*((t.1:ℤ) - (s.1:ℤ))))*g8
private lemma Z6 (n:ℕ) (t s:Fin n) :
    trace (L1 n t*(L1 n s).conjTranspose) =
      (2:ℂ)⁻¹ * (a4 n (2*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-2*((t.1:ℤ) - (s.1:ℤ))) +
        a4 n (4*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-4*((t.1:ℤ) - (s.1:ℤ)))) +
      a4 n (3*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-3*((t.1:ℤ) - (s.1:ℤ))) +
      a4 n (5*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-5*((t.1:ℤ) - (s.1:ℤ))) +
      a4 n (7*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-7*((t.1:ℤ) - (s.1:ℤ))):=by
  rw [a3]
  simp only [Fin.sum_univ_eight,L1,of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3:Fin 8).1=3 from rfl,show (4:Fin 8).1=4 from rfl,show (5:Fin 8).1=5 from rfl,
    show (6:Fin 8).1=6 from rfl,show (7:Fin 8).1=7 from rfl,
    zero_mul,mul_zero,add_zero,zero_add,star_zero,d0]
  simp only [star_neg,star_mul',star_inv₀,star_ofNat,e5,c4]
  linear_combination
    (-(2:ℂ)⁻¹ * (a4 n (2*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-2*((t.1:ℤ) - (s.1:ℤ)))) -
      (gS1*star gS1)*(a4 n (3*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-3*((t.1:ℤ) - (s.1:ℤ)))) -
      2*(gR2*gR2)*(a4 n (-5*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-7*((t.1:ℤ) - (s.1:ℤ)))))*I_mul_I +
    (a4 n (3*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-3*((t.1:ℤ) - (s.1:ℤ))))*t3 +
    (2*a4 n (5*((t.1:ℤ) - (s.1:ℤ)))+2*a4 n (-5*((t.1:ℤ) - (s.1:ℤ))) +
      2*a4 n (7*((t.1:ℤ) - (s.1:ℤ)))+2*a4 n (-7*((t.1:ℤ) - (s.1:ℤ))))*g8
private lemma Y4 (n:ℕ) (t s:Fin n) :
    trace (K9 n t*(L1 n s).conjTranspose) =
      I*(2:ℂ)⁻¹ * (a4 n (2*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-2*((t.1:ℤ) - (s.1:ℤ)))) +
      (2:ℂ)⁻¹ * (a4 n (4*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-4*((t.1:ℤ) - (s.1:ℤ)))):=by
  rw [a3]
  simp only [Fin.sum_univ_eight,K9,L1,of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3:Fin 8).1=3 from rfl,show (4:Fin 8).1=4 from rfl,show (5:Fin 8).1=5 from rfl,
    show (6:Fin 8).1=6 from rfl,show (7:Fin 8).1=7 from rfl,
    zero_mul,mul_zero,add_zero,zero_add,star_zero,d0]
  simp only [star_neg,star_mul',star_inv₀,star_ofNat,e5,c4];ring
private def T2 (i j:Fin 8):Bool :=
  match i.1,j.1 with
  | 0,1 | 1,0 | 2,3 | 3,2 | 4,5 | 5,4 | 6,7 | 7,6
  | 0,3 | 3,0 | 1,2 | 2,1 | 4,7 | 7,4 | 5,6 | 6,5
  | 0,7 | 7,0 | 1,6 | 6,1 | 2,5 | 5,2 | 3,4 | 4,3=>true
  | _,_=>false
private def T3 (i j:Fin 8):Bool :=
  match i.1,j.1 with
  | 0,1 | 1,0 | 2,3 | 3,2 | 4,5 | 5,4 | 6,7 | 7,6
  | 0,3 | 3,0 | 1,2 | 2,1 | 4,7 | 7,4 | 5,6 | 6,5
  | 3,5 | 5,3 | 0,6 | 6,0 | 2,4 | 4,2 | 1,7 | 7,1=>true
  | _,_=>false
def G2 (i j:Fin 11):Bool :=
  if i.1 < 3 then decide (j.1 < 3) else if j.1 < 3 then false else T2 ⟨i.1 - 3,by omega⟩ ⟨j.1 - 3,by omega⟩
def G3 (i j:Fin 11):Bool :=
  if i.1 < 3 then decide (j.1 < 3) else if j.1 < 3 then false else T3 ⟨i.1 - 3,by omega⟩ ⟨j.1 - 3,by omega⟩
def V3 (i j:Fin 11):Prop:=G2 i j=true
def V4 (i j:Fin 11):Prop:=G3 i j=true
private lemma j9 (n:ℕ) (t s:Fin n) (c:ℤ) :
    a4 n (((t.1:ℤ) - (s.1:ℤ))*c)=a4 n (c*((t.1:ℤ) - (s.1:ℤ))):=by congr 1;ring
private lemma B5 (n:ℕ) (t:Fin n):(l4 n t).IsSymm:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [l4]
private lemma B6 (n:ℕ) (t:Fin n):(m4 n t).IsSymm:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [m4]
noncomputable def ah5 (n:ℕ):TwoLayerGadget n 11 where
  suppA:=V3
  suppB:=V4
  suppA_symm i j:=by unfold V3;revert i j;decide
  suppB_symm i j:=by unfold V4;revert i j;decide
  freqA k:=match k.1 with | 0=>0 | 1=>2 | 2=>-2 | 3=>3 | 4=>-3 | 5=>4 | 6=>-4 | 7=>5 | 8=>-5 | 9=>7 | _=>-7
  freqB k:=match k.1 with | 0=>0 | 1=>2 | 2=>-2 | 3=>3 | 4=>-3 | 5=>4 | 6=>-4 | 7=>5 | 8=>-5 | 9=>7 | _=>-7
  matA t:=a6 (l4 n t) (K9 n t)
  matB t:=a6 (m4 n t) (L1 n t)
  isSymmA t:=c5 (B5 n t) (by ext i j;fin_cases i <;> fin_cases j <;> rfl)
  isSymmB t:=c5 (B6 n t) (by ext i j;fin_cases i <;> fin_cases j <;> rfl)
  isUnitaryA t:=b3 (m5 n t) (R9 n t)
  isUnitaryB t:=b3 (p5 n t) (S3 n t)
  supportedA _:=b7 (SM:=fun _ _=>True) (SN:=fun a b=>T2 a b=true)
    (fun _ _ h=>absurd trivial h)
    (fun i j h=>by fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl)
    (fun i j hi hj _=>by simp [V3,G2,hi,hj])
    (fun i j hi hj h=>by simp [V3,G2,hi,hj,h])
  supportedB _:=b7 (SM:=fun _ _=>True) (SN:=fun a b=>T3 a b=true)
    (fun _ _ h=>absurd trivial h)
    (fun i j h=>by fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl)
    (fun i j hi hj _=>by simp [V4,G3,hi,hj])
    (fun i j hi hj h=>by simp [V4,G3,hi,hj,h])
  traceAA t s:=by
    rw [b4,w7,Z5,M6];dsimp only
    simp only [mul_zero,j4,j9];ring
  traceBB t s:=by
    rw [b4,w8,Z6,M6];dsimp only
    simp only [mul_zero,j4,j9];ring
  traceAB t s:=by rw [b4,u6,Y4];ring
private noncomputable def f7 (n:ℕ) (a m b:ℤ) (t:Fin n):SquareMatrix 4 :=
  of fun i j=>match i.1,j.1 with
    | 0,0=>gR2*a4 n (a*(t.1:ℤ))
    | 0,1 | 1,0=>(I*gR2)*a4 n (m*(t.1:ℤ))
    | 1,1=>gR2*a4 n (b*(t.1:ℤ))
    | 2,2=>gR2*a4 n (-a*(t.1:ℤ))
    | 2,3 | 3,2=>(I*gR2)*a4 n (-m*(t.1:ℤ))
    | 3,3=>gR2*a4 n (-b*(t.1:ℤ))
    | _,_=>0
private lemma k0 (n:ℕ) (a m b:ℤ) (hmid:2*m=a+b) (t:Fin n) :
    f7 n a m b t ∈ unitaryGroup (Fin 4) ℂ:=by
  let blk (p q r:ℤ):SquareMatrix 2:=of fun i j=>match i.1,j.1 with
    | 0,0=>gR2*a4 n (p*(t.1:ℤ)) | 0,1 | 1,0=>(I*gR2)*a4 n (q*(t.1:ℤ)) | _,_=>gR2*a4 n (r*(t.1:ℤ))
  have hblk:∀ p q r:ℤ,2*q=p+r->blk p q r ∈ unitaryGroup (Fin 2) ℂ:=fun p q r hpqr=>by
    apply r7
    . rw [b5,c4];exact g8
    . rw [b5,star_mul',e5,c4];linear_combination -(gR2*gR2)*I_mul_I+g8
    . rw [b5,c4];exact g8
    . rw [d3,d3,star_mul',e5,c4,
        show q*(t.1:ℤ) - r*(t.1:ℤ)=p*(t.1:ℤ) - q*(t.1:ℤ) by nlinarith];ring
  have heq:f7 n a m b t=a6 (blk a m b) (blk (-a) (-m) (-b)):=by
    ext i j;fin_cases i <;> fin_cases j <;> simp [f7,blk,a6]
  rw [heq];exact b3 (hblk a m b hmid) (hblk (-a) (-m) (-b) (by omega))
private def z7:Fin 4 ≃ Fin 4 where
  toFun i:=match i.1 with | 0=>0 | 1=>2 | 2=>3 | _=>1
  invFun i:=match i.1 with | 0=>0 | 1=>3 | 2=>1 | _=>2
  left_inv i:=by fin_cases i <;> rfl
  right_inv i:=by fin_cases i <;> rfl
private noncomputable def e8 (n:ℕ) (a m b:ℤ) (t:Fin n):SquareMatrix 4 :=
  of fun i j=>match i.1,j.1 with
    | 0,0=>(-(I*gR2))*a4 n (a*(t.1:ℤ))
    | 0,3 | 3,0=>gP1*a4 n (-m*(t.1:ℤ))
    | 3,3=>gR2*a4 n (-b*(t.1:ℤ))
    | 1,1=>gR2*a4 n (b*(t.1:ℤ))
    | 1,2 | 2,1=>gP1*a4 n (m*(t.1:ℤ))
    | 2,2=>(-(I*gR2))*a4 n (-a*(t.1:ℤ))
    | _,_=>0
private lemma q7 (n:ℕ) (a m b:ℤ) (hmid:2*m=b - a) (t:Fin n) :
    e8 n a m b t ∈ unitaryGroup (Fin 4) ℂ:=by
  let M1:SquareMatrix 2:=of fun i j=>match i.1,j.1 with
    | 0,0=>(-(I*gR2))*a4 n (a*(t.1:ℤ)) | 0,1 | 1,0=>gP1*a4 n (-m*(t.1:ℤ)) | _,_=>gR2*a4 n (-b*(t.1:ℤ))
  let M2:SquareMatrix 2:=of fun i j=>match i.1,j.1 with
    | 0,0=>gR2*a4 n (b*(t.1:ℤ)) | 0,1 | 1,0=>gP1*a4 n (m*(t.1:ℤ)) | _,_=>(-(I*gR2))*a4 n (-a*(t.1:ℤ))
  have h1:M1 ∈ unitaryGroup (Fin 2) ℂ:=by
    apply r7
    . rw [b5,star_neg,star_mul',e5,c4];linear_combination -(gR2*gR2)*I_mul_I+g8
    . rw [b5];exact I8
    . rw [b5,c4];exact g8
    . rw [d3,d3,c4,W3,
        show -m*(t.1:ℤ) - -b*(t.1:ℤ)=a*(t.1:ℤ) - -m*(t.1:ℤ) by nlinarith]
      dsimp only [gP1];linear_combination (2:ℂ)⁻¹ * gR2*a4 n (a*(t.1:ℤ) - -m*(t.1:ℤ))*I_mul_I
  have h2:M2 ∈ unitaryGroup (Fin 2) ℂ:=by
    apply r7
    . rw [b5,c4];exact g8
    . rw [b5];exact I8
    . rw [b5,star_neg,star_mul',e5,c4];linear_combination -(gR2*gR2)*I_mul_I+g8
    . rw [d3,d3,star_neg,star_mul',e5,c4,W3,
        show m*(t.1:ℤ) - -a*(t.1:ℤ)=b*(t.1:ℤ) - m*(t.1:ℤ) by nlinarith]
      dsimp only [gP1];linear_combination (2:ℂ)⁻¹ * gR2*a4 n (b*(t.1:ℤ) - m*(t.1:ℤ))*I_mul_I
  have heq:e8 n a m b t=(a6 M1 M2).submatrix z7 z7:=by
    ext i j;fin_cases i <;> fin_cases j <;> simp [e8,M1,M2,a6,z7]
  rw [heq];exact o8 z7 (b3 h1 h2)
private noncomputable def c9 (n:ℕ) (a m b:ℤ) (t:Fin n):SquareMatrix 4 :=
  of fun i j=>match i.1,j.1 with
    | 0,0=>(-gR2)*a4 n (a*(t.1:ℤ))
    | 0,3 | 3,0=>gR2*a4 n (m*(t.1:ℤ))
    | 3,3=>gR2*a4 n (-b*(t.1:ℤ))
    | 1,1=>gR2*a4 n (b*(t.1:ℤ))
    | 1,2 | 2,1=>gR2*a4 n (-m*(t.1:ℤ))
    | 2,2=>(-gR2)*a4 n (-a*(t.1:ℤ))
    | _,_=>0
private lemma o4 (n:ℕ) (a m b:ℤ) (hmid:2*m=a - b) (t:Fin n) :
    c9 n a m b t ∈ unitaryGroup (Fin 4) ℂ:=by
  let M1:SquareMatrix 2:=of fun i j=>match i.1,j.1 with
    | 0,0=>(-gR2)*a4 n (a*(t.1:ℤ)) | 0,1 | 1,0=>gR2*a4 n (m*(t.1:ℤ)) | _,_=>gR2*a4 n (-b*(t.1:ℤ))
  let M2:SquareMatrix 2:=of fun i j=>match i.1,j.1 with
    | 0,0=>gR2*a4 n (b*(t.1:ℤ)) | 0,1 | 1,0=>gR2*a4 n (-m*(t.1:ℤ)) | _,_=>(-gR2)*a4 n (-a*(t.1:ℤ))
  have h1:M1 ∈ unitaryGroup (Fin 2) ℂ:=by
    apply r7
    . rw [b5,star_neg,c4];linear_combination g8
    . rw [b5,c4];exact g8
    . rw [b5,c4];exact g8
    . rw [d3,d3,c4,
        show m*(t.1:ℤ) - -b*(t.1:ℤ)=a*(t.1:ℤ) - m*(t.1:ℤ) by nlinarith];ring
  have h2:M2 ∈ unitaryGroup (Fin 2) ℂ:=by
    apply r7
    . rw [b5,c4];exact g8
    . rw [b5,c4];exact g8
    . rw [b5,star_neg,c4];linear_combination g8
    . rw [d3,d3,star_neg,c4,
        show -m*(t.1:ℤ) - -a*(t.1:ℤ)=b*(t.1:ℤ) - -m*(t.1:ℤ) by nlinarith];ring
  have heq:c9 n a m b t=(a6 M1 M2).submatrix z7 z7:=by
    ext i j;fin_cases i <;> fin_cases j <;> simp [c9,M1,M2,a6,z7]
  rw [heq];exact o8 z7 (b3 h1 h2)
private lemma o5 (n:ℕ) (a m b:ℤ) (t s:Fin n) :
    trace (f7 n a m b t*(f7 n a m b s).conjTranspose) =
      (2:ℂ)⁻¹ * (a4 n (a*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-a*((t.1:ℤ) - (s.1:ℤ))) +
        a4 n (b*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-b*((t.1:ℤ) - (s.1:ℤ)))) +
      a4 n (m*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-m*((t.1:ℤ) - (s.1:ℤ))):=by
  rw [a3]
  simp only [Fin.sum_univ_four,f7,of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3:Fin 4).1=3 from rfl,zero_mul,mul_zero,add_zero,zero_add,star_zero,d0]
  simp only [star_mul',e5,c4]
  linear_combination -(2*(gR2*gR2)*(a4 n (m*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-m*((t.1:ℤ) - (s.1:ℤ)))))*I_mul_I +
    (a4 n (a*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-a*((t.1:ℤ) - (s.1:ℤ))) +
     a4 n (b*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-b*((t.1:ℤ) - (s.1:ℤ))) +
     2*a4 n (m*((t.1:ℤ) - (s.1:ℤ)))+2*a4 n (-m*((t.1:ℤ) - (s.1:ℤ))))*g8
private lemma w9 (n:ℕ) (a m b:ℤ) (t s:Fin n) :
    trace (e8 n a m b t*(e8 n a m b s).conjTranspose) =
      (2:ℂ)⁻¹ * (a4 n (a*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-a*((t.1:ℤ) - (s.1:ℤ))) +
        a4 n (b*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-b*((t.1:ℤ) - (s.1:ℤ)))) +
      a4 n (m*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-m*((t.1:ℤ) - (s.1:ℤ))):=by
  rw [a3]
  simp only [Fin.sum_univ_four,e8,of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3:Fin 4).1=3 from rfl,zero_mul,mul_zero,add_zero,zero_add,star_zero,d0]
  simp only [star_neg,star_mul',e5,c4]
  linear_combination -((gR2*gR2)*(a4 n (a*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-a*((t.1:ℤ) - (s.1:ℤ)))))*I_mul_I +
    (a4 n (a*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-a*((t.1:ℤ) - (s.1:ℤ))) +
     a4 n (b*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-b*((t.1:ℤ) - (s.1:ℤ))))*g8 +
    (2*a4 n (m*((t.1:ℤ) - (s.1:ℤ)))+2*a4 n (-m*((t.1:ℤ) - (s.1:ℤ))))*I8
private lemma t5 (n:ℕ) (a m b:ℤ) (t s:Fin n) :
    trace (c9 n a m b t*(c9 n a m b s).conjTranspose) =
      (2:ℂ)⁻¹ * (a4 n (a*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-a*((t.1:ℤ) - (s.1:ℤ))) +
        a4 n (b*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-b*((t.1:ℤ) - (s.1:ℤ)))) +
      a4 n (m*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-m*((t.1:ℤ) - (s.1:ℤ))):=by
  rw [a3]
  simp only [Fin.sum_univ_four,c9,of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3:Fin 4).1=3 from rfl,zero_mul,mul_zero,add_zero,zero_add,star_zero,d0]
  simp only [star_neg,c4]
  linear_combination (a4 n (a*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-a*((t.1:ℤ) - (s.1:ℤ))) +
     a4 n (b*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-b*((t.1:ℤ) - (s.1:ℤ))) +
     2*a4 n (m*((t.1:ℤ) - (s.1:ℤ)))+2*a4 n (-m*((t.1:ℤ) - (s.1:ℤ))))*g8
private lemma v3 (n:ℕ) (a m1 m2 b:ℤ) (t s:Fin n) :
    trace (f7 n a m1 b t*(e8 n a m2 b s).conjTranspose) =
      I*(2:ℂ)⁻¹ * (a4 n (a*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-a*((t.1:ℤ) - (s.1:ℤ)))) +
      (2:ℂ)⁻¹ * (a4 n (b*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-b*((t.1:ℤ) - (s.1:ℤ)))):=by
  rw [a3]
  simp only [Fin.sum_univ_four,f7,e8,of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3:Fin 4).1=3 from rfl,zero_mul,mul_zero,add_zero,zero_add,star_zero,d0]
  simp only [star_neg,star_mul',e5,c4]
  linear_combination (I*(a4 n (a*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-a*((t.1:ℤ) - (s.1:ℤ)))) +
    a4 n (b*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-b*((t.1:ℤ) - (s.1:ℤ))))*g8
private lemma r8 (n:ℕ) (a m1 m2 b:ℤ) (t s:Fin n) :
    trace (f7 n a m1 b t*(c9 n a m2 b s).conjTranspose) =
      -(2:ℂ)⁻¹ * (a4 n (a*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-a*((t.1:ℤ) - (s.1:ℤ)))) +
      (2:ℂ)⁻¹ * (a4 n (b*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-b*((t.1:ℤ) - (s.1:ℤ)))):=by
  rw [a3]
  simp only [Fin.sum_univ_four,f7,c9,of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3:Fin 4).1=3 from rfl,zero_mul,mul_zero,add_zero,zero_add,star_zero,d0]
  simp only [star_neg,c4]
  linear_combination (-(a4 n (a*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-a*((t.1:ℤ) - (s.1:ℤ)))) +
    a4 n (b*((t.1:ℤ) - (s.1:ℤ)))+a4 n (-b*((t.1:ℤ) - (s.1:ℤ))))*g8
private def f3 (i j:Fin 4):Bool :=
  match i.1,j.1 with | 0,0 | 1,1 | 2,2 | 3,3 | 0,1 | 1,0 | 2,3 | 3,2=>true | _,_=>false
private def d8 (i j:Fin 4):Bool :=
  match i.1,j.1 with | 0,0 | 1,1 | 2,2 | 3,3 | 0,3 | 3,0 | 1,2 | 2,1=>true | _,_=>false
def n8 (i j:Fin 7):Bool :=
  if i.1 < 3 then decide (j.1 < 3) else if j.1 < 3 then false else f3 ⟨i.1 - 3,by omega⟩ ⟨j.1 - 3,by omega⟩
def n9 (i j:Fin 7):Bool :=
  if i.1 < 3 then decide (j.1 < 3) else if j.1 < 3 then false else d8 ⟨i.1 - 3,by omega⟩ ⟨j.1 - 3,by omega⟩
def r3 (i j:Fin 7):Prop:=n8 i j=true
def r4 (i j:Fin 7):Prop:=n9 i j=true
private lemma B7 (n:ℕ) (a m b:ℤ) (t:Fin n):(f7 n a m b t).IsSymm:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [f7]
private lemma E3 (n:ℕ) (a m b:ℤ) (t:Fin n):(e8 n a m b t).IsSymm:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [e8]
private lemma L2 (n:ℕ) (a m b:ℤ) (t:Fin n):(c9 n a m b t).IsSymm:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [c9]
private lemma v4 (n:ℕ) (a m b:ℤ) (t:Fin n) (i j:Fin 4) (h:¬ f3 i j=true) :
    f7 n a m b t i j=0:=by fin_cases i <;> fin_cases j <;> simp [f3,f7] at h ⊢
private lemma x9 (n:ℕ) (a m b:ℤ) (t:Fin n) (i j:Fin 4) (h:¬ d8 i j=true) :
    e8 n a m b t i j=0:=by fin_cases i <;> fin_cases j <;> simp [d8,e8] at h ⊢
private lemma H9 (n:ℕ) (a m b:ℤ) (t:Fin n) (i j:Fin 4) (h:¬ d8 i j=true) :
    c9 n a m b t i j=0:=by fin_cases i <;> fin_cases j <;> simp [d8,c9] at h ⊢
noncomputable def ah6 (n:ℕ):TwoLayerGadget n 7 where
  suppA:=r3
  suppB:=r4
  suppA_symm i j:=by unfold r3;revert i j;decide
  suppB_symm i j:=by unfold r4;revert i j;decide
  freqA k:=match k.1 with | 0=>0 | 1=>2 | 2=>-2 | 3=>3 | 4=>-3 | 5=>4 | _=>-4
  freqB k:=match k.1 with | 0=>0 | 1=>1 | 2=>-1 | 3=>2 | 4=>-2 | 5=>4 | _=>-4
  matA t:=a6 (l4 n t) (f7 n 2 3 4 t)
  matB t:=a6 (m4 n t) (e8 n 2 1 4 t)
  isSymmA t:=c5 (B5 n t) (B7 n 2 3 4 t)
  isSymmB t:=c5 (B6 n t) (E3 n 2 1 4 t)
  isUnitaryA t:=b3 (m5 n t) (k0 n 2 3 4 (by norm_num) t)
  isUnitaryB t:=b3 (p5 n t) (q7 n 2 1 4 (by norm_num) t)
  supportedA t:=b7 (SM:=fun _ _=>True) (SN:=fun a b=>f3 a b=true)
    (fun _ _ h=>absurd trivial h) (v4 n 2 3 4 t)
    (fun i j hi hj _=>by simp [r3,n8,hi,hj])
    (fun i j hi hj h=>by simp [r3,n8,hi,hj,h])
  supportedB t:=b7 (SM:=fun _ _=>True) (SN:=fun a b=>d8 a b=true)
    (fun _ _ h=>absurd trivial h) (x9 n 2 1 4 t)
    (fun i j hi hj _=>by simp [r4,n9,hi,hj])
    (fun i j hi hj h=>by simp [r4,n9,hi,hj,h])
  traceAA t s:=by
    rw [b4,w7,o5,ab0];dsimp only
    simp only [mul_zero,j4,j9];ring
  traceBB t s:=by
    rw [b4,w8,w9,ab0];dsimp only
    simp only [mul_zero,j4,j9];ring
  traceAB t s:=by rw [b4,u6,v3];ring
def r9 (i j:Fin 11):Bool :=
  if hi:i.1 < 7 then if hj:j.1 < 7 then n8 ⟨i.1,hi⟩ ⟨j.1,hj⟩ else false
  else if j.1 < 7 then false else f3 ⟨i.1 - 7,by omega⟩ ⟨j.1 - 7,by omega⟩
def s4 (i j:Fin 11):Bool :=
  if hi:i.1 < 7 then if hj:j.1 < 7 then n9 ⟨i.1,hi⟩ ⟨j.1,hj⟩ else false
  else if j.1 < 7 then false else d8 ⟨i.1 - 7,by omega⟩ ⟨j.1 - 7,by omega⟩
def C9 (i j:Fin 11):Prop:=r9 i j=true
def D3 (i j:Fin 11):Prop:=s4 i j=true
noncomputable def ah7 (n:ℕ):TwoLayerGadget n 11 where
  suppA:=C9
  suppB:=D3
  suppA_symm i j:=by unfold C9;revert i j;decide
  suppB_symm i j:=by unfold D3;revert i j;decide
  freqA k:=match k.1 with | 0=>0 | 1=>2 | 2=>-2 | 3=>4 | 4=>-4 | 5=>8 | 6=>-8 | 7=>9 | 8=>-9 | 9=>14 | _=>-14
  freqB k:=match k.1 with | 0=>0 | 1=>2 | 2=>-2 | 3=>4 | 4=>-4 | 5=>5 | 6=>-5 | 7=>6 | 8=>-6 | 9=>14 | _=>-14
  matA t:=a6 (a6 (l4 n t) (f7 n 2 8 14 t)) (f7 n 14 9 4 t)
  matB t:=a6 (a6 (m4 n t) (e8 n 2 6 14 t)) (c9 n 14 5 4 t)
  isSymmA t:=c5 (c5 (B5 n t) (B7 n 2 8 14 t)) (B7 n 14 9 4 t)
  isSymmB t:=c5 (c5 (B6 n t) (E3 n 2 6 14 t)) (L2 n 14 5 4 t)
  isUnitaryA t:=b3 (b3 (m5 n t) (k0 n 2 8 14 (by norm_num) t))
    (k0 n 14 9 4 (by norm_num) t)
  isUnitaryB t:=b3 (b3 (p5 n t) (q7 n 2 6 14 (by norm_num) t))
    (o4 n 14 5 4 (by norm_num) t)
  supportedA t:=b7 (SM:=r3) (SN:=fun a b=>f3 a b=true)
    (b7 (SM:=fun _ _=>True) (SN:=fun a b=>f3 a b=true)
      (fun _ _ h=>absurd trivial h) (v4 n 2 8 14 t)
      (fun i j hi hj _=>by simp [r3,n8,hi,hj])
      (fun i j hi hj h=>by simp [r3,n8,hi,hj,h]))
    (v4 n 14 9 4 t)
    (fun i j hi hj h=>by simp [C9,r9,r3,hi,hj] at h ⊢;exact h)
    (fun i j hi hj h=>by simp [C9,r9,r3,hi,hj] at h ⊢;exact h)
  supportedB t:=b7 (SM:=r4) (SN:=fun a b=>d8 a b=true)
    (b7 (SM:=fun _ _=>True) (SN:=fun a b=>d8 a b=true)
      (fun _ _ h=>absurd trivial h) (x9 n 2 6 14 t)
      (fun i j hi hj _=>by simp [r4,n9,hi,hj])
      (fun i j hi hj h=>by simp [r4,n9,hi,hj,h]))
    (H9 n 14 5 4 t)
    (fun i j hi hj h=>by simp [D3,s4,r4,hi,hj] at h ⊢;exact h)
    (fun i j hi hj h=>by simp [D3,s4,r4,hi,hj] at h ⊢;exact h)
  traceAA t s:=by
    rw [b4,b4,w7,o5,o5,M6];dsimp only
    simp only [mul_zero,j4,j9];ring
  traceBB t s:=by
    rw [b4,b4,w8,w9,t5,M6];dsimp only
    simp only [mul_zero,j4,j9];ring
  traceAB t s:=by rw [b4,b4,u6,v3,r8];ring
end FourierSimplex
section Mod4Eq1
theorem ab1:HasOBSU 1 :=
  ⟨Fin 1,inferInstance,by decide,fun _=>(1:SquareMatrix 1),
    fun _=>Matrix.isSymm_one,fun _=>one_mem _,fun i j hij=>absurd (Subsingleton.elim i j) hij⟩
structure K2uFrame (u:ℕ) where
  matchEquiv:(h:Fin u)->Bool->({x:Fin u // x≠h}×Bool) ≃ (Fin (u - 1)×Bool)
  cross_hole:∀ (h:Fin u) (b:Bool) (p:Fin (u - 1)),
    ((matchEquiv h b).symm (p,false)).1.1≠((matchEquiv h b).symm (p,true)).1.1
  edge_unique:∀ (h1 h2:Fin u) (b1 b2:Bool) (p1 p2:Fin (u - 1)),
    let x1:=(matchEquiv h1 b1).symm (p1,false)
    let y1:=(matchEquiv h1 b1).symm (p1,true)
    let x2:=(matchEquiv h2 b2).symm (p2,false)
    let y2:=(matchEquiv h2 b2).symm (p2,true)
    ((x1.1.1=x2.1.1/\x1.2=x2.2/\y1.1.1=y2.1.1/\y1.2=y2.2) \/
     (x1.1.1=y2.1.1/\x1.2=y2.2/\y1.1.1=x2.1.1/\y1.2=x2.2)) ->
    h1=h2/\b1=b2
private lemma l7 {m k:ℕ} [NeZero m] (hk0:0 < k) (hkm:k < m) :
    ((-(k:ℤ):ℤ):ZMod m).val=m - k:=by
  have h:((-(k:ℤ):ℤ):ZMod m)=((m - k:ℕ):ZMod m):=by
    rw [Nat.cast_sub hkm.le,ZMod.natCast_self];push_cast;ring
  rw [h,ZMod.val_natCast_of_lt (by omega)]
private lemma L3 (u:ℕ) (e:Fin (4*u+1) ≃ Fin 1⊕(Fin u×Fin 4)) :
    Function.Bijective (fun x:Fin (4*u+1) =>
      (a5 (r6 (4*u+1)).freq
        (fun p:Fin u=>((2*p.1+1:ℤ),(2*p.1+2:ℤ))) (e x):ZMod (4*u+1))):=by
  have:NeZero (4*u+1):=⟨by omega⟩
  rw [Fintype.bijective_iff_injective_and_card];refine ⟨?_,by simp [ZMod.card]⟩
  have hcomp:Function.Injective (fun y:Fin 1⊕(Fin u×Fin 4) =>
      (a5 (r6 (4*u+1)).freq
        (fun p:Fin u=>((2*p.1+1:ℤ),(2*p.1+2:ℤ))) y:ZMod (4*u+1))):=by
    intro y1 y2 heq
    have hval:∀ y:Fin 1⊕(Fin u×Fin 4),
        (a5 (r6 (4*u+1)).freq
          (fun p:Fin u=>((2*p.1+1:ℤ),(2*p.1+2:ℤ))) y:ZMod (4*u+1)).val =
        match y with
        | Sum.inl _=>0
        | Sum.inr (p,i)=>match i.1 with
          | 0=>2*p.1+1 | 1=>4*u+1 - (2*p.1+1)
          | 2=>2*p.1+2 | _=>4*u+1 - (2*p.1+2):=fun y=>by
      rcases y with k | ⟨p,i⟩
      . fin_cases k;simp [a5,r6]
      . fin_cases i
        . simp only [a5,Fin.val_zero];exact_mod_cast ZMod.val_natCast_of_lt (by omega:2*p.1+1 < 4*u+1)
        . simp only [a5,Fin.val_one]
          rw [show (-(2*(p.1:ℤ)+1):ℤ)=-((2*p.1+1:ℕ):ℤ) by push_cast;ring]
          exact l7 (by omega) (by omega)
        . simp only [a5,Fin.val_two];exact_mod_cast ZMod.val_natCast_of_lt (by omega:2*p.1+2 < 4*u+1)
        . simp only [a5,show (3:Fin 4).1=3 from rfl]
          rw [show (-(2*(p.1:ℤ)+2):ℤ)=-((2*p.1+2:ℕ):ℤ) by push_cast;ring]
          exact l7 (by omega) (by omega)
    have hv:=congrArg ZMod.val heq;rw [hval y1,hval y2] at hv
    rcases y1 with k1 | ⟨p1,i1⟩ <;> rcases y2 with k2 | ⟨p2,i2⟩
    . exact congrArg Sum.inl (Subsingleton.elim k1 k2)
    . fin_cases i2 <;> simp at hv <;> omega
    . fin_cases i1 <;> simp at hv <;> omega
    . fin_cases i1 <;> fin_cases i2 <;> simp at hv <;> first | omega | (have hp:p1=p2:=Fin.ext (by omega);subst hp;rfl)
  exact hcomp.comp e.injective
private lemma C5 (u:ℕ) (hu:1≤ u)
    (e:Fin (4*u+1) ≃ Fin 5⊕(Fin (u - 1)×Fin 4)) :
    Function.Bijective (fun x:Fin (4*u+1) =>
      (a5 (p4 (4*u+1)).freqA
        (fun p:Fin (u - 1)=>((2*p.1+3:ℤ),(2*p.1+4:ℤ))) (e x):ZMod (4*u+1))):=by
  have:NeZero (4*u+1):=⟨by omega⟩
  rw [Fintype.bijective_iff_injective_and_card];refine ⟨?_,by simp [ZMod.card]⟩
  have hcomp:Function.Injective (fun y:Fin 5⊕(Fin (u - 1)×Fin 4) =>
      (a5 (p4 (4*u+1)).freqA
        (fun p:Fin (u - 1)=>((2*p.1+3:ℤ),(2*p.1+4:ℤ))) y:ZMod (4*u+1))):=by
    intro y1 y2 heq
    have hval:∀ y:Fin 5⊕(Fin (u - 1)×Fin 4),
        (a5 (p4 (4*u+1)).freqA
          (fun p:Fin (u - 1)=>((2*p.1+3:ℤ),(2*p.1+4:ℤ))) y:ZMod (4*u+1)).val =
        match y with
        | Sum.inl k=>match k.1 with | 0=>0 | 1=>1 | 2=>4*u | 3=>2 | _=>4*u - 1
        | Sum.inr (p,i)=>match i.1 with
          | 0=>2*p.1+3 | 1=>4*u+1 - (2*p.1+3)
          | 2=>2*p.1+4 | _=>4*u+1 - (2*p.1+4):=fun y=>by
      rcases y with k | ⟨p,i⟩
      . fin_cases k
        . simp [a5,p4]
        . simp only [a5,p4,Fin.val_one];exact_mod_cast ZMod.val_natCast_of_lt (by omega:1 < 4*u+1)
        . simp only [a5,p4,Fin.val_two]
          simpa using l7 (m:=4*u+1) (k:=1) (by omega) (by omega)
        . simp only [a5,p4,show (3:Fin 5).1=3 from rfl]
          exact_mod_cast ZMod.val_natCast_of_lt (by omega:2 < 4*u+1)
        . simp only [a5,p4,show (4:Fin 5).1=4 from rfl]
          have h:=l7 (m:=4*u+1) (k:=2) (by omega) (by omega)
          simpa [show 4*u+1 - 2=4*u - 1 by omega] using h
      . fin_cases i
        . simp only [a5,Fin.val_zero];exact_mod_cast ZMod.val_natCast_of_lt (by omega:2*p.1+3 < 4*u+1)
        . simp only [a5,Fin.val_one]
          rw [show (-(2*(p.1:ℤ)+3):ℤ)=-((2*p.1+3:ℕ):ℤ) by push_cast;ring]
          exact l7 (by omega) (by omega)
        . simp only [a5,Fin.val_two];exact_mod_cast ZMod.val_natCast_of_lt (by omega:2*p.1+4 < 4*u+1)
        . simp only [a5,show (3:Fin 4).1=3 from rfl]
          rw [show (-(2*(p.1:ℤ)+4):ℤ)=-((2*p.1+4:ℕ):ℤ) by push_cast;ring]
          exact l7 (by omega) (by omega)
    have hv:=congrArg ZMod.val heq;rw [hval y1,hval y2] at hv
    rcases y1 with k1 | ⟨p1,i1⟩ <;> rcases y2 with k2 | ⟨p2,i2⟩
    . fin_cases k1 <;> fin_cases k2 <;> simp at hv <;> first | rfl | omega
    . fin_cases k1 <;> fin_cases i2 <;> simp at hv <;> omega
    . fin_cases i1 <;> fin_cases k2 <;> simp at hv <;> omega
    . fin_cases i1 <;> fin_cases i2 <;> simp at hv <;> first | omega | (have hp:p1=p2:=Fin.ext (by omega);subst hp;rfl)
  exact hcomp.comp e.injective
private def c8 (u:ℕ):Fin (4*u+1) ≃ Fin 1⊕(Fin u×Fin 4) where
  toFun x:=if hx:x.1=0 then Sum.inl 0 else Sum.inr (⟨(x.1 - 1)/4,by omega⟩,⟨(x.1 - 1) % 4,by omega⟩)
  invFun
    | Sum.inl _=>⟨0,by omega⟩
    | Sum.inr (h,k)=>⟨1+4*h.1+k.1,by omega⟩
  left_inv x:=by by_cases hx:x.1=0 <;> simp only [hx,↓reduceDIte] <;> (ext;dsimp;omega)
  right_inv
    | Sum.inl k=>by fin_cases k;simp
    | Sum.inr (h,k)=>by simp only [show 1+4*h.1+k.1≠0 by omega,↓reduceDIte];congr 1;ext <;> dsimp <;> omega
private def I9 (k:Fin 4):Fin 4:=match k.1 with | 0=>0 | 1=>2 | 2=>1 | _=>3
private lemma Q4 (k:Fin 4):I9 (I9 k)=k:=by fin_cases k <;> rfl
private def a7 {u:ℕ} (F:K2uFrame u) (h:Fin u) (b:Bool) :
    Fin (4*u+1) ≃ Fin 5⊕(Fin (u - 1)×Fin 4) :=
  (c8 u).trans
    { toFun:=fun
        | Sum.inl _=>Sum.inl 0
        | Sum.inr (x,k) =>
          if hx:x=h then Sum.inl ⟨(I9 k).1+1,by omega⟩
          else
            let q:=F.matchEquiv h b (⟨x,hx⟩,decide (2≤ k.1))
            Sum.inr (q.1,⟨2*(if q.2 then 1 else 0)+k.1 % 2,by cases q.2 <;> simp <;> omega⟩)
      invFun:=fun
        | Sum.inl j=>if hj:j.1=0 then Sum.inl 0 else Sum.inr (h,I9 ⟨j.1 - 1,by omega⟩)
        | Sum.inr (p,i) =>
          let xb:=(F.matchEquiv h b).symm (p,decide (2≤ i.1))
          Sum.inr (xb.1.1,⟨2*(if xb.2 then 1 else 0)+i.1 % 2,by cases xb.2 <;> simp <;> omega⟩)
      left_inv:=fun
        | Sum.inl z=>by fin_cases z;rfl
        | Sum.inr (x,k)=>by
          by_cases hx:x=h
          . subst hx;simp only [↓reduceDIte,show (I9 k).1+1≠0 by omega]
            refine congrArg Sum.inr (Prod.ext rfl ?_)
            rw [show (⟨(I9 k).1+1 - 1,by omega⟩:Fin 4)=I9 k by ext;simp,Q4]
          . simp only [hx,↓reduceDIte]
            set q:=F.matchEquiv h b (⟨x,hx⟩,decide (2≤ k.1))
            have hside:decide (2≤2*(if q.2 then 1 else 0)+k.1 % 2)=q.2:=by cases q.2 <;> simp <;> omega
            have hmod:(2*(if q.2 then 1 else 0)+k.1 % 2) % 2=k.1 % 2:=by cases q.2 <;> simp <;> omega
            have hsym:(F.matchEquiv h b).symm (q.1,q.2)=(⟨x,hx⟩,decide (2≤ k.1)):=by simp [q]
            refine congrArg Sum.inr (Prod.ext (by dsimp only;rw [hside,hsym]) (Fin.ext ?_))
            dsimp only;rw [hside,hmod,hsym];by_cases hm:2≤ k.1 <;> simp [hm] <;> omega
      right_inv:=fun
        | Sum.inl j=>by
          by_cases hj:j.1=0
          . simp only [hj,↓reduceDIte];congr 1;ext;exact hj.symm
          . simp only [hj,↓reduceDIte];refine congrArg Sum.inl (Fin.ext ?_);dsimp only;rw [Q4];dsimp only;omega
        | Sum.inr (p,i)=>by
          set xb:=(F.matchEquiv h b).symm (p,decide (2≤ i.1))
          have hne:((F.matchEquiv h b).symm (p,decide (2≤ i.1))).1.1≠h:=xb.1.2
          simp only [hne,↓reduceDIte]
          have hpb:decide (2≤2*(if xb.2 then 1 else 0)+i.1 % 2)=xb.2:=by cases xb.2 <;> simp <;> omega
          have hmd:(2*(if xb.2 then 1 else 0)+i.1 % 2) % 2=i.1 % 2:=by cases xb.2 <;> simp <;> omega
          have happ:F.matchEquiv h b (⟨xb.1.1,hne⟩,xb.2)=(p,decide (2≤ i.1)):=by
            rw [show (⟨xb.1.1,hne⟩,xb.2)=xb from Prod.ext (Subtype.ext rfl) rfl];simp [xb]
          refine congrArg Sum.inr (Prod.ext (by dsimp only;rw [hpb,happ]) (Fin.ext ?_))
          dsimp only;rw [hpb,hmd,happ];by_cases hm:2≤ i.1 <;> simp [hm] <;> omega }
private lemma k3 {u:ℕ} (F:K2uFrame u) (h:Fin u) (b:Bool) (i:Fin (4*u+1))
    (z:Fin 1) (hi:c8 u i=Sum.inl z):a7 F h b i=Sum.inl 0:=by simp [a7,hi]
private lemma j8 {u:ℕ} (F:K2uFrame u) (h:Fin u) (b:Bool) (i:Fin (4*u+1))
    (k:Fin 4) (hi:c8 u i=Sum.inr (h,k)) :
    a7 F h b i=Sum.inl ⟨(I9 k).1+1,by omega⟩:=by simp [a7,hi]
private lemma i5 {u:ℕ} (F:K2uFrame u) (h:Fin u) (b:Bool) (i:Fin (4*u+1))
    (x:Fin u) (k:Fin 4) (hi:c8 u i=Sum.inr (x,k)) (hx:x≠h) :
    a7 F h b i =
      let q:=F.matchEquiv h b (⟨x,hx⟩,decide (2≤ k.1))
      Sum.inr (q.1,⟨2*(if q.2 then 1 else 0)+k.1 % 2,by cases q.2 <;> simp <;> omega⟩):=by
  simp [a7,hi,hx]
private def E4 {u:ℕ} (F:K2uFrame u) (h:Fin u) (b:Bool) (i j:Fin (4*u+1)):Prop :=
  match a7 F h b i,a7 F h b j with
  | Sum.inl k1,Sum.inl k2=>q1 k1 k2 | _,_=>False
private def t9 {u:ℕ} (F:K2uFrame u) (h:Fin u) (b:Bool) (i j:Fin (4*u+1)):Prop :=
  match a7 F h b i,a7 F h b j with
  | Sum.inr (p,a),Sum.inr (q,c)=>p=q/\m8 a c | _,_=>False
private lemma J1 {u:ℕ} (F:K2uFrame u) (h:Fin u) (b:Bool) (i j:Fin (4*u+1))
    (hm:t9 F h b i j) :
    ∃ (xi xj:{x:Fin u // x≠h}) (ki kj:Fin 4) (p:Fin (u - 1)),
      c8 u i=Sum.inr (xi.1,ki)/\c8 u j=Sum.inr (xj.1,kj) /\
      (((F.matchEquiv h b).symm (p,false)=(xi,decide (2≤ ki.1)) /\
        (F.matchEquiv h b).symm (p,true)=(xj,decide (2≤ kj.1))) \/
       ((F.matchEquiv h b).symm (p,true)=(xi,decide (2≤ ki.1)) /\
        (F.matchEquiv h b).symm (p,false)=(xj,decide (2≤ kj.1)))):=by
  dsimp only [t9] at hm
  cases hi:c8 u i with
  | inl z=>rw [k3 F h b i z hi] at hm;exact False.elim hm
  | inr xki =>
    rcases xki with ⟨xi,ki⟩
    cases hj:c8 u j with
    | inl z=>rw [k3 F h b j z hj] at hm;cases a7 F h b i <;> simp at hm
    | inr xkj =>
      rcases xkj with ⟨xj,kj⟩
      by_cases hxi:xi=h
      . subst hxi;rw [j8 F xi b i ki hi] at hm;exact False.elim hm
      by_cases hxj:xj=h
      . subst hxj;rw [j8 F xj b j kj hj] at hm;cases a7 F xj b i <;> simp at hm
      rw [i5 F h b i xi ki hi hxi,i5 F h b j xj kj hj hxj] at hm
      dsimp at hm;rcases hm with ⟨hp,hc⟩
      set qi:=F.matchEquiv h b (⟨xi,hxi⟩,decide (2≤ ki.1))
      set qj:=F.matchEquiv h b (⟨xj,hxj⟩,decide (2≤ kj.1))
      have hne:qi.2≠qj.2:=fun heq=>by
        rw [heq] at hc
        have:ki.1 % 2 < 2:=Nat.mod_lt _ (by norm_num)
        have:kj.1 % 2 < 2:=Nat.mod_lt _ (by norm_num)
        cases qj.2 <;> simp only [m8,↓reduceIte,Bool.false_eq_true] at hc <;> omega
      have hsymi:(F.matchEquiv h b).symm (qi.1,qi.2)=(⟨xi,hxi⟩,decide (2≤ ki.1)):=by simp [qi]
      have hsymj:(F.matchEquiv h b).symm (qi.1,qj.2)=(⟨xj,hxj⟩,decide (2≤ kj.1)):=by rw [hp];simp [qj]
      refine ⟨⟨xi,hxi⟩,⟨xj,hxj⟩,ki,kj,qi.1,rfl,rfl,?_⟩
      generalize qi.2=si at hne hsymi;generalize qj.2=sj at hne hsymj
      cases si <;> cases sj
      . exact absurd rfl hne
      . exact Or.inl ⟨hsymi,hsymj⟩
      . exact Or.inr ⟨hsymi,hsymj⟩
      . exact absurd rfl hne
private lemma Q5 {u:ℕ} (F:K2uFrame u) (h1 h2:Fin u) (b1 b2:Bool) (i j:Fin (4*u+1))
    (hm1:t9 F h1 b1 i j) (hm2:t9 F h2 b2 i j):h1=h2/\b1=b2:=by
  rcases J1 F h1 b1 i j hm1 with ⟨xi1,xj1,ki1,kj1,p1,hi1,hj1,he1⟩
  rcases J1 F h2 b2 i j hm2 with ⟨xi2,xj2,ki2,kj2,p2,hi2,hj2,he2⟩
  rw [hi1] at hi2;rw [hj1] at hj2
  have ⟨hxi,hki⟩:=Prod.mk.inj (Sum.inr.inj hi2)
  have ⟨hxj,hkj⟩:=Prod.mk.inj (Sum.inr.inj hj2)
  refine F.edge_unique h1 h2 b1 b2 p1 p2 ?_
  rcases he1 with ⟨a1,b1'⟩ | ⟨a1,b1'⟩ <;> rcases he2 with ⟨a2,b2'⟩ | ⟨a2,b2'⟩ <;>
    simp [a1,b1',a2,b2',hxi,hxj,hki,hkj]
private lemma B8 {u:ℕ} (F:K2uFrame u) (h:Fin u) (b:Bool) (i j:Fin (4*u+1))
    (hm:t9 F h b i j) :
    ∃ xi xj ki kj,c8 u i=Sum.inr (xi,ki)/\c8 u j=Sum.inr (xj,kj)/\xi≠xj:=by
  rcases J1 F h b i j hm with ⟨xi,xj,ki,kj,p,hi,hj,⟨h0,h1⟩ | ⟨h0,h1⟩⟩
  . refine ⟨xi.1,xj.1,ki,kj,hi,hj,?_⟩;have:=F.cross_hole h b p;rw [h0,h1] at this;exact this
  . refine ⟨xi.1,xj.1,ki,kj,hi,hj,?_⟩;have:=F.cross_hole h b p;rw [h0,h1] at this;exact this.symm
private lemma q2 {u:ℕ} (F:K2uFrame u) (h:Fin u) (b:Bool) (i j:Fin (4*u+1))
    (hm:E4 F h b i j) :
    (c8 u i=Sum.inl 0/\∃ k,c8 u j=Sum.inr (h,k)) \/
    (c8 u j=Sum.inl 0/\∃ k,c8 u i=Sum.inr (h,k)) \/
    (∃ ki kj:Fin 4,c8 u i=Sum.inr (h,ki)/\c8 u j=Sum.inr (h,kj)/\¬ m8 ki kj):=by
  dsimp only [E4] at hm
  cases hi:c8 u i with
  | inl z1 =>
    cases hj:c8 u j with
    | inl z2 =>
      rw [k3 F h b i z1 hi,k3 F h b j z2 hj] at hm
      rcases hm with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp at h1 h2
    | inr xkj =>
      rcases xkj with ⟨xj,kj⟩
      by_cases hxj:xj=h
      . subst hxj;fin_cases z1;exact Or.inl ⟨rfl,kj,rfl⟩
      . rw [k3 F h b i z1 hi,i5 F h b j xj kj hj hxj] at hm;exact False.elim hm
  | inr xki =>
    rcases xki with ⟨xi,ki⟩
    cases hj:c8 u j with
    | inl z2 =>
      by_cases hxi:xi=h
      . subst hxi;fin_cases z2;exact Or.inr (Or.inl ⟨rfl,ki,rfl⟩)
      . rw [i5 F h b i xi ki hi hxi,k3 F h b j z2 hj] at hm;exact False.elim hm
    | inr xkj =>
      rcases xkj with ⟨xj,kj⟩
      by_cases hxi:xi=h
      . subst xi
        by_cases hxj:xj=h
        . subst xj;rw [j8 F h b i ki hi,j8 F h b j kj hj] at hm
          right;right;refine ⟨ki,kj,rfl,rfl,?_⟩
          fin_cases ki <;> fin_cases kj <;> simp [q1,I9,m8] at hm ⊢
        . rw [j8 F h b i ki hi,i5 F h b j xj kj hj hxj] at hm;exact False.elim hm
      . rw [i5 F h b i xi ki hi hxi] at hm;cases a7 F h b j <;> simp at hm
private lemma B9 {u:ℕ} (F:K2uFrame u) (h:Fin u) (i j:Fin (4*u+1))
    (hw:a8 q1 (a7 F h true i) (a7 F h true j) \/
          a8 q1 (a7 F h false i) (a7 F h false j)) :
    (∃ b:Bool,E4 F h b i j)\/(∃ b:Bool,t9 F h b i j):=by
  rcases hw with hA | hB
  . cases e1:a7 F h true i <;> cases e2:a7 F h true j <;> simp [a8,e1,e2] at hA
    . exact Or.inl ⟨true,by simp [E4,e1,e2,hA]⟩
    . exact Or.inr ⟨true,by simp [t9,e1,e2,hA]⟩
  . cases e1:a7 F h false i <;> cases e2:a7 F h false j <;> simp [a8,e1,e2] at hB
    . exact Or.inl ⟨false,by simp [E4,e1,e2,hB]⟩
    . exact Or.inr ⟨false,by simp [t9,e1,e2,hB]⟩
private lemma U8 (u:ℕ) (i j:Fin (4*u+1))
    (hs:a8 (r6 (4*u+1)).supp (c8 u i) (c8 u j)) :
    (c8 u i=Sum.inl 0/\c8 u j=Sum.inl 0) \/
    (∃ x:Fin u,∃ ki kj:Fin 4,c8 u i=Sum.inr (x,ki)/\c8 u j=Sum.inr (x,kj)/\m8 ki kj):=by
  cases hi:c8 u i with
  | inl z1=>cases hj:c8 u j with
    | inl z2=>fin_cases z1;fin_cases z2;exact Or.inl ⟨rfl,rfl⟩
    | inr _=>simp [a8,hi,hj] at hs
  | inr xki=>rcases xki with ⟨xi,ki⟩;cases hj:c8 u j with
    | inl _=>simp [a8,hi,hj] at hs
    | inr xkj=>rcases xkj with ⟨xj,kj⟩;simp only [a8,hi,hj] at hs
               rcases hs with ⟨rfl,hc4⟩;exact Or.inr ⟨xi,ki,kj,rfl,rfl,hc4⟩
private lemma L4 {u:ℕ} (F:K2uFrame u) (h:Fin u) (i j:Fin (4*u+1))
    (h0:a8 (r6 (4*u+1)).supp (c8 u i) (c8 u j))
    (hw:a8 q1 (a7 F h true i) (a7 F h true j) \/
          a8 q1 (a7 F h false i) (a7 F h false j)):False:=by
  have h0s:=U8 u i j h0
  rcases B9 F h i j hw with ⟨b,hc⟩ | ⟨b,hf⟩
  . rcases q2 F h b i j hc with ⟨hi0,kj,hjh⟩ | ⟨hj0,ki,hih⟩ | ⟨ki,kj,hih,hjh,hnc4⟩
    . rcases h0s with ⟨_,hj0⟩ | ⟨_,_,_,hi',_,_⟩ <;> simp_all
    . rcases h0s with ⟨hi0,_⟩ | ⟨_,_,_,_,hj',_⟩ <;> simp_all
    . rcases h0s with ⟨hi0,_⟩ | ⟨x,ki',kj',hi',hj',hc4⟩
      . simp_all
      . rw [hih] at hi';rw [hjh] at hj'
        rcases Prod.mk.inj (Sum.inr.inj hi') with ⟨rfl,rfl⟩
        rcases Prod.mk.inj (Sum.inr.inj hj') with ⟨_,rfl⟩
        exact hnc4 hc4
  . rcases B8 F h b i j hf with ⟨xi,xj,ki,kj,hih,hjh,hne⟩
    rcases h0s with ⟨hi0,_⟩ | ⟨x,ki',kj',hi',hj',_⟩
    . simp_all
    . rw [hih] at hi';rw [hjh] at hj'
      exact hne ((Prod.mk.inj (Sum.inr.inj hi')).1.trans (Prod.mk.inj (Sum.inr.inj hj')).1.symm)
theorem C6 {u:ℕ} (hu:1≤ u) (F:K2uFrame u):HasOBSU (4*u+1):=by
  have hn:0 < 4*u+1:=by omega
  let c4d:Fin u->ℤ×ℤ:=fun p=>((2*p.1+1:ℤ),(2*p.1+2:ℤ))
  let c4w:Fin (u - 1)->ℤ×ℤ:=fun p=>((2*p.1+3:ℤ),(2*p.1+4:ℤ))
  let blk0:=(r6 (4*u+1)).toSupportBlock hn c4d (c8 u) (L3 u (c8 u))
  let blkW:Fin u->SupportBlock (4*u+1):=fun h =>
    (p4 (4*u+1)).toSupportBlock hn c4w c4w (a7 F h true) (a7 F h false)
      (fun k=>by simp [a7])
      (fun i j hmA hmB=>Bool.noConfusion (Q5 F h h true false i j
        (by cases h1:a7 F h true i <;> cases h2:a7 F h true j <;> simp only [t9,h1,h2] at hmA ⊢ <;> exact hmA)
        (by cases h1:a7 F h false i <;> cases h2:a7 F h false j <;> simp only [t9,h1,h2] at hmB ⊢ <;> exact hmB)).2)
      (C5 u hu (a7 F h true))
      (C5 u hu (a7 F h false))
  let blocks:Option (Fin u)->SupportBlock (4*u+1) | none=>blk0 | some h=>blkW h
  refine k4 blocks ?_ ?_
  . rintro (rfl | h1) (rfl | h2) hbne i j ⟨hs1,hs2⟩
    . exact hbne rfl
    . exact L4 F h2 i j hs1 hs2
    . exact L4 F h1 i j hs2 hs1
    . have hhne:h1≠h2:=fun h=>hbne (congrArg some h)
      rcases B9 F h1 i j hs1 with ⟨b1,hc1⟩ | ⟨b1,hf1⟩ <;>
      rcases B9 F h2 i j hs2 with ⟨b2,hc2⟩ | ⟨b2,hf2⟩
      . rcases q2 F h1 b1 i j hc1 with ⟨hi0,_,hjh⟩ | ⟨hj0,_,hih⟩ | ⟨_,_,hih,hjh,_⟩ <;>
        rcases q2 F h2 b2 i j hc2 with ⟨hi0',_,hjh'⟩ | ⟨hj0',_,hih'⟩ | ⟨_,_,hih',hjh',_⟩ <;>
        ((try rw [hjh] at hjh');(try rw [hih] at hih');simp_all)
      . rcases B8 F h2 b2 i j hf2 with ⟨_,_,_,_,hih,hjh,hne⟩
        rcases q2 F h1 b1 i j hc1 with ⟨hi0,_,_⟩ | ⟨hj0,_,_⟩ | ⟨_,_,hih',hjh',_⟩
        . simp_all
        . simp_all
        . rw [hih] at hih';rw [hjh] at hjh'
          exact hne ((Prod.mk.inj (Sum.inr.inj hih')).1.trans (Prod.mk.inj (Sum.inr.inj hjh')).1.symm)
      . rcases B8 F h1 b1 i j hf1 with ⟨_,_,_,_,hih,hjh,hne⟩
        rcases q2 F h2 b2 i j hc2 with ⟨hi0,_,_⟩ | ⟨hj0,_,_⟩ | ⟨_,_,hih',hjh',_⟩
        . simp_all
        . simp_all
        . rw [hih] at hih';rw [hjh] at hjh'
          exact hne ((Prod.mk.inj (Sum.inr.inj hih')).1.trans (Prod.mk.inj (Sum.inr.inj hjh')).1.symm)
      . exact hhne (Q5 F h1 h2 b1 b2 i j hf1 hf2).1
  . rw [Fintype.sum_option]
    change Fintype.card (Fin (4*u+1)) + ∑ _:Fin u,Fintype.card (Bool×Fin (4*u+1))=(4*u+1+1).choose 2
    simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.choose_two_right]
    rw [show 4*u+1+1=4*u+2 by omega,show 4*u+2 - 1=4*u+1 by omega,
      show (4*u+2)*(4*u+1)=2*((2*u+1)*(4*u+1)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num:0 < 2)];ring
private lemma u7 {m h k:ℕ} (hh:h < m) (hk:k≤ m) :
    ((h+k) % m+(h+m - k) % m) % m=(2*h) % m:=by
  rw [Nat.add_mod,Nat.mod_mod,Nat.mod_mod,<-Nat.add_mod,
    show (h+k)+(h+m - k)=2*h+m by omega,Nat.add_mod_right]
private lemma n4 {m h k:ℕ} (hh:h < m) (hk0:0 < k) (hk:k < m):(h+k) % m≠h:=fun heq=>by
  have:=d6 hh hk
  rw [heq,show h+m - h=m by omega,Nat.mod_self] at this;omega
private lemma q3 {m h k:ℕ} (hh:h < m) (hk0:0 < k) (hk:k < m):(h+m - k) % m≠h:=by
  rw [show h+m - k=h+(m - k) by omega];exact n4 hh (by omega) (by omega)
private lemma o6 {s h k:ℕ} (hh:h < 2*s+1) (hk0:0 < k) (hk:k≤ s) :
    (h+k) % (2*s+1)≠(h+(2*s+1) - k) % (2*s+1):=fun heq=>by
  have h1:=d6 hh (by omega:k < 2*s+1)
  have h2:=i7 hh hk0 (by omega:k < 2*s+1)
  rw [heq] at h1;omega
private lemma M9 {s h1 h2:ℕ} (h1lt:h1 < 2*s+1) (h2lt:h2 < 2*s+1)
    (heq:(2*h1) % (2*s+1)=(2*h2) % (2*s+1)):h1=h2 :=
  j7 (by omega) h1lt h2lt heq
private def J2 (s:ℕ):Fin s×Bool ≃ Fin (2*s) where
  toFun p:=⟨(if p.2 then s else 0)+p.1.1,by cases p.2 <;> simp <;> omega⟩
  invFun p:=if h:p.1 < s then (⟨p.1,h⟩,false) else (⟨p.1 - s,by omega⟩,true)
  left_inv:=fun ⟨k,c⟩=>by
    cases c
    . simp [k.2]
    . have h:¬ (s+k.1 < s):=by omega
      simp [h]
  right_inv p:=by by_cases h:p.1 < s <;> simp [h] <;> (ext;dsimp;omega)
private def D4 (s:ℕ) (h:Fin (2*s+1)):{x:Fin (2*s+1) // x≠h} ≃ Fin s×Bool where
  toFun:=fun ⟨x,hx⟩ =>
    let d:=(x.1+(2*s+1) - h.1) % (2*s+1)
    have hdlt:d < 2*s+1:=Nat.mod_lt _ (by omega)
    have hd0:0 < d:=by
      dsimp [d];have hxne:x.1≠h.1:=fun e=>hx (Fin.ext e)
      by_cases hle:h.1≤ x.1
      . rw [show x.1+(2*s+1) - h.1=(x.1 - h.1)+(2*s+1) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)];omega
      . rw [Nat.mod_eq_of_lt (by omega)];omega
    if hds:d≤ s then (⟨d - 1,by omega⟩,false) else (⟨2*s+1 - d - 1,by omega⟩,true)
  invFun:=fun ⟨k,dir⟩ =>
    let xv:=match dir with | false=>(h.1+(k.1+1)) % (2*s+1) | true=>(h.1+(2*s+1) - (k.1+1)) % (2*s+1)
    ⟨⟨xv,by cases dir <;> exact Nat.mod_lt _ (by omega)⟩,fun heq=>by
      have hv:xv=h.1:=congrArg Fin.val heq
      cases dir
      . exact n4 h.2 (by omega) (by omega) hv
      . exact q3 h.2 (by omega) (by omega) hv⟩
  left_inv:=fun ⟨x,hx⟩=>by
    have hxne:x.1≠h.1:=fun e=>hx (Fin.ext e)
    let d:=(x.1+(2*s+1) - h.1) % (2*s+1)
    have hd_def:d=(x.1+(2*s+1) - h.1) % (2*s+1):=rfl
    have hdlt:d < 2*s+1:=Nat.mod_lt _ (by omega)
    have hd0:0 < d:=by
      dsimp [d];by_cases hle:h.1≤ x.1
      . rw [show x.1+(2*s+1) - h.1=(x.1 - h.1)+(2*s+1) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)];omega
      . rw [Nat.mod_eq_of_lt (by omega)];omega
    dsimp only;simp only [<-hd_def]
    by_cases hds:d≤ s
    . simp only [hds,↓reduceDIte];apply Subtype.ext;apply Fin.ext;dsimp only
      rw [show d - 1+1=d by omega];exact l9 h.2 x.2
    . simp only [hds,↓reduceDIte];apply Subtype.ext;apply Fin.ext;dsimp only
      rw [show 2*s+1 - d - 1+1=2*s+1 - d by omega];exact D8 h.2 x.2 hxne
  right_inv:=fun ⟨k,dir⟩=>by
    cases dir <;> dsimp only
    . have hm:=d6 h.2 (by omega:k.1+1 < 2*s+1)
      have hle:k.1+1≤ s:=by omega
      simp only [hm,hle,↓reduceDIte]
      exact Prod.ext (Fin.ext (Nat.add_sub_cancel k.1 1)) rfl
    . have hm:=i7 h.2 (by omega) (by omega:k.1+1 < 2*s+1)
      have hgt:¬ (2*s+1 - (k.1+1)≤ s):=by omega
      simp only [hm,hgt,↓reduceDIte];exact Prod.ext (Fin.ext (by dsimp;omega)) rfl
private def D5 (s:ℕ):Bool->(Fin s×Bool)×Bool ≃ (Fin s×Bool)×Bool
  | false=>⟨fun ⟨⟨k,dir⟩,c⟩=>((k,c),dir),fun ⟨⟨k,t⟩,side⟩=>((k,side),t),fun _=>rfl,fun _=>rfl⟩
  | true=>⟨fun ⟨⟨k,dir⟩,c⟩=>((k,xor dir c),c),fun ⟨⟨k,t⟩,side⟩=>((k,xor t side),side),
      fun ⟨⟨_,dir⟩,c⟩=>by cases dir <;> cases c <;> rfl,
      fun ⟨⟨_,t⟩,side⟩=>by cases t <;> cases side <;> rfl⟩
private def z8 (s:ℕ) (h:Fin (2*s+1)) (b:Bool) :
    ({x:Fin (2*s+1) // x≠h}×Bool) ≃ (Fin (2*s+1 - 1)×Bool) :=
  ((D4 s h).prodCongr (Equiv.refl Bool)).trans
    ((D5 s b).trans (((J2 s).trans (finCongr (by omega:2*s=2*s+1 - 1))).prodCongr (Equiv.refl Bool)))
private lemma L5 (s:ℕ) (h:Fin (2*s+1)) (b:Bool) (p:Fin (2*s+1 - 1)) :
    let e0:=(z8 s h b).symm (p,false)
    let e1:=(z8 s h b).symm (p,true)
    e0.1.1≠e1.1.1/\(e0.2=e1.2↔b=false)/\(e0.1.1.1+e1.1.1.1) % (2*s+1)=(2*h.1) % (2*s+1):=by
  set kt:=(J2 s).symm ((finCongr (by omega:2*s=2*s+1 - 1)).symm p)
  rcases hkt:kt with ⟨k,t⟩
  have he:∀ side:Bool,(z8 s h b).symm (p,side) =
      let q:=(D5 s b).symm ((k,t),side)
      ((D4 s h).symm q.1,q.2):=fun side=>by
    simp only [z8,Equiv.symm_trans_apply,Equiv.prodCongr_symm,
      Equiv.prodCongr_apply,Equiv.refl_symm,Equiv.refl_apply,Prod.map_apply]
    rw [show (J2 s).symm ((finCongr _).symm p)=(k,t) from hkt];rfl
  dsimp only;rw [he false,he true]
  cases b
  . dsimp only [D5,D4,Equiv.coe_fn_symm_mk]
    exact ⟨fun h'=>o6 h.2 (by omega) (by omega:k.1+1≤ s) (congrArg Fin.val h'),
      by simp,u7 h.2 (by omega)⟩
  . cases t <;> dsimp only [D5,D4,Equiv.coe_fn_symm_mk]
    . exact ⟨fun h'=>o6 h.2 (by omega) (by omega:k.1+1≤ s) (congrArg Fin.val h'),
        by decide,u7 h.2 (by omega)⟩
    . exact ⟨fun h'=>o6 h.2 (by omega) (by omega:k.1+1≤ s) (congrArg Fin.val h').symm,
        by decide,by rw [Nat.add_comm];exact u7 h.2 (by omega)⟩
def ab2 (s:ℕ):K2uFrame (2*s+1) where
  matchEquiv:=z8 s
  cross_hole h b p:=(L5 s h b p).1
  edge_unique h1 h2 b1 b2 p1 p2 hrel:=by
    have ⟨_,hcb1,hs1⟩:=L5 s h1 b1 p1
    have ⟨_,hcb2,hs2⟩:=L5 s h2 b2 p2
    have hb:b1=b2:=by
      have hiff:(b1=false)↔(b2=false):=by
        rw [<-hcb1,<-hcb2]
        rcases hrel with ⟨_,h1',_,h2'⟩ | ⟨_,h1',_,h2'⟩
        . rw [h1',h2']
        . rw [h1',h2'];exact eq_comm
      cases b1 <;> cases b2 <;> simp_all
    have hh:h1=h2:=Fin.ext (M9 h1.2 h2.2 (by
      rw [<-hs1,<-hs2]
      rcases hrel with ⟨hx,_,hy,_⟩ | ⟨hx,_,hy,_⟩
      . rw [hx,hy]
      . rw [hx,hy,Nat.add_comm]))
    exact ⟨hh,hb⟩
private lemma y9 {b i d:ℕ} (hi:i < b) (hd0:0 < d) (hd:2*d < b) :
    ((i+d) % b+b - (i+b - d) % b) % b=2*d:=by
  have h1:(i+d) % b=((i+b - d) % b+2*d) % b:=by
    symm;rw [Nat.add_mod,Nat.mod_mod,<-Nat.add_mod,show i+b - d+2*d=(i+d)+b by omega,Nat.add_mod_right]
  rw [h1];exact d6 (Nat.mod_lt _ (by omega)) hd
private lemma I0 {b i d:ℕ} (hi:i < b) (hd0:0 < d) (hd:2*d < b) :
    ((i+b - d) % b+b - (i+d) % b) % b=b - 2*d:=by
  have h1:(i+b - d) % b=((i+d) % b+(b - 2*d)) % b:=by
    symm;rw [Nat.add_mod,Nat.mod_mod,<-Nat.add_mod,show i+d+(b - 2*d)=i+b - d by omega]
  rw [h1];exact d6 (Nat.mod_lt _ (by omega)) (by omega)
private def p6 (b x y:ℕ):ℕ :=
  let t:=(x+y) % b;if t % 2=0 then t/2 else (t+b)/2
private lemma N9 {b x y:ℕ} (hb:0 < b) (hodd:b % 2=1):p6 b x y < b:=by
  dsimp [p6];have:=Nat.mod_lt (x+y) hb;split_ifs <;> omega
private lemma J7 (b x y:ℕ):p6 b x y=p6 b y x:=by
  simp only [p6,Nat.add_comm]
private lemma J9 {b h d:ℕ} (hodd:b % 2=1) (hh:h < b) (hd:d≤ b) :
    p6 b ((h+b - d) % b) ((h+d) % b)=h:=by
  dsimp [p6];rw [Nat.add_comm,u7 hh hd]
  by_cases h2:2*h < b
  . have ht:(2*h) % b=2*h:=Nat.mod_eq_of_lt h2
    rw [ht];split_ifs <;> omega
  . have ht:(2*h) % b=2*h - b:=by
      conv_lhs=>rw [show 2*h=(2*h - b)+b by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [ht];split_ifs <;> omega
private def p7 (s:ℕ) (hs:2≤ s) (h:Fin (2*s)) (layer:Bool) :
    ({x:Fin (2*s) // x≠h}×Bool)->(Fin (2*s - 1)×Bool) :=
  let b:=2*s - 1
  have hb_def:b=2*s - 1:=rfl
  have hb3:3≤ b:=by omega
  if hh:h.1=b then
    fun ⟨⟨x,hx⟩,c⟩ =>
      if c=layer then (⟨(x.1+1) % b,Nat.mod_lt _ (by omega)⟩,false)
      else (⟨(x.1+b - 1) % b,Nat.mod_lt _ (by omega)⟩,true)
  else
    have hhb:h.1 < b:=by omega
    fun ⟨⟨x,hx⟩,c⟩ =>
      if hxb:x.1=b then (⟨if c=false then 1 else 2,by cases c <;> simp <;> omega⟩,false)
      else
        let d:=(x.1+b - h.1) % b
        have hdlt:d < b:=Nat.mod_lt _ (by omega)
        have hd0:0 < d:=by
          dsimp [d];have hxne:x.1≠h.1:=fun e=>hx (Fin.ext e)
          by_cases hle:h.1≤ x.1
          . rw [show x.1+b - h.1=(x.1 - h.1)+b by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)];omega
          . rw [Nat.mod_eq_of_lt (by omega)];omega
        if hd1:d=1 then
          if c=layer then (⟨0,by omega⟩,true) else (⟨if layer=false then 2 else 1,by cases layer <;> simp <;> omega⟩,true)
        else if hdm1:d=b - 1 then
          if c=layer then (⟨0,by omega⟩,false) else (⟨if layer=false then 1 else 2,by cases layer <;> simp <;> omega⟩,true)
        else if hds:d < s then
          let idx:=if layer=false then (if c=false then 2*d - 1 else 2*d) else (if c=false then 2*d else 2*d - 1)
          (⟨idx,by dsimp [idx];cases layer <;> cases c <;> simp <;> omega⟩,true)
        else
          let k:=b - d
          (⟨if c=false then 2*k - 1 else 2*k,by dsimp [k];cases c <;> simp <;> omega⟩,false)
private def e3 (s:ℕ) (hs:2≤ s) (h:Fin (2*s)) (layer:Bool) :
    (Fin (2*s - 1)×Bool)->({x:Fin (2*s) // x≠h}×Bool) :=
  let b:=2*s - 1
  have hb_def:b=2*s - 1:=rfl
  have hb3:3≤ b:=by omega
  if hh:h.1=b then
    fun ⟨p,side⟩ =>
      if side=false then
        (⟨⟨(p.1+b - 1) % b,by have:=Nat.mod_lt (p.1+b - 1) (by omega:0 < b);omega⟩,
          fun heq=>by have hv:(p.1+b - 1) % b=b:=(congrArg Fin.val heq).trans hh;have:=Nat.mod_lt (p.1+b - 1) (by omega:0 < b);omega⟩,layer)
      else
        (⟨⟨(p.1+1) % b,by have:=Nat.mod_lt (p.1+1) (by omega:0 < b);omega⟩,
          fun heq=>by have hv:(p.1+1) % b=b:=(congrArg Fin.val heq).trans hh;have:=Nat.mod_lt (p.1+1) (by omega:0 < b);omega⟩,!layer)
  else
    have hhb:h.1 < b:=by omega
    fun ⟨p,side⟩ =>
      if hp0:p.1=0 then
        let xv:=if side=false then (h.1+b - 1) % b else (h.1+1) % b
        (⟨⟨xv,by
            cases side
            . dsimp [xv];have:=Nat.mod_lt (h.1+b - 1) (by omega:0 < b);omega
            . dsimp [xv];have:=Nat.mod_lt (h.1+1) (by omega:0 < b);omega⟩,fun heq=>by
          have hv:xv=h.1:=congrArg Fin.val heq
          cases side
          . exact q3 hhb (by omega) (by omega) hv
          . exact n4 hhb (by omega) (by omega) hv⟩,layer)
      else if hp1:p.1=1 then
        if side=false then (⟨⟨b,by omega⟩,fun heq=>by have hv:b=h.1:=congrArg Fin.val heq;omega⟩,false)
        else
          let xv:=if layer=false then (h.1+b - 1) % b else (h.1+1) % b
          (⟨⟨xv,by
              cases layer
              . dsimp [xv];have:=Nat.mod_lt (h.1+b - 1) (by omega:0 < b);omega
              . dsimp [xv];have:=Nat.mod_lt (h.1+1) (by omega:0 < b);omega⟩,fun heq=>by
            have hv:xv=h.1:=congrArg Fin.val heq
            cases layer
            . exact q3 hhb (by omega) (by omega) hv
            . exact n4 hhb (by omega) (by omega) hv⟩,!layer)
      else if hp2:p.1=2 then
        if side=false then (⟨⟨b,by omega⟩,fun heq=>by have hv:b=h.1:=congrArg Fin.val heq;omega⟩,true)
        else
          let xv:=if layer=false then (h.1+1) % b else (h.1+b - 1) % b
          (⟨⟨xv,by
              cases layer
              . dsimp [xv];have:=Nat.mod_lt (h.1+1) (by omega:0 < b);omega
              . dsimp [xv];have:=Nat.mod_lt (h.1+b - 1) (by omega:0 < b);omega⟩,fun heq=>by
            have hv:xv=h.1:=congrArg Fin.val heq
            cases layer
            . exact n4 hhb (by omega) (by omega) hv
            . exact q3 hhb (by omega) (by omega) hv⟩,!layer)
      else
        let d:=(p.1+1)/2;let isOdd:=decide (p.1 % 2=1)
        let xv:=if side=false then (h.1+b - d) % b else (h.1+d) % b
        let c:=if side=false then !isOdd else (if layer=false then !isOdd else isOdd)
        (⟨⟨xv,by
            cases side
            . dsimp [xv];have:=Nat.mod_lt (h.1+b - d) (by omega:0 < b);omega
            . dsimp [xv];have:=Nat.mod_lt (h.1+d) (by omega:0 < b);omega⟩,fun heq=>by
          have hv:xv=h.1:=congrArg Fin.val heq
          have hd0:0 < d:=by omega
          have hdb:d < b:=by omega
          cases side
          . exact q3 hhb hd0 hdb hv
          . exact n4 hhb hd0 hdb hv⟩,c)
private lemma W4 (s:ℕ) (hs:2≤ s) (h:Fin (2*s)) (layer:Bool)
    (y:{x:Fin (2*s) // x≠h}×Bool) :
    e3 s hs h layer (p7 s hs h layer y)=y:=by
  let b:=2*s - 1;have hb_def:b=2*s - 1:=rfl;have hb3:3≤ b:=by omega
  rcases y with ⟨⟨x,hx⟩,c⟩
  by_cases hh:h.1=b
  . simp only [p7,e3,<-hb_def,hh,↓reduceDIte]
    have hxb:x.1 < b:=by have:x.1≠b:=fun e=>hx (Fin.ext (e.trans hh.symm));omega
    by_cases hcl:c=layer
    . subst hcl;simp only [↓reduceIte];refine Prod.ext (Subtype.ext (Fin.ext ?_)) rfl;dsimp only
      rw [show (x.1+1) % b+b - 1=(x.1+1) % b+(b - 1) by omega,Nat.add_mod,Nat.mod_mod,<-Nat.add_mod,
        show x.1+1+(b - 1)=x.1+b by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hxb]
    . simp only [hcl,↓reduceIte,Bool.true_eq_false]
      refine Prod.ext (Subtype.ext (Fin.ext ?_)) (by cases c <;> cases layer <;> simp_all)
      dsimp only;rw [Nat.add_mod,Nat.mod_mod,<-Nat.add_mod,
        show x.1+b - 1+1=x.1+b by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hxb]
  . have hhb:h.1 < b:=by omega
    simp only [p7,e3,<-hb_def,hh,↓reduceDIte]
    by_cases hxb:x.1=b
    . cases c <;> simp only [hxb,↓reduceDIte,↓reduceIte,Bool.true_eq_false] <;>
        exact Prod.ext (Subtype.ext (Fin.ext hxb.symm)) rfl
    . have hxlt:x.1 < b:=by omega
      have hxne:x.1≠h.1:=fun e=>hx (Fin.ext e)
      simp only [hxb,↓reduceDIte]
      let d:=(x.1+b - h.1) % b;have hd_def:d=(x.1+b - h.1) % b:=rfl
      have hdlt:d < b:=Nat.mod_lt _ (by omega)
      have hd0:0 < d:=by
        dsimp [d];by_cases hle:h.1≤ x.1
        . rw [show x.1+b - h.1=(x.1 - h.1)+b by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)];omega
        . rw [Nat.mod_eq_of_lt (by omega)];omega
      have hadd:(h.1+d) % b=x.1:=l9 hhb hxlt
      have hneg:(h.1+b - (b - d)) % b=x.1:=D8 hhb hxlt hxne
      simp only [<-hd_def]
      by_cases hd1:d=1
      . cases layer <;> cases c <;>
          simp only [hd1,↓reduceDIte,↓reduceIte,Bool.false_eq_true,Bool.true_eq_false,Bool.not_false,
            Bool.not_true,Nat.one_ne_zero,OfNat.ofNat_ne_zero,OfNat.ofNat_ne_one]
        all_goals (refine Prod.ext (Subtype.ext (Fin.ext ?_)) rfl;dsimp only;rw [<-hd1];exact hadd)
      . simp only [hd1,↓reduceDIte]
        by_cases hdm1:d=b - 1
        . have hbm1:b - d=1:=by omega
          cases layer <;> cases c <;>
            simp only [hdm1,↓reduceDIte,↓reduceIte,Bool.false_eq_true,Bool.true_eq_false,Bool.not_false,
              Bool.not_true,Nat.one_ne_zero,OfNat.ofNat_ne_zero,OfNat.ofNat_ne_one]
          all_goals (refine Prod.ext (Subtype.ext (Fin.ext ?_)) rfl;dsimp only;rw [<-hbm1];exact hneg)
        . by_cases hds:d < s
          . have n0:2*d - 1≠0:=by omega
            have n1:2*d - 1≠1:=by omega
            have n2:2*d - 1≠2:=by omega
            have m0:2*d≠0:=by omega
            have m1:2*d≠1:=by omega
            have m2:2*d≠2:=by omega
            have ho:(2*d - 1+1)/2=d:=by omega
            have he:(2*d+1)/2=d:=by omega
            have po:(2*d - 1) % 2=1:=by omega
            have pe:(2*d) % 2≠1:=by omega
            cases layer <;> cases c <;>
              simp only [hd1,hdm1,hds,↓reduceDIte,↓reduceIte,Bool.false_eq_true,Bool.true_eq_false,
                n0,n1,n2,m0,m1,m2,ho,he,po,pe,decide_true,decide_false,Bool.not_true,Bool.not_false]
            all_goals (refine Prod.ext (Subtype.ext (Fin.ext ?_)) rfl;exact hadd)
          . let k:=b - d;have hk_def:k=b - d:=rfl;have hk2:2≤ k:=by omega
            have n0:2*k - 1≠0:=by omega
            have n1:2*k - 1≠1:=by omega
            have n2:2*k - 1≠2:=by omega
            have m0:2*k≠0:=by omega
            have m1:2*k≠1:=by omega
            have m2:2*k≠2:=by omega
            have ho:(2*k - 1+1)/2=k:=by omega
            have he:(2*k+1)/2=k:=by omega
            have po:(2*k - 1) % 2=1:=by omega
            have pe:(2*k) % 2≠1:=by omega
            cases c <;>
              simp only [hd1,hdm1,hds,↓reduceDIte,↓reduceIte,Bool.false_eq_true,Bool.true_eq_false,
                <-hk_def,n0,n1,n2,m0,m1,m2,ho,he,po,pe,decide_true,decide_false,Bool.not_true,Bool.not_false]
            all_goals (refine Prod.ext (Subtype.ext (Fin.ext ?_)) rfl;exact hneg)
private lemma U9 (s:ℕ) (hs:2≤ s) (h:Fin (2*s)) (layer:Bool)
    (y:Fin (2*s - 1)×Bool) :
    p7 s hs h layer (e3 s hs h layer y)=y:=by
  let b:=2*s - 1;have hb_def:b=2*s - 1:=rfl;have hb3:3≤ b:=by omega
  rcases y with ⟨p,side⟩
  by_cases hh:h.1=b
  . simp only [p7,e3,<-hb_def,hh,↓reduceDIte]
    cases side
    . simp only [↓reduceIte];refine Prod.ext (Fin.ext ?_) rfl;dsimp only
      rw [Nat.add_mod,Nat.mod_mod,<-Nat.add_mod,show p.1+b - 1+1=p.1+b by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    . have hne:(!layer)≠layer:=by cases layer <;> decide
      simp only [hne,↓reduceIte,Bool.true_eq_false]
      refine Prod.ext (Fin.ext ?_) rfl;dsimp only
      rw [show (p.1+1) % b+b - 1=(p.1+1) % b+(b - 1) by omega,Nat.add_mod,Nat.mod_mod,<-Nat.add_mod,
        show p.1+1+(b - 1)=p.1+b by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  . have hhb:h.1 < b:=by omega
    have hmod_ne:∀ k:ℕ,k % b≠b:=fun k=>by have:=Nat.mod_lt k (by omega:0 < b);omega
    have hbm1:b - 1≠1:=by omega
    simp only [p7,e3,<-hb_def,hh,↓reduceDIte]
    by_cases hp0:p.1=0
    . simp only [hp0,↓reduceDIte]
      cases side
      . simp only [↓reduceDIte,↓reduceIte,hmod_ne,i7 hhb (by omega:0 < 1) (by omega:1 < b),hbm1]
        exact Prod.ext (Fin.ext hp0.symm) rfl
      . simp only [↓reduceDIte,↓reduceIte,Bool.true_eq_false,hmod_ne,d6 hhb (by omega:1 < b)]
        exact Prod.ext (Fin.ext hp0.symm) rfl
    . simp only [hp0,↓reduceDIte]
      by_cases hp1:p.1=1
      . simp only [hp1,↓reduceDIte]
        cases side
        . simp only [↓reduceDIte,↓reduceIte];exact Prod.ext (Fin.ext hp1.symm) rfl
        . cases layer
          . simp only [↓reduceDIte,↓reduceIte,Bool.true_eq_false,Bool.not_false,hmod_ne,
              i7 hhb (by omega:0 < 1) (by omega:1 < b),hbm1]
            exact Prod.ext (Fin.ext hp1.symm) rfl
          . simp only [↓reduceDIte,↓reduceIte,Bool.true_eq_false,Bool.false_eq_true,Bool.not_true,hmod_ne,
              d6 hhb (by omega:1 < b)]
            exact Prod.ext (Fin.ext hp1.symm) rfl
      . simp only [hp1,↓reduceDIte]
        by_cases hp2:p.1=2
        . simp only [hp2,↓reduceDIte]
          cases side
          . simp only [↓reduceDIte,↓reduceIte,Bool.true_eq_false];exact Prod.ext (Fin.ext hp2.symm) rfl
          . cases layer
            . simp only [↓reduceDIte,↓reduceIte,Bool.true_eq_false,Bool.not_false,hmod_ne,
                d6 hhb (by omega:1 < b)]
              exact Prod.ext (Fin.ext hp2.symm) rfl
            . simp only [↓reduceDIte,↓reduceIte,Bool.true_eq_false,Bool.false_eq_true,Bool.not_true,hmod_ne,
                i7 hhb (by omega:0 < 1) (by omega:1 < b),hbm1]
              exact Prod.ext (Fin.ext hp2.symm) rfl
        . simp only [hp2,↓reduceDIte]
          let d:=(p.1+1)/2;have hd_def:d=(p.1+1)/2:=rfl
          have hd2:2≤ d:=by omega
          have hds:d < s:=by omega
          have hdb:d < b:=by omega
          have h1:b - d≠1:=by omega
          have h2:b - d≠b - 1:=by omega
          have h3:¬ b - d < s:=by omega
          cases side
          . by_cases hodd:p.1 % 2=1 <;>
              simp only [<-hd_def,↓reduceDIte,↓reduceIte,hmod_ne,i7 hhb (by omega:0 < d) hdb,
                h1,h2,h3,hodd,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.true_eq_false] <;>
              exact Prod.ext (Fin.ext (by dsimp only [d];omega)) rfl
          . have hd_ne1:d≠1:=by omega
            have hd_nem1:d≠b - 1:=by omega
            cases layer <;> by_cases hodd:p.1 % 2=1 <;>
              simp only [<-hd_def,↓reduceDIte,↓reduceIte,hmod_ne,d6 hhb hdb,
                hd_ne1,hd_nem1,hds,hodd,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.true_eq_false,Bool.false_eq_true] <;>
              exact Prod.ext (Fin.ext (by dsimp only [d];omega)) rfl
private def k5 (s:ℕ) (hs:2≤ s) (h:Fin (2*s)) (layer:Bool) :
    ({x:Fin (2*s) // x≠h}×Bool) ≃ (Fin (2*s - 1)×Bool) :=
  ⟨p7 s hs h layer,e3 s hs h layer,W4 s hs h layer,U9 s hs h layer⟩
private lemma E5 (s:ℕ) (hs:2≤ s) (h:Fin (2*s)) (layer:Bool) (p:Fin (2*s - 1)) :
    ((k5 s hs h layer).symm (p,false)).1.1≠((k5 s hs h layer).symm (p,true)).1.1:=by
  let b:=2*s - 1;have hb_def:b=2*s - 1:=rfl;have hb_odd:b=2*(s - 1)+1:=by omega
  by_cases hh:h.1=b
  . simp only [k5,e3,Equiv.coe_fn_symm_mk,<-hb_def,hh,↓reduceDIte];dsimp;intro heq
    exact o6 (s:=s - 1) (h:=p.1) (by omega) (by omega:0 < 1) (by omega:1≤ s - 1)
      (by simpa [hb_odd] using (congrArg Fin.val heq).symm)
  . simp only [k5,e3,Equiv.coe_fn_symm_mk,<-hb_def,hh,↓reduceDIte]
    by_cases hp0:p.1=0
    . simp only [hp0,↓reduceDIte];dsimp;intro heq
      exact o6 (s:=s - 1) (h:=h.1) (by omega) (by omega:0 < 1) (by omega:1≤ s - 1)
        (by simpa [hb_odd] using (congrArg Fin.val heq).symm)
    . by_cases hp1:p.1=1
      . simp only [hp0,hp1,↓reduceDIte];dsimp;intro heq
        have hv:=congrArg Fin.val heq
        cases layer
        . dsimp at hv;have:=Nat.mod_lt (h.1+b - 1) (by omega:0 < b);omega
        . dsimp at hv;have:=Nat.mod_lt (h.1+1) (by omega:0 < b);omega
      . by_cases hp2:p.1=2
        . simp only [hp0,hp1,hp2,↓reduceDIte];dsimp;intro heq
          have hv:=congrArg Fin.val heq
          cases layer
          . dsimp at hv;have:=Nat.mod_lt (h.1+1) (by omega:0 < b);omega
          . dsimp at hv;have:=Nat.mod_lt (h.1+b - 1) (by omega:0 < b);omega
        . simp only [hp0,hp1,hp2,↓reduceDIte];dsimp;intro heq
          exact o6 (s:=s - 1) (h:=h.1) (by omega) (by omega:0 < (p.1+1)/2)
            (by omega:(p.1+1)/2≤ s - 1) (by simpa [hb_odd] using (congrArg Fin.val heq).symm)
private def l5 (s:ℕ) (hs:2≤ s) (x:Fin (2*s)) (cx:Bool)
    (y:Fin (2*s)) (cy:Bool):Fin (2*s)×Bool :=
  let b:=2*s - 1
  have hb_def:b=2*s - 1:=rfl
  have hb3:3≤ b:=by omega
  if x.1=b then
    let l:=!cy
    (⟨if cx=l then (y.1+1) % b else (y.1+b - 1) % b,by
      split_ifs
      . have:=Nat.mod_lt (y.1+1) (by omega:0 < b);omega
      . have:=Nat.mod_lt (y.1+b - 1) (by omega:0 < b);omega⟩,l)
  else if y.1=b then
    let l:=!cx
    (⟨if cy=l then (x.1+1) % b else (x.1+b - 1) % b,by
      split_ifs
      . have:=Nat.mod_lt (x.1+1) (by omega:0 < b);omega
      . have:=Nat.mod_lt (x.1+b - 1) (by omega:0 < b);omega⟩,l)
  else if (x.1+b - y.1) % b=2\/(y.1+b - x.1) % b=2 then
    if cx=cy then (⟨p6 b x.1 y.1,by have:=N9 (x:=x.1) (y:=y.1) (by omega:0 < b) (by omega);omega⟩,cx)
    else
      let xt:=if cx then x.1 else y.1
      let xf:=if cx then y.1 else x.1
      (⟨b,by omega⟩,decide ((xt+b - xf) % b≠2))
  else
    (⟨p6 b x.1 y.1,by have:=N9 (x:=x.1) (y:=y.1) (by omega:0 < b) (by omega);omega⟩,decide (cx≠cy))
private lemma Q6 (s:ℕ) (hs:2≤ s) (x y:Fin (2*s)) (cx cy:Bool) (hxy:x≠y) :
    l5 s hs x cx y cy=l5 s hs y cy x cx:=by
  let b:=2*s - 1;have hb_def:b=2*s - 1:=rfl
  simp only [l5,<-hb_def]
  by_cases hx:x.1=b
  . have hy:y.1≠b:=fun h=>hxy (Fin.ext (hx.trans h.symm));simp [hx,hy]
  . by_cases hy:y.1=b
    . simp [hx,hy]
    . by_cases h2:(x.1+b - y.1) % b=2\/(y.1+b - x.1) % b=2
      . have h2':(y.1+b - x.1) % b=2\/(x.1+b - y.1) % b=2:=h2.symm
        simp only [hx,hy,h2,h2',↓reduceIte];cases cx <;> cases cy <;> simp [J7]
      . have h2':¬ ((y.1+b - x.1) % b=2\/(x.1+b - y.1) % b=2):=fun h=>h2 h.symm
        simp only [hx,hy,h2,h2',↓reduceIte];cases cx <;> cases cy <;> simp [J7]
set_option maxHeartbeats 400000 in
private lemma I1 (s:ℕ) (hs:2≤ s) (h:Fin (2*s)) (layer:Bool) (p:Fin (2*s - 1)) :
    let e0:=e3 s hs h layer (p,false)
    let e1:=e3 s hs h layer (p,true)
    l5 s hs e0.1.1 e0.2 e1.1.1 e1.2=(h,layer):=by
  let b:=2*s - 1
  have hb_def:b=2*s - 1:=rfl
  have hb3:3≤ b:=by omega
  have hodd:b % 2=1:=by omega
  have hmod_lt:∀ k:ℕ,k % b≠b:=fun k=>by have:=Nat.mod_lt k (by omega:0 < b);omega
  dsimp only
  by_cases hh:h.1=b
  . simp only [e3,<-hb_def,hh,↓reduceDIte,↓reduceIte,Bool.true_eq_false]
    simp only [l5,<-hb_def,hmod_lt,↓reduceIte]
    have hd1:((p.1+1) % b+b - (p.1+b - 1) % b) % b=2:=by
      simpa using y9 (b:=b) (i:=p.1) (d:=1) (by omega) (by omega) (by omega)
    have hd2:((p.1+b - 1) % b+b - (p.1+1) % b) % b=b - 2:=by
      simpa using I0 (b:=b) (i:=p.1) (d:=1) (by omega) (by omega) (by omega)
    have h2:((p.1+b - 1) % b+b - (p.1+1) % b) % b=2\/((p.1+1) % b+b - (p.1+b - 1) % b) % b=2:=Or.inr hd1
    simp only [h2,↓reduceIte]
    cases layer
    . simp only [Bool.not_false,Bool.false_eq_true,↓reduceIte,hd1,ne_eq,not_true_eq_false,decide_false]
      exact Prod.ext (Fin.ext hh.symm) rfl
    . simp only [Bool.not_true,Bool.true_eq_false,↓reduceIte,hd2,ne_eq,show b - 2≠2 by omega,not_false_eq_true,decide_true]
      exact Prod.ext (Fin.ext hh.symm) rfl
  . have hhb:h.1 < b:=by omega
    simp only [e3,<-hb_def,hh,↓reduceDIte]
    by_cases hp0:p.1=0
    . simp only [hp0,↓reduceDIte,↓reduceIte,Bool.true_eq_false]
      simp only [l5,<-hb_def,hmod_lt,↓reduceIte]
      have hd1:((h.1+1) % b+b - (h.1+b - 1) % b) % b=2:=by
        simpa using y9 (b:=b) (i:=h.1) (d:=1) hhb (by omega) (by omega)
      have h2:((h.1+b - 1) % b+b - (h.1+1) % b) % b=2\/((h.1+1) % b+b - (h.1+b - 1) % b) % b=2:=Or.inr hd1
      simp only [h2,↓reduceIte];exact Prod.ext (Fin.ext (J9 hodd hhb (by omega))) rfl
    . simp only [hp0,↓reduceDIte]
      by_cases hp1:p.1=1
      . simp only [hp1,↓reduceDIte,↓reduceIte,Bool.true_eq_false]
        simp only [l5,<-hb_def,↓reduceIte]
        cases layer <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
        . exact Prod.ext (Fin.ext (by dsimp;rw [Nat.add_mod,Nat.mod_mod,<-Nat.add_mod,
            show h.1+b - 1+1=h.1+b by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hhb])) rfl
        . exact Prod.ext (Fin.ext (by dsimp;rw [show (h.1+1) % b+b - 1=(h.1+1) % b+(b - 1) by omega,
            Nat.add_mod,Nat.mod_mod,<-Nat.add_mod,show h.1+1+(b - 1)=h.1+b by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hhb])) rfl
      . simp only [hp1,↓reduceDIte]
        by_cases hp2:p.1=2
        . simp only [hp2,↓reduceDIte,↓reduceIte,Bool.true_eq_false]
          simp only [l5,<-hb_def,↓reduceIte]
          cases layer <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
          . exact Prod.ext (Fin.ext (by dsimp;rw [show (h.1+1) % b+b - 1=(h.1+1) % b+(b - 1) by omega,
              Nat.add_mod,Nat.mod_mod,<-Nat.add_mod,show h.1+1+(b - 1)=h.1+b by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hhb])) rfl
          . exact Prod.ext (Fin.ext (by dsimp;rw [Nat.add_mod,Nat.mod_mod,<-Nat.add_mod,
              show h.1+b - 1+1=h.1+b by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hhb])) rfl
        . simp only [hp2,↓reduceDIte,↓reduceIte,Bool.true_eq_false]
          simp only [l5,<-hb_def,hmod_lt,↓reduceIte]
          set d:=(p.1+1)/2
          have hd1:=y9 (b:=b) (i:=h.1) (d:=d) hhb (by omega) (by omega)
          have hd2:=I0 (b:=b) (i:=h.1) (d:=d) hhb (by omega) (by omega)
          have hn2:¬ (((h.1+b - d) % b+b - (h.1+d) % b) % b=2\/((h.1+d) % b+b - (h.1+b - d) % b) % b=2):=by
            rw [hd2,hd1];omega
          rw [if_neg hn2]
          refine Prod.ext (Fin.ext (J9 hodd hhb (by omega))) ?_
          generalize decide (p.1 % 2=1)=oddB;cases layer <;> cases oddB <;> rfl
private lemma N3 (s:ℕ) (hs:2≤ s) (h1 h2:Fin (2*s)) (b1 b2:Bool)
    (p1 p2:Fin (2*s - 1))
    (hrel :
      let e10:=(k5 s hs h1 b1).symm (p1,false)
      let e11:=(k5 s hs h1 b1).symm (p1,true)
      let e20:=(k5 s hs h2 b2).symm (p2,false)
      let e21:=(k5 s hs h2 b2).symm (p2,true)
      (e10.1.1=e20.1.1/\e10.2=e20.2/\e11.1.1=e21.1.1/\e11.2=e21.2) \/
      (e10.1.1=e21.1.1/\e10.2=e21.2/\e11.1.1=e20.1.1/\e11.2=e20.2)):h1=h2/\b1=b2:=by
  have h1o:=I1 s hs h1 b1 p1
  have h2o:=I1 s hs h2 b2 p2
  dsimp only at h1o h2o;dsimp only [k5,Equiv.coe_fn_symm_mk] at hrel
  rcases hrel with ⟨hx,hcx,hy,hcy⟩ | ⟨hx,hcx,hy,hcy⟩
  . rw [hx,hcx,hy,hcy,h2o] at h1o;exact Prod.mk.inj h1o.symm
  . have hne:(e3 s hs h2 b2 (p2,true)).1.1≠(e3 s hs h2 b2 (p2,false)).1.1 :=
      (E5 s hs h2 b2 p2).symm
    rw [hx,hcx,hy,hcy,Q6 s hs _ _ _ _ hne,h2o] at h1o
    exact Prod.mk.inj h1o.symm
def Z7 (s:ℕ) (hs:2≤ s):K2uFrame (2*s) where
  matchEquiv:=k5 s hs
  cross_hole:=E5 s hs
  edge_unique:=N3 s hs
theorem L6 (u:ℕ) (hu:u≠2):HasOBSU (4*u+1):=by
  rcases Nat.even_or_odd u with ⟨s,rfl⟩ | ⟨s,rfl⟩
  . by_cases hs0:s=0
    . subst hs0;exact ab1
    . rw [show 4*(s+s)+1=4*(2*s)+1 by ring]
      exact C6 (by omega) (Z7 s (by omega))
  . exact C6 (by omega) (ab2 s)
private noncomputable def c6:ℂ:=⟨-(1:ℝ)/2,Real.sqrt 3/2⟩
private lemma C0:c6*star c6=1:=by
  apply Complex.ext <;> simp only [c6,Complex.star_def,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im]
  . nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤3)]
  . ring
private lemma y4:c6*c6+c6+1=0:=by
  apply Complex.ext <;> simp only [c6,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.one_re,Complex.one_im,Complex.zero_re,Complex.zero_im]
  . nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤3)]
  . ring
private lemma x4:star c6=c6*c6:=by
  apply Complex.ext <;> simp only [c6,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  . nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤3)]
  . ring
private lemma L7:c6*c6*c6=1:=by
  rw [<-x4,mul_comm,C0]
private lemma e6 (x:ZMod 3):x=0\/x=1\/x=2:=by decide +revert
private lemma Q7:(1:ZMod 3)≠0:=by decide
private lemma Q8:(2:ZMod 3)≠0:=by decide
private lemma W5:(1:ZMod 3)≠2:=by decide
private lemma T4:(2:ZMod 3)≠1:=by decide
private lemma ab3:-(1:ZMod 3)=2:=by decide
private lemma ab4:-(2:ZMod 3)=1:=by decide
private lemma ab5:(2:ZMod 3)*2=1:=by decide
private lemma ad7:(1:ZMod 3)+1=2:=by decide
private lemma ad8:(1:ZMod 3)+2=0:=by decide
private lemma ad9:(2:ZMod 3)+1=0:=by decide
private lemma ae0:(2:ZMod 3)+2=1:=by decide
private lemma ae1:(0:ZMod 3) - 1=2:=by decide
private lemma ae2:(0:ZMod 3) - 2=1:=by decide
private lemma ae3:(1:ZMod 3) - 1=0:=by decide
private lemma ae4:(1:ZMod 3) - 2=2:=by decide
private lemma ae5:(2:ZMod 3) - 1=1:=by decide
private lemma ae6:(2:ZMod 3) - 2=0:=by decide
private lemma q4:(3:ZMod 3)=0:=by decide
private noncomputable def z9 (x:ZMod 3):ℂ :=
  if x=0 then 1 else if x=1 then c6 else c6*c6
private lemma L8:z9 0=1:=by simp [z9]
private lemma S4:z9 1=c6:=by simp [z9,Q7]
private lemma S5:z9 2=c6*c6:=by simp [z9,Q8,T4]
private lemma L9 (a b:ZMod 3):z9 (a+b)=z9 a*z9 b:=by
  rcases e6 a with rfl | rfl | rfl <;> rcases e6 b with rfl | rfl | rfl <;>
    simp [L8,S4,S5,ad7,ad8,ad9,ae0] <;>
    first | linear_combination -L7 | linear_combination -c6*L7
private lemma Y7 (a:ZMod 3):star (z9 a)=z9 (-a):=by
  rcases e6 a with rfl | rfl | rfl
  . simp [L8]
  . rw [ab3,S4,S5];exact x4
  . rw [ab4,S4,S5,<-x4,star_star]
private lemma O0 (a:ZMod 3):z9 a*star (z9 a)=1:=by
  rw [Y7,<-L9,add_neg_cancel,L8]
private lemma I2 (F:ZMod 3->ℂ):(∑ x:ZMod 3,F x)=F 0+F 1+F 2:=by
  rw [show (Finset.univ:Finset (ZMod 3))={0,1,2} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton];ring
private lemma W6 (c:ZMod 3):(∑ x:ZMod 3,z9 (c*x))=if c=0 then 3 else 0:=by
  rcases e6 c with rfl | rfl | rfl
  . rw [I2];simp [L8];norm_num
  . rw [I2,if_neg Q7];simp only [one_mul,L8,S4,S5];linear_combination y4
  . rw [I2,if_neg Q8,mul_zero,mul_one,ab5,L8,S4,S5];linear_combination y4
private lemma W7 (x0 y0 u v:ℝ) (huv:u ^ 2+v ^ 2=1) (hz0:x0 ^ 2+y0 ^ 2=1) :
    let s3:ℝ:=Real.sqrt 3;let s5:ℝ:=Real.sqrt 5;let s15:ℝ:=s3*s5
    let α:ℂ:=⟨(-1+3*s5)/8,(s3+s15)/8⟩
    let z0:ℂ:=⟨x0,y0⟩;let z1:ℂ:=α * z0;let z2:ℂ:=⟨u,v⟩
    let A1:ℝ:=(3+s5)*(2+u)+(-s3+s15)*v
    let B1:ℝ:=(s3 - s15)*(2+u)+(3+s5)*v
    let D1:ℝ:=20+16*u
    7*((z0+2*z1+2*z2+4)*star (z0+2*z1+2*z2+4)).re -
      4*((z0+2*z1+2*z2+4) *
        star (z0+2*z1 - z2 - 2+c6*(z0 - z1+2*z2 - 2+2*(z0 - z1 - z2+1)))).re =
      9*(A1*x0+B1*y0+D1):=by
  intro s3 s5 s15 α z0 z1 z2 A1 B1 D1
  have hs3:Real.sqrt 3 ^ 2=3:=Real.sq_sqrt (by norm_num)
  have hs5:Real.sqrt 5 ^ 2=5:=Real.sq_sqrt (by norm_num)
  have hs3_3:Real.sqrt 3 ^ 3=3*Real.sqrt 3:=by rw [pow_succ,hs3]
  have hs5_3:Real.sqrt 5 ^ 3=5*Real.sqrt 5:=by rw [pow_succ,hs5]
  have hv2:v ^ 2=1 - u ^ 2:=by linarith
  have hy2:y0 ^ 2=1 - x0 ^ 2:=by linarith
  simp only [z1,z0,z2,α,c6,A1,B1,D1,s15,s3,s5,Complex.star_def,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.re_ofNat,Complex.im_ofNat,Complex.one_re,Complex.one_im]
  ring_nf;simp only [hs3,hs3_3,hs5,hs5_3,hv2,hy2];ring
private lemma V0 (x0 y0 u v:ℝ) (huv:u ^ 2+v ^ 2=1) (hz0:x0 ^ 2+y0 ^ 2=1) :
    let s3:ℝ:=Real.sqrt 3;let s5:ℝ:=Real.sqrt 5;let s15:ℝ:=s3*s5
    let α:ℂ:=⟨(-1+3*s5)/8,(s3+s15)/8⟩
    let z0:ℂ:=⟨x0,y0⟩;let z1:ℂ:=α * z0;let z2:ℂ:=⟨u,v⟩
    let A2:ℝ:=(3 - s5)*(1 - u)+(-s3 - s15)*v
    let B2:ℝ:=(-s3 - s15)*(1 - u)+(-3+s5)*v
    let D2:ℝ:=4*(1 - u)+4*s3*v
    ((z0+2*z1+2*z2+4)*star (z0+2*z1+2*z2+4)).re +
      4*(star c6*(z0+2*z1 - z2 - 2)*star (z0 - z1+2*z2 - 2)).re +
      4*((z0 - z1 - z2+1)*star (z0 - z1 - z2+1)).re -
      (((z0+2*z1+2*z2+4)*star (z0+2*z1+2*z2+4)).re +
       4*((star c6*(z0+2*z1 - z2 - 2)+(z0 - z1+2*z2 - 2))*star (z0 - z1 - z2+1)).re) =
      (9/2:ℝ)*(A2*x0+B2*y0+D2):=by
  intro s3 s5 s15 α z0 z1 z2 A2 B2 D2
  have hs3:Real.sqrt 3 ^ 2=3:=Real.sq_sqrt (by norm_num)
  have hs5:Real.sqrt 5 ^ 2=5:=Real.sq_sqrt (by norm_num)
  have hs3_3:Real.sqrt 3 ^ 3=3*Real.sqrt 3:=by rw [pow_succ,hs3]
  have hs5_3:Real.sqrt 5 ^ 3=5*Real.sqrt 5:=by rw [pow_succ,hs5]
  have hv2:v ^ 2=1 - u ^ 2:=by linarith
  have hy2:y0 ^ 2=1 - x0 ^ 2:=by linarith
  simp only [z1,z0,z2,α,c6,A2,B2,D2,s15,s3,s5,Complex.star_def,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.re_ofNat,Complex.im_ofNat,Complex.one_re,Complex.one_im]
  ring_nf;simp only [hs3,hs3_3,hs5,hs5_3,hv2,hy2];ring
private lemma V1 (x0 y0 u v:ℝ) (huv:u ^ 2+v ^ 2=1) (hz0:x0 ^ 2+y0 ^ 2=1) :
    let s3:ℝ:=Real.sqrt 3;let s5:ℝ:=Real.sqrt 5;let s15:ℝ:=s3*s5
    let α:ℂ:=⟨(-1+3*s5)/8,(s3+s15)/8⟩
    let z0:ℂ:=⟨x0,y0⟩;let z1:ℂ:=α * z0;let z2:ℂ:=⟨u,v⟩
    2*(((z0+2*z1+2*z2+4)*star (z0+2*z1+2*z2+4)).re +
        4*(star c6*(z0+2*z1 - z2 - 2)*star (z0 - z1+2*z2 - 2)).re +
        4*((z0 - z1 - z2+1)*star (z0 - z1 - z2+1)).re) +
      4*(((z0+2*z1+2*z2+4)*star (z0+2*z1+2*z2+4)).re +
        4*((star c6*(z0+2*z1 - z2 - 2)+(z0 - z1+2*z2 - 2))*star (z0 - z1 - z2+1)).re) =
      7*((z0+2*z1+2*z2+4)*star (z0+2*z1+2*z2+4)).re -
      4*((z0+2*z1+2*z2+4) *
        star (z0+2*z1 - z2 - 2+c6*(z0 - z1+2*z2 - 2+2*(z0 - z1 - z2+1)))).re:=by
  intro s3 s5 s15 α z0 z1 z2
  have hs3:Real.sqrt 3 ^ 2=3:=Real.sq_sqrt (by norm_num)
  have hs5:Real.sqrt 5 ^ 2=5:=Real.sq_sqrt (by norm_num)
  have hs3_3:Real.sqrt 3 ^ 3=3*Real.sqrt 3:=by rw [pow_succ,hs3]
  have hs5_3:Real.sqrt 5 ^ 3=5*Real.sqrt 5:=by rw [pow_succ,hs5]
  have hv2:v ^ 2=1 - u ^ 2:=by linarith
  have hy2:y0 ^ 2=1 - x0 ^ 2:=by linarith
  simp only [z1,z0,z2,α,c6,s15,s3,s5,Complex.star_def,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.re_ofNat,Complex.im_ofNat,Complex.one_re,Complex.one_im]
  ring_nf;simp only [hs3,hs3_3,hs5,hs5_3,hv2,hy2];ring
private lemma Q9 (x0 y0:ℝ) (hz0:x0 ^ 2+y0 ^ 2=1) :
    let s3:ℝ:=Real.sqrt 3;let s5:ℝ:=Real.sqrt 5
    let α:ℂ:=⟨(-1+3*s5)/8,(s3+s3*s5)/8⟩;let z0:ℂ:=⟨x0,y0⟩
    (z0+2*(α * z0)).re ^ 2+(z0+2*(α * z0)).im ^ 2=(9+3*s5)/2:=by
  intro s3 s5 α z0
  have hs3:Real.sqrt 3 ^ 2=3:=Real.sq_sqrt (by norm_num)
  have hs5:Real.sqrt 5 ^ 2=5:=Real.sq_sqrt (by norm_num)
  have hy2:y0 ^ 2=1 - x0 ^ 2:=by linarith
  simp only [z0,α,s3,s5,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat]
  ring_nf;simp only [hs3,hs5,hy2];ring
private lemma N4 :
    ∃ x0 y0 u0 v0:ℝ,
      x0 ^ 2+y0 ^ 2=1/\u0 ^ 2+v0 ^ 2=1/\u0≤-12/13 /\
      ((3+Real.sqrt 5)*(2+u0)+(-Real.sqrt 3+Real.sqrt 3*Real.sqrt 5)*v0)*x0 +
      ((Real.sqrt 3 - Real.sqrt 3*Real.sqrt 5)*(2+u0)+(3+Real.sqrt 5)*v0)*y0+(20+16*u0)=0 /\
      ((3 - Real.sqrt 5)*(1 - u0)+(-Real.sqrt 3 - Real.sqrt 3*Real.sqrt 5)*v0)*x0 +
      ((-Real.sqrt 3 - Real.sqrt 3*Real.sqrt 5)*(1 - u0)+(-3+Real.sqrt 5)*v0)*y0 +
      (4*(1 - u0)+4*Real.sqrt 3*v0)=0:=by
  set s3:ℝ:=Real.sqrt 3;set s5:ℝ:=Real.sqrt 5;set s15:ℝ:=s3*s5
  have hs3:s3 ^ 2=3:=Real.sq_sqrt (by norm_num)
  have hs5:s5 ^ 2=5:=Real.sq_sqrt (by norm_num)
  have hs3_3:s3 ^ 3=3*s3:=by rw [pow_succ,hs3]
  have hs5_3:s5 ^ 3=5*s5:=by rw [pow_succ,hs5]
  have hs3_pos:0 < s3:=Real.sqrt_pos.mpr (by norm_num)
  let u:ℝ->ℝ:=fun s=>-(1 - s ^ 2)/(1+s ^ 2)
  let v:ℝ->ℝ:=fun s=>2*s/(1+s ^ 2)
  have huv:∀ s:ℝ,u s ^ 2+v s ^ 2=1:=fun s=>by
    have hden:1+s ^ 2≠0:=by positivity
    dsimp [u,v];field_simp [hden];ring
  let A1:ℝ->ℝ:=fun s=>(3+s5)*(2+u s)+(-s3+s15)*v s
  let B1:ℝ->ℝ:=fun s=>(s3 - s15)*(2+u s)+(3+s5)*v s
  let D1:ℝ->ℝ:=fun s=>20+16*u s
  let A2:ℝ->ℝ:=fun s=>(3 - s5)*(1 - u s)+(-s3 - s15)*v s
  let B2:ℝ->ℝ:=fun s=>(-s3 - s15)*(1 - u s)+(-3+s5)*v s
  let D2:ℝ->ℝ:=fun s=>4*(1 - u s)+4*s3*v s
  let det:ℝ->ℝ:=fun s=>A1 s*B2 s - B1 s*A2 s
  let nx:ℝ->ℝ:=fun s=>-(D1 s*B2 s - B1 s*D2 s)
  let ny:ℝ->ℝ:=fun s=>-(A1 s*D2 s - D1 s*A2 s)
  let g:ℝ->ℝ:=fun s=>nx s ^ 2+ny s ^ 2 - det s ^ 2
  have hdet_eq:∀ s:ℝ,det s=-16*(s3*(1 - u s)+3*v s):=fun s=>by
    have hv2:v s ^ 2=1 - u s ^ 2:=by linarith [huv s]
    dsimp [det,A1,B1,A2,B2,s15];ring_nf;simp only [hs3,hs5,hv2];ring
  have hg0:g 0=-1024:=by
    have hu0:u 0=-1:=by dsimp [u];norm_num
    have hv0:v 0=0:=by dsimp [v];norm_num
    have hnx0:nx 0=16*s3:=by dsimp [nx,B1,D1,B2,D2,s15];rw [hu0,hv0];ring
    have hny0:ny 0=-16*s5:=by dsimp [ny,A1,D1,A2,D2,s15];rw [hu0,hv0];ring
    dsimp [g];rw [hnx0,hny0,hdet_eq,hu0,hv0];ring_nf;simp only [hs3,hs5];norm_num
  have hg15:g (1/5)=3020800/2197+1856000/2197*s3:=by
    have hu1:u (1/5)=-12/13:=by dsimp [u];norm_num
    have hv1:v (1/5)=5/13:=by dsimp [v];norm_num
    have hnx1:nx (1/5)=3360/169+3400/169*s3 - 680/169*s5+400/169*s15:=by
      dsimp [nx,B1,D1,B2,D2,s15];rw [hu1,hv1];ring_nf;simp only [hs3,hs5];ring
    have hny1:ny (1/5)=1200/169 - 680/169*s3 - 3400/169*s5 - 1120/169*s15:=by
      dsimp [ny,A1,D1,A2,D2,s15];rw [hu1,hv1];ring_nf;simp only [hs3,hs5];ring
    dsimp [g];rw [hnx1,hny1,hdet_eq,hu1,hv1];dsimp [s15];ring_nf;simp only [hs3,hs3_3,hs5,hs5_3];ring
  have hcont_u:Continuous u:=Continuous.div (by fun_prop) (by fun_prop) fun _=>by positivity
  have hcont_v:Continuous v:=Continuous.div (by fun_prop) (by fun_prop) fun _=>by positivity
  have hcont_g:Continuous g:=by
    have hA1:Continuous A1:=(continuous_const.mul (continuous_const.add hcont_u)).add (continuous_const.mul hcont_v)
    have hB1:Continuous B1:=(continuous_const.mul (continuous_const.add hcont_u)).add (continuous_const.mul hcont_v)
    have hD1:Continuous D1:=continuous_const.add (continuous_const.mul hcont_u)
    have hA2:Continuous A2:=(continuous_const.mul (continuous_const.sub hcont_u)).add (continuous_const.mul hcont_v)
    have hB2:Continuous B2:=(continuous_const.mul (continuous_const.sub hcont_u)).add (continuous_const.mul hcont_v)
    have hD2:Continuous D2:=(continuous_const.mul (continuous_const.sub hcont_u)).add (continuous_const.mul hcont_v)
    exact ((((hD1.mul hB2).sub (hB1.mul hD2)).neg.pow 2).add (((hA1.mul hD2).sub (hD1.mul hA2)).neg.pow 2)).sub
      (((hA1.mul hB2).sub (hB1.mul hA2)).pow 2)
  obtain ⟨s,⟨hs0,hs15⟩,hgs⟩:=intermediate_value_Icc (by norm_num:(0:ℝ)≤1/5) hcont_g.continuousOn
    (show (0:ℝ) ∈ Set.Icc (g 0) (g (1/5)) by rw [hg0,hg15];exact ⟨by norm_num,by positivity⟩)
  have hden_pos:0 < 1+s ^ 2:=by positivity
  have h1mu:1 - u s=2/(1+s ^ 2):=by dsimp [u];field_simp [hden_pos.ne'];ring
  have hdet_ne:det s≠0:=by
    rw [hdet_eq,h1mu]
    have:0≤ v s:=div_nonneg (by linarith) hden_pos.le
    have:0 < s3*(2/(1+s ^ 2))+3*v s:=by positivity
    linarith
  set x0:ℝ:=nx s/det s;set y0:ℝ:=ny s/det s
  refine ⟨x0,y0,u s,v s,?_,huv s,?_,?_,?_⟩
  . dsimp [x0,y0];have:nx s ^ 2+ny s ^ 2=det s ^ 2:=by dsimp [g] at hgs;linarith
    field_simp [hdet_ne];linarith
  . dsimp [u];rw [div_le_iff₀ hden_pos]
    have:0≤(1/5 - s)*(1/5+s):=mul_nonneg (by linarith) (by linarith);linarith
  . dsimp only [x0,y0];field_simp [hdet_ne];dsimp only [nx,ny,det];ring
  . dsimp only [x0,y0];field_simp [hdet_ne];dsimp only [nx,ny,det];ring
private lemma N5 :
    ∃ z0 z1 z2:ℂ,
      z0*star z0=1/\z1*star z1=1/\z2*star z2=1 /\
      let a:ℂ:=z0+2*z1+2*z2+4
      let u1:ℂ:=z0+2*z1 - z2 - 2
      let u2:ℂ:=z0 - z1+2*z2 - 2
      let u3:ℂ:=z0 - z1 - z2+1
      let UB:ℂ:=u1+c6*(u2+2*u3)
      a≠0/\7*(a*star a).re - 4*(a*star UB).re=0 /\
      (a*star a).re+4*(star c6*u1*star u2).re+4*(u3*star u3).re=0 /\
      (a*star a).re+4*((star c6*u1+u2)*star u3).re=0:=by
  obtain ⟨x0,y0,u0,v0,hz0_norm,huv,hu_le,hlin1,hlin2⟩:=N4
  set s3:ℝ:=Real.sqrt 3;set s5:ℝ:=Real.sqrt 5
  have hs3:s3 ^ 2=3:=Real.sq_sqrt (by norm_num)
  have hs5:s5 ^ 2=5:=Real.sq_sqrt (by norm_num)
  have hs5_gt1:1 < s5:=by rw [<-Real.sqrt_one];exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let α:ℂ:=⟨(-1+3*s5)/8,(s3+s3*s5)/8⟩
  have hα_norm:α.re ^ 2 + α.im ^ 2=1:=by dsimp [α];ring_nf;simp only [hs3,hs5];ring
  let z0:ℂ:=⟨x0,y0⟩;let z1:ℂ:=α * z0;let z2:ℂ:=⟨u0,v0⟩
  have heq0:7*((z0+2*z1+2*z2+4)*star (z0+2*z1+2*z2+4)).re -
      4*((z0+2*z1+2*z2+4) *
        star (z0+2*z1 - z2 - 2+c6*(z0 - z1+2*z2 - 2+2*(z0 - z1 - z2+1)))).re=0:=by
    rw [W7 x0 y0 u0 v0 huv hz0_norm,hlin1];ring
  have hdiff:((z0+2*z1+2*z2+4)*star (z0+2*z1+2*z2+4)).re +
      4*(star c6*(z0+2*z1 - z2 - 2)*star (z0 - z1+2*z2 - 2)).re +
      4*((z0 - z1 - z2+1)*star (z0 - z1 - z2+1)).re -
      (((z0+2*z1+2*z2+4)*star (z0+2*z1+2*z2+4)).re +
       4*((star c6*(z0+2*z1 - z2 - 2)+(z0 - z1+2*z2 - 2))*star (z0 - z1 - z2+1)).re)=0:=by
    rw [V0 x0 y0 u0 v0 huv hz0_norm,hlin2];ring
  have hcomb:=V1 x0 y0 u0 v0 huv hz0_norm
  have hunit:∀ c:ℂ,c.re ^ 2+c.im ^ 2=1->c*star c=1:=fun c hc=>by
    apply Complex.ext <;> simp only [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,
      Complex.conj_im,Complex.one_re,Complex.one_im]
    . linear_combination hc
    . ring
  refine ⟨z0,z1,z2,hunit z0 hz0_norm,?_,hunit z2 huv,?_,heq0,by linarith,by linarith⟩
  . dsimp only [z1];rw [star_mul];linear_combination (α * star α)*hunit z0 hz0_norm+hunit α hα_norm
  . intro ha0
    have hsum:z0+2*z1=-(2*z2+4):=eq_neg_of_add_eq_zero_left (by linear_combination ha0)
    have hsq:(z0+2*z1).re ^ 2+(z0+2*z1).im ^ 2=(-(2*z2+4)).re ^ 2+(-(2*z2+4)).im ^ 2:=by
      rw [congrArg Complex.re hsum,congrArg Complex.im hsum]
    have hR:(-(2*z2+4)).re ^ 2+(-(2*z2+4)).im ^ 2=20+16*u0:=by
      simp only [z2,Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat];linear_combination 4*huv
    rw [Q9 x0 y0 hz0_norm,hR] at hsq;linarith
private def l0 (r:Fin 5) (p:ZMod 3×ZMod 3):ZMod 3 :=
  match r.1 with
  | 0=>0 | 1=>p.2*p.2 | 2=>p.1*p.1 | 3=>(p.1 - p.2)*(p.1 - p.2) | _=>(p.1+p.2)*(p.1+p.2)
private lemma Y5 (r:Fin 5) (p q:ZMod 3×ZMod 3) :
    l0 r (p+q)=-(l0 r p) - l0 r q - l0 r (p - q):=by
  rcases p with ⟨x1,y1⟩;rcases q with ⟨x2,y2⟩
  fin_cases r <;> fin_cases x1 <;> fin_cases y1 <;> fin_cases x2 <;> fin_cases y2 <;> decide
private def i3 (p:ZMod 3×ZMod 3):Fin 5 :=
  if p.1=0/\p.2=0 then 0 else if p.2=0 then 1 else if p.1=0 then 2 else if p.1=p.2 then 3 else 4
private lemma Z8 (p:ZMod 3×ZMod 3):i3 (-p)=i3 p:=by
  rcases p with ⟨x,y⟩;fin_cases x <;> fin_cases y <;> decide
private def e9:Fin 9 ≃ ZMod 3×ZMod 3 where
  toFun i:=((i.1/3:ℕ),(i.1 % 3:ℕ))
  invFun p:=⟨3*p.1.val+p.2.val,by have:=p.1.val_lt;have:=p.2.val_lt;omega⟩
  left_inv i:=by fin_cases i <;> decide
  right_inv p:=by rcases p with ⟨x,y⟩;fin_cases x <;> fin_cases y <;> decide
private lemma ab6 (z0 z1 z2:ℂ) (hz0:z0*star z0=1) (hz1:z1*star z1=1) (hz2:z2*star z2=1)
    (δ:ZMod 3×ZMod 3) :
    let a:ℂ:=z0+2*z1+2*z2+4;let u1:ℂ:=z0+2*z1 - z2 - 2
    let u2:ℂ:=z0 - z1+2*z2 - 2;let u3:ℂ:=z0 - z1 - z2+1
    let g1:(ZMod 3×ZMod 3)->ℂ:=fun d=>match (i3 d).1 with | 0=>a/9 | 1=>u1/9 | 2=>u2/9 | _=>u3/9
    (∑ d:ZMod 3×ZMod 3,g1 d*star (g1 (d - δ)))=if δ=0 then 1 else 0:=by
  intro a u1 u2 u3 g1
  have hz0':star z0*z0=1:=mul_comm z0 _ ▸ hz0
  have hz1':star z1*z1=1:=mul_comm z1 _ ▸ hz1
  have hz2':star z2*z2=1:=mul_comm z2 _ ▸ hz2
  rcases δ with ⟨dx,dy⟩
  have hline:(∑ d:ZMod 3×ZMod 3,g1 d*star (g1 (d - (dx,dy)))) =
      match (i3 (dx,dy)).1 with
      | 0=>(a*star a+2*(u1*star u1)+2*(u2*star u2)+4*(u3*star u3))/81
      | 1=>(a*star u1+u1*star a+u1*star u1+2*(u2*star u3+u3*star u2+u3*star u3))/81
      | 2=>(a*star u2+u2*star a+u2*star u2+2*(u1*star u3+u3*star u1+u3*star u3))/81
      | _=>(a*star u3+u3*star a+u1*star u2+u2*star u1 +
              u1*star u3+u3*star u1+u2*star u3+u3*star u2+u3*star u3)/81:=by
    rcases e6 dx with rfl | rfl | rfl <;> rcases e6 dy with rfl | rfl | rfl <;>
      (rw [Fintype.sum_prod_type];simp_rw [I2]
       simp only [Prod.mk_sub_mk,sub_zero,ae1,ae2,ae3,ae4,ae5,ae6,
         g1,i3,Q7,Q8,W5,T4,↓reduceIte,and_self,and_false,false_and,
         Fin.val_zero,Fin.val_one,Fin.val_two,star_div₀,Complex.star_def,map_ofNat]
       simp only [<-Complex.star_def];norm_num;ring)
  rw [hline]
  have h0:(a*star a+2*(u1*star u1)+2*(u2*star u2)+4*(u3*star u3))/81=1:=by
    simp only [a,u1,u2,u3,star_add,star_sub,star_mul',star_ofNat,star_one];ring_nf;simp only [hz0,hz1,hz2,hz0',hz1',hz2'];ring
  have h1:(a*star u1+u1*star a+u1*star u1+2*(u2*star u3+u3*star u2+u3*star u3))/81=0:=by
    simp only [a,u1,u2,u3,star_add,star_sub,star_mul',star_ofNat,star_one];ring_nf;simp only [hz0,hz1,hz2,hz0',hz1',hz2'];ring
  have h2:(a*star u2+u2*star a+u2*star u2+2*(u1*star u3+u3*star u1+u3*star u3))/81=0:=by
    simp only [a,u1,u2,u3,star_add,star_sub,star_mul',star_ofNat,star_one];ring_nf;simp only [hz0,hz1,hz2,hz0',hz1',hz2'];ring
  have h3:(a*star u3+u3*star a+u1*star u2+u2*star u1 +
      u1*star u3+u3*star u1+u2*star u3+u3*star u2+u3*star u3)/81=0:=by
    simp only [a,u1,u2,u3,star_add,star_sub,star_mul',star_ofNat,star_one];ring_nf;simp only [hz0,hz1,hz2,hz0',hz1',hz2'];ring
  rcases e6 dx with rfl | rfl | rfl <;> rcases e6 dy with rfl | rfl | rfl
  . simp only [show (i3 (0,0)).1=0 by decide,Prod.mk_zero_zero,↓reduceIte];exact h0
  . simp only [show (i3 (0,1)).1=2 by decide,show ((0,1):ZMod 3×ZMod 3)≠0 by decide,↓reduceIte];exact h2
  . simp only [show (i3 (0,2)).1=2 by decide,show ((0,2):ZMod 3×ZMod 3)≠0 by decide,↓reduceIte];exact h2
  . simp only [show (i3 (1,0)).1=1 by decide,show ((1,0):ZMod 3×ZMod 3)≠0 by decide,↓reduceIte];exact h1
  . simp only [show (i3 (1,1)).1=3 by decide,show ((1,1):ZMod 3×ZMod 3)≠0 by decide,↓reduceIte];exact h3
  . simp only [show (i3 (1,2)).1=4 by decide,show ((1,2):ZMod 3×ZMod 3)≠0 by decide,↓reduceIte];exact h3
  . simp only [show (i3 (2,0)).1=1 by decide,show ((2,0):ZMod 3×ZMod 3)≠0 by decide,↓reduceIte];exact h1
  . simp only [show (i3 (2,1)).1=4 by decide,show ((2,1):ZMod 3×ZMod 3)≠0 by decide,↓reduceIte];exact h3
  . simp only [show (i3 (2,2)).1=3 by decide,show ((2,2):ZMod 3×ZMod 3)≠0 by decide,↓reduceIte];exact h3
private noncomputable def s6 (a u1 u2 u3 A0 B0:ℂ) (r:Fin 5) (d:ZMod 3×ZMod 3):ℂ :=
  let l:=i3 d
  match r.1 with
  | 0=>if l=0 then A0 else B0
  | 1=>match l.1 with | 0=>a/9 | 1=>u1/9 | 2=>c6*u2/9 | _=>c6*u3/9
  | 2=>match l.1 with | 0=>a/9 | 1=>c6*u2/9 | 2=>u1/9 | _=>c6*u3/9
  | 3=>match l.1 with | 0=>a/9 | 1=>c6*u3/9 | 2=>c6*u3/9 | 3=>u1/9 | _=>c6*u2/9
  | _=>match l.1 with | 0=>a/9 | 1=>c6*u3/9 | 2=>c6*u3/9 | 3=>c6*u2/9 | _=>u1/9
private noncomputable def l3 (a u1 u2 u3 A0 B0:ℂ) (r:Fin 5) (d:ZMod 3×ZMod 3):ℂ :=
  z9 (-l0 r d)*s6 a u1 u2 u3 A0 B0 r d
private lemma v5 (w:ℂ):w+star w=((2*w.re:ℝ):ℂ):=by
  apply Complex.ext <;> simp;ring
private lemma l8 (w:ℂ):((w*star w).re:ℂ)=w*star w:=by
  apply Complex.ext <;> simp [Complex.mul_im];ring
private lemma ab7 (a u1 u2 u3 A0 B0:ℂ) (δ:ZMod 3×ZMod 3) :
    (∑ d:ZMod 3×ZMod 3,l3 a u1 u2 u3 A0 B0 0 d*star (l3 a u1 u2 u3 A0 B0 0 (d - δ))) =
      if δ=0 then A0*star A0+8*(B0*star B0) else (A0*star B0+B0*star A0)+7*(B0*star B0):=by
  have hg0:∀ d:ZMod 3×ZMod 3,l3 a u1 u2 u3 A0 B0 0 d=if d=0 then A0 else B0:=fun ⟨x,y⟩=>by
    rcases e6 x with rfl | rfl | rfl <;> rcases e6 y with rfl | rfl | rfl <;>
      simp only [l3,l0,Fin.val_zero,neg_zero,L8,one_mul,s6,i3,Prod.mk_zero_zero,
        Prod.mk_eq_zero,Q7,Q8,W5,T4,show (1:Fin 5)≠0 by decide,show (2:Fin 5)≠0 by decide,
        show (3:Fin 5)≠0 by decide,show (4:Fin 5)≠0 by decide,↓reduceIte,and_self,and_false,false_and]
  simp_rw [hg0];have hcard:(Finset.univ:Finset (ZMod 3×ZMod 3)).card=9:=by decide
  by_cases hδ:δ=0
  . subst hδ;rw [if_pos rfl,<-Finset.add_sum_erase _ _ (Finset.mem_univ (0:ZMod 3×ZMod 3))]
    simp only [sub_zero,↓reduceIte]
    have h1:(∑ d ∈ Finset.univ.erase (0:ZMod 3×ZMod 3),
        (if d=0 then A0 else B0)*star (if d=0 then A0 else B0)) =
        ∑ _d ∈ Finset.univ.erase (0:ZMod 3×ZMod 3),B0*star B0 :=
      Finset.sum_congr rfl fun d hd=>by simp [(Finset.mem_erase.mp hd).1]
    rw [h1,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),hcard];norm_num
  . rw [if_neg hδ,<-Finset.add_sum_erase _ _ (Finset.mem_univ (0:ZMod 3×ZMod 3))]
    have hδ_mem:δ ∈ Finset.univ.erase (0:ZMod 3×ZMod 3):=Finset.mem_erase.mpr ⟨hδ,Finset.mem_univ _⟩
    rw [<-Finset.add_sum_erase _ _ hδ_mem]
    simp only [↓reduceIte,show (0:ZMod 3×ZMod 3) - δ≠0 by simp [hδ],hδ,sub_self,<-add_assoc]
    have h1:(∑ d ∈ (Finset.univ.erase (0:ZMod 3×ZMod 3)).erase δ,
        (if d=0 then A0 else B0)*star (if d - δ=0 then A0 else B0)) =
        ∑ _d ∈ (Finset.univ.erase (0:ZMod 3×ZMod 3)).erase δ,B0*star B0 :=
      Finset.sum_congr rfl fun d hd=>by
        simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1,sub_ne_zero.mpr (Finset.mem_erase.mp hd).1]
    rw [h1,Finset.sum_const,Finset.card_erase_of_mem hδ_mem,Finset.card_erase_of_mem (Finset.mem_univ _),hcard];norm_num
private lemma Z9 (a u1 u2 u3 UB:ℂ) (N0sq N0 s2:ℝ)
    (hN0sq_pos:0 < N0sq) (hN0_sq:(N0:ℂ)*(N0:ℂ)=(N0sq:ℂ)) (hN0_ne:(N0:ℂ)≠0)
    (hs2_sq:(s2:ℂ)*(s2:ℂ)=2) (hs2_ne:(s2:ℂ)≠0)
    (hN0sq_def:N0sq=2*(UB*star UB).re+4*(a*star a).re)
    (heq0:7*(a*star a).re - 4*(a*star UB).re=0) (δ:ZMod 3×ZMod 3) :
    let A0:ℂ:=(s2:ℂ)*star UB/(N0:ℂ);let B0:ℂ:=-(star a)/((s2:ℂ)*(N0:ℂ))
    (∑ d:ZMod 3×ZMod 3,l3 a u1 u2 u3 A0 B0 0 d*star (l3 a u1 u2 u3 A0 B0 0 (d - δ))) =
      if δ=0 then 1 else 0:=by
  intro A0 B0
  have heq0C:7*(a*star a) - 2*(a*star UB+UB*star a)=0:=by
    rw [show UB*star a=star (a*star UB) by simp [mul_comm],v5,<-l8 a]
    exact_mod_cast (by linarith [heq0]:(7*(a*star a).re - 2*(2*(a*star UB).re):ℝ)=0)
  have hN0sq_C:(N0sq:ℂ)=2*(UB*star UB)+4*(a*star a):=by
    rw [hN0sq_def];push_cast;rw [l8 a,l8 UB]
  have hN0sq_ne:(N0sq:ℂ)≠0:=by exact_mod_cast hN0sq_pos.ne'
  have hN0_sq':(N0:ℂ) ^ 2=(N0sq:ℂ):=by rw [sq,hN0_sq]
  have hs2_sq':(s2:ℂ) ^ 2=2:=by rw [sq,hs2_sq]
  have hA0s:A0*star A0=2*(UB*star UB)/(N0sq:ℂ):=by
    dsimp [A0];simp only [Complex.star_def,map_div₀,map_mul,Complex.conj_conj,Complex.conj_ofReal]
    simp only [<-Complex.star_def];field_simp [hN0_ne,hN0sq_ne];rw [hN0_sq',hs2_sq'];ring
  have hB0s:B0*star B0=(a*star a)/(2*(N0sq:ℂ)):=by
    dsimp [B0];simp only [Complex.star_def,map_div₀,map_neg,map_mul,Complex.conj_conj,Complex.conj_ofReal]
    simp only [<-Complex.star_def];field_simp [hN0_ne,hs2_ne,hN0sq_ne];rw [hN0_sq',hs2_sq'];ring
  have hAB:A0*star B0+B0*star A0=-(a*star UB+UB*star a)/(N0sq:ℂ):=by
    dsimp [A0,B0];simp only [Complex.star_def,map_div₀,map_neg,map_mul,Complex.conj_conj,Complex.conj_ofReal]
    simp only [<-Complex.star_def];field_simp [hN0_ne,hs2_ne,hN0sq_ne];rw [hN0_sq'];ring
  rw [ab7]
  by_cases h0:δ=0
  . rw [if_pos h0,if_pos h0,hA0s,hB0s];field_simp [hN0sq_ne];rw [hN0sq_C];ring
  . rw [if_neg h0,if_neg h0,hAB,hB0s];field_simp [hN0sq_ne];linear_combination heq0C
private lemma V2 (z0 z1 z2 A0 B0:ℂ)
    (hz0:z0*star z0=1) (hz1:z1*star z1=1) (hz2:z2*star z2=1)
    (r:Fin 5) (hr:r≠0) (δ:ZMod 3×ZMod 3) :
    let a:ℂ:=z0+2*z1+2*z2+4;let u1:ℂ:=z0+2*z1 - z2 - 2
    let u2:ℂ:=z0 - z1+2*z2 - 2;let u3:ℂ:=z0 - z1 - z2+1
    (∑ d:ZMod 3×ZMod 3,l3 a u1 u2 u3 A0 B0 r d*star (l3 a u1 u2 u3 A0 B0 r (d - δ))) =
      if δ=0 then 1 else 0:=by
  intro a u1 u2 u3
  have hw3:c6 ^ 3=1:=by linear_combination L7
  have hf3:((3:Fin 5):ℕ)=3:=rfl;have hf4:((4:Fin 5):ℕ)=4:=rfl
  have hconv1:∀ δ':ZMod 3×ZMod 3,
      (∑ d:ZMod 3×ZMod 3,l3 a u1 u2 u3 A0 B0 1 d*star (l3 a u1 u2 u3 A0 B0 1 (d - δ'))) =
        if δ'=0 then 1 else 0:=fun δ'=>by
    have hg1:∀ d:ZMod 3×ZMod 3,l3 a u1 u2 u3 A0 B0 1 d =
        match (i3 d).1 with | 0=>a/9 | 1=>u1/9 | 2=>u2/9 | _=>u3/9:=fun ⟨x,y⟩=>by
      rcases e6 x with rfl | rfl | rfl <;> rcases e6 y with rfl | rfl | rfl <;>
        simp only [l3,l0,s6,i3,mul_zero,mul_one,ab5,neg_zero,ab3,ab4,
          Q7,Q8,W5,T4,↓reduceIte,and_self,and_false,false_and,Fin.val_zero,Fin.val_one,
          Fin.val_two,hf3,hf4,L8,S4,S5,one_mul] <;>
        first | rfl | linear_combination (u2/9)*hw3 | linear_combination (u3/9)*hw3 | ring
    simp_rw [hg1];exact ab6 z0 z1 z2 hz0 hz1 hz2 δ'
  have hvia:∀ (r':Fin 5) (L:(ZMod 3×ZMod 3) ≃ (ZMod 3×ZMod 3)),
      (∀ d,L (d - δ)=L d - L δ)->L 0=0 ->
      (∀ d,l3 a u1 u2 u3 A0 B0 r' d=l3 a u1 u2 u3 A0 B0 1 (L d)) ->
      (∑ d:ZMod 3×ZMod 3,l3 a u1 u2 u3 A0 B0 r' d*star (l3 a u1 u2 u3 A0 B0 r' (d - δ))) =
        if δ=0 then 1 else 0:=fun r' L hsub h0 hG=>by
    have hsum:(∑ d:ZMod 3×ZMod 3,l3 a u1 u2 u3 A0 B0 r' d*star (l3 a u1 u2 u3 A0 B0 r' (d - δ))) =
        ∑ d:ZMod 3×ZMod 3,l3 a u1 u2 u3 A0 B0 1 d*star (l3 a u1 u2 u3 A0 B0 1 (d - L δ)) :=
      Fintype.sum_equiv L _ _ fun d=>by rw [hG d,hG (d - δ),hsub]
    rw [hsum,hconv1 (L δ)]
    simp [show (L δ=0)↔(δ=0) from ⟨fun h=>L.injective (h.trans h0.symm),fun h=>h ▸ h0⟩]
  let sw:(ZMod 3×ZMod 3) ≃ (ZMod 3×ZMod 3):=Equiv.prodComm _ _
  let lin3:(ZMod 3×ZMod 3) ≃ (ZMod 3×ZMod 3) :=
    ⟨fun p=>(p.1+p.2,p.1 - p.2),fun p=>(2*(p.1+p.2),2*(p.1 - p.2)),
     fun ⟨x,y⟩=>Prod.ext (by dsimp;linear_combination x*q4) (by dsimp;linear_combination y*q4),
     fun ⟨x,y⟩=>Prod.ext (by dsimp;linear_combination x*q4) (by dsimp;linear_combination y*q4)⟩
  let lin4:(ZMod 3×ZMod 3) ≃ (ZMod 3×ZMod 3):=lin3.trans sw
  fin_cases r
  . exact absurd rfl hr
  . exact hconv1 δ
  . rw [show (⟨2,by decide⟩:Fin 5)=2 by rfl]
    refine hvia 2 sw (fun _=>rfl) rfl fun ⟨x,y⟩=>?_
    rcases e6 x with rfl | rfl | rfl <;> rcases e6 y with rfl | rfl | rfl <;>
      simp only [l3,l0,s6,i3,sw,Equiv.prodComm_apply,Prod.swap_prod_mk,mul_zero,mul_one,
        ab5,neg_zero,ab3,ab4,Q7,Q8,W5,T4,↓reduceIte,and_self,and_false,false_and,
        Fin.val_zero,Fin.val_one,Fin.val_two,hf3,hf4]
  . rw [show (⟨3,by decide⟩:Fin 5)=3 by rfl]
    refine hvia 3 lin3 (fun ⟨x,y⟩=>by rcases δ with ⟨dx,dy⟩;ext <;> dsimp [lin3] <;> ring) (by simp [lin3]) fun ⟨x,y⟩=>?_
    rcases e6 x with rfl | rfl | rfl <;> rcases e6 y with rfl | rfl | rfl <;>
      simp only [l3,l0,s6,i3,lin3,Equiv.coe_fn_mk,add_zero,zero_add,sub_zero,
        ad7,ad8,ad9,ae0,ae1,ae2,ae3,ae4,ae5,ae6,
        mul_zero,mul_one,ab5,neg_zero,ab3,ab4,Q7,Q8,W5,T4,↓reduceIte,
        and_self,and_false,false_and,Fin.val_zero,Fin.val_one,Fin.val_two,hf3,hf4]
  . rw [show (⟨4,by decide⟩:Fin 5)=4 by rfl]
    refine hvia 4 lin4 (fun ⟨x,y⟩=>by rcases δ with ⟨dx,dy⟩;ext <;> dsimp [lin4,lin3,sw] <;> ring) (by simp [lin4,lin3,sw]) fun ⟨x,y⟩=>?_
    rcases e6 x with rfl | rfl | rfl <;> rcases e6 y with rfl | rfl | rfl <;>
      simp only [l3,l0,s6,i3,lin4,lin3,sw,Equiv.trans_apply,Equiv.prodComm_apply,
        Prod.swap_prod_mk,Equiv.coe_fn_mk,add_zero,zero_add,sub_zero,ad7,ad8,ad9,ae0,
        ae1,ae2,ae3,ae4,ae5,ae6,mul_zero,mul_one,ab5,neg_zero,ab3,ab4,
        Q7,Q8,W5,T4,↓reduceIte,and_self,and_false,false_and,Fin.val_zero,Fin.val_one,Fin.val_two,hf3,hf4]
private lemma W8 (a u1 u2 u3:ℂ) (N0 s2:ℝ)
    (hN0_ne:(N0:ℂ)≠0) (hs2_sq:(s2:ℂ)*(s2:ℂ)=2) (hs2_ne:(s2:ℂ)≠0)
    (heq12:(a*star a).re+4*(star c6*u1*star u2).re+4*(u3*star u3).re=0)
    (heq13:(a*star a).re+4*((star c6*u1+u2)*star u3).re=0)
    (r1 r2:Fin 5) (hrne:r1≠r2) :
    let UB:ℂ:=u1+c6*(u2+2*u3)
    let A0:ℂ:=(s2:ℂ)*star UB/(N0:ℂ);let B0:ℂ:=-(star a)/((s2:ℂ)*(N0:ℂ))
    (∑ d:ZMod 3×ZMod 3,s6 a u1 u2 u3 A0 B0 r1 d*star (s6 a u1 u2 u3 A0 B0 r2 d))=0:=by
  intro UB A0 B0
  have hs2_sq':(s2:ℂ) ^ 2=2:=by rw [sq,hs2_sq]
  have hf3:((3:Fin 5):ℕ)=3:=rfl;have hf4:((4:Fin 5):ℕ)=4:=rfl
  have heq12C:a*star a+2*(star c6*u1*star u2+c6*u2*star u1)+4*(u3*star u3)=0:=by
    rw [show c6*u2*star u1=star (star c6*u1*star u2) by simp [mul_comm,mul_left_comm],
      v5,<-l8 a,<-l8 u3]
    exact_mod_cast (by linarith [heq12]:(a*star a).re+2*(2*(star c6*u1*star u2).re)+4*(u3*star u3).re=0)
  have heq13C:a*star a+2*((star c6*u1+u2)*star u3+u3*(c6*star u1+star u2))=0:=by
    rw [show u3*(c6*star u1+star u2)=star ((star c6*u1+u2)*star u3) by simp [mul_add];ring,
      v5,<-l8 a]
    exact_mod_cast (by linarith [heq13]:(a*star a).re+2*(2*((star c6*u1+u2)*star u3).re)=0)
  have hlt:∀ r1' r2':Fin 5,r1'.1 < r2'.1 ->
      (∑ d:ZMod 3×ZMod 3,s6 a u1 u2 u3 A0 B0 r1' d*star (s6 a u1 u2 u3 A0 B0 r2' d))=0:=by
    intro r1' r2' hlt';fin_cases r1' <;> fin_cases r2'
    all_goals try (exfalso;revert hlt';decide)
    all_goals
      simp only [Fintype.sum_prod_type,I2,s6,i3,Q7,Q8,W5,T4,
        show (1:Fin 5)≠0 by decide,show (2:Fin 5)≠0 by decide,show (3:Fin 5)≠0 by decide,
        show (4:Fin 5)≠0 by decide,Fin.val_zero,Fin.val_one,Fin.val_two,hf3,hf4,↓reduceIte,
        and_self,and_false,false_and]
      first
      | (dsimp only [A0,B0,UB];simp only [Complex.star_def,map_div₀,map_add,map_mul,map_neg,map_ofNat,
          Complex.conj_conj,Complex.conj_ofReal];simp only [<-Complex.star_def];field_simp [hN0_ne,hs2_ne];rw [hs2_sq'];ring)
      | (simp only [Complex.star_def,map_div₀,map_mul,map_ofNat];simp only [<-Complex.star_def]
         have h1:=C0
         linear_combination (1/81:ℂ)*heq12C+(4/81:ℂ)*(u3*star u3)*(h1 - 1))
      | (simp only [Complex.star_def,map_div₀,map_mul,map_ofNat];simp only [<-Complex.star_def]
         have h1:=C0
         linear_combination (1/81:ℂ)*heq13C+(2/81:ℂ)*(u2*star u3+u3*star u2)*(h1 - 1))
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hrne) with h | h
  . exact hlt r1 r2 h
  . have hconj:star (∑ d:ZMod 3×ZMod 3,s6 a u1 u2 u3 A0 B0 r2 d*star (s6 a u1 u2 u3 A0 B0 r1 d)) =
        ∑ d:ZMod 3×ZMod 3,s6 a u1 u2 u3 A0 B0 r1 d*star (s6 a u1 u2 u3 A0 B0 r2 d):=by
      simp [map_sum,mul_comm]
    rw [<-hconj,hlt r2 r1 h,star_zero]
private def ah8:((ZMod 3×ZMod 3)×(ZMod 3×ZMod 3)) ≃ ((ZMod 3×ZMod 3)×(ZMod 3×ZMod 3)) where
  toFun:=fun ⟨⟨x1,y1⟩,⟨x2,y2⟩⟩=>((x1+x2,y1+y2),(x1 - x2,y1 - y2))
  invFun:=fun ⟨⟨sx,sy⟩,⟨dx,dy⟩⟩=>((2*(sx+dx),2*(sy+dy)),(2*(sx - dx),2*(sy - dy)))
  left_inv:=fun ⟨⟨x1,y1⟩,⟨x2,y2⟩⟩ =>
    Prod.ext (Prod.ext (by dsimp;linear_combination x1*q4) (by dsimp;linear_combination y1*q4))
             (Prod.ext (by dsimp;linear_combination x2*q4) (by dsimp;linear_combination y2*q4))
  right_inv:=fun ⟨⟨x1,y1⟩,⟨x2,y2⟩⟩ =>
    Prod.ext (Prod.ext (by dsimp;linear_combination x1*q4) (by dsimp;linear_combination y1*q4))
             (Prod.ext (by dsimp;linear_combination x2*q4) (by dsimp;linear_combination y2*q4))
theorem aa0:HasOBSU 9:=by
  obtain ⟨z0,z1,z2,hz0,hz1,hz2,ha_ne,heq0,heq12,heq13⟩:=N5
  set a:ℂ:=z0+2*z1+2*z2+4;set u1:ℂ:=z0+2*z1 - z2 - 2
  set u2:ℂ:=z0 - z1+2*z2 - 2;set u3:ℂ:=z0 - z1 - z2+1
  set UB:ℂ:=u1+c6*(u2+2*u3)
  have ha_pos:0 < (a*star a).re:=by
    rw [show (a*star a).re=a.re ^ 2+a.im ^ 2 by simp [Complex.mul_re];ring]
    by_contra hle;push_neg at hle
    exact ha_ne (Complex.ext (by simp only [Complex.zero_re];nlinarith) (by simp only [Complex.zero_im];nlinarith))
  have hUB_nn:0≤(UB*star UB).re:=by
    rw [show (UB*star UB).re=UB.re ^ 2+UB.im ^ 2 by simp [Complex.mul_re];ring];positivity
  set N0sq:ℝ:=2*(UB*star UB).re+4*(a*star a).re
  have hN0sq_pos:0 < N0sq:=by change 0 < 2*(UB*star UB).re+4*(a*star a).re;linarith
  set N0:ℝ:=Real.sqrt N0sq
  have hN0_sq:(N0:ℂ)*(N0:ℂ)=(N0sq:ℂ):=by norm_cast;exact Real.mul_self_sqrt hN0sq_pos.le
  have hN0_ne:(N0:ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr hN0sq_pos).ne'
  set s2:ℝ:=Real.sqrt 2
  have hs2_sq:(s2:ℂ)*(s2:ℂ)=2:=by norm_cast;exact Real.mul_self_sqrt (by norm_num)
  have hs2_ne:(s2:ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num:(0:ℝ) < 2)).ne'
  let A0:ℂ:=(s2:ℂ)*star UB/(N0:ℂ);let B0:ℂ:=-(star a)/((s2:ℂ)*(N0:ℂ))
  let f:=s6 a u1 u2 u3 A0 B0;let g:=l3 a u1 u2 u3 A0 B0
  let M:(Fin 5×ZMod 3×ZMod 3)->SquareMatrix 9:=fun ⟨r,ca,cb⟩ =>
    Matrix.of fun i j=>z9 (ca*((e9 i).1+(e9 j).1)+cb*((e9 i).2+(e9 j).2)+l0 r (e9 i+e9 j))*f r (e9 i - e9 j)
  refine ⟨Fin 5×ZMod 3×ZMod 3,inferInstance,by decide,M,?_,?_,?_⟩
  . intro ⟨r,ca,cb⟩;ext i j;simp only [Matrix.transpose_apply,M,Matrix.of_apply]
    have hf_even:∀ d,f r (-d)=f r d:=fun d=>by dsimp only [f,s6];rw [Z8]
    rw [show e9 j - e9 i=-(e9 i - e9 j) by ring,hf_even,add_comm (e9 j).1,add_comm (e9 j).2,add_comm (e9 j) (e9 i)]
  . have hconv:∀ (r:Fin 5) (δ:ZMod 3×ZMod 3),(∑ d:ZMod 3×ZMod 3,g r d*star (g r (d - δ)))=if δ=0 then 1 else 0:=fun r δ=>by
      by_cases hr0:r=0
      . subst hr0;exact Z9 a u1 u2 u3 UB N0sq N0 s2 hN0sq_pos hN0_sq hN0_ne hs2_sq hs2_ne rfl heq0 δ
      . exact V2 z0 z1 z2 A0 B0 hz0 hz1 hz2 r hr0 δ
    intro ⟨r,ca,cb⟩;rw [Matrix.mem_unitaryGroup_iff];ext i j
    simp only [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,M,Matrix.of_apply]
    let dp:(ZMod 3×ZMod 3)->ℂ:=fun p=>z9 (ca*p.1+cb*p.2 - l0 r p)
    have hfact:∀ p1 p2:ZMod 3×ZMod 3,
        z9 (ca*(p1.1+p2.1)+cb*(p1.2+p2.2)+l0 r (p1+p2))*f r (p1 - p2)=dp p1*dp p2*g r (p1 - p2):=fun p1 p2=>by
      dsimp only [dp,g,l3];rw [<-mul_assoc,<-L9,<-L9,Y5];congr 2;ring
    simp_rw [hfact]
    have hterm:∀ l:Fin 9,dp (e9 i)*dp (e9 l)*g r (e9 i - e9 l)*star (dp (e9 j)*dp (e9 l)*g r (e9 j - e9 l)) =
        dp (e9 i)*star (dp (e9 j))*(g r (e9 i - e9 l)*star (g r (e9 j - e9 l))):=fun l=>by
      have hdp1:dp (e9 l)*star (dp (e9 l))=1:=O0 _
      simp only [star_mul'];linear_combination dp (e9 i)*star (dp (e9 j))*(g r (e9 i - e9 l)*star (g r (e9 j - e9 l)))*hdp1
    simp_rw [hterm,<-Finset.mul_sum]
    have hsum_e:(∑ l:Fin 9,g r (e9 i - e9 l)*star (g r (e9 j - e9 l))) =
        ∑ d:ZMod 3×ZMod 3,g r d*star (g r (d - (e9 i - e9 j))) :=
      Fintype.sum_equiv (e9.trans (Equiv.subLeft (e9 i))) _ _ fun l=>by
        change g r (e9 i - e9 l)*star (g r (e9 j - e9 l))=g r (e9 i - e9 l)*star (g r ((e9 i - e9 l) - (e9 i - e9 j)))
        rw [show e9 j - e9 l=(e9 i - e9 l) - (e9 i - e9 j) by ring]
    rw [hsum_e,hconv r (e9 i - e9 j)]
    by_cases hij:i=j
    . subst hij;rw [if_pos rfl,if_pos (sub_self _),mul_one];exact O0 _
    . simp [hij,sub_ne_zero.mpr (e9.injective.ne hij)]
  . intro ⟨r1,a1,b1⟩ ⟨r2,a2,b2⟩ heqne;rw [a3];simp only [M,Matrix.of_apply]
    let sdEquiv:(Fin 9×Fin 9) ≃ ((ZMod 3×ZMod 3)×(ZMod 3×ZMod 3)):=(Equiv.prodCongr e9 e9).trans ah8
    have htr:(∑ i:Fin 9,∑ j:Fin 9,
        z9 (a1*((e9 i).1+(e9 j).1)+b1*((e9 i).2+(e9 j).2)+l0 r1 (e9 i+e9 j))*f r1 (e9 i - e9 j) *
        star (z9 (a2*((e9 i).1+(e9 j).1)+b2*((e9 i).2+(e9 j).2)+l0 r2 (e9 i+e9 j))*f r2 (e9 i - e9 j))) =
        (∑ s:ZMod 3×ZMod 3,z9 ((a1 - a2)*s.1+(b1 - b2)*s.2+l0 r1 s - l0 r2 s)) *
        (∑ d:ZMod 3×ZMod 3,f r1 d*star (f r2 d)):=by
      rw [<-Fintype.sum_prod_type']
      rw [Fintype.sum_equiv sdEquiv _ (fun ⟨s,d⟩ =>
        z9 ((a1 - a2)*s.1+(b1 - b2)*s.2+l0 r1 s - l0 r2 s)*(f r1 d*star (f r2 d)))]
      . rw [Fintype.sum_prod_type,Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _=>(Finset.mul_sum _ _ _).symm
      . intro ⟨i,j⟩
        have hsd:sdEquiv (i,j)=(e9 i+e9 j,e9 i - e9 j):=rfl
        rw [hsd];simp only [star_mul',Y7]
        have hph:z9 (a1*((e9 i).1+(e9 j).1)+b1*((e9 i).2+(e9 j).2)+l0 r1 (e9 i+e9 j)) *
            z9 (-(a2*((e9 i).1+(e9 j).1)+b2*((e9 i).2+(e9 j).2)+l0 r2 (e9 i+e9 j))) =
            z9 ((a1 - a2)*(e9 i+e9 j).1+(b1 - b2)*(e9 i+e9 j).2+l0 r1 (e9 i+e9 j) - l0 r2 (e9 i+e9 j)):=by
          rw [<-L9];congr 1;simp [Prod.fst_add,Prod.snd_add];ring
        rw [<-hph];ring
    rw [htr]
    by_cases hr:r1=r2
    . subst hr
      have hab:a1≠a2\/b1≠b2:=by by_contra h;push_neg at h;exact heqne (by simp [h.1,h.2])
      have hchar:(∑ s:ZMod 3×ZMod 3,z9 ((a1 - a2)*s.1+(b1 - b2)*s.2+l0 r1 s - l0 r1 s))=0:=by
        simp only [add_sub_cancel_right];rw [Fintype.sum_prod_type]
        simp_rw [L9,<-Finset.mul_sum,<-Finset.sum_mul,W6]
        rcases hab with ha | hb
        . simp [sub_ne_zero.mpr ha]
        . simp [sub_ne_zero.mpr hb]
      rw [hchar,zero_mul]
    . rw [W8 a u1 u2 u3 N0 s2 hN0_ne hs2_sq hs2_ne heq12 heq13 r1 r2 hr,mul_zero]
theorem S6 (u:ℕ):HasOBSU (4*u+1):=by
  by_cases hu:u=2
  . subst hu;exact aa0
  . exact L6 u hu
end Mod4Eq1
section QpChirp
open Complex Finset
private lemma mL {a b c:ℝ} (h:a <= b) (hc:0 <= c):c*a <= c*b:=mul_le_mul_of_nonneg_left h hc
private lemma mR {a b c:ℝ} (h:a <= b) (hc:0 <= c):a*c <= b*c:=mul_le_mul_of_nonneg_right h hc
private lemma dR {a b c:ℝ} (h:a <= b) (hc:0 <= c):a/c <= b/c:=div_le_div_of_nonneg_right h hc
private lemma reN {z:ℂ} {b:ℝ} (h:‖z‖ <= b):|z.re| <= b:=(abs_re_le_norm z).trans h
private lemma imN {z:ℂ} {b:ℝ} (h:‖z‖ <= b):|z.im| <= b:=(abs_im_le_norm z).trans h
private lemma C1 (x:ℝ):‖(x:ℂ)‖=|x|:=by rw [Complex.norm_real,Real.norm_eq_abs]
private lemma T5 {a b c:ℂ} {e1 e2:ℝ} (h1:‖a - b‖ <= e1) (h2:‖b - c‖ <= e2):‖a - c‖ <= e1+e2:=by
 rw [show a - c=(a - b)+(b - c) by ring];exact (norm_add_le _ _).trans (add_le_add h1 h2)
private lemma ab8 {a b c e1 e2:ℝ} (h1:|a - b| <= e1) (h2:|b - c| <= e2):|a - c| <= e1+e2:=(abs_sub_le a b c).trans (add_le_add h1 h2)
private lemma ab9 {ι:Type*} {s:Finset ι} {f:ι -> ℂ} {B:ℝ} (h:∀ i ∈ s,‖f i‖ <= B) :
    ‖∑ i ∈ s,f i‖ <= (s.card:ℝ)*B:=(norm_sum_le _ _).trans ((sum_le_sum h).trans (by simp))
private lemma ac0 {ι:Type*} {s:Finset ι} {f g:ι -> ℂ} {B:ℝ} (h:∀ i ∈ s,‖f i - g i‖ <= B) :
    ‖∑ i ∈ s,f i - ∑ i ∈ s,g i‖ <= (s.card:ℝ)*B:=by rw [<- sum_sub_distrib];exact ab9 h
private lemma aj9 {m:ℕ} {M u:Fin m -> ℝ} {B D:ℝ} (hM:∑ j,|M j| <= B) (hu:∀ j,|u j| <= D) (hD:0 <= D) :
    |∑ j,M j*u j| <= B*D:=by
 calc _ <= ∑ j,|M j*u j|:=abs_sum_le_sum_abs _ _
   _ <= ∑ j,|M j| * D:=sum_le_sum fun j _=>by rw [abs_mul];exact mL (hu j) (abs_nonneg _)
   _=(∑ j,|M j|)*D:=(sum_mul _ _ _).symm
   _ <= B*D:=mR hM hD
private lemma al2 (x:ℝ) (hx0:0 <= x) (n:ℕ) :
    |Real.arctan x - ∑ k ∈ range n,(-1:ℝ) ^ k*x ^ (2*k+1)/(2*k+1:ℝ)| <= x ^ (2*n+1)/(2*n+1:ℝ):=by
 let g (t:ℝ):=Real.arctan t - ∑ k ∈ range n,(-1:ℝ) ^ k*t ^ (2*k+1)/(2*k+1:ℝ)
 have hpd:∀ (k:ℕ) (t:ℝ),HasDerivAt (fun s:ℝ=>s ^ (2*k+1)/(2*k+1:ℝ)) (t ^ (2*k)) t:=fun k t=>by
  have hp:HasDerivAt (fun s:ℝ=>s ^ (2*k+1)) ((2*k+1:ℕ)*t ^ (2*k)) t:=by simpa using hasDerivAt_pow (2*k+1) t
  have h1:=hp.div_const (2*(k:ℝ)+1);have hne:(2*(k:ℝ)+1)≠0:=by positivity
  rwa [show ((2*k+1:ℕ)*t ^ (2*k))/(2*(k:ℝ)+1)=t ^ (2*k) by push_cast;field_simp] at h1
 have hgd:∀ t:ℝ,HasDerivAt g ((-1:ℝ) ^ n*t ^ (2*n)/(1+t ^ 2)) t:=fun t=>by
  have hs:HasDerivAt (fun s=>∑ k ∈ range n,(-1:ℝ) ^ k*s ^ (2*k+1)/(2*k+1:ℝ)) (∑ k ∈ range n,(-1:ℝ) ^ k*t ^ (2*k)) t :=
   HasDerivAt.fun_sum fun k _=>by simpa [mul_div_assoc] using (hpd k t).const_mul ((-1:ℝ) ^ k)
  have hdiff:=(Real.hasDerivAt_arctan t).sub hs;have hpos:(1+t ^ 2:ℝ)≠0:=by positivity
  have hpow:∀ k:ℕ,(-1:ℝ) ^ k*t ^ (2*k)=(-t ^ 2) ^ k:=fun k=>by rw [show (-t ^ 2:ℝ)=(-1)*t ^ 2 by ring,mul_pow,pow_mul]
  have hgeom:(∑ k ∈ range n,(-1:ℝ) ^ k*t ^ (2*k))*(1+t ^ 2)=1 - (-1:ℝ) ^ n*t ^ (2*n):=by
   simp_rw [hpow];have hgs:=geom_sum_mul (-t ^ 2) n
   linarith [show (∑ k ∈ range n,(-t ^ 2) ^ k)*((-t ^ 2) - 1)=-((∑ k ∈ range n,(-t ^ 2) ^ k)*(1+t ^ 2)) by ring]
  rwa [show 1/(1+t ^ 2) - ∑ k ∈ range n,(-1:ℝ) ^ k*t ^ (2*k)=(-1:ℝ) ^ n*t ^ (2*n)/(1+t ^ 2) from
   (eq_div_iff hpos).mpr (by rw [sub_mul,div_mul_cancel₀ _ hpos];linear_combination -hgeom)] at hdiff
 let h (t:ℝ):=t ^ (2*n+1)/(2*n+1:ℝ)
 have hm:∀ s:ℝ,|s| = 1 -> s*g x <= h x:=fun s hs=>by
  have hd:∀ t:ℝ,HasDerivAt (fun u=>h u - s*g u) (t ^ (2*n) - s*((-1:ℝ) ^ n*t ^ (2*n)/(1+t ^ 2))) t :=
   fun t=>(hpd n t).sub ((hgd t).const_mul s)
  have hmo:MonotoneOn (fun u=>h u - s*g u) (Set.Icc 0 x):=by
   refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) (fun t _=>(hd t).continuousAt.continuousWithinAt)
    (fun t _=>(hd t).differentiableAt.differentiableWithinAt) fun t _=>?_
   rw [(hd t).deriv]
   have htn:0 <= t ^ (2*n):=by rw [show t ^ (2*n)=(t ^ n) ^ 2 by ring];exact sq_nonneg _
   have ha:|s*((-1:ℝ) ^ n*t ^ (2*n)/(1+t ^ 2))| <= t ^ (2*n):=by
    rw [abs_mul,hs,one_mul,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg htn,abs_of_pos (by positivity)]
    exact (div_le_div_of_nonneg_left htn (by positivity) (by nlinarith:(1:ℝ) <= 1+t ^ 2)).trans (by rw [div_one])
   linarith [(abs_le.mp ha).2]
  have h0x:=hmo (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  have hg0:g 0=0:=by simp only [g,Real.arctan_zero,zero_sub,neg_eq_zero];exact sum_eq_zero fun k _=>by simp [zero_pow (Nat.succ_ne_zero _)]
  have hh0:h 0=0:=by simp [h,zero_pow (Nat.succ_ne_zero _)]
  simp only [hh0,hg0,mul_zero,sub_zero] at h0x;linarith
 exact abs_le.mpr ⟨by linarith [hm (-1) (by norm_num)],by linarith [hm 1 (by norm_num)]⟩
lemma R0 :
    |Real.pi - (31415926535897932384626:ℝ)/10 ^ 22| <= (1:ℝ)/10 ^ 21:=by
 have h1:Real.arctan (1/5:ℝ)+Real.arctan (1/5:ℝ)=Real.arctan (5/12:ℝ):=by rw [Real.arctan_add (by norm_num)];norm_num
 have h2:Real.arctan (5/12:ℝ)+Real.arctan (5/12:ℝ)=Real.arctan (120/119:ℝ):=by rw [Real.arctan_add (by norm_num)];norm_num
 have h3:Real.arctan (120/119:ℝ)+Real.arctan (-(1/239:ℝ))=Real.arctan 1:=by rw [Real.arctan_add (by norm_num)];norm_num
 rw [Real.arctan_one,Real.arctan_neg] at h3
 have h5:=al2 (1/5:ℝ) (by norm_num) 16;have h239:=al2 (1/239:ℝ) (by norm_num) 5
 simp only [sum_range_succ,sum_range_zero] at h5 h239;norm_num at h5 h239;rw [abs_le] at h5 h239 ⊢;constructor <;> linarith
def c7:ℤ:=10000000000000000000000
private abbrev S22:=c7
private def piS:ℤ:=31415926535897932384626
private def ac1:ℤ:=20000000000000000000000
private def S12:ℤ:=1000000000000
private abbrev E10:ℤ:=10000000000
private abbrev E11:ℤ:=100000000000
private abbrev E14:ℤ:=100000000000000
private noncomputable abbrev cis (a:ℝ):ℂ:=⟨Real.cos a,Real.sin a⟩
private noncomputable abbrev ac2 (a:ℝ):ℂ:=⟨-Real.sin a,Real.cos a⟩
private abbrev zE (p:ℕ) [NeZero p]:Finset (ZMod p):=univ.erase 0
private abbrev Hm (p:ℕ):=Fin ((p - 1)/2)
private def cMS (S:ℤ) (a b:ℤ×ℤ):ℤ×ℤ:=((a.1*b.1 - a.2*b.2)/S,(a.1*b.2+a.2*b.1)/S)
private def ak0 (S:ℤ) (a b:ℤ×ℤ):ℤ×ℤ:=((a.1*b.1+a.2*b.2)/S,(a.2*b.1 - a.1*b.2)/S)
private noncomputable def o2 (S:ℤ) (cs:ℤ×ℤ):ℂ:=⟨(cs.1:ℝ)/(S:ℝ),(cs.2:ℝ)/(S:ℝ)⟩
private abbrev cM:=cMS S22
private abbrev cMC:=ak0 S22
private abbrev ah9:=cMS S12
private abbrev G4:=ak0 S12
private noncomputable abbrev toC:=o2 S22
private noncomputable abbrev i4:=o2 S12
private lemma T6 (a d:ℤ) (hd:0 < d):|((a/d:ℤ):ℝ) - (a:ℝ)/d| <= 1:=by
 have hcast:(a:ℝ)=(d:ℝ)*((a/d:ℤ):ℝ)+((a % d:ℤ):ℝ):=by exact_mod_cast (Int.mul_ediv_add_emod a d).symm
 have hdpos:(0:ℝ) < d:=by exact_mod_cast hd
 rw [show ((a/d:ℤ):ℝ) - (a:ℝ)/d=-((a % d:ℤ):ℝ)/d by rw [hcast];field_simp;ring,
  abs_div,abs_neg,abs_of_nonneg (by exact_mod_cast Int.emod_nonneg a (ne_of_gt hd)),abs_of_pos hdpos,div_le_one hdpos]
 exact_mod_cast le_of_lt (Int.emod_lt_of_pos a hd)
private lemma W9 {S d:ℤ} (hS:0 < S) (hd:0 < d) (a b:ℤ) :
    ‖o2 S (a/d,b/d) - ⟨(a:ℝ)/((d:ℝ)*S),(b:ℝ)/((d:ℝ)*S)⟩‖ <= 2/(S:ℝ):=by
 have hSp:(0:ℝ) < S:=by exact_mod_cast hS
 have hdp:(0:ℝ) < d:=by exact_mod_cast hd
 have hre:(o2 S (a/d,b/d) - ⟨(a:ℝ)/((d:ℝ)*S),(b:ℝ)/((d:ℝ)*S)⟩).re=(((a/d:ℤ):ℝ) - (a:ℝ)/d)/S:=by simp only [o2,sub_re];field_simp
 have him:(o2 S (a/d,b/d) - ⟨(a:ℝ)/((d:ℝ)*S),(b:ℝ)/((d:ℝ)*S)⟩).im=(((b/d:ℤ):ℝ) - (b:ℝ)/d)/S:=by simp only [o2,sub_im];field_simp
 calc _ <= |_| + |_|:=norm_le_abs_re_add_abs_im _
   _ <= 1/(S:ℝ)+1/(S:ℝ):=by rw [hre,him,abs_div,abs_div,abs_of_pos hSp];exact add_le_add (dR (T6 a d hd) (le_of_lt hSp)) (dR (T6 b d hd) (le_of_lt hSp))
   _=2/(S:ℝ):=by ring
private lemma af5 (a a' b b':ℂ):‖a*b - a' * b'‖ <= ‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖:=by
 rw [show a*b - a' * b'=(a - a')*b+a' * (b - b') by ring];exact (norm_add_le _ _).trans (by rw [norm_mul,norm_mul])
private lemma X0 {a a' b b':ℂ} {ea nb na' eb:ℝ} (ha:‖a - a'‖ <= ea) (hb:‖b‖ <= nb) (ha':‖a'‖ <= na') (hbd:‖b - b'‖ <= eb) :
    ‖a*star b - a' * star b'‖ <= ea*nb+na' * eb:=by
 have h:=af5 a a' (star b) (star b');rw [<- star_sub,norm_star,norm_star] at h
 exact h.trans (add_le_add (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)) (mul_le_mul ha' hbd (norm_nonneg _) ((norm_nonneg _).trans ha')))
private lemma am0 {S:ℤ} (hS:0 < S) (a b:ℤ×ℤ):‖o2 S (cMS S a b) - o2 S a*o2 S b‖ <= 2/(S:ℝ):=by
 rw [show o2 S a*o2 S b=⟨((a.1*b.1 - a.2*b.2:ℤ):ℝ)/((S:ℝ)*S),((a.1*b.2+a.2*b.1:ℤ):ℝ)/((S:ℝ)*S)⟩ by
  apply Complex.ext <;> (simp only [o2,mul_re,mul_im];push_cast;ring)]
 exact W9 hS hS _ _
private lemma ak1 {S:ℤ} (hS:0 < S) (a b:ℤ×ℤ):‖o2 S (ak0 S a b) - o2 S a*star (o2 S b)‖ <= 2/(S:ℝ):=by
 rw [show o2 S a*star (o2 S b)=⟨((a.1*b.1+a.2*b.2:ℤ):ℝ)/((S:ℝ)*S),((a.2*b.1 - a.1*b.2:ℤ):ℝ)/((S:ℝ)*S)⟩ by
  apply Complex.ext <;> (simp only [o2,star_def,mul_re,mul_im,conj_re,conj_im];push_cast;ring)]
 exact W9 hS hS _ _
private lemma am1 {S:ℤ} (hS:0 < S) {a b:ℤ×ℤ} {A B:ℂ} {ea eb nA nB:ℝ}
    (hA:‖o2 S a - A‖ <= ea) (hB:‖o2 S b - B‖ <= eb) (hnA:‖A‖ <= nA) (hnB:‖B‖ <= nB) :
    ‖o2 S (cMS S a b) - A*B‖ <= 2/(S:ℝ)+(ea*(nB+eb)+nA*eb) :=
 T5 (am0 hS a b) ((af5 _ _ _ _).trans (add_le_add (mul_le_mul hA ((norm_le_insert' _ _).trans (add_le_add hnB hB)) (norm_nonneg _) ((norm_nonneg _).trans hA)) (mul_le_mul hnA hB (norm_nonneg _) ((norm_nonneg _).trans hnA))))
private lemma T7 {S:ℤ} (hS:0 < S) {a b:ℤ×ℤ} {A B:ℂ} {ea eb nA nB:ℝ}
    (hA:‖o2 S a - A‖ <= ea) (hB:‖o2 S b - B‖ <= eb) (hnA:‖A‖ <= nA) (hnB:‖B‖ <= nB) :
    ‖o2 S (ak0 S a b) - A*star B‖ <= 2/(S:ℝ)+(ea*(nB+eb)+nA*eb) :=
 T5 (ak1 hS a b) (X0 hA ((norm_le_insert' _ _).trans (add_le_add hnB hB)) hnA hB)
private lemma al3 {S:ℤ} (hS:0 < S) {p:ℕ} (hp:0 < p) {c x:ℤ} {r e:ℝ} (hc:0 <= c) (hx:|(x:ℝ)/S - r| <= e) :
    |(((c*x)/(p:ℤ):ℤ):ℝ)/S - (c:ℝ)/p*r| <= 1/(S:ℝ)+(c:ℝ)/p*e:=by
 have hSp:(0:ℝ) < S:=by exact_mod_cast hS
 have hpp:(0:ℝ) < p:=Nat.cast_pos.mpr hp
 have hcp:(0:ℝ) <= c:=by exact_mod_cast hc
 have h1:=T6 (c*x) (p:ℤ) (by omega)
 rw [show (((c*x)/(p:ℤ):ℤ):ℝ)/S - (c:ℝ)/p*r =
  ((((c*x)/(p:ℤ):ℤ):ℝ) - ((c*x:ℤ):ℝ)/p)/S+(c:ℝ)/p*((x:ℝ)/S - r) by push_cast;field_simp;ring]
 refine (abs_add_le _ _).trans ?_
 rw [abs_div,abs_of_pos hSp,abs_mul,abs_of_nonneg (div_nonneg hcp (le_of_lt hpp))]
 exact add_le_add (dR (by simpa only [Int.cast_natCast] using h1) (le_of_lt hSp)) (mL hx (div_nonneg hcp (le_of_lt hpp)))
private lemma am2 (a:ℝ):‖cis a‖=1:=by
 rw [Complex.norm_def,normSq_apply];simp [show Real.cos a*Real.cos a+Real.sin a*Real.sin a=1 by simpa [sq] using Real.cos_sq_add_sin_sq a]
private lemma ai0 (a:ℝ):cis a*star (cis a)=1:=by
 apply Complex.ext
 . simp only [star_def,mul_re,conj_re,conj_im,one_re];linarith [Real.cos_sq_add_sin_sq a]
 . simp only [star_def,mul_im,conj_re,conj_im,one_im];ring
private lemma ai1 (a b:ℝ):‖cis a - cis b‖ <= 2 * |a - b| :=
 (norm_le_abs_re_add_abs_im _).trans <| by simp only [cis,sub_re,sub_im];linarith [Real.abs_cos_sub_cos_le a b,Real.abs_sin_sub_sin_le a b]
private lemma ai2 (a:ℝ):‖ac2 a‖=1:=by
 rw [Complex.norm_def,normSq_apply];simp [show Real.sin a*Real.sin a+Real.cos a*Real.cos a=1 by have:=Real.cos_sq_add_sin_sq a;nlinarith]
private lemma ak2 (a b:ℝ):‖ac2 a - ac2 b‖ <= 2 * |a - b|:=by
 refine (norm_le_abs_re_add_abs_im _).trans ?_;simp only [ac2,sub_re,sub_im]
 rw [show (-Real.sin a) - (-Real.sin b)=-(Real.sin a - Real.sin b) by ring,abs_neg];linarith [Real.abs_sin_sub_sin_le a b,Real.abs_cos_sub_cos_le a b]
def P0 (cs:ℤ×ℤ):ℤ×ℤ:=((cs.1*cs.1 - cs.2*cs.2)/c7,(2*cs.1*cs.2)/c7)
def X1 (x:ℤ):ℤ×ℤ :=
 let y:=x/1048576;let y2:=(y*y)/c7;let y3:=(y2*y)/c7
 (P0^[20]) (c7 - y2/2,y - y3/6)
private lemma sqE (c s:ℤ) (t ε:ℝ) (hε:0 <= ε) (herr:‖toC (c,s) - cis t‖ <= ε) :
    let p:=P0 (c,s);‖toC p - cis (2*t)‖ <= (2 + ε) * ε + (2:ℝ)/S22:=by
 dsimp [P0];set z:=toC (c,s);set w:=cis t
 have hw2:w*w=cis (2*t):=by
  apply Complex.ext
  . simp only [w,mul_re,Real.cos_two_mul];linarith [Real.cos_sq_add_sin_sq t]
  . simp only [w,mul_im,Real.sin_two_mul];ring
 have hsq:‖z*z - w*w‖ <= (2 + ε) * ε:=by
  rw [show z*z - w*w=(z - w)*(z+w) by ring,norm_mul]
  have hzw:‖z+w‖ <= 2 + ε:=by
   rw [show z+w=(z - w)+2*w by ring]
   have:=norm_add_le (z - w) (2*w);rw [norm_mul,show ‖(2:ℂ)‖=2 by simp,am2] at this;linarith
  linarith [mul_le_mul herr hzw (norm_nonneg _) hε]
 have hz2:‖toC ((c*c - s*s)/S22,(2*c*s)/S22) - z*z‖ <= 2/(S22:ℝ):=by
  rw [show z*z=⟨((c*c - s*s:ℤ):ℝ)/((S22:ℝ)*S22),((2*c*s:ℤ):ℝ)/((S22:ℝ)*S22)⟩ by
   apply Complex.ext <;> (simp only [z,o2,mul_re,mul_im];push_cast;ring)]
  exact W9 (by decide) (by decide) _ _
 rw [<- hw2];exact (T5 hz2 hsq).trans (by linarith)
lemma X2 (x:ℤ) (hx:|x| <= 7*c7) :
    let p:=X1 x
    ‖(⟨(p.1:ℝ)/c7,(p.2:ℝ)/c7⟩:ℂ) -
      ⟨Real.cos ((x:ℝ)/c7),Real.sin ((x:ℝ)/c7)⟩‖ <= (1:ℝ)/10 ^ 14:=by
 set y:ℤ:=x/1048576;set y2:ℤ:=(y*y)/S22;set y3:ℤ:=(y2*y)/S22
 set c0:ℤ:=S22 - y2/2;set s0:ℤ:=y - y3/6
 set t0:ℝ:=((x:ℝ)/S22)/1048576;set yr:ℝ:=(y:ℝ)/S22
 have hS:(0:ℝ) < S22:=by norm_num [c7]
 have hx_le:|(x:ℝ)| <= 7*(S22:ℝ):=by exact_mod_cast hx
 have ht0:|t0| <= (7:ℝ)/1048576:=by
  dsimp [t0];rw [abs_div,abs_div,abs_of_pos hS,abs_of_pos (by norm_num:(0:ℝ) < 1048576),div_le_iff₀ (by norm_num:(0:ℝ) < 1048576),div_le_iff₀ hS];linarith
 have hyE:|yr - t0| <= 1/(S22:ℝ):=by
  rw [show yr - t0=((y:ℝ) - (x:ℝ)/1048576)/S22 by dsimp [yr,t0];ring,abs_div,abs_of_pos hS]
  exact dR (by simpa [y] using T6 x 1048576 (by decide)) (le_of_lt hS)
 have hyr:|yr| <= (8:ℝ)/1048576:=by
  have:=(abs_add_le (yr - t0) t0).trans (add_le_add hyE ht0);rw [sub_add_cancel] at this;norm_num [c7] at this ⊢;linarith
 have hy2E:|(y2:ℝ)/S22 - yr ^ 2| <= 1/(S22:ℝ):=by
  rw [show (y2:ℝ)/S22 - yr ^ 2=((y2:ℝ) - ((y*y:ℤ):ℝ)/S22)/S22 by dsimp [y2,yr];push_cast;field_simp,abs_div,abs_of_pos hS]
  exact dR (T6 (y*y) S22 (by decide)) (le_of_lt hS)
 have hy3E:|(y3:ℝ)/S22 - yr ^ 3| <= 2/(S22:ℝ):=by
  rw [show (y3:ℝ)/S22 - yr ^ 3=((y3:ℝ) - ((y2*y:ℤ):ℝ)/S22)/S22+((y2:ℝ)/S22 - yr ^ 2)*yr by dsimp [y3,yr];push_cast;field_simp;ring]
  have h1:|((y3:ℝ) - ((y2*y:ℤ):ℝ)/S22)/S22+((y2:ℝ)/S22 - yr ^ 2)*yr| <= 1/(S22:ℝ)+(1/(S22:ℝ))*(8/1048576) :=
   (abs_add_le _ _).trans (by rw [abs_div,abs_of_pos hS,abs_mul];have:=T6 (y2*y) S22 (by decide);gcongr)
  norm_num [c7] at h1 ⊢;linarith
 have hlin:∀ (a q k:ℤ) (r e:ℝ),0 < k -> |(q:ℝ)/S22 - r| <= e -> |((a - q/k:ℤ):ℝ)/S22 - ((a:ℝ)/S22 - r/k)| <= 1/(S22:ℝ)+e/k:=fun a q k r e hk hq=>by
  have hkp:(0:ℝ) < k:=by exact_mod_cast hk
  rw [show ((a - q/k:ℤ):ℝ)/S22 - ((a:ℝ)/S22 - r/k)=-(((q/k:ℤ):ℝ) - (q:ℝ)/k)/S22 - ((q:ℝ)/S22 - r)/k by push_cast;field_simp;ring]
  exact (abs_sub _ _).trans (by rw [abs_div,abs_neg,abs_of_pos hS,abs_div,abs_of_pos hkp];exact add_le_add (dR (T6 q k hk) (le_of_lt hS)) (dR hq (le_of_lt hkp)))
 have hc0E:|(c0:ℝ)/S22 - Real.cos t0| <= (10:ℝ)/10 ^ 22:=by
  have h1:|(c0:ℝ)/S22 - (1 - yr ^ 2/2)| <= 2/(S22:ℝ):=by
   have h0:=hlin S22 y2 2 (yr ^ 2) (1/S22) (by decide) hy2E;rw [div_self (ne_of_gt hS)] at h0;dsimp only [c0];norm_num [c7] at h0 ⊢;linarith
  have h2:|(1 - yr ^ 2/2) - (1 - t0 ^ 2/2)| <= 1/(S22:ℝ):=by
   rw [show (1 - yr ^ 2/2) - (1 - t0 ^ 2/2)=-(yr - t0)*(yr+t0)/2 by ring,abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num:(0:ℝ) < 2)]
   have hm:=mul_le_mul hyE (show |yr+t0| <= 15/1048576 by linarith [abs_add_le yr t0]) (abs_nonneg _) (by positivity);norm_num [c7] at hm ⊢;linarith
  have h3:|t0| ^ 4*(5/96) <= (2:ℝ)/10 ^ 22:=by have:=pow_le_pow_left₀ (abs_nonneg _) ht0 4;linarith [show ((7:ℝ)/1048576) ^ 4*(5/96) <= 2/10 ^ 22 by norm_num]
  have:=ab8 (ab8 h1 h2) (abs_sub_comm (Real.cos t0) _ ▸ Real.cos_bound (ht0.trans (by norm_num)));norm_num [c7] at this ⊢;linarith
 have hs0E:|(s0:ℝ)/S22 - Real.sin t0| <= (10:ℝ)/10 ^ 22:=by
  have h1:|(s0:ℝ)/S22 - (yr - yr ^ 3/6)| <= 2/(S22:ℝ):=by have h0:=hlin y y3 6 (yr ^ 3) (2/S22) (by decide) hy3E;dsimp only [s0,yr] at h0 ⊢;norm_num [c7] at h0 ⊢;linarith
  have h2:|(yr - yr ^ 3/6) - (t0 - t0 ^ 3/6)| <= 2/(S22:ℝ):=by
   rw [show (yr - yr ^ 3/6) - (t0 - t0 ^ 3/6)=(yr - t0)*(1 - (yr ^ 2+yr*t0+t0 ^ 2)/6) by ring,abs_mul]
   have hq:|yr ^ 2+yr*t0+t0 ^ 2| <= 1:=by
    calc _ <= |yr ^ 2+yr*t0| + |t0 ^ 2|:=abs_add_le _ _
      _ <= |yr ^ 2| + |yr*t0| + |t0 ^ 2|:=by linarith [abs_add_le (yr ^ 2) (yr*t0)]
      _=|yr| ^ 2 + |yr| * |t0| + |t0| ^ 2:=by rw [abs_pow,abs_mul,abs_pow]
      _ <= (8/1048576) ^ 2+(8/1048576)*(7/1048576)+(7/1048576) ^ 2:=by gcongr
      _ <= 1:=by norm_num
   have hf:|1 - (yr ^ 2+yr*t0+t0 ^ 2)/6| <= 2:=by rw [abs_le] at hq ⊢;constructor <;> linarith
   exact (mul_le_mul hyE hf (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have h3:|t0| ^ 5/100 <= (1:ℝ)/10 ^ 22:=by have:=pow_le_pow_left₀ (abs_nonneg _) ht0 5;linarith [show ((7:ℝ)/1048576) ^ 5/100 <= 1/10 ^ 22 by norm_num]
  have:=ab8 (ab8 h1 h2) (abs_sub_comm (Real.sin t0) _ ▸ Real.sin_bound (ht0.trans (by norm_num)));norm_num [c7] at this ⊢;linarith
 have hstep0:‖toC (c0,s0) - cis t0‖ <= (20:ℝ)/10 ^ 22:=(norm_le_abs_re_add_abs_im _).trans (by simp only [toC,o2,cis,sub_re,sub_im];linarith)
 have hstep:∀ k≤20,‖toC ((P0^[k]) (c0,s0)) - cis ((2:ℝ) ^ k*t0)‖ <= ((21:ℝ)/10) ^ k*((25:ℝ)/10 ^ 22):=by
  intro k;induction k with
  | zero=>intro _;simpa using hstep0.trans (by norm_num)
  | succ k ih =>
   intro hk;set p:=(P0^[k]) (c0,s0);set ε:ℝ:=((21:ℝ)/10) ^ k*((25:ℝ)/10 ^ 22)
   have hpow:((21:ℝ)/10) ^ k <= ((21:ℝ)/10) ^ 20:=pow_le_pow_right₀ (by norm_num) (by omega)
   have hε1:ε <= (1:ℝ)/100:=(mR hpow (by norm_num)).trans (by norm_num)
   have h1:(1:ℝ) <= ((21:ℝ)/10) ^ k:=one_le_pow₀ (by norm_num)
   have hge:(25:ℝ)/10 ^ 22 <= ε:=by simpa [ε] using mR h1 (by norm_num:(0:ℝ) <= 25/10 ^ 22)
   rw [Function.iterate_succ_apply',show (2:ℝ) ^ (k+1)*t0=2*((2:ℝ) ^ k*t0) by ring]
   refine (sqE p.1 p.2 ((2:ℝ) ^ k*t0) ε (by positivity) (ih (by omega))).trans ?_
   rw [show ((21:ℝ)/10) ^ (k+1)*((25:ℝ)/10 ^ 22)=(21/10) * ε by ring]
   have hsq:ε * ε <= (1/100) * ε:=mR hε1 (by positivity)
   norm_num [c7];nlinarith
 have h20:=hstep 20 le_rfl
 rw [show (2:ℝ) ^ 20*t0=(x:ℝ)/S22 by dsimp [t0];ring] at h20;exact h20.trans (by norm_num)
lemma M0 {m:ℕ} (F:(Fin m -> ℝ) -> (Fin m -> ℝ)) (J:(Fin m -> ℝ) -> Fin m -> Fin m -> ℝ)
    (hderiv:∀ (θ v:Fin m -> ℝ) (i:Fin m) (t:ℝ),
      HasDerivAt (fun s:ℝ=>F (fun k=>θ k+s*v k) i) (∑ j:Fin m,J (fun k=>θ k+t*v k) i j*v j) t)
    (L:ℝ) (hL0:0 <= L) (hJlip:∀ (θ θ':Fin m -> ℝ) (i:Fin m),∑ j:Fin m,|J θ i j - J θ' i j| <= L*dist θ θ')
    (θ0:Fin m -> ℝ) (r:ℝ) (hr:0 < r) (A:Fin m -> Fin m -> ℝ)
    (MA:ℝ) (hMA:∀ i:Fin m,∑ j:Fin m,|A i j| <= MA)
    (hF0:∀ i:Fin m,|∑ j:Fin m,A i j*F θ0 j| <= r/2)
    (hAJ:∀ i:Fin m,∑ j:Fin m,|(if i=j then (1:ℝ) else 0) - ∑ k:Fin m,A i k*J θ0 k j| <= 1/4)
    (hAL:MA*L*r <= 1/4):∃ θ:Fin m -> ℝ,dist θ θ0 <= r/\F θ=0:=by
 let T (θ:Fin m -> ℝ) (i:Fin m):=θ i - ∑ j,A i j*F θ j
 let E (θ:Fin m -> ℝ) (i j:Fin m):ℝ:=(if i=j then 1 else 0) - ∑ k,A i k*J θ k j
 have hswap:∀ (M:Fin m -> Fin m -> ℝ) (u:Fin m -> ℝ) i,(∑ k,A i k * ∑ j,M k j*u j)=∑ j,(∑ k,A i k*M k j)*u j:=fun M u i=>by
  simp_rw [mul_sum];rw [sum_comm];exact sum_congr rfl fun j _=>by rw [sum_mul];exact sum_congr rfl fun k _=>by ring
 have hTL:∀ θ θ':Fin m -> ℝ,dist θ θ0 <= r -> dist θ' θ0 <= r -> dist (T θ) (T θ') <= (1/2:ℝ)*dist θ θ':=fun θ θ' hθ hθ'=>by
  rw [dist_pi_le_iff (by positivity)];intro i
  let v (k:Fin m):=θ' k - θ k;let φ (s:ℝ):=T (fun k=>θ k+s*v k) i
  have hφd:∀ s:ℝ,HasDerivAt φ (∑ j,E (fun l=>θ l+s*v l) i j*v j) s:=fun s=>by
   have h1:HasDerivAt (fun s:ℝ=>θ i+s*v i) (v i) s:=by simpa using (hasDerivAt_id s |>.mul_const (v i)).const_add (θ i)
   have h3:=h1.sub (HasDerivAt.fun_sum (u:=univ) fun k _=>(hderiv θ v k s).const_mul (A i k))
   rwa [show v i - ∑ k,A i k * ∑ j,J (fun l=>θ l+s*v l) k j*v j=∑ j,E (fun l=>θ l+s*v l) i j*v j by
    rw [show v i=∑ j,(if i=j then (1:ℝ) else 0)*v j by simp,hswap,<- sum_sub_distrib];exact sum_congr rfl fun j _=>by dsimp [E];ring] at h3
  obtain ⟨c,⟨hc0,hc1⟩,hsl⟩:=exists_hasDerivAt_eq_slope φ _ (by norm_num:(0:ℝ) < 1) (fun s _=>(hφd s).continuousAt.continuousWithinAt) (fun s _=>hφd s)
  rw [show φ 1=T θ' i by simp [φ,v],show φ 0=T θ i by simp [φ,v],sub_zero,div_one] at hsl
  set θc:Fin m -> ℝ:=fun l=>θ l+c*v l
  have hθc:dist θc θ0 <= r:=by
   rw [dist_pi_le_iff (le_of_lt hr)];intro l
   have hl1:|θ l - θ0 l| <= r:=by simpa [Real.dist_eq] using (dist_le_pi_dist θ θ0 l).trans hθ
   have hl2:|θ' l - θ0 l| <= r:=by simpa [Real.dist_eq] using (dist_le_pi_dist θ' θ0 l).trans hθ'
   rw [Real.dist_eq,show θc l - θ0 l=(1 - c)*(θ l - θ0 l)+c*(θ' l - θ0 l) by dsimp [θc,v];ring]
   have h1:|(1 - c)*(θ l - θ0 l)+c*(θ' l - θ0 l)| <= (1 - c)*r+c*r :=
    (abs_add_le _ _).trans (by rw [abs_mul,abs_mul,abs_of_pos (by linarith),abs_of_pos hc0];gcongr)
   linarith
  have hrow:∑ j,|E θc i j| <= 1/2:=by
   calc
    _ <= ∑ j,(|E θ0 i j| + ∑ k,|A i k| * |J θ0 k j - J θc k j|):=by
      refine sum_le_sum fun j _=>?_
      rw [show E θc i j=E θ0 i j + ∑ k,A i k*(J θ0 k j - J θc k j) by dsimp [E];simp_rw [mul_sub,sum_sub_distrib];ring]
      exact (abs_add_le _ _).trans (by gcongr;exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _=>by rw [abs_mul]))
    _=(∑ j,|E θ0 i j|) + ∑ k,|A i k| * ∑ j,|J θ0 k j - J θc k j|:=by rw [sum_add_distrib];congr 1;rw [sum_comm];exact sum_congr rfl fun k _=>(mul_sum _ _ _).symm
    _ <= 1/4+(∑ k,|A i k|)*(L*r):=by rw [sum_mul];exact add_le_add (hAJ i) (sum_le_sum fun k _=>mL ((hJlip θ0 θc k).trans (by rw [dist_comm];exact mL hθc hL0)) (abs_nonneg _))
    _ <= 1/2:=by linarith [mR (hMA i) (mul_nonneg hL0 (le_of_lt hr))]
  rw [Real.dist_eq,abs_sub_comm,<- hsl]
  exact aj9 hrow (fun j=>by rw [dist_comm];simpa [v,Real.dist_eq] using dist_le_pi_dist θ' θ j) dist_nonneg
 have hTS:∀ θ,dist θ θ0 <= r -> dist (T θ) θ0 <= r:=fun θ hθ=>by
  have hT0:dist (T θ0) θ0 <= r/2:=by
   rw [dist_pi_le_iff (by positivity)];intro i;rw [Real.dist_eq,show T θ0 i - θ0 i=-(∑ j,A i j*F θ0 j) by dsimp [T];ring,abs_neg];exact hF0 i
  linarith [dist_triangle (T θ) (T θ0) θ0,hTL θ θ0 hθ (by simp [le_of_lt hr])]
 let B:=Metric.closedBall θ0 r;have:CompleteSpace B:=Metric.isClosed_closedBall.completeSpace_coe
 let TB:B -> B:=fun x=>⟨T x.1,Metric.mem_closedBall.mpr (hTS x.1 (Metric.mem_closedBall.mp x.2))⟩
 have hTB:ContractingWith (1/2:NNReal) TB:=⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y=>by
  simpa [TB,Subtype.dist_eq] using hTL x.1 y.1 (Metric.mem_closedBall.mp x.2) (Metric.mem_closedBall.mp y.2)⟩
 obtain ⟨xS,hfix,_,_⟩:=hTB.exists_fixedPoint ⟨θ0,Metric.mem_closedBall_self (le_of_lt hr)⟩ (edist_ne_top _ _)
 have hAF0:∀ i,∑ j,A i j*F xS.1 j=0:=fun i=>by have hi:=congrFun (congrArg Subtype.val hfix) i;dsimp [TB,T] at hi;linarith
 have hAJi:Function.Injective (fun v:Fin m -> ℝ=>fun i=>∑ k,A i k * ∑ j,J θ0 k j*v j):=by
  let M (v:Fin m -> ℝ) (i:Fin m):=∑ k,A i k * ∑ j,J θ0 k j*v j
  intro v1 v2 heq;set w:Fin m -> ℝ:=fun j=>v1 j - v2 j
  have hw0:∀ i,M w i=0:=fun i=>by
   have hi:M v1 i=M v2 i:=congrFun heq i
   have:M w i=M v1 i - M v2 i:=by dsimp [M,w];simp_rw [mul_sub,sum_sub_distrib,mul_sub,sum_sub_distrib]
   linarith
  have hwn:dist w 0 <= (1/4:ℝ)*dist w 0:=by
   rw [dist_pi_le_iff (by positivity)];intro i;rw [Real.dist_eq,Pi.zero_apply,sub_zero]
   have hrew:w i=∑ j,E θ0 i j*w j:=by
    have hwi:w i=∑ j,(if i=j then (1:ℝ) else 0)*w j:=by simp
    have h0:=hw0 i;dsimp [M] at h0;rw [hswap] at h0
    calc w i=w i - 0:=(sub_zero _).symm
      _=(∑ j,(if i=j then (1:ℝ) else 0)*w j) - ∑ j,(∑ k,A i k*J θ0 k j)*w j:=by rw [<- hwi,h0]
      _=_:=by rw [<- sum_sub_distrib];exact sum_congr rfl fun j _=>by dsimp [E];ring
   rw [hrew];exact aj9 (hAJ i) (fun j=>by simpa [Real.dist_eq] using dist_le_pi_dist w 0 j) dist_nonneg
  have hwz:w=0:=dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)
  funext j;have:=congrFun hwz j;dsimp [w] at this;linarith
 let LA:(Fin m -> ℝ) →ₗ[ℝ] (Fin m -> ℝ):=Matrix.mulVecLin (Matrix.of A)
 let LJ:(Fin m -> ℝ) →ₗ[ℝ] (Fin m -> ℝ):=Matrix.mulVecLin (Matrix.of (J θ0))
 have hLAi:Function.Injective LA:=LinearMap.injective_iff_surjective.mpr fun y =>
  let ⟨x,hx⟩:=LinearMap.injective_iff_surjective.mp
   (fun v1 v2 h=>hAJi (funext fun i=>by simpa [LA,LJ,Matrix.mulVec,dotProduct] using congrFun h i):Function.Injective (LA.comp LJ)) y
  ⟨LJ x,hx⟩
 refine ⟨xS.1,Metric.mem_closedBall.mp xS.2,hLAi ?_⟩
 rw [map_zero];funext i;simpa [LA,Matrix.mulVec,dotProduct] using hAF0 i
open Matrix
private noncomputable def wP (p:ℕ) (x:ZMod p):ℂ:=cis (2*Real.pi*(x.val:ℝ)/p)
private lemma wPN (p:ℕ) (x:ZMod p):‖wP p x‖=1:=am2 _
private lemma wPR (p:ℕ) (x:ZMod p):|(wP p x).re| <= 1:=reN (le_of_eq (wPN p _))
private lemma wPE (p:ℕ) (x:ZMod p):wP p x=exp (2*Real.pi*I*(x.val:ℂ)/p):=by
 rw [show 2*Real.pi*I*(x.val:ℂ)/(p:ℂ)=(((2*Real.pi*(x.val:ℝ)/p:ℝ):ℂ)*I) by push_cast;ring,exp_mul_I,<- ofReal_cos,<- ofReal_sin]
 apply Complex.ext <;> simp only [wP,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im] <;> ring
private lemma wP0 (p:ℕ) [NeZero p]:wP p 0=1:=by rw [wPE];simp
private lemma wPA (p:ℕ) [NeZero p] (a b:ZMod p):wP p (a+b)=wP p a*wP p b:=by
 rw [wPE,wPE,wPE,<- exp_add]
 have hp:(p:ℂ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne p);set q:ℕ:=(a.val+b.val)/p
 have hval:((a+b).val:ℤ)=(a.val:ℤ)+b.val - (q:ℤ)*p:=by
  rw [ZMod.val_add]
  have hcast:((p*q:ℕ):ℤ)+(((a.val+b.val) % p:ℕ):ℤ)=(a.val:ℤ)+b.val:=by exact_mod_cast Nat.div_add_mod (a.val+b.val) p
  rw [Nat.cast_mul] at hcast;linarith
 have hcast:((a+b).val:ℂ)=(a.val:ℂ)+b.val - (q:ℂ)*p:=by exact_mod_cast hval
 let τ:ℂ:=2*Real.pi*I
 rw [hcast,show τ * ((a.val:ℂ)+b.val - (q:ℂ)*p)/p=(τ * (a.val:ℂ)/p + τ * (b.val:ℂ)/p)+(-(q:ℤ):ℤ) * τ by push_cast;field_simp;ring,exp_add,exp_int_mul_two_pi_mul_I,mul_one]
private lemma ai3 (p:ℕ) [NeZero p] (a:ZMod p):wP p (-a)=star (wP p a):=by
 have h1:wP p a*wP p (-a)=1:=by rw [<- wPA,add_neg_cancel,wP0]
 have h2:wP p a*star (wP p a)=1:=ai0 _
 exact mul_left_cancel₀ (fun h=>by rw [h,zero_mul] at h2;exact zero_ne_one h2) (h1.trans h2.symm)
private lemma wPM (p:ℕ) [NeZero p] (a:ZMod p):wP p a*star (wP p a)=1:=ai0 _
private lemma sWP (p:ℕ) [NeZero p] (c:ZMod p):(∑ x:ZMod p,wP p (c*x))=if c=0 then (p:ℂ) else 0:=by
 by_cases hc:c=0
 . subst hc;simp [wP0,ZMod.card]
 . rw [if_neg hc]
   have hne:wP p c≠1:=fun h=>by
    rw [wPE,exp_eq_one_iff] at h;obtain ⟨k,hk⟩:=h
    have hpi:(2*Real.pi*I:ℂ)≠0:=by simp [Real.pi_ne_zero,I_ne_zero]
    have hrat:(c.val:ℂ)/p=(k:ℂ):=mul_left_cancel₀ hpi (by linear_combination hk)
    have hint:(c.val:ℤ)=k*p:=by exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne p))).mp hrat
    have h0:0 < c.val:=Nat.pos_of_ne_zero fun h0=>hc ((ZMod.val_eq_zero c).mp h0)
    have hlt:c.val < p:=ZMod.val_lt c
    have:(c.val:ℤ) % p=0:=by rw [hint];exact Int.mul_emod_left k p
    have:(c.val:ℤ) % p=c.val:=Int.emod_eq_of_lt (by omega) (by omega);omega
   have hsh:wP p c*(∑ x:ZMod p,wP p (c*x))=∑ x:ZMod p,wP p (c*x):=by
    rw [mul_sum];refine Fintype.sum_equiv (Equiv.addRight (1:ZMod p)) _ _ fun x=>?_
    change wP p c*wP p (c*x)=wP p (c*(x+1));rw [<- wPA];congr 1;ring
   exact (mul_eq_zero.mp (show (wP p c - 1)*(∑ x:ZMod p,wP p (c*x))=0 by linear_combination hsh)).resolve_left (sub_ne_zero.mpr hne)
private noncomputable def qZ (p:ℕ) (θ:Hm p -> ℝ) (k:ZMod p):ℂ :=
 if hk0:k.val=0 then 1
 else if hk1:k.val <= (p - 1)/2 then cis (θ ⟨k.val - 1,by omega⟩)
 else if hk2:p - k.val - 1 < (p - 1)/2 then cis (θ ⟨p - k.val - 1,hk2⟩)
 else 1
private lemma qZU (p:ℕ) (θ:Hm p -> ℝ) (k:ZMod p):qZ p θ k*star (qZ p θ k)=1:=by unfold qZ;split_ifs <;> first | exact ai0 _ | simp
private lemma znV (p:ℕ) [NeZero p] (k:ZMod p) (hk:k≠0):(-k).val=p - k.val:=by
 have hpos:0 < k.val:=Nat.pos_of_ne_zero fun h=>hk ((ZMod.val_eq_zero k).mp h)
 have hlt:k.val < p:=ZMod.val_lt k
 rw [ZMod.neg_val' k,Nat.mod_eq_of_lt (by omega)]
private lemma qZN (p:ℕ) [NeZero p] (hp:p % 2=1) (θ:Hm p -> ℝ) (k:ZMod p):qZ p θ (-k)=qZ p θ k:=by
 by_cases hk0:k=0
 . subst hk0;simp
 . have hkp:0 < k.val:=Nat.pos_of_ne_zero fun h=>hk0 ((ZMod.val_eq_zero k).mp h)
   have hkl:k.val < p:=ZMod.val_lt k
   unfold qZ;simp only [znV p k hk0,show p - k.val≠0 by omega,show k.val≠0 by omega,↓reduceDIte]
   by_cases h1:k.val <= (p - 1)/2
   . have h3:p - (p - k.val) - 1 < (p - 1)/2:=by omega
     simp only [h1,show ¬ p - k.val <= (p - 1)/2 by omega,h3,↓reduceDIte]
     rw [show (⟨p - (p - k.val) - 1,h3⟩:Hm p)=⟨k.val - 1,by omega⟩ from Fin.ext (by dsimp;omega)]
   . simp only [h1,show p - k.val <= (p - 1)/2 by omega,show p - k.val - 1 < (p - 1)/2 by omega,↓reduceDIte]
private noncomputable def qC (p:ℕ) (d:ZMod p) (k:Hm p):ℝ :=
 (2/(p:ℝ))*Real.cos (2*Real.pi*(((((k.1+1:ℕ):ZMod p)*d).val:ℝ))/p)
private noncomputable def qG1 (p:ℕ) (θ:Hm p -> ℝ) (d:ZMod p):ℂ:=((1/(p:ℝ)):ℂ) + ∑ k:Hm p,(qC p d k:ℂ)*cis (θ k)
private lemma qGD (p:ℕ) [NeZero p] (hp:p % 2=1) (θ:Hm p -> ℝ) (d:ZMod p) :
    qG1 p θ d=(p:ℂ)⁻¹ * ∑ u:ZMod p,qZ p θ u*wP p (u*d):=by
 have hp0:0 < p:=Nat.pos_of_ne_zero (NeZero.ne p)
 have hpm:p=2*((p - 1)/2)+1:=by omega
 let Z:=qZ p θ;let kZ (k:Hm p):ZMod p:=((k.1+1:ℕ):ZMod p)
 let e:(Fin 1⊕(Hm p×Bool)) ≃ ZMod p :=
  { toFun:=fun
      | Sum.inl _=>0
      | Sum.inr (k,false)=>kZ k
      | Sum.inr (k,true)=>-(kZ k)
    invFun:=fun u=>if hu0:u.val=0 then Sum.inl 0
      else if hu1:u.val <= (p - 1)/2 then Sum.inr (⟨u.val - 1,by omega⟩,false)
      else Sum.inr (⟨p - u.val - 1,by have:=ZMod.val_lt u;omega⟩,true)
    left_inv:=fun x=>by
     rcases x with a | ⟨k,b⟩
     . fin_cases a;simp
     . have hk1:k.1+1 < p:=by omega
       cases b
       . simp only [kZ,ZMod.val_natCast_of_lt hk1,show k.1+1≠0 by omega,show k.1+1 <= (p - 1)/2 by omega,↓reduceDIte,Nat.add_sub_cancel,Fin.eta]
       . have hne0:kZ k≠0:=fun h=>by have:=congrArg ZMod.val h;rw [ZMod.val_natCast_of_lt hk1] at this;simp at this
         have hv:(-(kZ k)).val=p - (k.1+1):=by rw [znV p _ hne0,ZMod.val_natCast_of_lt hk1]
         simp only [hv,show p - (k.1+1)≠0 by omega,show ¬ p - (k.1+1) <= (p - 1)/2 by omega,↓reduceDIte];congr 2;ext;dsimp;omega
    right_inv:=fun u=>by
     dsimp only;by_cases hu0:u.val=0
     . simp only [hu0,↓reduceDIte];exact ((ZMod.val_eq_zero u).mp hu0).symm
     . by_cases hu1:u.val <= (p - 1)/2
       . simp only [kZ,hu0,hu1,↓reduceDIte,show u.val - 1+1=u.val by omega,ZMod.natCast_zmod_val]
       . have hlt:u.val < p:=ZMod.val_lt u
         simp only [kZ,hu0,hu1,↓reduceDIte,show p - u.val - 1+1=p - u.val by omega,Nat.cast_sub (le_of_lt hlt),ZMod.natCast_self,zero_sub,neg_neg,ZMod.natCast_zmod_val] }
 rw [(Fintype.sum_equiv e (fun x=>Z (e x)*wP p (e x*d)) (fun u=>Z u*wP p (u*d)) (fun _=>rfl)).symm,
  Fintype.sum_sum_type,Fin.sum_univ_one,Fintype.sum_prod_type,
  show Z (e (Sum.inl 0))*wP p (e (Sum.inl 0)*d)=1 by simp [e,Z,qZ,wP0],mul_add,mul_one,mul_sum]
 dsimp only [qG1];rw [one_div];push_cast;congr 1
 refine sum_congr rfl fun k _=>?_;rw [Fintype.sum_bool];symm
 change (p:ℂ)⁻¹ * (Z (-(kZ k))*wP p (-(kZ k)*d)+Z (kZ k)*wP p (kZ k*d))=_
 rw [show Z (-(kZ k))=Z (kZ k) from qZN p hp θ _]
 have hzk:Z (kZ k)=cis (θ k):=by
  have hk1:k.1+1 < p:=by omega
  unfold Z qZ;simp only [kZ,ZMod.val_natCast_of_lt hk1,show k.1+1≠0 by omega,show k.1+1 <= (p - 1)/2 by omega,↓reduceDIte,Nat.add_sub_cancel,Fin.eta]
 rw [hzk];set x:ZMod p:=kZ k*d;rw [show -(kZ k)*d=-x by ring,ai3 p x]
 have hwsum:wP p x+star (wP p x)=((2*Real.cos (2*Real.pi*(x.val:ℝ)/p):ℝ):ℂ):=by
  apply Complex.ext <;> simp only [wP,add_re,add_im,star_def,conj_re,conj_im,ofReal_re,ofReal_im] <;> ring
 rw [add_comm,show (p:ℂ)⁻¹ * (cis (θ k)*wP p x+cis (θ k)*star (wP p x))=(p:ℂ)⁻¹ * (wP p x+star (wP p x))*cis (θ k) by ring,hwsum]
 dsimp [qC,x,kZ];push_cast;ring
private lemma qGE (p:ℕ) [NeZero p] (hp:p % 2=1) (θ:Hm p -> ℝ) (d:ZMod p):qG1 p θ (-d)=qG1 p θ d:=by
 rw [qGD p hp,qGD p hp];congr 1;refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun u=>?_
 change qZ p θ u*wP p (u * -d)=qZ p θ (-u)*wP p (-u*d);rw [qZN p hp θ u,show u * -d=-u*d by ring]
private lemma qGC (p:ℕ) [NeZero p] (hp:p % 2=1) (θ:Hm p -> ℝ) (s:ZMod p) :
    (∑ d:ZMod p,qG1 p θ d*star (qG1 p θ (d - s)))=if s=0 then 1 else 0:=by
 simp_rw [qGD p hp];have hp_ne:(p:ℂ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne p)
 let Z:=qZ p θ;let ip:ℂ:=(p:ℂ)⁻¹
 have h1:∀ d:ZMod p,(ip * ∑ u,Z u*wP p (u*d))*star (ip * ∑ v,Z v*wP p (v*(d - s))) =
   ip*ip * ∑ u:ZMod p,∑ v:ZMod p,Z u*star (Z v)*wP p (v*s)*wP p ((u - v)*d):=fun d=>by
  simp only [star_mul',show star ip=ip by simp [ip],star_sum,<- ai3]
  calc _=ip*ip*((∑ u,Z u*wP p (u*d)) * ∑ v,star (Z v)*wP p (-(v*(d - s)))):=by ring
    _=ip*ip * ∑ u,∑ v,(Z u*wP p (u*d))*(star (Z v)*wP p (-(v*(d - s)))):=by rw [sum_mul_sum]
    _=_:=by
     congr 1;refine sum_congr rfl fun u _=>sum_congr rfl fun v _=>?_
     have hw:wP p (u*d)*wP p (-(v*(d - s)))=wP p (v*s)*wP p ((u - v)*d):=by rw [<- wPA,<- wPA];congr 1;ring
     linear_combination (Z u*star (Z v))*hw
 rw [sum_congr rfl fun d _=>h1 d,<- mul_sum,sum_comm]
 rw [show (∑ u:ZMod p,∑ d:ZMod p,∑ v:ZMod p,Z u*star (Z v)*wP p (v*s)*wP p ((u - v)*d)) =
   ∑ u:ZMod p,∑ v:ZMod p,Z u*star (Z v)*wP p (v*s) * ∑ d:ZMod p,wP p ((u - v)*d) from
   sum_congr rfl fun u _=>by rw [sum_comm];exact sum_congr rfl fun v _=>(mul_sum _ _ _).symm]
 simp_rw [sWP]
 have hcol:(∑ u:ZMod p,∑ v:ZMod p,Z u*star (Z v)*wP p (v*s)*(if u - v=0 then (p:ℂ) else 0)) =
   (p:ℂ) * ∑ u:ZMod p,wP p (s*u):=by
  rw [mul_sum];refine sum_congr rfl fun u _=>?_;rw [sum_eq_single u]
  . simp only [sub_self,↓reduceIte,Z,qZU p θ u,one_mul];rw [mul_comm (u:ZMod p) s,mul_comm]
  . intro v _ hvu;simp [sub_ne_zero.mpr (Ne.symm hvu)]
  . intro hu;exact absurd (mem_univ u) hu
 rw [hcol,sWP];dsimp [ip];split_ifs <;> [field_simp;ring]
private noncomputable def qF1 (p:ℕ) (θ:Hm p -> ℝ) (d:ZMod p):ℂ:=wP p (d*d)*qG1 p θ d
private lemma qFE (p:ℕ) [NeZero p] (hp:p % 2=1) (θ:Hm p -> ℝ) (d:ZMod p):qF1 p θ (-d)=qF1 p θ d:=by dsimp [qF1];rw [neg_mul_neg,qGE p hp]
private noncomputable def qU (p:ℕ) [NeZero p] (θ:Hm p -> ℝ):ℂ:=∑ d ∈ zE p,qF1 p θ d
theorem P1 (p:ℕ) [Fact p.Prime] (hp3:p % 4=3) (θ:Fin ((p - 1)/2) -> ℝ)
    (hden:((p:ℂ) - 1)*qF1 p θ 0 - qU p θ≠0)
    (heq0:((p:ℝ) - 2)*(qF1 p θ 0*star (qF1 p θ 0)).re - 2*(qF1 p θ 0*star (qU p θ)).re=0)
    (hqr:∀ v:ZMod p,v≠0 -> v*v≠1 -> (∑ d:ZMod p,qF1 p θ d*star (qF1 p θ (v*d)))=0):HasOBSU p:=by
 have hp0:0 < p:=(Fact.out:p.Prime).pos;have:NeZero p:=⟨ne_of_gt hp0⟩
 have hpo:p % 2=1:=by omega
 let m:=(p - 1)/2
 have hpm:p=2*m+1:=by omega
 let F:=qF1 p θ;let f00:=F 0;let U0:=qU p θ
 let num:ℂ:=-(star f00+star U0);let den:ℂ:=((p:ℂ) - 1)*star f00 - star U0
 have hds0:den≠0:=fun h=>hden <| by
  have h1:=congrArg star h;simp only [den,f00,F,U0,star_sub,star_mul',star_natCast,star_one,star_star,star_zero] at h1;exact h1
 let γ:ℂ:=num/den
 have hγu:γ * star γ=1:=by
  have hne:num*star num=den*star den:=by
   have hre:(num*star num - den*star den).re=0:=by
    rw [show num*star num - den*star den=-(((p:ℂ)*((p:ℂ) - 2))*(f00*star f00) - (p:ℂ)*(f00*star U0+star f00*U0)) by
     dsimp only [num,den];simp only [star_neg,star_add,star_sub,star_mul',star_natCast,star_one,star_star];ring]
    have hc:(f00*star U0+star f00*U0).re=2*(f00*star U0).re:=by
     rw [show star f00*U0=star (f00*star U0) by simp [mul_comm],add_re,star_def,conj_re];ring
    have h2r:∀ c:ℂ,(((p:ℂ)*((p:ℂ) - 2))*c).re=(p:ℝ)*((p:ℝ) - 2)*c.re:=fun c=>by
     rw [show (p:ℂ)*((p:ℂ) - 2)=(((p:ℝ)*((p:ℝ) - 2):ℝ):ℂ) by push_cast;ring];simp
    simp only [neg_re,sub_re,h2r,show ∀ c:ℂ,((p:ℂ)*c).re=(p:ℝ)*c.re from fun c=>by simp,hc]
    dsimp only [f00,F,U0];linear_combination -(p:ℝ)*heq0
   have him:(num*star num - den*star den).im=0:=by
    have hz:∀ c:ℂ,(c*star c).im=0:=fun c=>by simp only [star_def,mul_im,conj_re,conj_im];ring
    rw [sub_im,hz,hz,sub_self]
   exact sub_eq_zero.mp (Complex.ext hre him)
  dsimp only [γ];rw [star_div₀];have hds:star den≠0:=star_ne_zero.mpr hds0;field_simp;exact hne
 let A0:ℂ:=(1+((p:ℂ) - 1) * γ)/p;let B0:ℂ:=(1 - γ)/p
 let g0 (d:ZMod p):ℂ:=if d=0 then A0 else B0
 have h01:A0*star f00+B0*star U0=0:=by
  have hpn:(p:ℂ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne p);dsimp only [A0,B0,γ];field_simp [hpn,hds0];dsimp only [num,den];ring
 let vOf (j:Fin m):ZMod p:=((j.1+1:ℕ):ZMod p)
 have hvn:∀ j:Fin m,vOf j≠0:=fun j h=>by have:=congrArg ZMod.val h;rw [ZMod.val_natCast_of_lt (show j.1+1 < p by omega)] at this;simp at this
 let vr (r:Fin (m+1)):ZMod p:=vOf ⟨r.1 - 1,by omega⟩
 let qF (r:Fin (m+1)):ZMod p:=if hr:r.1=0 then 0 else vr r*vr r
 let gF (r:Fin (m+1)) (d:ZMod p):ℂ:=if hr:r.1=0 then g0 d else qG1 p θ (vr r*d)
 let fF (r:Fin (m+1)) (d:ZMod p):ℂ:=wP p (qF r*(d*d))*gF r d
 have hfN:∀ (r:Fin (m+1)),r.1≠0 -> ∀ d,fF r d=F (vr r*d):=fun r hr d=>by
  dsimp only [fF,qF,gF,F,qF1];simp only [hr,↓reduceDIte];congr 2;ring
 have hfZ:∀ (r:Fin (m+1)),r.1=0 -> ∀ d,fF r d=g0 d:=fun r hr d=>by dsimp only [fF,qF,gF];simp [hr,wP0]
 have hgE:∀ r d,gF r (-d)=gF r d:=fun r d=>by
  by_cases hr:r.1=0
  . simp only [gF,g0,hr,↓reduceDIte,neg_eq_zero]
  . simp only [gF,hr,↓reduceDIte,mul_neg];exact qGE p hpo θ _
 have hgC:∀ r s,(∑ d:ZMod p,gF r d*star (gF r (d - s)))=if s=0 then 1 else 0:=fun r s=>by
  by_cases hr:r.1=0
  . simp only [gF,hr,↓reduceDIte];have hpn:(p:ℂ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne p)
    by_cases hs:s=0
    . subst hs;simp only [sub_zero,↓reduceIte];rw [<- add_sum_erase _ _ (mem_univ (0:ZMod p))]
      rw [show (∑ d ∈ zE p,g0 d*star (g0 d))=∑ _d ∈ zE p,B0*star B0 from sum_congr rfl fun d hd=>by simp [g0,ne_of_mem_erase hd],
       sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one]
      dsimp only [g0,A0,B0];simp only [↓reduceIte,star_div₀,star_add,star_sub,star_mul',star_natCast,star_one]
      field_simp;linear_combination ((p:ℂ)*((p:ℂ) - 1))*hγu
    . rw [if_neg hs];have hms:s ∈ zE p:=mem_erase.mpr ⟨hs,mem_univ _⟩
      rw [<- add_sum_erase _ _ (mem_univ (0:ZMod p)),<- add_sum_erase _ _ hms]
      have h3:(∑ d ∈ (zE p).erase s,g0 d*star (g0 (d - s)))=((p:ℂ) - 2)*(B0*star B0):=by
       rw [show (∑ d ∈ (zE p).erase s,g0 d*star (g0 (d - s)))=∑ _d ∈ (zE p).erase s,B0*star B0 from
         sum_congr rfl fun d hd=>by simp [g0,ne_of_mem_erase (mem_of_mem_erase hd),sub_ne_zero.mpr (ne_of_mem_erase hd)],
        sum_const,card_erase_of_mem hms,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)];push_cast;ring
      rw [show g0 0*star (g0 (0 - s))=A0*star B0 by simp [g0,hs],show g0 s*star (g0 (s - s))=B0*star A0 by simp [g0,hs],h3]
      dsimp only [A0,B0];simp only [star_div₀,star_add,star_sub,star_mul',star_natCast,star_one];field_simp;linear_combination -((p:ℂ))*hγu
  . simp only [gF,hr,↓reduceDIte];set v:=vr r;have hv0:v≠0:=hvn _
    rw [Fintype.sum_equiv (Equiv.mulLeft₀ v hv0) _ (fun u=>qG1 p θ u*star (qG1 p θ (u - v*s)))
     (fun d=>by change qG1 p θ (v*d)*star (qG1 p θ (v*(d - s)))=qG1 p θ (v*d)*star (qG1 p θ (v*d - v*s));rw [mul_sub]),qGC p hpo θ (v*s)]
    simp [hv0]
 have h0O:∀ r:Fin (m+1),r.1≠0 -> (∑ d:ZMod p,g0 d*star (F (vr r*d)))=0:=fun r hr=>by
  set v:=vr r;have hv0:v≠0:=hvn _
  rw [<- add_sum_erase _ _ (mem_univ (0:ZMod p))];simp only [g0,↓reduceIte,mul_zero]
  have hrest:(∑ d ∈ zE p,(if d=0 then A0 else B0)*star (F (v*d)))=B0*star U0:=by
   rw [show (∑ d ∈ zE p,(if d=0 then A0 else B0)*star (F (v*d)))=B0*star (∑ d ∈ zE p,F (v*d)) by
    rw [star_sum,mul_sum];exact sum_congr rfl fun d hd=>by simp [ne_of_mem_erase hd]]
   congr 2;dsimp only [U0,qU,F]
   exact sum_bij (fun d _=>v*d) (fun d hd=>mem_erase.mpr ⟨mul_ne_zero hv0 (ne_of_mem_erase hd),mem_univ _⟩)
    (fun _ _ _ _ hab=>mul_left_cancel₀ hv0 hab)
    (fun y hy=>⟨v⁻¹ * y,mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hv0) (ne_of_mem_erase hy),mem_univ _⟩,by rw [<- mul_assoc,mul_inv_cancel₀ hv0,one_mul]⟩) (fun _ _=>rfl)
  rw [hrest];exact h01
 have hfO:∀ r1 r2:Fin (m+1),r1≠r2 -> (∑ d:ZMod p,fF r1 d*star (fF r2 d))=0:=fun r1 r2 hrne=>by
  by_cases h1:r1.1=0
  . have h2:r2.1≠0:=fun h=>hrne (Fin.ext (h1.trans h.symm));simp_rw [hfZ r1 h1,hfN r2 h2];exact h0O r2 h2
  . by_cases h2:r2.1=0
    . have hsym:=congrArg star (show (∑ d:ZMod p,fF r2 d*star (fF r1 d))=0 by simp_rw [hfZ r2 h2,hfN r1 h1];exact h0O r1 h1)
      simp only [star_sum,star_mul',star_star,star_zero] at hsym;exact (sum_congr rfl fun d _=>mul_comm _ _).trans hsym
    . simp_rw [hfN r1 h1,hfN r2 h2]
      set v1:=vr r1;set v2:=vr r2;have hv1:=hvn ⟨r1.1 - 1,by omega⟩;have hv2:=hvn ⟨r2.1 - 1,by omega⟩
      rw [Fintype.sum_equiv (Equiv.mulLeft₀ v1 hv1) _ (fun u=>F u*star (F ((v2*v1⁻¹)*u)))
       (fun d=>by
        change F (v1*d)*star (F (v2*d))=F (v1*d)*star (F ((v2*v1⁻¹)*(v1*d)))
        rw [show (v2*v1⁻¹)*(v1*d)=v2*d by rw [mul_assoc,<- mul_assoc v1⁻¹,inv_mul_cancel₀ hv1,one_mul]])]
      refine hqr (v2*v1⁻¹) (mul_ne_zero hv2 (inv_ne_zero hv1)) fun hsq=>?_
      have hv12:v2*v2=v1*v1:=by
       have:(v2*v1⁻¹)*(v2*v1⁻¹)*(v1*v1)=1*(v1*v1):=by rw [hsq]
       rw [show (v2*v1⁻¹)*(v2*v1⁻¹)*(v1*v1)=v2*v2*((v1⁻¹ * v1)*(v1⁻¹ * v1)) by ring,inv_mul_cancel₀ hv1] at this;simpa using this
      rcases mul_eq_zero.mp (show (v2 - v1)*(v2+v1)=0 by linear_combination hv12) with hm | hp'
      . have hv:=congrArg ZMod.val (sub_eq_zero.mp hm)
        rw [ZMod.val_natCast_of_lt (show r2.1 - 1+1 < p by omega),ZMod.val_natCast_of_lt (show r1.1 - 1+1 < p by omega)] at hv;exact hrne (Fin.ext (by omega))
      . have hv:=congrArg ZMod.val hp'
        rw [show v2+v1=(((r2.1 - 1+1)+(r1.1 - 1+1):ℕ):ZMod p) by dsimp only [v1,v2,vr,vOf];push_cast;ring,
         ZMod.val_natCast_of_lt (show (r2.1 - 1+1)+(r1.1 - 1+1) < p by omega)] at hv;simp at hv
 let ep:Fin p ≃ ZMod p:=ZMod.finEquiv p;let eA (r:Fin (m+1)) (a s:ZMod p):ZMod p:=a*s+qF r*s*s
 let S (i j:Fin p):=ep i+ep j;let D (i j:Fin p):=ep i - ep j
 let M:(Fin (m+1)×ZMod p) -> SquareMatrix p:=fun ⟨r,a⟩=>Matrix.of fun i j=>wP p (eA r a (S i j))*fF r (D i j)
 refine ⟨Fin (m+1)×ZMod p,inferInstance,?_,M,?_,?_,?_⟩
 . rw [Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.choose_two_right,Nat.add_sub_cancel,show (p+1)*p=((m+1)*p)*2 by rw [hpm];ring,Nat.mul_div_cancel _ (by decide)]
 . intro ⟨r,a⟩;ext i j;simp only [M,transpose_apply,of_apply]
   rw [show S j i=S i j from add_comm _ _,show D j i=-(D i j) by dsimp [D];ring,show fF r (-(D i j))=fF r (D i j) by dsimp only [fF];rw [neg_mul_neg,hgE]]
 . intro ⟨r,a⟩;rw [mem_unitaryGroup_iff];ext i j
   simp only [star_eq_conjTranspose,mul_apply,conjTranspose_apply,one_apply,M,of_apply]
   let ph (x:Fin p):ℂ:=wP p (a*ep x+2*qF r*ep x*ep x)
   have hMF:∀ x y:Fin p,wP p (eA r a (S x y))*fF r (D x y)=ph x*ph y*gF r (D x y):=fun x y=>by
    dsimp only [eA,ph,fF,S,D];rw [<- mul_assoc,<- wPA,<- wPA];congr 2;ring
   simp_rw [hMF]
   have ht:∀ k:Fin p,ph i*ph k*gF r (D i k)*star (ph j*ph k*gF r (D j k)) =
     ph i*star (ph j)*(gF r (D i k)*star (gF r (D i k - D i j))):=fun k=>by
    simp only [star_mul',show D i k - D i j=D j k by dsimp [D];ring]
    linear_combination (ph i*star (ph j)*gF r (D i k)*star (gF r (D j k)))*wPM p (a*ep k+2*qF r*ep k*ep k)
   simp_rw [ht,<- mul_sum]
   have hs:(∑ k:Fin p,gF r (D i k)*star (gF r (D i k - D i j)))=∑ d:ZMod p,gF r d*star (gF r (d - D i j)) :=
    Fintype.sum_equiv (ep.trans (Equiv.subLeft (ep i))) _ _ (fun _=>rfl)
   rw [hs,hgC r (D i j)]
   by_cases hij:i=j
   . subst hij;simp only [D,sub_self,↓reduceIte,mul_one];exact wPM p _
   . simp [hij,D,sub_ne_zero.mpr (ep.injective.ne hij)]
 . intro ⟨r1,a1⟩ ⟨r2,a2⟩ hne
   simp only [Matrix.trace,diag_apply,mul_apply,conjTranspose_apply,M,of_apply]
   have h2u:(2:ZMod p)≠0:=fun h=>by
    have:=congrArg ZMod.val h;rw [show (2:ZMod p)=((2:ℕ):ZMod p) by norm_num,ZMod.val_natCast_of_lt (show 2 < p by omega)] at this;simp at this
   have h2i:(2:ZMod p)⁻¹ * 2=1:=inv_mul_cancel₀ h2u
   let sd:(Fin p×Fin p) ≃ (ZMod p×ZMod p):=(Equiv.prodCongr ep ep).trans
    { toFun:=fun ⟨x,y⟩=>(x+y,x - y),invFun:=fun ⟨s,d⟩=>((2:ZMod p)⁻¹ * (s+d),(2:ZMod p)⁻¹ * (s - d))
      left_inv:=fun ⟨x,y⟩=>by dsimp only;ext <;> [linear_combination x*h2i;linear_combination y*h2i]
      right_inv:=fun ⟨s,d⟩=>by dsimp only;ext <;> [linear_combination s*h2i;linear_combination d*h2i] }
   let P (s:ZMod p):ℂ:=wP p ((a1 - a2)*s+(qF r1 - qF r2)*s*s)
   have htr:(∑ i:Fin p,∑ j:Fin p,wP p (eA r1 a1 (S i j))*fF r1 (D i j)*star (wP p (eA r2 a2 (S i j))*fF r2 (D i j))) =
     (∑ s:ZMod p,P s) * ∑ d:ZMod p,fF r1 d*star (fF r2 d):=by
    rw [<- Fintype.sum_prod_type',Fintype.sum_equiv sd _ (fun ⟨s,d⟩=>P s*(fF r1 d*star (fF r2 d)))]
    . rw [Fintype.sum_prod_type,sum_mul];exact sum_congr rfl fun s _=>(mul_sum _ _ _).symm
    . intro ⟨i,j⟩
      change wP p (eA r1 a1 (S i j))*fF r1 (D i j)*star (wP p (eA r2 a2 (S i j))*fF r2 (D i j))=P (S i j)*(fF r1 (D i j)*star (fF r2 (D i j)))
      simp only [star_mul',<- ai3]
      have hph:wP p (eA r1 a1 (S i j))*wP p (-(eA r2 a2 (S i j)))=P (S i j):=by rw [<- wPA];dsimp only [eA,P];congr 1;ring
      linear_combination (fF r1 (D i j)*star (fF r2 (D i j)))*hph
   rw [htr];by_cases hr:r1=r2
   . subst hr;have ha:a1 - a2≠0:=sub_ne_zero.mpr (fun h=>hne (by simp [h]))
     simp only [P,sub_self,zero_mul,add_zero,sWP,if_neg ha,zero_mul]
   . rw [hfO r1 r2 hr,mul_zero]
private def fI {α:Type} (z:ℤ) (k:ℤ -> α):α:=match z with | Int.ofNat n=>k (Int.ofNat n) | Int.negSucc n=>k (Int.negSucc n)
private lemma E6 {α:Type} (z:ℤ) (k:ℤ -> α):fI z k=k z:=by cases z <;> rfl
private def fN {α:Type} (n:ℕ) (k:ℕ -> α):α:=match n with | 0=>k 0 | m+1=>k (m+1)
private lemma af6 {α:Type} (n:ℕ) (k:ℕ -> α):fN n k=k n:=by cases n <;> rfl
private def fP {α:Type} (p:ℕ×ℕ) (k:ℕ×ℕ -> α):α:=match p with | (a,b)=>fN a fun a=>fN b fun b=>k (a,b)
private lemma an6 {α:Type} (p:ℕ×ℕ) (k:ℕ×ℕ -> α):fP p k=k p:=by cases p with | mk a b=>simp [fP,af6]
private def fIP {α:Type} (p:ℤ×ℤ) (k:ℤ×ℤ -> α):α:=match p with | (a,b)=>fI a fun a=>fI b fun b=>k (a,b)
private lemma q8 {α:Type} (p:ℤ×ℤ) (k:ℤ×ℤ -> α):fIP p k=k p:=by cases p with | mk a b=>simp [fIP,E6]
private def fL {α β:Type} (f:α -> (α -> β) -> β):List α -> (List α -> β) -> β
 | [],k=>k []
 | x :: xs,k=>f x fun x'=>fL f xs fun xs'=>k (x' :: xs')
private lemma u4 {α β:Type} (f:α -> (α -> β) -> β) (hf:∀ x k,f x k=k x):∀ (L:List α) (k:List α -> β),fL f L k=k L
 | [],_=>rfl
 | x :: xs,k=>by simp only [fL,hf,u4 f hf xs]
private def aa1:ℕ -> ℤ×ℤ -> ℤ×ℤ
 | 0,cs=>cs
 | n+1,cs=>fIP (P0 cs) fun cs'=>aa1 n cs'
private lemma ag5 (n:ℕ) (cs:ℤ×ℤ):aa1 n cs=(P0^[n]) cs:=by
 induction n generalizing cs with
 | zero=>rfl
 | succ n ih=>simp only [aa1,q8,Function.iterate_succ_apply];exact ih _
private def eCS (x:ℤ):ℤ×ℤ :=
 fI (x/1048576) fun y=>fI ((y*y)/S22) fun y2=>fI ((y2*y)/S22) fun y3 =>
 fI (S22 - y2/2) fun c0=>fI (y - y3/6) fun s0=>aa1 20 (c0,s0)
private lemma al4 (x:ℤ):eCS x=X1 x:=by unfold eCS X1;simp only [E6];exact ag5 20 _
private def gD {α:Type} [Inhabited α]:List α -> ℕ -> α
 | [],_=>default
 | x :: _,0=>x
 | _ :: xs,n+1=>gD xs n
private def dP (p:ℕ×ℕ):ℤ×ℤ:=((p.1:ℤ) - ac1,(p.2:ℤ) - ac1)
private def dP2 (p:ℕ×ℕ):ℤ×ℤ:=(((p.1:ℤ) - ac1)/10 ^ 10,((p.2:ℤ) - ac1)/10 ^ 10)
private noncomputable def qDF (p:ℕ) (θ:Hm p -> ℝ) (d:ZMod p) (k:Hm p):ℂ:=wP p (d*d)*(qC p d k:ℂ)*ac2 (θ k)
private noncomputable def qDU (p:ℕ) [NeZero p] (θ:Hm p -> ℝ) (k:Hm p):ℂ:=∑ d ∈ zE p,qDF p θ d k
private noncomputable def qF (p:ℕ) [NeZero p] (reps:List ℕ) (θ:Hm p -> ℝ) (i:Hm p):ℝ :=
 if i.1=0 then ((p:ℝ) - 2)*(qF1 p θ 0*star (qF1 p θ 0)).re - 2*(qF1 p θ 0*star (qU p θ)).re
 else let s:ℂ:=∑ d:ZMod p,qF1 p θ d*star (qF1 p θ (((gD reps ((i.1 - 1)/2):ℕ):ZMod p)*d));if i.1 % 2=1 then s.re else s.im
private noncomputable def qJ (p:ℕ) [NeZero p] (reps:List ℕ) (θ:Hm p -> ℝ) (i k:Hm p):ℝ :=
 if i.1=0 then 2*((p:ℝ) - 2)*(qDF p θ 0 k*star (qF1 p θ 0)).re - 2*((qDF p θ 0 k*star (qU p θ)).re+(qF1 p θ 0*star (qDU p θ k)).re)
 else let v:ZMod p:=((gD reps ((i.1 - 1)/2):ℕ):ZMod p)
  let s:ℂ:=∑ d:ZMod p,(qDF p θ d k*star (qF1 p θ (v*d))+qF1 p θ d*star (qDF p θ (v*d) k));if i.1 % 2=1 then s.re else s.im
private lemma qCL (p:ℕ) (d:ZMod p) (k:Hm p):|qC p d k| <= 2/(p:ℝ):=by
 unfold qC;rw [abs_mul,abs_of_nonneg (by positivity:(0:ℝ) <= 2/p)];exact (mL (Real.abs_cos_le_one _) (by positivity)).trans (le_of_eq (mul_one _))
private lemma V5 {p:ℕ} [NeZero p] (f:ZMod p -> ℂ) {B:ℝ} (hB:0 <= B) (hf:∀ d,‖f d‖ <= B) :
    ‖∑ d ∈ zE p,f d‖ <= (p:ℝ)*B:=(ab9 fun d _=>hf d).trans <| mR
  (by have h1:(zE p).card <= (univ:Finset (ZMod p)).card:=card_erase_le;rw [card_univ,ZMod.card] at h1;exact_mod_cast h1) hB
private lemma f1N (p:ℕ) [NeZero p] (hp:p % 2=1) (θ:Hm p -> ℝ) (d:ZMod p):‖qF1 p θ d‖ <= 1:=by
 have hre:(∑ x:ZMod p,(qG1 p θ x*star (qG1 p θ x)).re)=1:=by rw [<- re_sum];simpa using congrArg Complex.re (qGC p hp θ 0)
 have ht:∀ x:ZMod p,(qG1 p θ x*star (qG1 p θ x)).re=‖qG1 p θ x‖ ^ 2:=fun x=>by
  rw [<- Complex.normSq_eq_norm_sq,normSq_apply];simp only [star_def,mul_re,conj_re,conj_im];ring
 simp_rw [ht] at hre;have hle:‖qG1 p θ d‖ ^ 2 <= 1:=hre ▸ single_le_sum (fun x _=>sq_nonneg ‖qG1 p θ x‖) (mem_univ d)
 dsimp [qF1];rw [norm_mul,wPN,one_mul];nlinarith [norm_nonneg (qG1 p θ d)]
private lemma uN (p:ℕ) [NeZero p] (hp:p % 2=1) (θ:Hm p -> ℝ):‖qU p θ‖ <= p:=by dsimp [qU];simpa only [mul_one] using V5 (qF1 p θ) zero_le_one (f1N p hp θ)
private lemma ak3 (p:ℕ) (θ:Hm p -> ℝ) (d:ZMod p) (k:Hm p):‖qDF p θ d k‖ <= 2/(p:ℝ):=by
 dsimp [qDF];rw [norm_mul,norm_mul,wPN,one_mul,ai2,mul_one,C1];exact qCL p d k
private lemma duN (p:ℕ) [NeZero p] (θ:Hm p -> ℝ) (k:Hm p):‖qDU p θ k‖ <= 2:=by
 have hpr:(0:ℝ) < p:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
 exact (V5 _ (by positivity) fun d=>ak3 p θ d k).trans (le_of_eq (by field_simp))
private lemma f1L (p:ℕ) [NeZero p] (θ θ':Hm p -> ℝ) (d:ZMod p):‖qF1 p θ d - qF1 p θ' d‖ <= 2*dist θ θ':=by
 have hpr:(0:ℝ) < p:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
 have hm:(2:ℝ)*(((p - 1)/2:ℕ):ℝ) <= p:=by exact_mod_cast (show 2*((p - 1)/2) <= p by omega)
 dsimp [qF1,qG1];rw [<- mul_sub,norm_mul,wPN,one_mul,add_sub_add_left_eq_sub]
 have hs:=ac0 (s:=(univ:Finset (Hm p))) (B:=(2/(p:ℝ))*(2*dist θ θ')) fun k _=>by
  rw [<- mul_sub,norm_mul,C1]
  have hk:|θ k - θ' k| <= dist θ θ':=by simpa [Real.dist_eq] using dist_le_pi_dist θ θ' k
  exact mul_le_mul (qCL p d k) ((ai1 _ _).trans (mL hk (by norm_num))) (norm_nonneg _) (by positivity)
 rw [card_univ,Fintype.card_fin] at hs
 exact hs.trans (by rw [show (((p - 1)/2:ℕ):ℝ)*((2/(p:ℝ))*(2*dist θ θ'))=((2:ℝ)*(((p - 1)/2:ℕ):ℝ))/p*(2*dist θ θ') by ring];exact (mR ((div_le_one hpr).mpr hm) (by positivity)).trans (le_of_eq (one_mul _)))
private lemma uL (p:ℕ) [NeZero p] (θ θ':Hm p -> ℝ):‖qU p θ - qU p θ'‖ <= 2*(p:ℝ)*dist θ θ':=by
 dsimp [qU];rw [<- sum_sub_distrib];exact (V5 _ (by positivity) fun d=>f1L p θ θ' d).trans (le_of_eq (by ring))
private lemma ak4 (p:ℕ) (θ θ':Hm p -> ℝ) (d:ZMod p) (k:Hm p):‖qDF p θ d k - qDF p θ' d k‖ <= (4/(p:ℝ))*dist θ θ':=by
 dsimp [qDF];rw [<- mul_sub,norm_mul,norm_mul,wPN,one_mul,C1]
 have hk:|θ k - θ' k| <= dist θ θ':=by simpa [Real.dist_eq] using dist_le_pi_dist θ θ' k
 exact (mul_le_mul (qCL p d k) ((ak2 _ _).trans (mL hk (by norm_num))) (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
private lemma duL (p:ℕ) [NeZero p] (θ θ':Hm p -> ℝ) (k:Hm p):‖qDU p θ k - qDU p θ' k‖ <= 4*dist θ θ':=by
 have hpr:(0:ℝ) < p:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
 dsimp [qDU];rw [<- sum_sub_distrib];exact (V5 _ (by positivity) fun d=>ak4 p θ θ' d k).trans (le_of_eq (by field_simp))
private lemma qJL (p:ℕ) [NeZero p] (hp:p % 2=1) (hp2:2 <= p) (reps:List ℕ) (θ θ':Hm p -> ℝ) (i:Hm p) :
    ∑ k:Hm p,|qJ p reps θ i k - qJ p reps θ' i k| <= (30*(p:ℝ))*dist θ θ':=by
 have hpr:(0:ℝ) < p:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
 have hm:(((p - 1)/2:ℕ):ℝ) <= (p:ℝ)/2:=by
  have:(2:ℝ)*(((p - 1)/2:ℕ):ℝ) <= p:=by exact_mod_cast (show 2*((p - 1)/2) <= p by omega)
  linarith
 have hterm:∀ k:Hm p,|qJ p reps θ i k - qJ p reps θ' i k| <= 60*dist θ θ':=fun k=>by
  let D:=qDF p θ;let D':=qDF p θ';let F:=qF1 p θ;let F':=qF1 p θ'
  have hdf:∀ d1 d2,‖D d1 k*star (F d2) - D' d1 k*star (F' d2)‖ <= (8/(p:ℝ))*dist θ θ' :=
   fun d1 d2=>(X0 (ak4 p θ θ' d1 k) (f1N p hp θ d2) (ak3 p θ' d1 k) (f1L p θ θ' d2)).trans (le_of_eq (by ring))
  dsimp [qJ];by_cases hi0:i.1=0
  . simp only [hi0,↓reduceIte]
    let a:=(D 0 k*star (F 0)).re;let a':=(D' 0 k*star (F' 0)).re
    let b:=(D 0 k*star (qU p θ)).re;let b':=(D' 0 k*star (qU p θ')).re
    let c:=(F 0*star (qDU p θ k)).re;let c':=(F' 0*star (qDU p θ' k)).re
    have h1:|a - a'| <= (8/(p:ℝ))*dist θ θ':=by dsimp [a,a'];rw [<- sub_re];exact reN (hdf 0 0)
    have h2:|b - b'| <= 8*dist θ θ':=by
     dsimp [b,b'];rw [<- sub_re];exact reN ((X0 (ak4 p θ θ' 0 k) (uN p hp θ) (ak3 p θ' 0 k) (uL p θ θ')).trans (le_of_eq (by field_simp;ring)))
    have h3:|c - c'| <= 8*dist θ θ':=by
     dsimp [c,c'];rw [<- sub_re];exact reN ((X0 (f1L p θ θ' 0) (duN p θ k) (f1N p hp θ' 0) (duL p θ θ' k)).trans (le_of_eq (by ring)))
    have hp2r:(0:ℝ) <= (p:ℝ) - 2:=by
     have:(2:ℝ) <= p:=by exact_mod_cast hp2
     linarith
    change |(2*((p:ℝ) - 2)*a - 2*(b+c)) - (2*((p:ℝ) - 2)*a' - 2*(b' + c'))| <= _
    rw [show (2*((p:ℝ) - 2)*a - 2*(b+c)) - (2*((p:ℝ) - 2)*a' - 2*(b' + c')) =
     2*((p:ℝ) - 2)*(a - a') - 2*(b - b') - 2*(c - c') by ring]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_mul,abs_of_nonneg (by positivity:(0:ℝ) <= 2*((p:ℝ) - 2)),abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2),abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2)]
    have ht1:2*((p:ℝ) - 2) * |a - a'| <= 16*dist θ θ' :=
     (mL h1 (by positivity)).trans <| (mR (by linarith:2*((p:ℝ) - 2) <= 2*p) (by positivity)).trans (le_of_eq (by field_simp;ring))
    linarith [dist_nonneg (x:=θ) (y:=θ')]
  . simp only [hi0,↓reduceIte];set v:ZMod p:=((gD reps ((i.1 - 1)/2):ℕ):ZMod p)
    have hsn:‖(∑ d:ZMod p,(D d k*star (F (v*d))+F d*star (D (v*d) k))) -
      (∑ d:ZMod p,(D' d k*star (F' (v*d))+F' d*star (D' (v*d) k)))‖ <= 16*dist θ θ':=by
     have hs:=ac0 (s:=(univ:Finset (ZMod p))) (B:=(16/(p:ℝ))*dist θ θ') fun d _=>by
      rw [show (D d k*star (F (v*d))+F d*star (D (v*d) k)) - (D' d k*star (F' (v*d))+F' d*star (D' (v*d) k)) =
        (D d k*star (F (v*d)) - D' d k*star (F' (v*d)))+(F d*star (D (v*d) k) - F' d*star (D' (v*d) k)) by ring]
      have ha:=hdf d (v*d)
      have hb:‖F d*star (D (v*d) k) - F' d*star (D' (v*d) k)‖ <= (8/(p:ℝ))*dist θ θ' :=
       (X0 (f1L p θ θ' d) (ak3 p θ (v*d) k) (f1N p hp θ' d) (ak4 p θ θ' (v*d) k)).trans (le_of_eq (by ring))
      exact (norm_add_le _ _).trans (by linarith [show (8/(p:ℝ))*dist θ θ' + (8/(p:ℝ))*dist θ θ'=(16/(p:ℝ))*dist θ θ' by ring])
     rw [card_univ,ZMod.card] at hs;exact hs.trans (le_of_eq (by field_simp))
    by_cases hodd:i.1 % 2=1
    . simp only [hodd,↓reduceIte];rw [<- sub_re];exact reN (hsn.trans (by linarith [dist_nonneg (x:=θ) (y:=θ')]))
    . simp only [hodd,↓reduceIte];rw [<- sub_im];exact imN (hsn.trans (by linarith [dist_nonneg (x:=θ) (y:=θ')]))
 calc _ <= ∑ _k:Hm p,(60*dist θ θ'):=sum_le_sum fun k _=>hterm k
   _=(((p - 1)/2:ℕ):ℝ)*(60*dist θ θ'):=by simp
   _ <= ((p:ℝ)/2)*(60*dist θ θ'):=mR hm (by positivity)
   _=(30*(p:ℝ))*dist θ θ':=by ring
private lemma ao8 (p:ℕ) (θ v:Hm p -> ℝ) (d:ZMod p) (t:ℝ) :
    HasDerivAt (fun s:ℝ=>(qF1 p (fun k=>θ k+s*v k) d).re) (∑ k:Hm p,(qDF p (fun l=>θ l+t*v l) d k).re*v k) t /\
    HasDerivAt (fun s:ℝ=>(qF1 p (fun k=>θ k+s*v k) d).im) (∑ k:Hm p,(qDF p (fun l=>θ l+t*v l) d k).im*v k) t:=by
 let a:=(wP p (d*d)).re;let b:=(wP p (d*d)).im
 have h1p:((1:ℂ)/(p:ℂ))=(((1/(p:ℝ):ℝ):ℂ)):=by push_cast;rfl
 have hcs:∀ (k:Hm p) (u w:ℝ),HasDerivAt (fun s=>qC p d k*(u*Real.cos (θ k+s*v k)+w*Real.sin (θ k+s*v k)))
   (qC p d k*(w*Real.cos (θ k+t*v k) - u*Real.sin (θ k+t*v k))*v k) t:=fun k u w=>by
  have hdl:HasDerivAt (fun s:ℝ=>θ k+s*v k) (v k) t:=by simpa using (hasDerivAt_id t |>.mul_const (v k)).const_add (θ k)
  have h1:=(((Real.hasDerivAt_cos (θ k+t*v k)).comp t hdl).const_mul u |>.add (((Real.hasDerivAt_sin (θ k+t*v k)).comp t hdl).const_mul w)).const_mul (qC p d k)
  rwa [show qC p d k*(u*(-Real.sin (θ k+t*v k)*v k)+w*(Real.cos (θ k+t*v k)*v k))=qC p d k*(w*Real.cos (θ k+t*v k) - u*Real.sin (θ k+t*v k))*v k by ring] at h1
 constructor
 . rw [show (fun s:ℝ=>(qF1 p (fun k=>θ k+s*v k) d).re)=fun s=>a*(1/(p:ℝ)) + ∑ k:Hm p,qC p d k*(a*Real.cos (θ k+s*v k)+(-b)*Real.sin (θ k+s*v k)) from
    funext fun s=>by dsimp [qF1,qG1];rw [mul_re,add_re,add_im,re_sum,im_sum,h1p,ofReal_re,ofReal_im,zero_add,mul_add,mul_sum,mul_sum,add_sub_assoc,<- sum_sub_distrib];congr 1;exact sum_congr rfl fun k _=>by simp [a,b];ring]
   exact (HasDerivAt.fun_sum fun k _=>by have h:=hcs k a (-b);rwa [show qC p d k*((-b)*Real.cos (θ k+t*v k) - a*Real.sin (θ k+t*v k))*v k=(qDF p (fun l=>θ l+t*v l) d k).re*v k by congr 1;simp [qDF,a,b];ring] at h).const_add _
 . rw [show (fun s:ℝ=>(qF1 p (fun k=>θ k+s*v k) d).im)=fun s=>b*(1/(p:ℝ)) + ∑ k:Hm p,qC p d k*(b*Real.cos (θ k+s*v k)+a*Real.sin (θ k+s*v k)) from
    funext fun s=>by dsimp [qF1,qG1];rw [mul_im,add_re,add_im,re_sum,im_sum,h1p,ofReal_re,ofReal_im,zero_add,mul_add,mul_sum,mul_sum,add_left_comm,<- sum_add_distrib];congr 1;exact sum_congr rfl fun k _=>by simp [a,b];ring]
   exact (HasDerivAt.fun_sum fun k _=>by have h:=hcs k b a;rwa [show qC p d k*(a*Real.cos (θ k+t*v k) - b*Real.sin (θ k+t*v k))*v k=(qDF p (fun l=>θ l+t*v l) d k).im*v k by congr 1;simp [qDF,a,b];ring] at h).const_add _
private lemma msD {f g:ℝ -> ℂ} {df dg:ℂ} {t:ℝ}
    (hf1:HasDerivAt (fun s=>(f s).re) df.re t) (hf2:HasDerivAt (fun s=>(f s).im) df.im t)
    (hg1:HasDerivAt (fun s=>(g s).re) dg.re t) (hg2:HasDerivAt (fun s=>(g s).im) dg.im t) :
    HasDerivAt (fun s=>(f s*star (g s)).re) ((df*star (g t)+f t*star dg).re) t /\
    HasDerivAt (fun s=>(f s*star (g s)).im) ((df*star (g t)+f t*star dg).im) t:=by
 constructor
 . rw [show (fun s=>(f s*star (g s)).re)=fun s=>(f s).re*(g s).re+(f s).im*(g s).im from funext fun s=>by simp only [star_def,mul_re,conj_re,conj_im];ring]
   have h1:=(hf1.mul hg1).add (hf2.mul hg2)
   rwa [show df.re*(g t).re+(f t).re*dg.re+(df.im*(g t).im+(f t).im*dg.im)=(df*star (g t)+f t*star dg).re by simp only [add_re,star_def,mul_re,conj_re,conj_im];ring] at h1
 . rw [show (fun s=>(f s*star (g s)).im)=fun s=>(f s).im*(g s).re - (f s).re*(g s).im from funext fun s=>by simp only [star_def,mul_im,conj_re,conj_im];ring]
   have h1:=(hf2.mul hg1).sub (hf1.mul hg2)
   rwa [show df.im*(g t).re+(f t).im*dg.re - (df.re*(g t).im+(f t).re*dg.im)=(df*star (g t)+f t*star dg).im by simp only [add_im,star_def,mul_im,conj_re,conj_im];ring] at h1
private lemma qFD (p:ℕ) [NeZero p] (reps:List ℕ) (θ v:Hm p -> ℝ) (i:Hm p) (t:ℝ) :
    HasDerivAt (fun s:ℝ=>qF p reps (fun k=>θ k+s*v k) i) (∑ k:Hm p,qJ p reps (fun l=>θ l+t*v l) i k*v k) t:=by
 let f (s:ℝ) (d:ZMod p):=qF1 p (fun k=>θ k+s*v k) d
 let θt:Hm p -> ℝ:=fun l=>θ l+t*v l;let F:=qF1 p θt;let DF:=qDF p θt
 let dfc (d:ZMod p):ℂ:=∑ k:Hm p,DF d k*(v k:ℂ)
 have hdf:∀ d,HasDerivAt (fun s=>(f s d).re) (dfc d).re t/\HasDerivAt (fun s=>(f s d).im) (dfc d).im t:=fun d=>by
  obtain ⟨h1,h2⟩:=ao8 p θ v d t
  rw [show (dfc d).re=∑ k,(DF d k).re*v k by simp [dfc,re_sum,mul_re],show (dfc d).im=∑ k,(DF d k).im*v k by simp [dfc,im_sum,mul_im]];exact ⟨h1,h2⟩
 dsimp [qF,qJ];by_cases hi0:i.1=0
 . simp only [hi0,↓reduceIte];let dUc:ℂ:=∑ k:Hm p,qDU p θt k*(v k:ℂ)
   have hdUc:(∑ d ∈ zE p,dfc d)=dUc:=by dsimp [dfc,dUc,qDU,DF];rw [sum_comm];exact sum_congr rfl fun k _=>(sum_mul _ _ _).symm
   have hdU:HasDerivAt (fun s=>(qU p (fun k=>θ k+s*v k)).re) dUc.re t/\HasDerivAt (fun s=>(qU p (fun k=>θ k+s*v k)).im) dUc.im t :=
    ⟨by rw [show (fun s=>(qU p (fun k=>θ k+s*v k)).re)=fun s=>∑ d ∈ zE p,(f s d).re from funext fun s=>by simp [qU,f,re_sum],<- hdUc,re_sum];exact HasDerivAt.fun_sum fun d _=>(hdf d).1,
     by rw [show (fun s=>(qU p (fun k=>θ k+s*v k)).im)=fun s=>∑ d ∈ zE p,(f s d).im from funext fun s=>by simp [qU,f,im_sum],<- hdUc,im_sum];exact HasDerivAt.fun_sum fun d _=>(hdf d).2⟩
   have hcomb:=((msD (hdf 0).1 (hdf 0).2 (hdf 0).1 (hdf 0).2).1.const_mul ((p:ℝ) - 2)).sub ((msD (hdf 0).1 (hdf 0).2 hdU.1 hdU.2).1.const_mul 2)
   have hsym:(F 0*star (dfc 0)).re=(dfc 0*star (F 0)).re:=by simp only [star_def,mul_re,conj_re,conj_im];ring
   have hmr:∀ (g:Hm p -> ℂ) (c:ℂ),((∑ k,g k*(v k:ℂ))*star c).re=∑ k,(g k*star c).re*v k:=fun g c=>by
    simp only [sum_mul,re_sum];exact sum_congr rfl fun k _=>by simp only [star_def,mul_re,mul_im,conj_re,conj_im,ofReal_re,ofReal_im];ring
   have h3:(F 0*star dUc).re=∑ k,(F 0*star (qDU p θt k)).re*v k:=by
    simp only [dUc,star_sum,mul_sum,re_sum];exact sum_congr rfl fun k _=>by simp only [star_mul',star_def,mul_re,mul_im,conj_re,conj_im,ofReal_re,ofReal_im];ring
   rwa [show ((p:ℝ) - 2)*(dfc 0*star (F 0)+F 0*star (dfc 0)).re - 2*(dfc 0*star (qU p θt)+F 0*star dUc).re =
    ∑ k:Hm p,(2*((p:ℝ) - 2)*(DF 0 k*star (F 0)).re - 2*((DF 0 k*star (qU p θt)).re+(F 0*star (qDU p θt k)).re))*v k by
     rw [add_re,hsym,add_re,hmr,hmr,h3];simp_rw [mul_add,sub_mul,add_mul,mul_assoc,sum_sub_distrib,sum_add_distrib,<- mul_sum];ring] at hcomb
 . simp only [hi0,↓reduceIte];set w:ZMod p:=((gD reps ((i.1 - 1)/2):ℕ):ZMod p)
   let D (d:ZMod p) (k:Hm p):=DF d k*star (F (w*d))+F d*star (DF (w*d) k)
   let G (d:ZMod p):=dfc d*star (F (w*d))+F d*star (dfc (w*d))
   have hsc:(∑ d:ZMod p,G d)=∑ k:Hm p,(∑ d:ZMod p,D d k)*(v k:ℂ):=by
    have h1:∀ d,G d=∑ k:Hm p,D d k*(v k:ℂ):=fun d=>by
     simp only [G,dfc,D,sum_mul,star_sum,mul_sum,<- sum_add_distrib];exact sum_congr rfl fun k _=>by simp only [star_mul',star_def,conj_ofReal];ring
    simp_rw [h1];rw [sum_comm];exact sum_congr rfl fun k _=>(sum_mul _ _ _).symm
   let S (s:ℝ):ℂ:=∑ d:ZMod p,f s d*star (f s (w*d))
   by_cases hodd:i.1 % 2=1
   . simp only [hodd,↓reduceIte]
     change HasDerivAt (fun s=>(S s).re) (∑ k:Hm p,(∑ d:ZMod p,D d k).re*v k) t
     rw [show (fun s=>(S s).re)=fun s=>∑ d:ZMod p,(f s d*star (f s (w*d))).re from funext fun s=>by simp [S,re_sum]]
     have hd_s:=HasDerivAt.fun_sum fun d (_:d ∈ univ)=>(msD (hdf d).1 (hdf d).2 (hdf (w*d)).1 (hdf (w*d)).2).1
     have hrc:=congrArg Complex.re hsc;simp only [re_sum,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] at hrc
     rwa [show (∑ k:Hm p,(∑ d:ZMod p,D d k).re*v k)=∑ d:ZMod p,(G d).re by simp_rw [re_sum];exact hrc.symm]
   . simp only [hodd,↓reduceIte]
     change HasDerivAt (fun s=>(S s).im) (∑ k:Hm p,(∑ d:ZMod p,D d k).im*v k) t
     rw [show (fun s=>(S s).im)=fun s=>∑ d:ZMod p,(f s d*star (f s (w*d))).im from funext fun s=>by simp [S,im_sum]]
     have hd_s:=HasDerivAt.fun_sum fun d (_:d ∈ univ)=>(msD (hdf d).1 (hdf d).2 (hdf (w*d)).1 (hdf (w*d)).2).2
     have hic:=congrArg Complex.im hsc;simp only [im_sum,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add] at hic
     rwa [show (∑ k:Hm p,(∑ d:ZMod p,D d k).im*v k)=∑ d:ZMod p,(G d).im by simp_rw [im_sum];exact hic.symm]
private lemma ak5 {α:Type*} [AddCommMonoid α] (n:ℕ) (f:ℕ -> α) (init:α) :
    (List.range n).foldl (fun acc i=>acc+f i) init=init + ∑ i:Fin n,f i.1:=by
 induction n generalizing init with
 | zero=>simp
 | succ n ih=>rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,Fin.sum_univ_castSucc];dsimp;rw [add_assoc]
private lemma af7 (n:ℕ) (f:ℕ -> ℤ×ℤ) (init:ℤ×ℤ) :
    (List.range n).foldl (fun acc i=>(acc.1+(f i).1,acc.2+(f i).2)) init=(init.1 + ∑ i:Fin n,(f i.1).1,init.2 + ∑ i:Fin n,(f i.1).2):=by
 induction n generalizing init with
 | zero=>simp
 | succ n ih=>rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc];ext <;> dsimp <;> ring
private lemma an7 (S:ℤ) (n:ℕ) (f:ℕ -> ℤ×ℤ) :
    o2 S ((List.range n).foldl (fun (acc:ℤ×ℤ) d=>let v:=f d;(acc.1+v.1,acc.2+v.2)) (0,0))=∑ i:Fin n,o2 S (f i.1):=by
 have h:=af7 n f (0,0);apply Complex.ext <;> (simp only [o2,h,zero_add,re_sum,im_sum];push_cast;rw [sum_div])
private lemma d2E (q:ℕ×ℕ):‖i4 (dP2 q) - toC (dP q)‖ <= 2/(S12:ℝ):=by
 rw [show toC (dP q)=⟨(((q.1:ℤ) - ac1:ℤ):ℝ)/(((10 ^ 10:ℤ):ℝ)*S12),(((q.2:ℤ) - ac1:ℤ):ℝ)/(((10 ^ 10:ℤ):ℝ)*S12)⟩ by
  apply Complex.ext <;> (simp only [toC,o2,dP,c7,S12];push_cast;ring)]
 exact W9 (by decide) (by decide) _ _
private lemma K0 (p a b:ℕ):((a:ZMod p)*(b:ZMod p))=(((a*b) % p:ℕ):ZMod p):=by rw [<- Nat.cast_mul];exact (ZMod.natCast_mod _ p).symm
private lemma nP1 {p:ℕ} (hp2:2 <= p):‖(p:ℂ) - 1‖ <= p:=by
 have h2:(2:ℝ) <= p:=by exact_mod_cast hp2
 rw [show (p:ℂ) - 1=(((p:ℝ) - 1:ℝ):ℂ) by push_cast;rfl,C1,abs_of_nonneg (by linarith)];linarith
private lemma af8 {p:ℕ} (hp2:2 <= p) {a b:ℂ} {ea eb:ℝ} (ha:‖a‖ <= ea) (hb:‖b‖ <= eb) :
    ‖((p:ℂ) - 1)*a - b‖ <= (p:ℝ)*ea+eb :=
 (norm_sub_le _ _).trans (by rw [norm_mul];exact add_le_add (mul_le_mul (nP1 hp2) ha (norm_nonneg _) (by positivity)) hb)
private lemma Y8 (z:ℤ):((z.natAbs:ℕ):ℝ)=|(z:ℝ)|:=by rw [<- Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
private def ai4 (p:ℕ) (wT zT:List (ℕ×ℕ)) (d:ℕ):ℤ×ℤ :=
 let g:=(List.range ((p - 1)/2)).foldl (fun (acc:ℤ×ℤ) k =>
  fI ((dP (gD wT (((k+1)*d) % p))).1) fun c=>fIP (dP (gD zT k)) fun z =>
  fIP (acc.1+2*((c*z.1)/S22),acc.2+2*((c*z.2)/S22)) id) (S22,0)
 fIP g fun g=>fIP (dP (gD wT ((d*d) % p))) fun w=>fIP (g.1/(p:ℤ),g.2/(p:ℤ)) fun gp=>cM w gp
private def T8 (p:ℕ) (fT:List (ℕ×ℕ)):ℤ×ℤ :=
 (List.range (p - 1)).foldl (fun (acc:ℤ×ℤ) d=>fIP (dP (gD fT (d+1))) fun v=>fIP (acc.1+v.1,acc.2+v.2) id) (0,0)
private def ai5 (p:ℕ) (reps:List ℕ):Bool :=
 let m:=(p - 1)/2
 reps.length == (m - 1)/2 && (List.range (p - 1)).all fun w0 =>
  let w:=w0+1;if (w*w) % p == 1 then true
  else (List.range ((m - 1)/2)).any fun r=>let v:=gD reps r;v != 0 && v < p && (w == v || (w+v) % p == 0 || (w*v) % p == 1 || (w*(p - v)) % p == 1)
private def cTh (m:ℕ) (th:List ℕ):Bool:=(List.range m).all fun k=>(((gD th k:ℕ):ℤ) - E14).natAbs <= 70000000000000
private def cW (p:ℕ) (wT:List (ℕ×ℕ)):Bool:=(List.range p).all fun a=>dP (gD wT a) == eCS ((2*piS*(a:ℤ))/p)
private def cZ (m:ℕ) (th:List ℕ) (zT:List (ℕ×ℕ)):Bool:=(List.range m).all fun k=>dP (gD zT k) == eCS ((((gD th k:ℕ):ℤ) - E14)*10 ^ 9)
private def cF1 (p:ℕ) (wT zT fT:List (ℕ×ℕ)):Bool:=(List.range p).all fun d=>dP (gD fT d) == ai4 p wT zT d
private def qFI (p:ℕ) (reps:List ℕ) (fT:List (ℕ×ℕ)):List ℤ :=
 let m:=(p - 1)/2
 fIP (dP (gD fT 0)) fun f0=>fIP (T8 p fT) fun U =>
 (List.range m).map fun i =>
  if i == 0 then ((p:ℤ) - 2)*(cMC f0 f0).1 - 2*(cMC f0 U).1
  else let v:=gD reps ((i - 1)/2)
   let s:=(List.range p).foldl (fun (acc:ℤ×ℤ) d =>
    fIP (dP (gD fT d)) fun fd=>fIP (dP (gD fT ((v*d) % p))) fun fvd =>
    fIP (cMC fd fvd) fun mc=>fIP (acc.1+mc.1,acc.2+mc.2) id) (0,0)
   if i % 2 == 1 then s.1 else s.2
private def am3 (p:ℕ) (fT:List (ℕ×ℕ)):Bool :=
 fIP (dP (gD fT 0)) fun f0=>fIP (T8 p fT) fun U =>
 (((p:ℤ) - 1)*f0.1 - U.1).natAbs+(((p:ℤ) - 1)*f0.2 - U.2).natAbs >= (S22/2).toNat
private def cMA (m MA3:ℕ) (A:List (List ℕ)):Bool :=
 (List.range m).all fun i=>let row:=gD A i;(List.range m).foldl (fun acc j=>fN (acc+(((gD row j:ℕ):ℤ) - 30000).natAbs) id) 0 <= MA3
private def cAF (p:ℕ) (reps:List ℕ) (fT:List (ℕ×ℕ)) (A:List (List ℕ)):Bool :=
 let m:=(p - 1)/2
 fL fI (qFI p reps fT) fun F =>
 (List.range m).all fun i=>let row:=gD A i;((List.range m).foldl (fun acc j=>fI (acc+(((gD row j:ℕ):ℤ) - 30000)*gD F j) id) 0).natAbs <= 10000000000000000
private def dLP:List ℤ -> List (ℤ×ℤ) -> ℤ -> ℤ -> ℤ×ℤ
 | c :: cs,p :: ps,ar,ai=>fI (ar+c*p.1) fun ar'=>fI (ai+c*p.2) fun ai'=>dLP cs ps ar' ai'
 | _,_,ar,ai=>(ar,ai)
private structure J8Ctx where
 z12:List (ℤ×ℤ)
 f12:List (ℤ×ℤ)
 wSq:List (ℤ×ℤ)
 cTab:List (List ℤ)
 f0:ℤ×ℤ
 base0:ℤ×ℤ
private def ak6 {α:Type} (c:J8Ctx) (k:J8Ctx -> α):α :=
 fL fIP c.z12 fun z12=>fL fIP c.f12 fun f12=>fL fIP c.wSq fun wSq =>
 fL (fL fI) c.cTab fun cTab=>fIP c.f0 fun f0=>fIP c.base0 fun base0=>k ⟨z12,f12,wSq,cTab,f0,base0⟩
private lemma ak7 {α:Type} (c:J8Ctx) (k:J8Ctx -> α):ak6 c k=k c:=by
 cases c;simp only [ak6,u4 _ q8,u4 _ (u4 _ E6),q8]
private def aa2 (p:ℕ) (wT zT fT:List (ℕ×ℕ)):J8Ctx :=
 fL fIP ((List.range p).map fun a=>dP2 (gD wT a)) fun w12 =>
 fL fI ((List.range p).map fun a=>(gD w12 a).1) fun c12 =>
 let z12:=(List.range ((p - 1)/2)).map fun k=>dP2 (gD zT k);let f12:=(List.range p).map fun d=>dP2 (gD fT d)
 let wSq:=(List.range p).map fun d=>gD w12 ((d*d) % p);let cTab:=(List.range p).map fun a=>(List.range p).map fun d=>gD c12 ((a*d) % p)
 let f0:=gD f12 0;let U:=(List.range (p - 1)).foldl (fun (acc:ℤ×ℤ) d=>fIP (gD f12 (d+1)) fun v=>fIP (acc.1+v.1,acc.2+v.2) id) (0,0)
 ⟨z12,f12,wSq,cTab,f0,(((p:ℤ) - 1)*f0.1 - U.1,((p:ℤ) - 1)*f0.2 - U.2)⟩
private def jV0 (p:ℕ) (ctx:J8Ctx) (k:ℕ):ℤ :=
 fIP (gD ctx.z12 k) fun z=>let iz:ℤ×ℤ:=(-z.2,z.1)
 fIP (dLP (gD ctx.cTab (k+1)) ctx.wSq 0 0) fun W=>fIP (W.1/S12,W.2/S12) fun Ws=>fIP (ah9 iz Ws) fun izW =>
 (4*((G4 iz ctx.base0).1 - (G4 ctx.f0 izW).1))/p
private def jPQ (p v:ℕ) (ctx:J8Ctx):List (ℤ×ℤ)×List (ℤ×ℤ) :=
 ((List.range p).map fun d=>G4 (gD ctx.wSq d) (gD ctx.f12 ((v*d) % p)),(List.range p).map fun d=>G4 (gD ctx.f12 d) (gD ctx.wSq ((v*d) % p)))
private def jVR (p v:ℕ) (ctx:J8Ctx) (P Q:List (ℤ×ℤ)) (k:ℕ):ℤ×ℤ :=
 fIP (gD ctx.z12 k) fun z=>let iz:ℤ×ℤ:=(-z.2,z.1)
 fIP (dLP (gD ctx.cTab (k+1)) P 0 0) fun S1=>fIP (dLP (gD ctx.cTab (((k+1)*v) % p)) Q 0 0) fun S2 =>
 fIP (S1.1/S12,S1.2/S12) fun S1s=>fIP (S2.1/S12,S2.2/S12) fun S2s =>
 fIP (ah9 iz S1s) fun t1=>fIP (G4 S2s iz) fun t2=>((2*(t1.1+t2.1))/p,(2*(t1.2+t2.2))/p)
private def cJ8 (p:ℕ) (reps:List ℕ) (wT zT fT:List (ℕ×ℕ)) (J8:List (List ℕ)):Bool :=
 let m:=(p - 1)/2;ak6 (aa2 p wT zT fT) fun ctx=>let j0:=gD J8 0
 ((List.range m).all fun k=>(jV0 p ctx k/10000 - (((gD j0 k:ℕ):ℤ) - E10)).natAbs <= 20) &&
 ((List.range ((m - 1)/2)).all fun r =>
  let v:=gD reps r;let pq:=jPQ p v ctx;let j1:=gD J8 (2*r+1);let j2:=gD J8 (2*r+2)
  fL fIP pq.1 fun P=>fL fIP pq.2 fun Q =>
  (List.range m).all fun k=>fIP (jVR p v ctx P Q k) fun vr =>
   (vr.1/10000 - (((gD j1 k:ℕ):ℤ) - E10)).natAbs <= 20 && (vr.2/10000 - (((gD j2 k:ℕ):ℤ) - E10)).natAbs <= 20)
private def am4 (m:ℕ) (A J8:List (List ℕ)):Bool :=
 (List.range m).all fun i=>let row:=gD A i
  (List.range m).foldl (fun acc j =>
   fI ((List.range m).foldl (fun a k=>fI (a+(((gD row k:ℕ):ℤ) - 30000)*(((gD (gD J8 k) j:ℕ):ℤ) - E10)) id) 0) fun dot =>
   fN (acc+((if i == j then E11 else 0) - dot).natAbs) id) 0 <= 20000000000
private def eP (v:ℤ×ℤ):ℕ×ℕ:=((v.1+ac1).toNat,(v.2+ac1).toNat)
private def mW (p:ℕ):List (ℕ×ℕ):=(List.range p).map fun a=>eP (eCS ((2*piS*(a:ℤ))/p))
private def mZ (th:List ℕ):List (ℕ×ℕ):=th.map fun t=>eP (eCS ((((t:ℕ):ℤ) - E14)*10 ^ 9))
private def mF (p:ℕ) (wT zT:List (ℕ×ℕ)):List (ℕ×ℕ):=(List.range p).map fun d=>eP (ai4 p wT zT d)
private def an8 (p:ℕ) (reps:List ℕ) (wT zT fT:List (ℕ×ℕ)):List (List ℕ) :=
 let m:=(p - 1)/2;ak6 (aa2 p wT zT fT) fun ctx =>
 ((List.range m).map fun k=>(jV0 p ctx k/10000+E10).toNat) ::
 ((List.range ((m - 1)/2)).flatMap fun r =>
  let v:=gD reps r;let pq:=jPQ p v ctx
  fL fIP pq.1 fun P=>fL fIP pq.2 fun Q =>
  fL fIP ((List.range m).map fun k=>jVR p v ctx P Q k) fun vs =>
  [vs.map fun q=>(q.1/10000+E10).toNat,vs.map fun q=>(q.2/10000+E10).toNat])
private def ae7 (p MA3:ℕ) (reps th:List ℕ) (A:List (List ℕ)):Bool :=
 let m:=(p - 1)/2
 fL fP (mW p) fun wT=>fL fP (mZ th) fun zT=>fL fP (mF p wT zT) fun fT=>fL (fL fN) (an8 p reps wT zT fT) fun J8 =>
 ai5 p reps && cTh m th && cW p wT && cZ m th zT && cF1 p wT zT fT && am3 p fT && cMA m MA3 A && cAF p reps fT A && cJ8 p reps wT zT fT J8 && am4 m A J8
private lemma ak8 (cs1 cs2:List ℤ) (ps1 ps2:List (ℤ×ℤ)) (h:cs1.length=ps1.length) (ar ai:ℤ) :
    dLP (cs1 ++ cs2) (ps1 ++ ps2) ar ai=let r:=dLP cs1 ps1 ar ai;dLP cs2 ps2 r.1 r.2:=by
 induction cs1 generalizing ps1 ar ai with
 | nil=>cases ps1 with | nil=>rfl | cons _ _=>simp at h
 | cons c cs ih=>cases ps1 with | nil=>simp at h | cons p ps=>simp only [List.cons_append,dLP,E6];exact ih ps (by simpa using h) _ _
private lemma ak9 (n:ℕ) (f:ℕ -> ℤ) (g:ℕ -> ℤ×ℤ) (ar ai:ℤ) :
    dLP ((List.range n).map f) ((List.range n).map g) ar ai=(ar + ∑ i:Fin n,f i.1*(g i.1).1,ai + ∑ i:Fin n,f i.1*(g i.1).2):=by
 induction n generalizing ar ai with
 | zero=>simp [dLP]
 | succ n ih =>
  rw [List.range_succ,List.map_append,List.map_append,ak8 _ _ _ _ (by simp),ih]
  simp only [List.map_singleton,dLP,E6,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last];exact Prod.ext (by ring) (by ring)
private lemma X3 {n:ℕ} {f:ℕ -> Bool} (h:(List.range n).all f=true):∀ i < n,f i=true :=
 fun i hi=>(List.all_eq_true.mp h) i (List.mem_range.mpr hi)
private lemma ai6 {α:Type} [Inhabited α]:∀ (L:List α) (i:ℕ) (h:i < L.length),gD L i=L[i]
 | [],_,h=>absurd h (Nat.not_lt_zero _)
 | _ :: _,0,_=>rfl
 | _ :: xs,n+1,h=>ai6 xs n (Nat.lt_of_succ_lt_succ h)
private lemma O1 {α:Type} [Inhabited α] {n i:ℕ} (f:ℕ -> α) (hi:i < n):gD ((List.range n).map f) i=f i:=by
 rw [ai6 _ _ (by simp [hi])];simp
private lemma al0 (p:ℕ) [NeZero p] {M:Type*} [AddCommMonoid M] (f:ZMod p -> M):(∑ d:ZMod p,f d)=∑ i:Fin p,f ((i.1:ℕ):ZMod p) :=
 sum_nbij (fun d=>⟨d.val,ZMod.val_lt d⟩) (fun _ _=>mem_univ _) (fun _ _ _ _ h=>(ZMod.val_injective p) (congrArg Fin.val h))
  (fun i _=>⟨(i.1:ZMod p),mem_univ _,Fin.ext (ZMod.val_natCast_of_lt i.2)⟩) (fun d _=>by rw [ZMod.natCast_zmod_val])
private lemma an9 (p:ℕ) [NeZero p] {M:Type*} [AddCommMonoid M] (f:ZMod p -> M):(∑ d ∈ zE p,f d)=∑ i:Fin (p - 1),f (((i.1+1:ℕ):ZMod p)):=by
 have hp0:0 < p:=Nat.pos_of_ne_zero (NeZero.ne p)
 have hvp:∀ {d:ZMod p},d ∈ zE p -> 0 < d.val:=fun hd=>Nat.pos_of_ne_zero fun h=>ne_of_mem_erase hd ((ZMod.val_eq_zero _).mp h)
 refine sum_bij (fun d hd=>⟨d.val - 1,by have:=ZMod.val_lt d;have:=hvp hd;omega⟩) (fun _ _=>mem_univ _)
  (fun d1 hd1 d2 hd2 heq=>(ZMod.val_injective p) (by have:=hvp hd1;have:=hvp hd2;have:=congrArg Fin.val heq;dsimp at this;omega))
  (fun i _=>⟨((i.1+1:ℕ):ZMod p),mem_erase.mpr ⟨fun h0=>by have:=congrArg ZMod.val h0;rw [ZMod.val_natCast_of_lt (show i.1+1 < p by omega),ZMod.val_zero] at this;omega,mem_univ _⟩,
   Fin.ext (by dsimp;rw [ZMod.val_natCast_of_lt (show i.1+1 < p by omega)];omega)⟩)
  (fun d hd=>by have:=hvp hd;rw [show d.val - 1+1=d.val by omega,ZMod.natCast_zmod_val])
private lemma al5 {S:ℤ} {p:ℕ} [NeZero p] {f:ℕ -> ℤ×ℤ} {g:ZMod p -> ℂ} {e:ℝ} (he:0 <= e)
    (hf:∀ d < p,‖o2 S (f d) - g (d:ZMod p)‖ <= e) :
    ‖o2 S ((List.range (p - 1)).foldl (fun (acc:ℤ×ℤ) d=>let v:=f (d+1);(acc.1+v.1,acc.2+v.2)) (0,0)) - ∑ d ∈ zE p,g d‖ <= (p:ℝ)*e:=by
 rw [an7,an9 p]
 exact (ac0 fun i _=>hf (i.1+1) (by have:=Nat.pos_of_ne_zero (NeZero.ne p);omega)).trans
  (by simp only [card_univ,Fintype.card_fin];exact mR (by exact_mod_cast Nat.sub_le p 1) he)
private noncomputable def θOf (p:ℕ) (th:List ℕ):Hm p -> ℝ:=fun k=>((((gD th k.1:ℕ):ℤ) - E14:ℤ):ℝ)/(10 ^ 13:ℝ)
private lemma ao9 (p:ℕ) [Fact p.Prime] (hp3:p % 4=3) (reps th:List ℕ) (wT zT fT:List (ℕ×ℕ))
    (hth:cTh ((p - 1)/2) th=true) (hw:cW p wT=true)
    (hz:cZ ((p - 1)/2) th zT=true) (hf1:cF1 p wT zT fT=true) :
    let θ0:=θOf p th
    (∀ a < p,‖toC (dP (gD wT a)) - wP p (a:ZMod p)‖ <= (2:ℝ)/10 ^ 14) /\
    (∀ k:Hm p,‖toC (dP (gD zT k.1)) - cis (θ0 k)‖ <= (1:ℝ)/10 ^ 14) /\
    (∀ d < p,‖toC (dP (gD fT d)) - qF1 p θ0 (d:ZMod p)‖ <= (1:ℝ)/10 ^ 13) /\
    ‖toC (T8 p fT) - qU p θ0‖ <= (p:ℝ)/10 ^ 13 /\
    (∀ i:Hm p,|((gD (qFI p reps fT) i.1:ℤ):ℝ)/S22 - qF p reps θ0 i| <= (10*(p:ℝ))/10 ^ 13):=by
 have hp0:0 < p:=(Fact.out:p.Prime).pos;have:NeZero p:=⟨ne_of_gt hp0⟩
 have hpo:p % 2=1:=by omega
 have hp2:2 <= p:=by omega
 have hpr:(0:ℝ) < p:=Nat.cast_pos.mpr hp0
 let m:=(p - 1)/2
 have hm2:(2:ℝ)*m <= p:=by exact_mod_cast (show 2*m <= p by omega)
 have hS:(0:ℝ) < S22:=by norm_num [c7]
 let W (a:ℕ):=dP (gD wT a);let Z (k:ℕ):=dP (gD zT k);let F1 (d:ℕ):=dP (gD fT d)
 let tI:Fin m -> ℤ:=fun k=>((gD th k.1:ℕ):ℤ) - E14;let θ0:=θOf p th
 let t2p:ℂ:=((2/(p:ℝ):ℝ):ℂ);let F:=qF1 p θ0
 have hwE:∀ a < p,‖toC (W a) - wP p (a:ZMod p)‖ <= (2:ℝ)/10 ^ 14:=fun a ha=>by
  have hwa:W a=X1 ((2*piS*(a:ℤ))/p):=by have h1:=X3 hw a ha;rwa [beq_iff_eq,al4] at h1
  set x:ℤ:=(2*piS*(a:ℤ))/p
  have hx_nn:0 <= x:=Int.ediv_nonneg (mul_nonneg (mul_nonneg (by decide) (by decide:(0:ℤ) <= piS)) (Nat.cast_nonneg a)) (by omega)
  have hx_le:x <= 7*S22:=(Int.ediv_le_iff_le_mul (by omega)).mpr
   (lt_of_le_of_lt ((mul_le_mul_of_nonneg_right (by decide:2*piS <= 7*S22) (by omega)).trans (mul_le_mul_of_nonneg_left (by omega:(a:ℤ) <= p) (by decide))) (by omega))
  have h1:‖toC (W a) - cis ((x:ℝ)/S22)‖ <= (1:ℝ)/10 ^ 14:=by rw [hwa];exact X2 x (by rw [abs_of_nonneg hx_nn];exact hx_le)
  have hpi':|(piS:ℝ)/S22 - Real.pi| <= (1:ℝ)/10 ^ 21:=by
   rw [abs_sub_comm,show (piS:ℝ)/S22=(31415926535897932384626:ℝ)/10 ^ 22 by norm_num [piS,c7]];exact R0
  have hang:|(x:ℝ)/S22 - 2*Real.pi*(a:ℝ)/p| <= (1:ℝ)/10 ^ 20:=by
   have hd:=al3 (S:=S22) (by decide) hp0 (c:=2*(a:ℤ)) (by omega) hpi'
   rw [show (2*(a:ℤ))*piS=2*piS*(a:ℤ) by ring,show ((2*(a:ℤ):ℤ):ℝ)/p*Real.pi=2*Real.pi*(a:ℝ)/p by push_cast;ring] at hd
   have ha_div:((2*(a:ℤ):ℤ):ℝ)/p <= 2:=by rw [div_le_iff₀ hpr];push_cast;have:(a:ℝ) <= p:=Nat.cast_le.mpr (le_of_lt ha);linarith
   exact hd.trans (by have:=mR ha_div (by positivity:(0:ℝ) <= 1/10 ^ 21);norm_num [c7] at this ⊢;linarith)
  have h2:‖cis ((x:ℝ)/S22) - wP p (a:ZMod p)‖ <= (1:ℝ)/10 ^ 14:=by dsimp [wP];rw [ZMod.val_natCast_of_lt ha];exact (ai1 _ _).trans (by linarith)
  exact (T5 h1 h2).trans (by norm_num)
 have hzE:∀ k:Fin m,‖toC (Z k.1) - cis (θ0 k)‖ <= (1:ℝ)/10 ^ 14:=fun k=>by
  have hzk:Z k.1=X1 (tI k*10 ^ 9):=by have h1:=X3 hz k.1 k.2;rwa [beq_iff_eq,al4] at h1
  have hbd:|tI k*10 ^ 9| <= 7*S22:=by
   have h1:=decide_eq_true_eq.mp (X3 hth k.1 k.2)
   have h2:|tI k| <= 70000000000000:=by
    have h3:((tI k).natAbs:ℤ) <= 70000000000000:=by exact_mod_cast h1
    rwa [Int.natCast_natAbs] at h3
   rw [abs_mul,abs_of_pos (by decide:(0:ℤ) < 10 ^ 9)];exact (mul_le_mul_of_nonneg_right h2 (by decide)).trans (by decide)
  have hcs:=X2 (tI k*10 ^ 9) hbd
  rw [show ((tI k*10 ^ 9:ℤ):ℝ)/S22=θ0 k by dsimp [θ0,θOf,tI,E14,S22,c7];push_cast;ring] at hcs;rw [hzk];exact hcs
 have hf1E:∀ d < p,‖toC (F1 d) - F (d:ZMod p)‖ <= (1:ℝ)/10 ^ 13:=fun d hd=>by
  have hfd:=beq_iff_eq.mp (X3 hf1 d hd);unfold ai4 at hfd;simp only [E6,q8,id_eq] at hfd
  let gP:ℤ×ℤ:=(List.range m).foldl (fun (acc:ℤ×ℤ) k =>
   let c:=(W (((k+1)*d) % p)).1;let z:=Z k;(acc.1+2*((c*z.1)/S22),acc.2+2*((c*z.2)/S22))) (S22,0)
  have hfd':F1 d=cM (W ((d*d) % p)) (gP.1/p,gP.2/p):=hfd
  have hgP:=af7 m (fun k=>(2*(((W (((k+1)*d) % p)).1*(Z k).1)/S22),2*(((W (((k+1)*d) % p)).1*(Z k).2)/S22))) (S22,0)
  have hgE:‖toC (gP.1/p,gP.2/p) - qG1 p θ0 (d:ZMod p)‖ <= (5:ℝ)/10 ^ 14:=by
   let gR:ℂ:=⟨(gP.1:ℝ)/((p:ℝ)*S22),(gP.2:ℝ)/((p:ℝ)*S22)⟩
   have hgd:‖toC (gP.1/p,gP.2/p) - gR‖ <= 2/(S22:ℝ):=by simpa [gR] using W9 (S:=S22) (d:=(p:ℤ)) (by decide) (by omega) gP.1 gP.2
   have h1p:((1:ℂ)/((p:ℝ):ℂ))=(((1/(p:ℝ):ℝ):ℂ)):=by push_cast;rfl
   let tK (k:Fin m):ℂ:=⟨((2*(((W (((k.1+1)*d) % p)).1*(Z k.1).1)/S22):ℤ):ℝ)/((p:ℝ)*S22),
    ((2*(((W (((k.1+1)*d) % p)).1*(Z k.1).2)/S22):ℤ):ℝ)/((p:ℝ)*S22)⟩
   have hRq:gR - qG1 p θ0 (d:ZMod p)=∑ k:Fin m,(tK k - (qC p (d:ZMod p) k:ℂ)*cis (θ0 k)):=by
    apply Complex.ext
    . simp only [gR,qG1,tK,sub_re,add_re,re_sum,gP,hgP,zero_add];rw [h1p,ofReal_re];push_cast
      rw [add_div,sum_div,show (S22:ℝ)/((p:ℝ)*S22)=1/(p:ℝ) by field_simp [ne_of_gt hS,ne_of_gt hpr],add_sub_add_left_eq_sub,<- sum_sub_distrib]
    . simp only [gR,qG1,tK,sub_im,add_im,im_sum,gP,hgP,zero_add];rw [h1p,ofReal_im,zero_add];push_cast;rw [sum_div,<- sum_sub_distrib]
   have htE:∀ k:Fin m,‖tK k - (qC p (d:ZMod p) k:ℂ)*cis (θ0 k)‖ <= (8:ℝ)/((p:ℝ)*10 ^ 14):=fun k=>by
    set idx:=((k.1+1)*d) % p;have hidx:idx < p:=Nat.mod_lt _ hp0;set cI:=(W idx).1;set zI:=Z k.1
    let cR:ℂ:=(((cI:ℝ)/S22:ℝ):ℂ)
    have hcz:‖cR*toC zI - ((wP p (idx:ZMod p)).re:ℂ)*cis (θ0 k)‖ <= (35:ℝ)/10 ^ 15:=by
     have hz1:‖toC zI‖ <= 1+(1:ℝ)/10 ^ 14:=(norm_le_insert' (toC zI) (cis (θ0 k))).trans (by rw [am2];linarith [hzE k])
     have hw1:‖((wP p (idx:ZMod p)).re:ℂ)‖ <= 1:=by rw [C1];exact wPR p _
     have hcd:‖cR - ((wP p (idx:ZMod p)).re:ℂ)‖ <= (2:ℝ)/10 ^ 14:=by dsimp [cR];rw [<- ofReal_sub,C1];exact reN (hwE idx hidx)
     exact ((af5 _ _ _ _).trans (add_le_add (mul_le_mul hcd hz1 (norm_nonneg _) (by positivity)) (mul_le_mul hw1 (hzE k) (norm_nonneg _) (by positivity)))).trans (by norm_num)
    have hrd:‖tK k - t2p*(cR*toC zI)‖ <= 4/((p:ℝ)*S22):=by
     rw [show tK k - t2p*(cR*toC zI)=t2p *
       (toC ((cI*zI.1)/S22,(cI*zI.2)/S22) - ⟨((cI*zI.1:ℤ):ℝ)/((S22:ℝ)*S22),((cI*zI.2:ℤ):ℝ)/((S22:ℝ)*S22)⟩) by
       apply Complex.ext <;> (simp only [tK,t2p,cR,toC,o2,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im];push_cast;ring),
      norm_mul,C1,abs_of_pos (by positivity:(0:ℝ) < 2/p)]
     exact (mL (W9 (by decide) (by decide) (cI*zI.1) (cI*zI.2)) (by positivity)).trans (le_of_eq (by ring))
    have hsc:‖t2p*(cR*toC zI) - (qC p (d:ZMod p) k:ℂ)*cis (θ0 k)‖ <= (7:ℝ)/((p:ℝ)*10 ^ 14):=by
     rw [show qC p (d:ZMod p) k=(2/(p:ℝ))*(wP p (idx:ZMod p)).re by dsimp [qC,wP];rw [K0],
      ofReal_mul,mul_assoc,<- mul_sub,norm_mul,C1,abs_of_pos (by positivity:(0:ℝ) < 2/p)]
     exact (mL hcz (by positivity)).trans (le_of_eq (by ring))
    have h4le:4/((p:ℝ)*S22) <= (1:ℝ)/((p:ℝ)*10 ^ 14):=by rw [div_le_div_iff₀ (by positivity) (by positivity)];norm_num [c7];nlinarith
    have:=T5 hrd hsc;linarith [show (1:ℝ)/((p:ℝ)*10 ^ 14)+(7:ℝ)/((p:ℝ)*10 ^ 14)=(8:ℝ)/((p:ℝ)*10 ^ 14) by ring]
   have hgRE:‖gR - qG1 p θ0 (d:ZMod p)‖ <= (4:ℝ)/10 ^ 14:=by
    rw [hRq];have hs:=ab9 (s:=(univ:Finset (Fin m))) fun k _=>htE k;rw [card_univ,Fintype.card_fin] at hs
    exact hs.trans (by rw [show (m:ℝ)*((8:ℝ)/((p:ℝ)*10 ^ 14))=((2:ℝ)*m)/p*((4:ℝ)/10 ^ 14) by ring];exact (mR ((div_le_one hpr).mpr hm2) (by positivity)).trans (le_of_eq (one_mul _)))
   exact (T5 hgd hgRE).trans (by norm_num [c7])
  rw [hfd'];dsimp [F,qF1];rw [K0]
  have hg1n:‖qG1 p θ0 (d:ZMod p)‖ <= 1:=by have:=f1N p hpo θ0 (d:ZMod p);dsimp [qF1] at this;rwa [norm_mul,wPN,one_mul] at this
  exact (am1 (by decide) (hwE _ (Nat.mod_lt _ hp0)) hgE (by rw [wPN]) hg1n).trans (by norm_num [c7])
 have hUE:‖toC (T8 p fT) - qU p θ0‖ <= (p:ℝ)/10 ^ 13:=by
  unfold T8;simp only [q8,id_eq];exact (al5 (by positivity) hf1E).trans (le_of_eq (by ring))
 have hFE:∀ i:Fin m,|((gD (qFI p reps fT) i.1:ℤ):ℝ)/S22 - qF p reps θ0 i| <= (10*(p:ℝ))/10 ^ 13:=fun i=>by
  have hFi:gD (qFI p reps fT) i.1=if i.1 == 0 then ((p:ℤ) - 2)*(cMC (F1 0) (F1 0)).1 - 2*(cMC (F1 0) (T8 p fT)).1
    else let v:=gD reps ((i.1 - 1)/2);let s:=(List.range p).foldl (fun (acc:ℤ×ℤ) d=>let mc:=cMC (F1 d) (F1 ((v*d) % p));(acc.1+mc.1,acc.2+mc.2)) (0,0)
     if i.1 % 2 == 1 then s.1 else s.2:=by unfold qFI;simp only [q8,id_eq];exact O1 _ i.2
  rw [hFi];dsimp [qF];by_cases hi0:i.1=0
  . simp only [hi0,beq_self_eq_true,↓reduceIte]
    have hf0:=hf1E 0 hp0;rw [Nat.cast_zero] at hf0
    let a0:=(cMC (F1 0) (F1 0)).1;let b0:=(cMC (F1 0) (T8 p fT)).1
    let r0:=(F 0*star (F 0)).re;let rU:=(F 0*star (qU p θ0)).re
    have hp2r:(0:ℝ) <= (p:ℝ) - 2:=by
     have:(2:ℝ) <= p:=by exact_mod_cast hp2
     linarith
    have h00:|(a0:ℝ)/S22 - r0| <= (3:ℝ)/10 ^ 13:=reN ((T7 (by decide) hf0 hf0 (f1N p hpo θ0 0) (f1N p hpo θ0 0)).trans (by norm_num [c7]))
    have h0U:|(b0:ℝ)/S22 - rU| <= (3*(p:ℝ))/10 ^ 13:=reN ((T7 (by decide) hf0 hUE (f1N p hpo θ0 0) (uN p hpo θ0)).trans (by norm_num [c7];linarith))
    change |((((p:ℤ) - 2)*a0 - 2*b0:ℤ):ℝ)/S22 - (((p:ℝ) - 2)*r0 - 2*rU)| <= _
    rw [show ((((p:ℤ) - 2)*a0 - 2*b0:ℤ):ℝ)/S22 - (((p:ℝ) - 2)*r0 - 2*rU)=((p:ℝ) - 2)*((a0:ℝ)/S22 - r0) - 2*((b0:ℝ)/S22 - rU) by push_cast;ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hp2r,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2)]
    have:=(mL h00 hp2r).trans (mR (by linarith:(p:ℝ) - 2 <= p) (by positivity));linarith
  . simp only [hi0,beq_iff_eq,↓reduceIte];set v:=gD reps ((i.1 - 1)/2)
    let sP:ℤ×ℤ:=(List.range p).foldl (fun (acc:ℤ×ℤ) d=>let mc:=cMC (F1 d) (F1 ((v*d) % p));(acc.1+mc.1,acc.2+mc.2)) (0,0)
    let sR:ℂ:=∑ d:ZMod p,F d*star (F ((v:ZMod p)*d))
    have hsE:‖toC sP - sR‖ <= (3*(p:ℝ))/10 ^ 13:=by
     rw [show toC sP=∑ d:Fin p,toC (cMC (F1 d.1) (F1 ((v*d.1) % p))) from an7 S22 p _];dsimp only [sR];rw [al0 p]
     refine (ac0 (s:=(univ:Finset (Fin p))) (B:=(3:ℝ)/10 ^ 13) fun d _=>?_).trans ?_
     . rw [K0];exact (T7 (by decide) (hf1E d.1 d.2) (hf1E _ (Nat.mod_lt _ hp0)) (f1N p hpo θ0 _) (f1N p hpo θ0 _)).trans (by norm_num [c7])
     . rw [card_univ,Fintype.card_fin];exact le_of_eq (by ring)
    by_cases hodd:i.1 % 2=1
    . simp only [hodd,↓reduceIte];exact (reN (z:=toC sP - sR) hsE).trans (by linarith)
    . simp only [hodd,↓reduceIte];exact (imN (z:=toC sP - sR) hsE).trans (by linarith)
 exact ⟨hwE,hzE,hf1E,hUE,hFE⟩
set_option maxHeartbeats 2000000 in
private lemma j8E (p:ℕ) [Fact p.Prime] (hp3:p % 4=3) (hp_le:p <= 70) (reps th:List ℕ) (wT zT fT:List (ℕ×ℕ)) (J8:List (List ℕ))
    (hJ8:cJ8 p reps wT zT fT J8=true)
    (hwE:∀ a < p,‖toC (dP (gD wT a)) - wP p (a:ZMod p)‖ <= (2:ℝ)/10 ^ 14)
    (hzE:∀ k:Hm p,‖toC (dP (gD zT k.1)) - cis (θOf p th k)‖ <= (1:ℝ)/10 ^ 14)
    (hf1E:∀ d < p,‖toC (dP (gD fT d)) - qF1 p (θOf p th) (d:ZMod p)‖ <= (1:ℝ)/10 ^ 13) :
    ∀ i k:Hm p,|((((gD (gD J8 i.1) k.1:ℕ):ℤ) - E10:ℤ):ℝ)/10 ^ 8 - qJ p reps (θOf p th) i k| <= (1:ℝ)/10 ^ 6:=by
 have hp0:0 < p:=(Fact.out:p.Prime).pos;have:NeZero p:=⟨ne_of_gt hp0⟩
 have hpo:p % 2=1:=by omega
 have hp2:2 <= p:=by omega
 have hpr:(0:ℝ) < p:=Nat.cast_pos.mpr hp0
 have hp1r:(1:ℝ) <= p:=by exact_mod_cast hp0
 let m:=(p - 1)/2;let θ0:=θOf p th;let F:=qF1 p θ0;let D:=qDF p θ0;let U:=qU p θ0
 let t2p:ℂ:=((2/(p:ℝ):ℝ):ℂ);let R (a:ZMod p):ℂ:=((wP p a).re:ℂ)
 let J8i:Fin m -> Fin m -> ℤ:=fun i j=>((gD (gD J8 i.1) j.1:ℕ):ℤ) - E10
 let W12 (a:ℕ):=dP2 (gD wT a);let F12 (d:ℕ):=dP2 (gD fT d);let Z12 (k:ℕ):=dP2 (gD zT k)
 have hml:∀ n,n % p < p:=fun n=>Nat.mod_lt n hp0
 have h12:∀ {q:ℕ×ℕ} {z:ℂ} {e:ℝ},‖toC (dP q) - z‖ <= e -> e <= (1:ℝ)/10 ^ 13 -> ‖i4 (dP2 q) - z‖ <= (3:ℝ)/10 ^ 12 :=
  fun h he=>(T5 (d2E _) h).trans (by norm_num [S12];linarith)
 have hw12:∀ a < p,‖i4 (W12 a) - wP p (a:ZMod p)‖ <= (3:ℝ)/10 ^ 12:=fun a ha=>h12 (hwE a ha) (by norm_num)
 have hf12:∀ d < p,‖i4 (F12 d) - F (d:ZMod p)‖ <= (3:ℝ)/10 ^ 12:=fun d hd=>h12 (hf1E d hd) (by norm_num)
 have hizE:∀ k:Fin m,‖i4 (-(Z12 k.1).2,(Z12 k.1).1) - ac2 (θ0 k)‖ <= (3:ℝ)/10 ^ 12:=fun k=>by
  rw [show i4 (-(Z12 k.1).2,(Z12 k.1).1) - ac2 (θ0 k)=I*(i4 (Z12 k.1) - cis (θ0 k)) by
   apply Complex.ext <;> simp [i4,o2,mul_re,mul_im] <;> ring,norm_mul,norm_I,one_mul]
  exact h12 (hzE k) (by norm_num)
 have hdot:∀ (cF:ℕ -> ℤ) (gF:ℕ -> ℤ×ℤ) (cR:Fin p -> ℝ) (gR:Fin p -> ℂ) (E:ℝ),
   0 <= E -> (∀ d:Fin p,|(cF d.1:ℝ)/S12 - cR d| <= (3:ℝ)/10 ^ 12) -> (∀ d:Fin p,|cR d| <= 1) ->
   (∀ d:Fin p,‖i4 (gF d.1) - gR d‖ <= E) -> (∀ d:Fin p,‖gR d‖ <= 1) ->
   let S:=dLP ((List.range p).map cF) ((List.range p).map gF) 0 0
   ‖i4 (S.1/S12,S.2/S12) - ∑ d:Fin p,(cR d:ℂ)*gR d‖ <= (p:ℝ)*(E+(4:ℝ)/10 ^ 12+(3:ℝ)/10 ^ 12*E)+2/(S12:ℝ):=by
  intro cF gF cR gR E hE hcE hc1 hgE hg1 S;have hSeq:=ak9 p cF gF 0 0
  let Sr:ℂ:=∑ d:Fin p,(((cF d.1:ℝ)/S12:ℝ):ℂ)*i4 (gF d.1)
  have hSd:‖i4 (S.1/S12,S.2/S12) - Sr‖ <= 2/(S12:ℝ):=by
   rw [show Sr=⟨(S.1:ℝ)/((S12:ℝ)*S12),(S.2:ℝ)/((S12:ℝ)*S12)⟩ by
    apply Complex.ext <;> (simp only [Sr,i4,o2,re_sum,im_sum,mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero,S,hSeq,zero_add,Int.cast_sum,Int.cast_mul,sum_div];exact sum_congr rfl fun d _=>by ring)]
   exact W9 (by decide) (by decide) S.1 S.2
  have hSs:‖Sr - ∑ d:Fin p,(cR d:ℂ)*gR d‖ <= (p:ℝ)*(E+(4:ℝ)/10 ^ 12+(3:ℝ)/10 ^ 12*E):=by
   have hs:=ac0 (s:=(univ:Finset (Fin p))) (B:=E+(4:ℝ)/10 ^ 12+(3:ℝ)/10 ^ 12*E) fun d _=>by
    have hgn:‖i4 (gF d.1)‖ <= 1+E:=(norm_le_insert' _ _).trans (add_le_add (hg1 d) (hgE d))
    have hcn:‖(((cF d.1:ℝ)/S12:ℝ):ℂ) - (cR d:ℂ)‖ <= (3:ℝ)/10 ^ 12:=by rw [<- ofReal_sub,C1];exact hcE d
    have hcr:‖(cR d:ℂ)‖ <= 1:=by rw [C1];exact hc1 d
    exact ((af5 _ _ _ _).trans (add_le_add (mul_le_mul hcn hgn (norm_nonneg _) (by positivity)) (mul_le_mul hcr (hgE d) (norm_nonneg _) (by positivity)))).trans (by linarith)
   rw [card_univ,Fintype.card_fin] at hs;exact hs
  exact (T5 hSd hSs).trans (le_of_eq (by ring))
 have hdj8:∀ (i k:Fin m) (val:ℤ),(val/10000 - J8i i k).natAbs <= 20 -> |(J8i i k:ℝ)/10 ^ 8 - (val:ℝ)/S12| <= (21:ℝ)/10 ^ 8:=fun i k val hna=>by
  have h1:|((val/10000:ℤ):ℝ) - J8i i k| <= 20:=by
   have:((val/10000 - J8i i k).natAbs:ℝ) <= 20:=by exact_mod_cast hna
   simpa [Y8] using this
  rw [show (J8i i k:ℝ)/10 ^ 8 - (val:ℝ)/S12=(((J8i i k:ℝ) - ((val/10000:ℤ):ℝ))+(((val/10000:ℤ):ℝ) - (val:ℝ)/10000))/10 ^ 8 by dsimp [S12];push_cast;ring,abs_div,abs_of_pos (by norm_num:(0:ℝ) < 10 ^ 8)]
  refine dR ((abs_add_le _ _).trans ?_) (by norm_num)
  rw [abs_sub_comm];linarith [show |((val/10000:ℤ):ℝ) - (val:ℝ)/10000| <= 1 by simpa using T6 val 10000 (by decide)]
 let ctx:=aa2 p wT zT fT
 unfold cJ8 at hJ8;simp only [ak7,u4 _ q8,q8,Bool.and_eq_true] at hJ8
 have hz12:∀ k < m,gD ctx.z12 k=Z12 k:=fun k hk=>by dsimp only [ctx,aa2];simp only [u4 _ q8,u4 _ E6];exact O1 _ hk
 have hf12g:∀ d < p,gD ctx.f12 d=F12 d:=fun d hd=>by dsimp only [ctx,aa2];simp only [u4 _ q8,u4 _ E6];exact O1 _ hd
 have hwSq:ctx.wSq=(List.range p).map fun d=>W12 ((d*d) % p):=by dsimp only [ctx,aa2];simp only [u4 _ q8,u4 _ E6];exact List.map_congr_left fun d _=>O1 _ (hml _)
 have hcTab:∀ a < p,gD ctx.cTab a=(List.range p).map fun d=>(W12 ((a*d) % p)).1:=fun a ha=>by
  dsimp only [ctx,aa2];simp only [u4 _ q8,u4 _ E6];rw [O1 _ ha];exact List.map_congr_left fun d _=>by rw [O1 _ (hml _),O1 _ (hml _)]
 let U12:=(List.range (p - 1)).foldl (fun (acc:ℤ×ℤ) d=>let v:=F12 (d+1);(acc.1+v.1,acc.2+v.2)) (0,0)
 have hf0eq:ctx.f0=F12 0:=by dsimp only [ctx,aa2];simp only [u4 _ q8,u4 _ E6];exact O1 _ hp0
 have hbase0eq:ctx.base0=(((p:ℤ) - 1)*(F12 0).1 - U12.1,((p:ℤ) - 1)*(F12 0).2 - U12.2):=by
  let U0:=(List.range (p - 1)).foldl (fun (acc:ℤ×ℤ) d=>let v:=gD ctx.f12 (d+1);(acc.1+v.1,acc.2+v.2)) (0,0)
  have hU:U0=U12:=by
   dsimp only [U0,U12];rw [af7 (p - 1) (fun d=>gD ctx.f12 (d+1)) (0,0),af7 (p - 1) (fun d=>F12 (d+1)) (0,0)]
   apply Prod.ext <;> exact congrArg (0 + ·) (sum_congr rfl fun d _=>by rw [hf12g (d.1+1) (by omega)])
  have hctx:ctx.base0=(((p:ℤ) - 1)*ctx.f0.1 - U0.1,((p:ℤ) - 1)*ctx.f0.2 - U0.2):=by
   dsimp only [ctx,aa2,U0];simp only [u4 _ q8,u4 _ E6,q8,id_eq]
  rw [hctx,hf0eq,hU]
 have hreW:∀ x:ZMod p,(wP p x).re=Real.cos (2*Real.pi*(x.val:ℝ)/p):=fun _=>rfl
 intro i k;change |(J8i i k:ℝ)/10 ^ 8 - qJ p reps θ0 i k| <= _
 let k1:ZMod p:=((k.1+1:ℕ):ZMod p);let iz:ℤ×ℤ:=(-(Z12 k.1).2,(Z12 k.1).1);let izR:ℂ:=ac2 (θ0 k)
 have hizn:‖izR‖ <= 1:=le_of_eq (ai2 _)
 have hfin:∀ (c:ℤ) (K:ℝ) (x:ℤ) (r0:ℝ),0 <= c -> (((c*x)/(p:ℤ))/10000 - J8i i k).natAbs <= 20 ->
   |(x:ℝ)/S12 - r0| <= K*(p:ℝ)/10 ^ 12 -> (c:ℝ)*K <= 200 -> |(J8i i k:ℝ)/10 ^ 8 - ((c:ℝ)/p)*r0| <= (1:ℝ)/10 ^ 6 :=
  fun c K x r0 hc hna hx hcK=>by
   have h2:|(((c*x)/(p:ℤ):ℤ):ℝ)/S12 - ((c:ℝ)/p)*r0| <= (210:ℝ)/10 ^ 12 :=
    (al3 (S:=S12) (by decide) hp0 hc hx).trans <| by
     have:(c:ℝ)/p*(K*(p:ℝ)/10 ^ 12)=(c:ℝ)*K/10 ^ 12:=by field_simp [ne_of_gt hpr]
     norm_num [S12] at this ⊢;linarith
   exact (ab8 (hdj8 i k ((c*x)/p) hna) h2).trans (by norm_num)
 by_cases hi0:i.1=0
 . dsimp only [qJ];simp only [hi0,↓reduceIte]
   have hkc:=decide_eq_true_eq.mp (X3 hJ8.1 k.1 k.2)
   change (jV0 p ctx k.1/10000 - (((gD (gD J8 0) k.1:ℕ):ℤ) - E10)).natAbs <= 20 at hkc
   unfold jV0 at hkc;simp only [q8] at hkc;rw [hz12 k.1 k.2,hf0eq,hwSq,hcTab (k.1+1) (by omega),hbase0eq] at hkc
   let base0:ℤ×ℤ:=(((p:ℤ) - 1)*(F12 0).1 - U12.1,((p:ℤ) - 1)*(F12 0).2 - U12.2)
   let W:=dLP ((List.range p).map fun d=>(W12 (((k.1+1)*d) % p)).1) ((List.range p).map fun d=>W12 ((d*d) % p)) 0 0
   let W':ℤ×ℤ:=(W.1/S12,W.2/S12);let rhs:=G4 iz base0;let lhs:=G4 (F12 0) (ah9 iz W')
   let B0R:ℂ:=((p:ℂ) - 1)*F 0 - U;let WR:ℂ:=∑ d:ZMod p,R (k1*d)*wP p (d*d)
   have hWRn:‖WR‖ <= p:=by simpa [ZMod.card] using ab9 (s:=(univ:Finset (ZMod p))) (B:=1) fun d _=>by rw [norm_mul,wPN,mul_one,C1];exact wPR p _
   let L0:=2*((p:ℝ) - 2)*(D 0 k*star (F 0)).re - 2*((D 0 k*star U).re+(F 0*star (qDU p θ0 k)).re)
   have hqpJ0:L0=(4/(p:ℝ))*((izR*star B0R).re - (F 0*star (izR*WR)).re):=by
    dsimp only [L0]
    have hdf0:D 0 k=t2p*izR:=by dsimp [D,qDF,qC,t2p,izR];rw [mul_zero,wP0,one_mul,mul_zero,ZMod.val_zero];simp
    have hdu:qDU p θ0 k=t2p*(izR*(WR - 1)):=by
     dsimp [qDU,qDF,qC,t2p,WR,R,k1,izR]
     have hse:∑ d ∈ zE p,R (k1*d)*wP p (d*d)=(∑ d:ZMod p,R (k1*d)*wP p (d*d)) - 1:=by
      have h0:=add_sum_erase univ (fun d:ZMod p=>R (k1*d)*wP p (d*d)) (mem_univ 0)
      rw [show R (k1*0)*wP p (0*0)=1 by dsimp [R];rw [mul_zero,mul_zero,wP0];simp] at h0;exact eq_sub_of_add_eq' h0
     rw [<- hse,mul_sum,mul_sum];exact sum_congr rfl fun d _=>by dsimp [R,k1];rw [hreW];push_cast;ring
    rw [hdf0,hdu]
    have hsc:(F 0*star izR).re=(izR*star (F 0)).re:=by simp only [star_def,mul_re,conj_re,conj_im];ring
    have hr1:∀ z:ℂ,(t2p*izR*star z).re=(2/(p:ℝ))*(izR*star z).re:=fun z=>by rw [mul_assoc];simp [t2p,mul_re]
    have hr3:(F 0*star (t2p*(izR*(WR - 1)))).re=(2/(p:ℝ))*((F 0*star (izR*WR)).re - (izR*star (F 0)).re):=by
     rw [show star (t2p*(izR*(WR - 1)))=t2p*(star (izR*WR) - star izR) by rw [mul_sub,mul_one,star_mul,star_sub,star_def,conj_ofReal,mul_comm],mul_left_comm,mul_sub]
     simp only [t2p,sub_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,hsc]
    have hr4:(izR*star B0R).re=((p:ℝ) - 1)*(izR*star (F 0)).re - (izR*star U).re:=by
     dsimp only [B0R];rw [star_sub,star_mul,mul_sub,sub_re,show star ((p:ℂ) - 1)=(((p:ℝ) - 1:ℝ):ℂ) by rw [show (p:ℂ) - 1=(((p:ℝ) - 1:ℝ):ℂ) by push_cast;rfl,star_def,conj_ofReal],mul_left_comm,<- mul_assoc];simp [mul_re];ring
    rw [hr1,hr1,hr3,hr4];ring
   change |(J8i i k:ℝ)/10 ^ 8 - L0| <= _
   rw [hqpJ0]
   have hU12E:‖i4 U12 - U‖ <= (3*(p:ℝ))/10 ^ 12:=(al5 (by positivity) hf12).trans (le_of_eq (by ring))
   have hf0e:‖i4 (F12 0) - F 0‖ <= (3:ℝ)/10 ^ 12:=by simpa using hf12 0 hp0
   have hbaseE:‖i4 base0 - B0R‖ <= (6*(p:ℝ))/10 ^ 12:=by
    rw [show i4 base0 - B0R=((p:ℂ) - 1)*(i4 (F12 0) - F 0) - (i4 U12 - U) by
     apply Complex.ext <;> simp [i4,o2,base0,B0R,sub_re,sub_im,mul_re,mul_im] <;> ring]
    exact (af8 hp2 hf0e hU12E).trans (le_of_eq (by ring))
   have hbaseRn:‖B0R‖ <= 2*(p:ℝ):=(af8 hp2 (f1N p hpo θ0 0) (uN p hpo θ0)).trans (le_of_eq (by ring))
   have hWE:‖i4 W' - WR‖ <= (10*(p:ℝ))/10 ^ 12:=by
    dsimp only [WR,R];rw [al0 p]
    exact (hdot _ _ _ _ ((3:ℝ)/10 ^ 12) (by positivity) (fun d=>by dsimp [k1];rw [K0];exact reN (hw12 _ (hml _)))
     (fun d=>wPR p _) (fun d=>by rw [K0];exact hw12 _ (hml _)) (fun d=>le_of_eq (wPN p _))).trans (by norm_num [S12];nlinarith)
   have hrhsE:‖i4 rhs - izR*star B0R‖ <= (15*(p:ℝ))/10 ^ 12:=(T7 (by decide) (hizE k) hbaseE hizn hbaseRn).trans (by norm_num [S12];nlinarith)
   have hizWE:‖i4 (ah9 iz W') - izR*WR‖ <= (16*(p:ℝ))/10 ^ 12:=(am1 (by decide) (hizE k) hWE hizn hWRn).trans (by norm_num [S12];nlinarith)
   have hlhsE:‖i4 lhs - F 0*star (izR*WR)‖ <= (22*(p:ℝ))/10 ^ 12 :=
    (T7 (by decide) hf0e hizWE (f1N p hpo θ0 0) (show ‖izR*WR‖ <= p by rw [norm_mul,ai2,one_mul];exact hWRn)).trans (by norm_num [S12];nlinarith)
   have hdre:|((rhs.1 - lhs.1:ℤ):ℝ)/S12 - ((izR*star B0R).re - (F 0*star (izR*WR)).re)| <= 37*(p:ℝ)/10 ^ 12:=by
    rw [show ((rhs.1 - lhs.1:ℤ):ℝ)/S12 - ((izR*star B0R).re - (F 0*star (izR*WR)).re)=(i4 rhs - izR*star B0R).re - (i4 lhs - F 0*star (izR*WR)).re by simp only [i4,o2,sub_re];push_cast;ring]
    exact (abs_sub _ _).trans (by linarith [reN hrhsE,reN hlhsE])
   simpa using hfin 4 37 (rhs.1 - lhs.1) ((izR*star B0R).re - (F 0*star (izR*WR)).re) (by decide)
    (by simpa [J8i,hi0,rhs,lhs,W',W,iz,base0,F12,U12] using hkc) hdre (by norm_num)
 . dsimp only [qJ];simp only [hi0,↓reduceIte]
   set r:=(i.1 - 1)/2;set v:=gD reps r;let vZ:ZMod p:=(v:ZMod p);let rp:=List.range p
   have hkc:=X3 (X3 hJ8.2 r (by omega)) k.1 k.2
   simp only [Bool.and_eq_true,decide_eq_true_eq] at hkc
   change ((jVR p v ctx (jPQ p v ctx).1 (jPQ p v ctx).2 k.1).1/10000 - (((gD (gD J8 (2*r+1)) k.1:ℕ):ℤ) - E10)).natAbs <= 20 /\
    ((jVR p v ctx (jPQ p v ctx).1 (jPQ p v ctx).2 k.1).2/10000 - (((gD (gD J8 (2*r+2)) k.1:ℕ):ℤ) - E10)).natAbs <= 20 at hkc
   unfold jVR jPQ at hkc;simp only [q8] at hkc
   have hPe:(rp.map fun d=>G4 (gD ctx.wSq d) (gD ctx.f12 ((v*d) % p)))=rp.map fun d=>G4 (W12 ((d*d) % p)) (F12 ((v*d) % p)) :=
    List.map_congr_left fun d hd=>by rw [hwSq,O1 _ (List.mem_range.mp hd),hf12g _ (hml _)]
   have hQe:(rp.map fun d=>G4 (gD ctx.f12 d) (gD ctx.wSq ((v*d) % p)))=rp.map fun d=>G4 (F12 d) (W12 (((v*d) % p*((v*d) % p)) % p)) :=
    List.map_congr_left fun d hd=>by rw [hf12g d (List.mem_range.mp hd),hwSq,O1 _ (hml _)]
   rw [hz12 k.1 k.2,hcTab (k.1+1) (by omega),hcTab (((k.1+1)*v) % p) (hml _),hPe,hQe] at hkc
   let S1:=dLP (rp.map fun d=>(W12 (((k.1+1)*d) % p)).1) (rp.map fun d=>G4 (W12 ((d*d) % p)) (F12 ((v*d) % p))) 0 0
   let S2:=dLP (rp.map fun d=>(W12 (((((k.1+1)*v) % p)*d) % p)).1) (rp.map fun d=>G4 (F12 d) (W12 (((v*d) % p*((v*d) % p)) % p))) 0 0
   let s1:ℤ×ℤ:=(S1.1/S12,S1.2/S12);let s2:ℤ×ℤ:=(S2.1/S12,S2.2/S12)
   let t1:=ah9 iz s1;let t2:=G4 s2 iz
   let S1R:ℂ:=∑ d:ZMod p,R (k1*d)*(wP p (d*d)*star (F (vZ*d)))
   let S2R:ℂ:=∑ d:ZMod p,R (k1*(vZ*d))*(F d*star (wP p ((vZ*d)*(vZ*d))))
   let TR:ℂ:=izR*S1R+S2R*star izR
   let S0:ℂ:=∑ d:ZMod p,(D d k*star (F (vZ*d))+F d*star (D (vZ*d) k))
   have hsum_eq:S0=t2p*TR:=by
    dsimp only [S0];rw [sum_add_distrib,mul_add];congr 1
    . dsimp only [S1R,R,k1,D,qDF,qC,t2p,izR];rw [mul_sum,mul_sum];exact sum_congr rfl fun d _=>by rw [hreW];push_cast;ring
    . dsimp only [S2R,R,k1,D,qDF,qC,t2p,izR];rw [sum_mul,mul_sum];exact sum_congr rfl fun d _=>by rw [hreW,star_mul,star_mul,star_def,conj_ofReal];push_cast;ring
   have hSRn:∀ (f:ZMod p -> ZMod p) (a b:ZMod p -> ℂ),(∀ d,‖a d‖ <= 1) -> (∀ d,‖b d‖ <= 1) ->
     ‖∑ d:ZMod p,R (f d)*(a d*star (b d))‖ <= p:=fun f a b ha hb=>by
    simpa [ZMod.card] using ab9 (s:=(univ:Finset (ZMod p))) (B:=1) fun d _=>by
     dsimp only [R];rw [norm_mul,norm_mul,C1,Complex.norm_conj];exact mul_le_one₀ (wPR p _) (by positivity) (mul_le_one₀ (ha d) (norm_nonneg _) (hb d))
   have hS1E:‖i4 s1 - S1R‖ <= (18*(p:ℝ))/10 ^ 12:=by
    dsimp only [S1R,R];rw [al0 p]
    exact (hdot _ _ _ _ ((10:ℝ)/10 ^ 12) (by positivity)
     (fun d=>by dsimp [k1];rw [K0];exact reN (hw12 _ (hml _))) (fun d=>wPR p _)
     (fun d=>by dsimp [vZ];rw [K0,K0];exact (T7 (by decide) (hw12 _ (hml _)) (hf12 _ (hml _)) (by rw [wPN]) (f1N p hpo θ0 _)).trans (by norm_num [S12]))
     (fun d=>by rw [norm_mul,wPN,one_mul,norm_star];exact f1N p hpo θ0 _)).trans (by norm_num [S12];nlinarith)
   have hS2E:‖i4 s2 - S2R‖ <= (18*(p:ℝ))/10 ^ 12:=by
    dsimp only [S2R,R];rw [al0 p]
    exact (hdot _ _ _ _ ((10:ℝ)/10 ^ 12) (by positivity)
     (fun d=>by dsimp [k1,vZ];rw [<- mul_assoc,K0,K0];exact reN (hw12 _ (hml _))) (fun d=>wPR p _)
     (fun d=>by dsimp [vZ];rw [K0,K0];exact (T7 (by decide) (hf12 d.1 d.2) (hw12 _ (hml _)) (f1N p hpo θ0 _) (by rw [wPN])).trans (by norm_num [S12]))
     (fun d=>by rw [norm_mul,norm_star,wPN,mul_one];exact f1N p hpo θ0 _)).trans (by norm_num [S12];nlinarith)
   have ht1E:‖i4 t1 - izR*S1R‖ <= (25*(p:ℝ))/10 ^ 12 :=
    (am1 (by decide) (hizE k) hS1E hizn (hSRn _ _ _ (fun _=>le_of_eq (wPN p _)) (fun _=>f1N p hpo θ0 _))).trans (by norm_num [S12];nlinarith)
   have ht2E:‖i4 t2 - S2R*star izR‖ <= (25*(p:ℝ))/10 ^ 12 :=
    (T7 (by decide) hS2E (hizE k) (hSRn _ _ _ (fun _=>f1N p hpo θ0 _) (fun _=>le_of_eq (wPN p _))) hizn).trans (by norm_num [S12];nlinarith)
   have hstE:‖(i4 t1+i4 t2) - TR‖ <= 50*(p:ℝ)/10 ^ 12:=by
    rw [show (i4 t1+i4 t2) - TR=(i4 t1 - izR*S1R)+(i4 t2 - S2R*star izR) by dsimp [TR];ring]
    exact (norm_add_le _ _).trans (by linarith)
   change |(J8i i k:ℝ)/10 ^ 8 - (if i.1 % 2=1 then S0.re else S0.im)| <= _
   rw [hsum_eq];by_cases hodd:i.1 % 2=1
   . simp only [hodd,↓reduceIte];rw [show (t2p*TR).re=(2/(p:ℝ))*TR.re by simp [t2p,mul_re]]
     simpa using hfin 2 50 (t1.1+t2.1) TR.re (by decide) (by simpa [J8i,show 2*r+1=i.1 by omega,t1,t2,s1,s2,S1,S2,iz,v] using hkc.1) (by
      rw [show ((t1.1+t2.1:ℤ):ℝ)/S12 - TR.re=((i4 t1+i4 t2) - TR).re by simp only [i4,o2,sub_re,add_re];push_cast;ring];exact reN hstE) (by norm_num)
   . simp only [hodd,↓reduceIte];rw [show (t2p*TR).im=(2/(p:ℝ))*TR.im by simp [t2p,mul_im]]
     simpa using hfin 2 50 (t1.2+t2.2) TR.im (by decide) (by simpa [J8i,show 2*r+2=i.1 by omega,t1,t2,s1,s2,S1,S2,iz,v] using hkc.2) (by
      rw [show ((t1.2+t2.2:ℤ):ℝ)/S12 - TR.im=((i4 t1+i4 t2) - TR).im by simp only [i4,o2,sub_im,add_im];push_cast;ring];exact imN hstE) (by norm_num)
theorem R1 (p MA3:ℕ) [Fact p.Prime] (hp3:p % 4=3) (hp_le:p <= 70)
    (reps th:List ℕ) (wT zT fT:List (ℕ×ℕ)) (A J8:List (List ℕ))
    (hMA_le:MA3 <= 300000) (hAL:MA3*(30*p)*2 <= 250*10 ^ 7)
    (hreps:ai5 p reps=true) (hth:cTh ((p - 1)/2) th=true)
    (hw:cW p wT=true) (hz:cZ ((p - 1)/2) th zT=true)
    (hf1:cF1 p wT zT fT=true) (hden:am3 p fT=true)
    (hMA:cMA ((p - 1)/2) MA3 A=true) (hAF:cAF p reps fT A=true)
    (hJ8:cJ8 p reps wT zT fT J8=true) (hAJ8:am4 ((p - 1)/2) A J8=true):HasOBSU p:=by
 have hp0:0 < p:=(Fact.out:p.Prime).pos;have:NeZero p:=⟨ne_of_gt hp0⟩
 have hpo:p % 2=1:=by omega
 have hp2:2 <= p:=by omega
 have hpl:(p:ℝ) <= 70:=by exact_mod_cast hp_le
 let m:=(p - 1)/2
 have hm_le:(m:ℝ) <= 35:=by exact_mod_cast (show m <= 35 by omega)
 have hS:(0:ℝ) < S22:=by norm_num [c7]
 let θ0:=θOf p th;let J0:=qJ p reps θ0;let Ai:Fin m -> Fin m -> ℤ:=fun i j=>((gD (gD A i.1) j.1:ℕ):ℤ) - 30000
 let Am:Fin m -> Fin m -> ℝ:=fun i j=>(Ai i j:ℝ)/1000
 let J8i:Fin m -> Fin m -> ℤ:=fun i j=>((gD (gD J8 i.1) j.1:ℕ):ℤ) - E10
 let J8r:Fin m -> Fin m -> ℝ:=fun i j=>(J8i i j:ℝ)/10 ^ 8;let FI:Fin m -> ℤ:=fun i=>gD (qFI p reps fT) i.1
 obtain ⟨hwE,hzE,hf1E,hUE,hFE⟩:=ao9 p hp3 reps th wT zT fT hth hw hz hf1
 have hJ8E:=j8E p hp3 hp_le reps th wT zT fT J8 hJ8 hwE hzE hf1E
 let MA:ℝ:=(MA3:ℝ)/1000
 have hMAr:MA <= 300:=by
  have:(MA3:ℝ) <= 300000:=by exact_mod_cast hMA_le
  dsimp [MA];linarith
 have hMA_row:∀ i:Fin m,∑ j:Fin m,|Am i j| <= MA:=fun i=>by
  have hi:=decide_eq_true_eq.mp (X3 hMA i.1 i.2);simp only [af6,id_eq] at hi;rw [ak5,zero_add] at hi
  have hr:(∑ j:Fin m,|(Ai i j:ℝ)|) <= MA3:=by
   have:((∑ j:Fin m,(Ai i j).natAbs:ℕ):ℝ) <= MA3:=by exact_mod_cast hi
   simpa [Nat.cast_sum,Y8] using this
  dsimp [Am,MA];simp_rw [abs_div,abs_of_pos (by norm_num:(0:ℝ) < 1000)];rw [<- sum_div];exact dR hr (by norm_num)
 have hF0_bd:∀ i:Fin m,|∑ j:Fin m,Am i j*qF p reps θ0 j| <= ((2:ℝ)/10 ^ 7)/2:=fun i=>by
  unfold cAF at hAF;simp only [u4 _ E6,E6,id_eq] at hAF
  have hi:=decide_eq_true_eq.mp (X3 hAF i.1 i.2);rw [ak5,zero_add] at hi
  let FIr (j:Fin m):ℝ:=(FI j:ℝ)/S22
  let S1:=∑ j:Fin m,Am i j*FIr j;let S2:=∑ j:Fin m,Am i j*(qF p reps θ0 j - FIr j)
  have hAFi:|S1| <= (1:ℝ)/10 ^ 9:=by
   have habs:|∑ j:Fin m,(Ai i j:ℝ)*(FI j:ℝ)| <= (10 ^ 16:ℝ):=by
    have hna:((∑ j:Fin m,Ai i j*FI j).natAbs:ℝ) <= (10 ^ 16:ℝ):=by exact_mod_cast hi
    simpa [Y8,Int.cast_sum,Int.cast_mul] using hna
   rw [show S1=(∑ j:Fin m,(Ai i j:ℝ)*(FI j:ℝ))/(1000*(S22:ℝ)) by
     dsimp [S1,Am,FIr];rw [sum_div];exact sum_congr rfl fun j _=>by ring,abs_div,abs_of_pos (by positivity:(0:ℝ) < 1000*S22)]
   exact (dR habs (by positivity)).trans (by norm_num [c7])
  have hdiff:|S2| <= MA*((10*(p:ℝ))/10 ^ 13):=aj9 (hMA_row i) (fun j=>by rw [abs_sub_comm];exact hFE j) (by positivity)
  rw [show (∑ j:Fin m,Am i j*qF p reps θ0 j)=S1+S2 by dsimp [S1,S2];rw [<- sum_add_distrib];exact sum_congr rfl fun j _=>by ring]
  have:=mul_le_mul hMAr (show (10*(p:ℝ))/10 ^ 13 <= (10*70:ℝ)/10 ^ 13 by linarith) (by positivity) (by norm_num)
  linarith [abs_add_le S1 S2]
 have hAJ_bd:∀ i:Fin m,∑ j:Fin m,|(if i=j then (1:ℝ) else 0) - ∑ k:Fin m,Am i k*J0 k j| <= 1/4:=fun i=>by
  unfold am4 at hAJ8;simp only [E6,af6,id_eq] at hAJ8
  have hi:=decide_eq_true_eq.mp (X3 hAJ8 i.1 i.2);rw [ak5,zero_add] at hi
  let EJ (M:Fin m -> Fin m -> ℝ) (j:Fin m):=(if i=j then (1:ℝ) else 0) - ∑ k:Fin m,Am i k*M k j
  let dot (j:Fin m):ℤ:=(List.range m).foldl (fun a k=>a+(((gD (gD A i.1) k:ℕ):ℤ) - 30000)*(((gD (gD J8 k) j.1:ℕ):ℤ) - E10)) 0
  let tj (j:Fin m):ℤ:=(if i.1 == j.1 then E11 else 0) - dot j
  let Dj (j:Fin m):ℝ:=∑ k:Fin m,Am i k*(J8r k j - J0 k j)
  have hAJi:∑ j:Fin m,|EJ J8r j| <= (2:ℝ)/10:=by
   have ht:∀ j:Fin m,|EJ J8r j| = (((tj j).natAbs:ℕ):ℝ)/10 ^ 11:=fun j=>by
    dsimp only [EJ,J8r,tj,dot];rw [ak5,zero_add,Y8,
     show (if i=j then (1:ℝ) else 0)=((if i.1 == j.1 then E11 else 0:ℤ):ℝ)/10 ^ 11 from
      if hij:i=j then by subst hij;norm_num [E11] else by simp [hij,beq_false_of_ne fun h=>hij (Fin.ext h)],
     show (∑ k:Fin m,Am i k*((J8i k j:ℝ)/10 ^ 8))=((∑ k:Fin m,Ai i k*J8i k j:ℤ):ℝ)/10 ^ 11 by simp only [Am,Int.cast_sum,Int.cast_mul,sum_div];exact sum_congr rfl fun k _=>by ring,
     <- sub_div,abs_div,abs_of_pos (by norm_num:(0:ℝ) < 10 ^ 11)];congr 1;simp only [Ai,J8i,Int.cast_sub]
   simp_rw [ht];rw [<- sum_div]
   have hhi:(∑ j:Fin m,(((tj j).natAbs:ℕ):ℝ)) <= 20000000000:=by
    simpa [Nat.cast_sum] using (show ((∑ j:Fin m,(tj j).natAbs:ℕ):ℝ) <= 20000000000 by exact_mod_cast hi)
   exact (dR hhi (by norm_num)).trans (by norm_num)
  have hdiff:∑ j:Fin m,|Dj j| <= MA*m*((1:ℝ)/10 ^ 6) :=
   (sum_le_sum fun j _=>aj9 (hMA_row i) (fun k=>hJ8E k j) (by positivity)).trans (le_of_eq (by simp;ring))
  have htri:∑ j:Fin m,|EJ J0 j| <= (∑ j:Fin m,|EJ J8r j|) + ∑ j:Fin m,|Dj j|:=by
   rw [<- sum_add_distrib];refine sum_le_sum fun j _=>?_
   rw [show EJ J0 j=EJ J8r j+Dj j by dsimp [EJ,Dj];simp_rw [mul_sub,sum_sub_distrib];ring];exact abs_add_le _ _
  have:=mul_le_mul hMAr hm_le (by positivity) (by norm_num);linarith
 have hALr:MA*(30*(p:ℝ))*((2:ℝ)/10 ^ 7) <= 1/4:=by
  have hnat:((MA3*(30*p)*2:ℕ):ℝ) <= 250*10 ^ 7:=by exact_mod_cast hAL
  push_cast at hnat;dsimp [MA];linarith
 obtain ⟨θ,hθd,hFθ⟩:=M0 (qF p reps) (qJ p reps) (fun θ v i t=>qFD p reps θ v i t)
  (30*(p:ℝ)) (by positivity) (fun θ θ' i=>qJL p hpo hp2 reps θ θ' i) θ0 ((2:ℝ)/10 ^ 7) (by norm_num) Am MA hMA_row hF0_bd hAJ_bd hALr
 let F:=qF1 p θ
 have hden_θ:((p:ℂ) - 1)*F 0 - qU p θ≠0:=fun h0=>by
  let f0p:=dP (gD fT 0);let U:=T8 p fT;let F0:=qF1 p θ0
  let D0:ℂ:=((p:ℂ) - 1)*toC f0p - toC U;let Dθ0:ℂ:=((p:ℂ) - 1)*F0 0 - qU p θ0
  have hchk:(((p:ℤ) - 1)*f0p.1 - U.1).natAbs+(((p:ℤ) - 1)*f0p.2 - U.2).natAbs >= (S22/2).toNat:=by simpa [am3,q8,f0p,U] using hden
  have hnge:(1:ℝ)/4 <= ‖D0‖:=by
   let a1:ℤ:=((p:ℤ) - 1)*f0p.1 - U.1;let a2:ℤ:=((p:ℤ) - 1)*f0p.2 - U.2
   have hr:|(a1:ℝ)| + |(a2:ℝ)| >= (S22:ℝ)/2:=by
    have h1:((a1.natAbs+a2.natAbs:ℕ):ℝ) >= ((S22/2).toNat:ℝ):=by exact_mod_cast hchk
    rw [Nat.cast_add,Y8,Y8,show ((S22/2).toNat:ℝ)=(S22:ℝ)/2 by rw [show (S22/2).toNat=5*10 ^ 21 by decide];norm_num [c7]] at h1;exact h1
   have h1:=abs_re_le_norm D0;have h2:=abs_im_le_norm D0
   rw [show D0.re=(a1:ℝ)/S22 by simp [D0,a1,toC,o2,sub_re,mul_re];ring,abs_div,abs_of_pos hS] at h1
   rw [show D0.im=(a2:ℝ)/S22 by simp [D0,a2,toC,o2,sub_im,mul_im];ring,abs_div,abs_of_pos hS] at h2
   have:(1:ℝ)/2 <= |(a1:ℝ)| / S22 + |(a2:ℝ)| / S22:=by rw [<- add_div,div_le_div_iff₀ (by norm_num) hS];linarith
   linarith
  have hd0:‖D0 - Dθ0‖ <= (2*(p:ℝ))/10 ^ 13:=by
   rw [show D0 - Dθ0=((p:ℂ) - 1)*(toC f0p - F0 0) - (toC U - qU p θ0) by dsimp [D0,Dθ0];ring]
   have hf0:=hf1E 0 hp0;rw [Nat.cast_zero] at hf0;exact (af8 hp2 hf0 hUE).trans (le_of_eq (by ring))
  have hdθ:‖Dθ0‖ <= (4*(p:ℝ))*((2:ℝ)/10 ^ 7):=by
   rw [<- sub_zero Dθ0,<- h0,show Dθ0 - (((p:ℂ) - 1)*F 0 - qU p θ)=((p:ℂ) - 1)*(F0 0 - F 0) - (qU p θ0 - qU p θ) by dsimp [Dθ0];ring]
   have hdd:dist θ0 θ <= (2:ℝ)/10 ^ 7:=by rw [dist_comm];exact hθd
   exact (af8 hp2 ((f1L p θ0 θ 0).trans (mL hdd (by norm_num))) ((uL p θ0 θ).trans (mL hdd (by positivity)))).trans (le_of_eq (by ring))
  have:=norm_le_insert' D0 Dθ0;nlinarith
 have heq0_θ:((p:ℝ) - 2)*(F 0*star (F 0)).re - 2*(F 0*star (qU p θ)).re=0:=by simpa [F,qF] using congrFun hFθ ⟨0,by omega⟩
 have hqr_θ:∀ w:ZMod p,w≠0 -> w*w≠1 -> (∑ d:ZMod p,F d*star (F (w*d)))=0:=fun w hw0 hww1=>by
  unfold ai5 at hreps;simp only [Bool.and_eq_true] at hreps
  have hwp:0 < w.val:=Nat.pos_of_ne_zero fun h=>hw0 ((ZMod.val_eq_zero w).mp h)
  have hwl:w.val < p:=ZMod.val_lt w
  have h1v:(1:ZMod p).val=1:=(ZMod.val_one_eq_one_mod p).trans (Nat.mod_eq_of_lt (show 1 < p by omega))
  have hsq:(w.val*w.val) % p≠1:=fun h1=>hww1 <| (ZMod.val_injective p) (by rw [ZMod.val_mul,h1,h1v])
  have hw_chk:=X3 hreps.2 (w.val - 1) (by omega)
  rw [show w.val - 1+1=w.val by omega,beq_false_of_ne hsq] at hw_chk
  simp only [Bool.false_eq_true,↓reduceIte,List.any_eq_true,List.mem_range] at hw_chk
  obtain ⟨r,hr_lt,hcond⟩:=hw_chk;set v:=gD reps r;let vZ:ZMod p:=(v:ZMod p)
  let S (u:ZMod p):ℂ:=∑ d:ZMod p,F d*star (F (u*d))
  have hv0:S vZ=0 :=
   Complex.ext (by simpa [S,F,qF,v,vZ,show (2*r+1 - 1)/2=r by omega,show (2*r+1) % 2=1 by omega] using congrFun hFθ ⟨2*r+1,by omega⟩)
    (by simpa [S,F,qF,v,vZ,show (2*r+1)/2=r by omega,show (2*r+2) % 2=0 by omega] using congrFun hFθ ⟨2*r+2,by omega⟩)
  simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,ne_eq,decide_eq_true_eq,beq_iff_eq] at hcond
  rcases hcond with ⟨⟨hv_ne0,hv_lt⟩,hcases⟩
  have hvz:vZ≠0:=fun h0=>hv_ne0 <| by have:=congrArg ZMod.val h0;rwa [ZMod.val_natCast_of_lt hv_lt,ZMod.val_zero] at this
  have hns:∀ u:ZMod p,S (-u)=S u:=fun u=>sum_congr rfl fun d _=>by dsimp only [F];rw [neg_mul,qFE p hpo θ]
  have his:∀ u:ZMod p,u≠0 -> S u=0 -> S u⁻¹=0:=fun u hu0 h0=>by
   have hst:(∑ d:ZMod p,star (F d*star (F (u*d))))=0:=by rw [<- star_sum];change star (S u)=0;rw [h0,star_zero]
   dsimp only [S]
   rw [<- Fintype.sum_equiv (Equiv.mulLeft₀ u hu0) (fun d=>F (u*d)*star (F (u⁻¹ * (u*d)))) _ (fun _=>rfl)]
   exact (sum_congr rfl fun d _=>by rw [<- mul_assoc,inv_mul_cancel₀ hu0,one_mul,star_mul,star_star]).trans hst
  have hweq:w=vZ\/w=-vZ\/w=vZ⁻¹\/w=-(vZ⁻¹):=by
   rcases hcases with ((h1 | h2) | h3) | h4
   . left;exact (ZMod.val_injective p) (h1.trans (ZMod.val_natCast_of_lt hv_lt).symm)
   . right;left;exact eq_neg_of_add_eq_zero_left ((ZMod.val_eq_zero _).mp (by rw [ZMod.val_add,ZMod.val_natCast_of_lt hv_lt];exact h2))
   . right;right;left;exact eq_inv_of_mul_eq_one_left ((ZMod.val_injective p) (by rw [ZMod.val_mul,ZMod.val_natCast_of_lt hv_lt,h1v];exact h3))
   . right;right;right
     rw [show w=(-vZ)⁻¹ from eq_inv_of_mul_eq_one_left ((ZMod.val_injective p) (by rw [ZMod.val_mul,znV p _ hvz,ZMod.val_natCast_of_lt hv_lt,h1v];exact h4)),inv_neg]
  change S w=0
  rcases hweq with rfl | rfl | rfl | rfl
  . exact hv0
  . rw [hns];exact hv0
  . exact his _ hvz hv0
  . rw [hns];exact his _ hvz hv0
 exact P1 p hp3 θ hden_θ heq0_θ hqr_θ
theorem i6 (p MA3:ℕ) [Fact p.Prime] (hp3:p % 4=3) (hp_le:p <= 70)
    (reps th:List ℕ) (A:List (List ℕ)) (hMA_le:MA3 <= 300000) (hAL:MA3*(30*p)*2 <= 250*10 ^ 7)
    (hall:ae7 p MA3 reps th A=true):HasOBSU p:=by
 dsimp [ae7] at hall;simp only [u4 _ an6,u4 _ (u4 _ af6),Bool.and_eq_true] at hall
 rcases hall with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩
 let w:=mW p;let z:=mZ th;let f:=mF p w z
 exact R1 p MA3 hp3 hp_le reps th w z f A (an8 p reps w z f) hMA_le hAL h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
private def ai7:List ℕ:=[5,4]
private def ao0:List ℕ:=[91184386002322,75858860709855,86559395731167,129733618813536,114246330522992]
private def A11:List (List ℕ):=[[31225,28958,31871,27282,28398],[32146,29767,28740,29230,27317],[30328,31824,28586,27925,27457],[32090,30412,31459,30185,27341],[31971,28883,29682,30278,24849]]
private lemma am5:ae7 11 8835 ai7 ao0 A11=true:=by decide +kernel
theorem ae8:HasOBSU 11:=by
  have:Fact (Nat.Prime 11):=⟨by norm_num⟩
  exact i6 11 8835 (by decide) (by decide) ai7 ao0 A11 (by decide) (by decide) am5
private def ai8:List ℕ:=[2,5,8,3]
private def ao1:List ℕ:=[129939546181038,112614540714398,115047323386205,96781566199787,120317618259944,70465579540956,83462289322664,99779442077032,90374424912993]
private def A19:List (List ℕ):=[[29148,30633,30935,25322,31561,31254,27455,33668,28937],[28486,29617,35096,26676,34516,29315,28308,33048,29576],[28877,33640,28313,24536,32400,30316,29161,35156,30665],[29161,32344,33650,26220,31667,30735,29251,35106,30241],[29213,34876,33641,24658,34305,29553,27407,33847,28014],[30375,37868,28690,20671,33134,29226,26891,35027,32041],[29459,30605,34198,27612,35010,29464,26643,35818,28023],[30968,33619,34765,23976,34391,27542,30637,33485,27407],[31430,34494,30829,24504,32962,31888,31382,31076,29878]]
private lemma am6:ae7 19 32967 ai8 ao1 A19=true:=by decide +kernel
theorem ae9:HasOBSU 19:=by
  have:Fact (Nat.Prime 19):=⟨by norm_num⟩
  exact i6 19 32967 (by decide) (by decide) ai8 ao1 A19 (by decide) (by decide) am6
private def ai9:List ℕ:=[2,7,3,15,10,12,4,19,8,5]
private def ao2:List ℕ:=[103982723891340,84996909822064,96742159952208,85463483791856,75618113229672,113199017219558,88396504588114,121133240810366,69000630832771,75584340578572,118120879412724,86586524326799,113419476028931,112645550221785,87691552043923,128122372864466,108326243579666,126431218430774,116653274665482,83352618603401,117669030982256]
private def A43:List (List ℕ):=[[29323,36158,32382,32750,28985,25572,32096,31920,34678,29618,30839,33567,30020,39811,25483,28762,29037,30430,25758,37274,30510],[28078,39436,30721,31748,28540,25920,30717,29881,32228,29704,34086,32901,28434,37797,24467,30480,31430,32136,24762,35215,30154],[29049,38950,31706,32779,28989,24151,33582,30071,30585,31825,32295,35732,27672,41022,21963,30264,32376,32050,24448,38055,28410],[28908,34449,29012,34540,26725,27804,31011,30255,32221,28894,27702,31335,29235,38171,24015,29599,31301,29965,26153,35925,30124],[28951,35430,30735,31631,26900,27170,32958,31671,32104,27229,30042,31214,29618,35786,24157,29050,28908,28374,28387,34805,28821],[29312,40016,28880,31280,31961,22941,31277,29890,32321,29908,33288,31316,25505,38266,25575,31439,31162,31018,23449,38698,30194],[28311,40769,34023,32404,30309,22906,34838,31155,34166,32232,34945,33193,25571,38679,21739,29882,30096,29744,23171,39066,33510],[29398,30991,28346,30756,27666,31524,28416,31158,33079,30220,31154,31475,29477,35553,24253,26932,27677,28313,30226,32395,26781],[28582,37132,29342,32877,29048,25169,32223,30880,31881,30222,32799,32430,28403,37262,23229,32042,26248,28980,26086,39167,32958],[28953,32757,27777,32275,27505,28548,28373,28266,28442,28385,29865,29878,30709,36352,27125,27092,30024,28237,29341,35553,28426],[29480,35897,28456,34403,30014,25096,31749,27617,32202,27873,32469,33341,29413,39615,23306,28974,29716,29462,26441,36687,30581],[29293,37156,29489,31700,30184,26728,32540,26892,32167,31573,31576,31060,28263,39550,25589,29925,28771,30487,27399,34222,27212],[30050,34607,31370,30987,26250,30826,31955,31841,31105,28411,31432,30397,29753,39696,21482,29304,28569,28487,27529,35670,30259],[31500,36684,26852,32312,27370,29139,31820,27173,30412,29420,27815,32835,30185,35700,28045,29209,27870,26809,26873,35303,29188],[28505,33640,31621,30823,29581,26072,27155,28955,30307,28634,29347,32122,29458,37340,22971,28581,31414,31025,25482,34039,28737],[29070,38195,30005,31561,28016,27033,34502,26985,34137,28639,32987,32132,27920,41135,20444,30482,29350,31300,25863,42130,30199],[30082,33154,27722,31511,25922,27383,29960,28200,30528,28574,30899,28210,29967,35651,25392,28097,28546,31440,27651,34042,28358],[29747,36649,31593,33023,27316,27597,32305,28171,30792,28710,32984,33853,25297,39161,23130,30426,28387,29920,26419,37234,29653],[30960,35813,32239,35097,28079,30901,31962,30353,28654,30296,31653,30556,29959,33343,24075,30330,26588,26232,27900,37054,28898],[29428,38212,33691,32307,28277,24611,37718,30363,35359,31263,35719,34663,27285,39999,23339,32753,27242,26355,22377,39745,31176],[28974,42829,36100,32671,27851,20435,36594,30279,36807,31676,36198,36017,24748,44334,17815,35150,32014,30588,23635,43484,32935]]
private lemma am7:ae7 43 124218 ai9 ao2 A43=true:=by decide +kernel
theorem af0:HasOBSU 43:=by
  have:Fact (Nat.Prime 43):=⟨by norm_num⟩
  exact i6 43 124218 (by decide) (by decide) ai9 ao2 A43 (by decide) (by decide) am7
private def aj0:List ℕ:=[11,2,8,19,3,4,14,27,9,5,26,18,6,7]
private def ao3:List ℕ:=[120679416604431,85617892393104,88110432346110,81689238382766,102706710524352,83665415802315,76075040066108,106026273058341,115983201814876,111763736622186,76730662908042,131312524281015,112944910207840,111658178917914,113600013076375,96441535382161,122299474344108,102404757948769,122909438941706,95239597057758,73442148919528,114099701514827,100931683054530,84565466970683,69533937477530,86562294416619,127939321999496,84759163610141,70489780088393]
private def A59:List (List ℕ):=[[30346,23076,32014,32965,33488,28022,26374,29785,33006,27051,31373,28150,27239,34885,25597,28098,33313,31403,21953,30397,29602,34768,27847,29332,29792,32780,31924,29348,30152],[31317,21881,28032,38068,39360,29152,27218,27103,28417,29011,36612,29328,28841,27790,23828,30524,28280,32277,18997,28546,26682,33023,25709,29582,28935,33479,33608,29902,27368],[29966,26223,32384,32866,34002,28676,29313,28397,29555,27685,33393,31737,31336,32317,26024,32573,28630,31762,24440,27430,30312,30151,26664,31235,28810,36340,31122,28563,29376],[29308,29613,32827,27553,33179,29266,25954,27463,30389,29235,31632,26646,29418,34251,24908,32123,33734,29411,26579,30960,31201,32919,28790,28835,33903,31311,31408,28533,28107],[30750,26739,29346,32094,31807,27465,28400,26607,28242,29983,33957,28009,31722,31012,22931,29187,28711,31222,23130,29254,29279,33602,28142,28887,30634,32918,32936,30533,28393],[28791,25411,29227,33036,41204,35558,30889,28514,30101,28784,35775,26252,30340,36406,26287,31866,36204,28654,20780,29325,31077,35294,28203,25011,31721,34736,30877,27780,28852],[29302,31349,29467,33766,32181,27655,31917,27343,31198,29500,30294,26861,36735,32572,26074,33797,31446,27370,25863,30343,31170,29415,28454,29971,26745,32083,28011,34036,22592],[30235,26472,26773,32133,33053,28007,28863,26960,29647,28596,34543,26830,31729,32746,23812,32582,30351,27417,26110,31456,30694,30831,28649,28962,31153,33324,31756,32324,27705],[31203,29688,30604,34073,34849,32824,30545,27924,28335,28137,31511,28726,30593,33820,26075,32950,31175,28619,23993,30466,28287,30611,27378,28229,31219,33703,29944,31375,27361],[31057,29251,29701,32951,38953,37695,31563,25809,29702,30395,35123,28716,33028,35021,26844,33941,32685,26103,22264,28322,29412,30875,28235,25042,29562,37578,28825,29965,21814],[30893,23076,31277,33866,37805,28420,25116,26658,28843,28212,37241,27947,26203,31772,22706,29991,32290,32619,20826,27473,29976,33685,23385,23949,30315,32613,33375,28989,28145],[29551,30024,29403,32201,30973,28434,28116,26613,32966,26647,32652,27194,34388,29581,26205,30092,30019,31529,24743,30045,29819,29041,24830,29995,29349,30874,31555,29175,26693],[32540,32362,31805,38364,34162,24233,29668,26514,32563,28829,33564,31871,33632,30621,25500,31558,27319,28771,28136,30325,30344,30164,29693,31389,28043,30906,30585,34563,25489],[31963,26038,31723,35908,38827,33175,29704,31260,29068,26953,35369,31489,30135,29955,24053,31985,32244,29995,23397,28884,29306,33621,25904,27440,29087,33986,28711,28725,27180],[29000,30990,32574,26234,34230,35296,31252,28482,30904,29715,31732,28843,34958,35611,27711,34802,37040,26015,25123,27050,33915,28698,31919,26093,33405,32403,26640,29479,28825],[29909,33956,35702,31543,37515,38649,31876,27802,29670,27347,31301,31199,37513,34637,26361,32856,31592,25214,25357,27763,32418,25892,29794,26890,25870,36589,27895,33069,22747],[32008,26049,32196,35666,33959,24702,28438,25979,28558,28021,35550,30540,26495,30032,21575,29379,30945,34230,23774,30073,31641,31656,29113,30003,28457,29991,32830,28812,28516],[29289,28351,30176,30792,34353,32447,29818,26907,31992,29888,28267,30711,32421,33757,23773,30817,35369,29657,25700,28842,34342,31705,30616,27741,32371,32397,31131,30569,29855],[30754,30074,30150,31020,33293,29878,24525,27741,29067,28393,31765,28735,32997,33771,25515,31819,33217,29949,22483,29743,29589,31015,27242,27898,26778,36802,32374,31797,25766],[30658,27766,29805,31477,38128,35870,32946,30731,30634,27044,33651,30164,28810,32313,25807,32070,32111,28536,22605,24225,27501,31363,30302,25364,31823,35079,30674,29193,26866],[28531,30566,29619,32139,32232,32231,29700,28443,34765,31226,31272,27592,33818,35200,26646,33811,33182,27879,24588,30550,31299,32361,29063,28773,29455,28551,31389,29103,28092],[29502,21957,29351,29261,37922,33002,29841,30117,30491,29051,35494,25733,29537,33119,27416,30114,33853,29295,20912,26392,28177,34662,21880,30558,32522,32249,35140,26757,29781],[30728,26782,31331,34514,32676,28317,28856,27917,30435,29859,34368,29656,30886,34027,24654,31764,31040,34037,26350,30358,28838,30485,30159,29678,29671,31363,31274,32669,26877],[29480,31790,31688,31417,30611,26710,29836,25823,32198,28699,32468,30423,32884,33138,25009,31497,31759,28705,26813,34124,30014,30578,28243,30035,27584,31335,29064,36373,26234],[28157,29707,31907,33010,28253,31029,28943,25248,34300,31472,29802,24875,31759,32842,24792,32113,36655,31320,26531,30096,34322,31529,30022,29817,29984,31636,31327,33738,28984],[28888,27029,30565,32731,33672,31511,30259,28364,30266,28397,31356,29612,32700,33575,25650,31523,35037,26845,25656,28102,29896,31823,30628,27776,32083,33132,31380,27789,29179],[30383,30015,29642,34453,29268,22672,25617,25409,33738,30431,31815,25693,29679,36014,23861,29465,30966,30250,28874,32873,26821,32955,27317,34459,26620,30440,29181,36168,28619],[30119,29431,30520,34352,33972,30425,28601,30377,28611,28904,34644,30839,29801,33700,25996,28611,30594,28283,25389,29584,29431,29653,26166,33038,29965,34299,28894,32793,26485],[29519,25805,28802,30879,31592,34647,26873,26850,30792,26819,28528,27370,28253,35013,26623,33783,36751,30899,23926,27351,31475,37631,32184,26243,32994,31481,31530,28955,30020]]
private lemma am8:ae7 59 101904 aj0 ao3 A59=true:=by decide +kernel
theorem af1:HasOBSU 59:=by
  have:Fact (Nat.Prime 59):=⟨by norm_num⟩
  exact i6 59 101904 (by decide) (by decide) aj0 ao3 A59 (by decide) (by decide) am8
private def aj1:List ℕ:=[2,26,3,12,9,4,32,25,31,5,19,30,10,6,21,24]
private def ao4:List ℕ:=[114546960411499,127712313957879,102543996056412,94837832177559,81925161623837,116168799612623,84129865497457,128419058968303,80037073258633,90188987769070,70434969719346,116525865232562,74510808666778,109662701233941,114238788130822,124967837571128,81641428352795,100306479098744,104641880520102,86420236978761,115793087578987,121439725268751,95341592297869,84944146242000,86049269957361,98078384055955,75609695316638,76480961787603,113291889048798,123227710834806,79309567603522,111673560762399,91966037704656]
private def A67:List (List ℕ):=[[32704,29790,26680,28928,35468,24261,37682,27303,28329,29891,36834,22240,26654,27925,25982,28930,33228,29297,33754,30539,23740,30549,29921,28702,26771,30824,18957,23811,30661,29576,30247,25069,26245],[34886,26607,23302,35380,28998,19926,39044,30856,25053,23318,41045,10521,25910,22470,28149,26106,35152,31063,36021,37112,22724,28008,27779,33326,31736,29729,21041,20655,36951,25904,41729,20812,20580],[32101,30353,25451,29233,28435,22885,35955,29716,30224,30058,36203,19956,30630,29065,29799,27963,31752,34642,30552,31963,25546,32746,27745,29508,32444,28582,25410,29089,32823,28543,27957,26692,29734],[30406,28253,29095,29050,32508,28600,34216,28997,31537,35767,32976,30030,29859,28970,28918,28753,32453,30337,30799,23682,29012,31628,27728,30768,27090,32591,26470,31911,26929,29952,19251,33395,29335],[34990,30460,24363,32202,32197,20475,38026,28407,28806,30005,37352,21779,30666,29491,28995,30021,35455,35927,33049,33394,21098,33053,27240,28511,30643,27544,22979,29300,31503,26586,26090,25170,25495],[29086,27070,25073,38442,37493,24429,31794,32666,29851,35801,38279,26745,25045,26240,25910,21249,23261,21527,32374,21866,29181,25795,30840,32971,29851,30026,29263,32654,25802,29514,31337,24477,20808],[34037,29205,24997,26730,32292,28154,33627,28515,29866,28433,34769,23461,29501,27160,28911,32551,36072,36919,32029,32201,23492,35177,31362,31481,25644,32588,19930,23044,34118,27436,24127,27915,29511],[33008,29326,27798,28378,32407,27336,34370,34266,27025,30126,36977,20984,28163,26168,30568,31035,35096,32182,32323,30176,24723,30529,28114,31327,32075,32893,24186,27135,33373,26935,30258,27453,25503],[34643,28051,26254,33476,32399,25743,31119,32478,24124,26117,35551,15116,28273,23904,32350,29003,34081,31012,36583,34681,27329,29550,31417,34301,36200,31033,20645,26457,35182,23168,34925,24312,24045],[35750,28522,23331,31536,32750,22609,36216,30221,27102,23965,41829,14269,29419,25463,29730,31457,36109,31114,36740,33932,22011,31131,27840,35433,32251,28590,20643,23629,35014,21420,34129,20716,22012],[34827,28950,22882,33656,29232,19271,37718,28335,29189,26893,38852,14100,29456,27270,28818,30514,35927,33320,33384,32338,22735,30268,28345,29190,32943,29625,24567,22653,34180,26877,35107,24439,24602],[34840,27427,20084,32808,26884,17748,33047,29095,23720,20559,33600,15592,26342,20350,35352,29077,37196,32709,36594,39685,23585,29457,33674,35276,39623,27945,20391,24756,37042,20166,36202,18739,25461],[33008,28696,26548,31611,32578,24348,36224,27814,27886,31856,39363,22609,27890,31789,26146,29713,26756,31571,30739,27149,25716,27734,27393,27823,26085,29250,22687,29821,31288,33205,28336,24305,27363],[31195,26169,25940,31188,36298,27008,38883,29446,31970,35151,36368,27362,30001,31164,23412,29439,32068,31473,31157,26799,25486,30265,28118,29260,23217,31895,24053,27693,27804,30884,23859,25834,28325],[34382,27186,26718,28700,31321,25173,35617,31932,25412,25703,33911,15280,25711,23405,27772,33382,37785,36169,35129,34016,21741,35199,29527,33821,30943,30847,20085,22695,35511,23567,31202,29630,26944],[34994,28395,24002,30662,30046,24313,34919,32451,24482,24979,37549,15653,29612,25627,30973,30452,37335,34100,34241,34819,19151,32535,27983,33570,35103,30127,19043,22952,35112,24841,29328,26447,25920],[31767,29588,31404,32588,31404,28993,34724,32789,32630,35198,40733,22354,29728,29012,23177,29043,29329,29064,30943,24642,25912,27411,24506,27455,23904,32888,25542,27749,32503,31676,35733,28179,28289],[32942,25365,27733,28018,39572,27392,39039,30492,30379,30951,37287,24753,28779,29287,23102,30723,29889,30645,33503,27202,21322,33864,28951,27748,21733,34604,17604,23497,30375,28263,24135,27862,23622],[36592,31237,20973,34205,28056,20506,35754,33739,21231,18274,38397,6451,27589,18840,33463,29668,38860,32079,38486,40094,20499,29592,28245,33598,37204,27860,17286,18118,44613,18357,41204,15972,21111],[34505,27756,23726,30003,35798,24786,39068,28984,30520,29544,33015,22360,29689,28485,23234,30702,30222,33917,33431,29547,22019,34208,28092,29599,24049,32828,19753,25225,34478,31932,31255,25546,26300],[32719,27351,25592,33638,29362,22874,38768,27167,29187,32415,42018,16685,29750,30467,26778,29997,32501,32577,31642,28516,22738,32128,24968,27733,27060,29651,23490,24602,32025,31451,35486,24106,24653],[36707,29640,20621,34434,22955,17529,37051,32049,26247,19672,37503,5680,27654,19785,32989,30458,42841,35806,34685,39992,21587,30551,26817,34466,40419,24858,20865,21080,37611,20105,41744,19287,20363],[35396,26110,28049,28911,34604,26208,37386,29168,30128,28486,39636,13829,29516,26592,25857,32877,36141,36646,35649,30934,18536,34134,25656,29938,25658,31810,20103,21606,34681,30243,28766,26690,26036],[35443,26203,27499,29586,26866,20134,38311,31007,29149,27127,36375,13069,29358,28822,28897,32249,40744,34983,31682,34117,22175,33988,26173,32021,26489,29166,20560,22699,36620,27887,30488,25525,27438],[34209,29964,27576,26696,29524,25961,38039,28430,31825,32960,35374,21982,31182,33356,24749,33498,34983,36943,32360,30768,21901,36537,24846,26421,24450,33601,22868,26643,29516,32974,21581,29473,29993],[32154,27519,29874,26704,36237,28680,38789,28954,33350,37131,37143,24214,32007,32433,22712,33139,29450,32476,29439,26541,21819,30651,25921,29134,17411,34808,21824,25380,30503,32386,24555,30462,26735],[35929,24777,20783,36686,34116,19901,35613,28867,24613,22338,36681,12490,22422,20784,29157,26175,32938,27550,35313,36260,23103,28632,29745,36212,33401,29627,18621,20676,37635,20765,41983,16755,20462],[35837,26777,23670,30599,32293,28348,37959,33324,27475,25678,35004,13489,28411,24796,27753,29305,37304,31299,36330,32990,19264,30934,28623,31216,26443,31798,19941,20170,37221,23005,38107,23712,23351],[32469,29419,29901,29264,33302,29433,33900,30999,30205,35048,40743,20264,31956,31818,20181,29237,32147,33764,31970,23814,23762,29285,23215,24677,21966,34095,24838,26189,32882,32948,34293,27562,26351],[30877,27423,29431,31158,36320,27790,38086,30277,32005,36026,33183,27782,28633,32147,25440,26915,29135,32118,31252,20498,23508,32559,28294,30097,22525,35003,25085,25818,25091,31783,25065,30275,27066],[29861,31183,34456,25886,34194,32543,35159,31051,32234,40636,38376,31534,34136,30063,21301,30204,30544,30855,27007,18897,26612,33606,26340,25821,21377,34070,28800,30612,24297,34044,18741,33536,30610],[32340,29303,29216,31541,27104,26168,35365,30431,28439,26900,37634,13950,30460,28381,28797,31356,37981,33988,30165,30761,23430,31667,27157,29419,27644,33144,23795,26040,35578,28588,34400,27044,28757],[35293,28763,23651,32236,28238,22191,32123,33849,23654,19295,37497,7653,28618,18516,35604,32184,39761,31884,34483,37322,23957,31380,27130,34462,33271,28631,20469,21500,38373,19408,39933,23384,25685]]
private lemma am9:ae7 67 250897 aj1 ao4 A67=true:=by decide +kernel
theorem af2:HasOBSU 67:=by
  have:Fact (Nat.Prime 67):=⟨by norm_num⟩
  exact i6 67 250897 (by decide) (by decide) aj1 ao4 A67 (by decide) (by decide) am9
end QpChirp
section S8Frames
structure MatchingFrame (V H:Type) where
  hole:V->H
  mate:V->V->V
  mate_invol:∀ p v,mate p (mate p v)=v
  mate_fix_hole:∀ p v,hole v=hole p->mate p v=v
  mate_cross:∀ p v,hole v≠hole p->hole (mate p v)≠hole v
  edge_cover:∀ u v,hole u≠hole v->∃! p:V,mate p u=v
lemma MatchingFrame.mate_ne_hole {V H:Type} (F:MatchingFrame V H) (p v:V)
    (hv:F.hole v≠F.hole p):F.hole (F.mate p v)≠F.hole p:=by
  intro h;have h1:=F.mate_fix_hole p (F.mate p v) h
  rw [F.mate_invol] at h1;exact F.mate_cross p v hv (by rw [<-h1])
private lemma ag6 (s:ℕ):(2:ZMod (2*s+1))*((s+1:ℕ):ZMod (2*s+1))=1:=by
  haveI:NeZero (2*s+1):=⟨by omega⟩
  rw [show (2:ZMod (2*s+1))*((s+1:ℕ):ZMod (2*s+1))=(((2*s+1)+1:ℕ):ZMod (2*s+1)) by push_cast;ring,
    Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one]
private lemma z3 (s:ℕ) (z:ZMod (2*s+1)):2*(z*((s+1:ℕ):ZMod (2*s+1)))=z:=by
  calc 2*(z*((s+1:ℕ):ZMod (2*s+1)))=((2:ZMod (2*s+1))*((s+1:ℕ):ZMod (2*s+1)))*z:=by ring
    _=z:=by rw [ag6,one_mul]
private lemma z4 (s:ℕ) (z1 z2:ZMod (2*s+1)) (h:2*z1=2*z2):z1=z2:=by
  have h1:=z3 s z1;have h2:=z3 s z2
  rw [<-h1,<-h2];linear_combination ((s+1:ℕ):ZMod (2*s+1))*h
def MatchingFrame.oneOdd (s:ℕ):MatchingFrame (ZMod (2*s+1)) (ZMod (2*s+1)) where
  hole:=id
  mate p v:=2*p - v
  mate_invol _ _:=by ring
  mate_fix_hole _ _ h:=by dsimp at h;rw [h];ring
  mate_cross p v h hv:=by dsimp at h hv;exact h (z4 s p v (by linear_combination hv)).symm
  edge_cover x y _ :=
    ⟨(x+y)*((s+1:ℕ):ZMod (2*s+1)),by dsimp only;rw [z3 s (x+y)];ring,
      fun p' hp'=>z4 s p' ((x+y)*((s+1:ℕ):ZMod (2*s+1))) (by rw [z3 s (x+y)];linear_combination hp')⟩
def MatchingFrame.blowup {V H:Type} [LinearOrder H] (F:MatchingFrame V H) (m:ℕ) :
    MatchingFrame (V×ZMod m) H :=
  let sh (r:ZMod m) (u v:V) (a:ZMod m):ZMod m:=if F.hole u < F.hole v then a+r else a - r
  { hole:=fun v=>F.hole v.1
    mate:=fun p v=>if F.hole v.1=F.hole p.1 then v else (F.mate p.1 v.1,sh p.2 v.1 (F.mate p.1 v.1) v.2)
    mate_invol:=fun p v=>by
      by_cases hv:F.hole v.1=F.hole p.1
      . simp [hv]
      . simp only [hv,F.mate_ne_hole p.1 v.1 hv,↓reduceIte,F.mate_invol]
        refine Prod.ext rfl ?_;dsimp [sh]
        rcases lt_or_gt_of_ne (F.mate_cross p.1 v.1 hv).symm with h | h <;> simp [h,not_lt.mpr h.le]
    mate_fix_hole:=fun _ _ h=>by simp [h]
    mate_cross:=fun p v h=>by simp only [h,↓reduceIte];exact F.mate_cross p.1 v.1 h
    edge_cover:=fun u v huv=>by
      obtain ⟨p0,hp0,hu0⟩:=F.edge_cover u.1 v.1 huv
      have hup:F.hole u.1≠F.hole p0:=fun h=>by
        have hm:=F.mate_fix_hole p0 u.1 h;rw [hp0] at hm;exact huv (congrArg F.hole hm).symm
      let r0:ZMod m:=if F.hole u.1 < F.hole v.1 then v.2 - u.2 else u.2 - v.2
      refine ⟨(p0,r0),by simp only [hup,↓reduceIte,hp0,sh,r0];exact Prod.ext rfl (by split_ifs <;> ring),?_⟩
      rintro ⟨p',r'⟩ h'
      by_cases hup':F.hole u.1=F.hole p'
      . simp only [hup',↓reduceIte] at h';exact absurd (congrArg (fun z=>F.hole z.1) h') huv
      . simp only [hup',↓reduceIte] at h'
        have hp_eq:p'=p0:=hu0 p' (congrArg Prod.fst h');subst hp_eq
        have h2:sh r' u.1 v.1 u.2=v.2:=by have hs:=congrArg Prod.snd h';rwa [hp0] at hs
        refine Prod.ext rfl ?_;dsimp [sh,r0] at h2 ⊢;split_ifs at h2 ⊢
        . linear_combination h2
        . linear_combination -h2 }
def MatchingFrame.fillHole {V H V' H':Type} [DecidableEq H]
    (F:MatchingFrame V H) (h0:H) (F':MatchingFrame V' H')
    (e:V' ≃ {v:V // F.hole v=h0}) :
    MatchingFrame V ({h:H // h≠h0}⊕H') :=
  let nh (v:V):{h:H // h≠h0}⊕H':=if hv:F.hole v=h0 then Sum.inr (F'.hole (e.symm ⟨v,hv⟩)) else Sum.inl ⟨F.hole v,hv⟩
  let nm (p v:V):V:=if hp:F.hole p=h0 then if hv:F.hole v=h0 then (e (F'.mate (e.symm ⟨p,hp⟩) (e.symm ⟨v,hv⟩))).1 else F.mate p v else F.mate p v
  { hole:=nh
    mate:=nm
    mate_invol:=fun p v=>by
      dsimp only [nm];by_cases hp:F.hole p=h0
      . simp only [hp,↓reduceDIte];by_cases hv:F.hole v=h0
        . simp only [hv,↓reduceDIte]
          set w:=e (F'.mate (e.symm ⟨p,hp⟩) (e.symm ⟨v,hv⟩))
          have hw:F.hole w.1=h0:=w.2;rw [dif_pos hw]
          have hew:e.symm ⟨w.1,hw⟩=F'.mate (e.symm ⟨p,hp⟩) (e.symm ⟨v,hv⟩):=e.symm_apply_apply _
          rw [hew,F'.mate_invol,e.apply_symm_apply]
        . simp only [hv,↓reduceDIte]
          have hmv:F.hole (F.mate p v)≠h0:=by rw [<-hp];exact F.mate_ne_hole p v (by rw [hp];exact hv)
          simp only [hmv,↓reduceDIte,F.mate_invol]
      . simp only [hp,↓reduceDIte,F.mate_invol]
    mate_fix_hole:=fun p v hvp=>by
      by_cases hp:F.hole p=h0 <;> by_cases hv:F.hole v=h0 <;> simp only [nh,nm,hp,hv,↓reduceDIte] at hvp ⊢
      . rw [F'.mate_fix_hole _ _ (Sum.inr.inj hvp),e.apply_symm_apply]
      . exact absurd hvp (by simp)
      . exact absurd hvp (by simp)
      . exact F.mate_fix_hole p v (congrArg Subtype.val (Sum.inl.inj hvp))
    mate_cross:=fun p v hvp=>by
      by_cases hp:F.hole p=h0 <;> by_cases hv:F.hole v=h0 <;> simp only [nh,nm,hp,hv,↓reduceDIte] at hvp ⊢
      . set w:=e (F'.mate (e.symm ⟨p,hp⟩) (e.symm ⟨v,hv⟩))
        have hw:F.hole w.1=h0:=w.2;rw [dif_pos hw];intro h
        have hew:e.symm ⟨w.1,hw⟩=F'.mate (e.symm ⟨p,hp⟩) (e.symm ⟨v,hv⟩):=e.symm_apply_apply _
        have h1:=Sum.inr.inj h;rw [hew] at h1
        exact F'.mate_cross _ _ (fun hc=>hvp (congrArg Sum.inr hc)) h1
      . have hne:F.hole v≠F.hole p:=by rw [hp];exact hv
        have hmv:F.hole (F.mate p v)≠h0:=by rw [<-hp];exact F.mate_ne_hole p v hne
        rw [dif_neg hmv];intro h;exact F.mate_cross p v hne (congrArg Subtype.val (Sum.inl.inj h))
      . have hcr:F.hole (F.mate p v)≠h0:=by have h1:=F.mate_cross p v (by rw [hv];exact Ne.symm hp);rwa [hv] at h1
        rw [dif_neg hcr];simp
      . have hcr:=F.mate_cross p v (fun h=>hvp (by congr 1;exact Subtype.ext h))
        by_cases hmv:F.hole (F.mate p v)=h0
        . simp [hmv]
        . rw [dif_neg hmv];intro h;exact hcr (congrArg Subtype.val (Sum.inl.inj h))
    edge_cover:=fun u v huv=>by
      by_cases hb:F.hole u=h0/\F.hole v=h0
      . rcases hb with ⟨hu,hv⟩;simp only [nh,hu,hv,↓reduceDIte] at huv
        obtain ⟨p',hp',hu'⟩:=F'.edge_cover (e.symm ⟨u,hu⟩) (e.symm ⟨v,hv⟩) (fun h=>huv (congrArg Sum.inr h))
        refine ⟨(e p').1,by simp only [nm,(e p').2,hu,↓reduceDIte,e.symm_apply_apply,hp',e.apply_symm_apply],fun q hq=>?_⟩
        dsimp only [nm] at hq;by_cases hq0:F.hole q=h0
        . simp only [hq0,hu,↓reduceDIte] at hq
          have h1:F'.mate (e.symm ⟨q,hq0⟩) (e.symm ⟨u,hu⟩)=e.symm ⟨v,hv⟩ :=
            e.injective (Subtype.ext (by rw [e.apply_symm_apply];exact hq))
          simpa [e.apply_symm_apply] using congrArg (fun z=>(e z).1) (hu' _ h1)
        . simp only [hq0,↓reduceDIte] at hq
          have hcr:=F.mate_cross q u (by rw [hu];exact Ne.symm hq0);rw [hq,hu,hv] at hcr;exact absurd rfl hcr
      . have hne:F.hole u≠F.hole v:=by
          intro h;by_cases hu:F.hole u=h0
          . exact hb ⟨hu,h.symm.trans hu⟩
          . have hv:F.hole v≠h0:=by rwa [<-h]
            simp only [nh,hu,hv,↓reduceDIte] at huv;exact huv (by congr 1;exact Subtype.ext h)
        obtain ⟨p0,hp0,hu0⟩:=F.edge_cover u v hne
        refine ⟨p0,?_,fun q hq=>?_⟩
        . dsimp only [nm];by_cases hp:F.hole p0=h0
          . by_cases hu:F.hole u=h0
            . have hm:=F.mate_fix_hole p0 u (hu.trans hp.symm);rw [hp0] at hm;exact absurd (congrArg F.hole hm).symm hne
            . simp [hp,hu,hp0]
          . simp [hp,hp0]
        . dsimp only [nm] at hq;by_cases hq0:F.hole q=h0
          . by_cases hu:F.hole u=h0
            . simp only [hq0,hu,↓reduceDIte] at hq;exact absurd ⟨hu,by rw [<-hq];exact (e _).2⟩ hb
            . simp only [hq0,hu,↓reduceDIte] at hq;exact hu0 q hq
          . simp only [hq0,↓reduceDIte] at hq;exact hu0 q hq }
structure LatinFPF (m k:ℕ) where
  L:Fin m->Fin m->Fin m
  row_inj:∀ a b1 b2,L a b1=L a b2->b1=b2
  col_inj:∀ a1 a2 b,L a1 b=L a2 b->a1=a2
  T:Fin k->Fin m->Fin m
  T_invol:∀ j a,T j (T j a)=a
  T_fpf:∀ j a,T j a≠a
  T_disj:∀ j1 j2 a,j1≠j2->T j1 a≠T j2 a
  T_trans:∀ j a1 a2,L a1 (T j a1)=L a2 (T j a2)->a1=a2
private noncomputable def aa3 {m:ℕ} (f:Fin m->Fin m) (hf:Function.Injective f) (c:Fin m):Fin m :=
  Classical.choose (Finite.injective_iff_surjective.mp hf c)
private lemma J3 {m:ℕ} {f:Fin m->Fin m} (hf:Function.Injective f) (c:Fin m) :
    f (aa3 f hf c)=c:=Classical.choose_spec (Finite.injective_iff_surjective.mp hf c)
noncomputable def LatinFPF.colInv {m k:ℕ} (LF:LatinFPF m k) (a c:Fin m):Fin m:=aa3 (LF.L a) (LF.row_inj a) c
lemma LatinFPF.L_colInv {m k:ℕ} (LF:LatinFPF m k) (a c:Fin m):LF.L a (LF.colInv a c)=c:=J3 (LF.row_inj a) c
lemma LatinFPF.colInv_L {m k:ℕ} (LF:LatinFPF m k) (a b:Fin m):LF.colInv a (LF.L a b)=b:=LF.row_inj a _ _ (LF.L_colInv a _)
noncomputable def LatinFPF.rowInv {m k:ℕ} (LF:LatinFPF m k) (b c:Fin m):Fin m:=aa3 (fun x=>LF.L x b) (fun x y h=>LF.col_inj x y b h) c
lemma LatinFPF.L_rowInv {m k:ℕ} (LF:LatinFPF m k) (b c:Fin m):LF.L (LF.rowInv b c) b=c:=J3 (fun x y h=>LF.col_inj x y b h) c
lemma LatinFPF.rowInv_L {m k:ℕ} (LF:LatinFPF m k) (a b:Fin m):LF.rowInv b (LF.L a b)=a:=LF.col_inj _ _ b (LF.L_rowInv b _)
private lemma LatinFPF.rowInv_colInv {m k:ℕ} (LF:LatinFPF m k) (a c:Fin m):LF.rowInv (LF.colInv a c) c=a :=
  LF.col_inj _ _ _ ((LF.L_rowInv _ _).trans (LF.L_colInv a c).symm)
private lemma LatinFPF.colInv_rowInv {m k:ℕ} (LF:LatinFPF m k) (b c:Fin m):LF.colInv (LF.rowInv b c) c=b :=
  LF.row_inj _ _ _ ((LF.L_colInv _ _).trans (LF.L_rowInv b c).symm)
noncomputable def LatinFPF.transInv {m k:ℕ} (LF:LatinFPF m k) (j:Fin k) (c:Fin m):Fin m:=aa3 (fun a=>LF.L a (LF.T j a)) (LF.T_trans j) c
lemma LatinFPF.L_transInv {m k:ℕ} (LF:LatinFPF m k) (j:Fin k) (c:Fin m):LF.L (LF.transInv j c) (LF.T j (LF.transInv j c))=c:=J3 (LF.T_trans j) c
lemma LatinFPF.transInv_L {m k:ℕ} (LF:LatinFPF m k) (j:Fin k) (a:Fin m):LF.transInv j (LF.L a (LF.T j a))=a:=LF.T_trans j _ _ (LF.L_transInv j _)
open Classical in
private noncomputable def V6 {α:Type} (P:α->Prop):Option α:=if h:∃ a,P a then some (Classical.choose h) else none
open Classical in
private lemma K1 {α:Type} {P:α->Prop} (hu:∀ a b,P a->P b->a=b) (a:α) :
    V6 P=some a↔P a:=by
  unfold V6;constructor
  . intro h;split_ifs at h with hex;rw [<-Option.some.inj h];exact Classical.choose_spec hex
  . intro ha;have hex:∃ x,P x:=⟨a,ha⟩;rw [dif_pos hex];exact congrArg some (hu _ a (Classical.choose_spec hex) ha)
set_option maxHeartbeats 800000 in
noncomputable def MatchingFrame.prolongOdd {m k:ℕ} (hk:0 < k) (s:ℕ) (hs:1≤ s)
    (LF:LatinFPF m k) (r:ℕ) (hr:r≤ k*s) :
    MatchingFrame ((ZMod (2*s+1)×Fin m)⊕(Fin r×Bool)) (Option (ZMod (2*s+1))) :=
  let u:=2*s+1;let V:=(ZMod u×Fin m)⊕(Fin r×Bool)
  haveI:NeZero u:=⟨by omega⟩
  let pD (p:Fin r):Fin s:=⟨p.1/k,Nat.div_lt_of_lt_mul (by linarith [p.2,mul_comm s k])⟩
  let pJ (p:Fin r):Fin k:=⟨p.1 % k,Nat.mod_lt _ hk⟩
  have hpDJ:∀ p1 p2:Fin r,pD p1=pD p2->pJ p1=pJ p2->p1=p2:=fun p1 p2 hd hj=>by
    have h1:k*(p1.1/k)=k*(p2.1/k):=congrArg (fun x:Fin s=>k*x.1) hd
    have h2:p1.1 % k=p2.1 % k:=congrArg Fin.val hj
    have h3:=Nat.div_add_mod p1.1 k;have h4:=Nat.div_add_mod p2.1 k;exact Fin.ext (by omega)
  let st (d:Fin s):ZMod u:=((d.1+1:ℕ):ZMod u)
  have hsv:∀ d:Fin s,(st d).val=d.1+1:=fun d=>ZMod.val_natCast_of_lt (by omega:d.1+1 < u)
  have hs0:∀ d:Fin s,st d≠0:=fun d h=>by have hv:=congrArg ZMod.val h;rw [hsv,ZMod.val_zero] at hv;omega
  have hnv:∀ d:Fin s,(-st d).val=u - (d.1+1):=fun d=>by rw [ZMod.neg_val,if_neg (hs0 d),hsv]
  have h20:∀ d:Fin s,2*st d≠0:=fun d h=>hs0 d (z4 s (st d) 0 (by simpa using h))
  have h2n:∀ d1 d2:Fin s,2*st d1≠-(2*st d2):=fun d1 d2 h=>by
    have h2:st d1+st d2=0:=z4 s _ 0 (by simpa using (by linear_combination h:2*(st d1+st d2)=0))
    have h4:=congrArg ZMod.val (by simpa [st] using h2:(((d1.1+1)+(d2.1+1):ℕ):ZMod u)=0)
    rw [ZMod.val_natCast_of_lt (by omega:(d1.1+1)+(d2.1+1) < u),ZMod.val_zero] at h4;omega
  have h2i:∀ d1 d2:Fin s,2*st d1=2*st d2->d1=d2:=fun d1 d2 h=>by
    have h2:=congrArg ZMod.val (z4 s _ _ h);rw [hsv,hsv] at h2;exact Fin.ext (by omega)
  have huL:∀ d c a (p1 p2:Fin r),(pD p1=d/\LF.transInv (pJ p1) c=a)->(pD p2=d/\LF.transInv (pJ p2) c=a)->p1=p2:=by
    rintro d c a p1 p2 ⟨hd1,ha1⟩ ⟨hd2,ha2⟩
    refine hpDJ p1 p2 (hd1.trans hd2.symm) (by
      by_contra hne;have h1:=LF.L_transInv (pJ p1) c;have h2:=LF.L_transInv (pJ p2) c
      rw [ha1] at h1;rw [ha2] at h2;exact LF.T_disj _ _ a hne (LF.row_inj a _ _ (h1.trans h2.symm)))
  have huR:∀ d c b (p1 p2:Fin r),(pD p1=d/\LF.T (pJ p1) (LF.transInv (pJ p1) c)=b)->(pD p2=d/\LF.T (pJ p2) (LF.transInv (pJ p2) c)=b)->p1=p2:=by
    rintro d c b p1 p2 ⟨hd1,hb1⟩ ⟨hd2,hb2⟩
    refine hpDJ p1 p2 (hd1.trans hd2.symm) (by
      by_contra hne;have hT1:LF.T (pJ p1) b=LF.transInv (pJ p1) c:=by rw [<-hb1,LF.T_invol]
      have hT2:LF.T (pJ p2) b=LF.transInv (pJ p2) c:=by rw [<-hb2,LF.T_invol]
      have h1:=LF.L_transInv (pJ p1) c;have h2:=LF.L_transInv (pJ p2) c
      rw [hb1,<-hT1] at h1;rw [hb2,<-hT2] at h2;exact LF.T_disj _ _ b hne (LF.col_inj _ _ b (h1.trans h2.symm)))
  let fL (d:Fin s) (c a:Fin m):=V6 fun p:Fin r=>pD p=d/\LF.transInv (pJ p) c=a
  let fR (d:Fin s) (c b:Fin m):=V6 fun p:Fin r=>pD p=d/\LF.T (pJ p) (LF.transInv (pJ p) c)=b
  have hfL:∀ d c a p,fL d c a=some p↔pD p=d/\LF.transInv (pJ p) c=a:=fun d c a p=>K1 (huL d c a) p
  have hfR:∀ d c b p,fR d c b=some p↔pD p=d/\LF.T (pJ p) (LF.transInv (pJ p) c)=b:=fun d c b p=>K1 (huR d c b) p
  have hfLR:∀ d c a,fL d c a=fR d c (LF.colInv a c):=fun d c a=>by
    cases hL:fL d c a with
    | some p =>
      rcases (hfL d c a p).mp hL with ⟨hd,ha⟩;symm;rw [hfR];refine ⟨hd,?_⟩
      have h1:=LF.L_transInv (pJ p) c;rw [ha] at h1 ⊢;exact LF.row_inj a _ _ (h1.trans (LF.L_colInv a c).symm)
    | none =>
      symm;cases hR:fR d c (LF.colInv a c) with
      | none=>rfl
      | some p =>
        rcases (hfR d c (LF.colInv a c) p).mp hR with ⟨hd,hb⟩;have h1:=LF.L_transInv (pJ p) c;rw [hb] at h1
        have h2:=(hfL d c a p).mpr ⟨hd,LF.col_inj _ _ _ (h1.trans (LF.L_colInv a c).symm)⟩;rw [hL] at h2;exact absurd h2 (by simp)
  have hfRL:∀ d c b,fR d c b=fL d c (LF.rowInv b c):=fun d c b=>by
    have h:=hfLR d c (LF.rowInv b c);rw [LF.colInv_rowInv] at h;exact h.symm
  let mOld (h:ZMod u) (c:Fin m):V->V
    | Sum.inr (p,side) =>
      if side=false then Sum.inl (h+st (pD p),LF.transInv (pJ p) c)
      else Sum.inl (h - st (pD p),LF.T (pJ p) (LF.transInv (pJ p) c))
    | Sum.inl (x,a) =>
      if hx:x=h then Sum.inl (x,a)
      else
        let df:=(x - h).val
        if hd:df≤ s then
          let d:Fin s:=⟨df - 1,by
            have h0:0 < df:=by by_contra h0;exact hx (sub_eq_zero.mp (ZMod.val_injective u (by rw [ZMod.val_zero];dsimp [df] at h0;omega)))
            omega⟩
          match fL d c a with | some p=>Sum.inr (p,false) | none=>Sum.inl (2*h - x,LF.colInv a c)
        else
          let d:Fin s:=⟨u - df - 1,by have hlt:=ZMod.val_lt (x - h);omega⟩
          match fR d c a with | some p=>Sum.inr (p,true) | none=>Sum.inl (2*h - x,LF.rowInv a c)
  let mNew (p:Fin r) (side:Bool):V->V
    | Sum.inr q=>Sum.inr q
    | Sum.inl (x,a) =>
      Sum.inl (x+(if (decide (a.1 < (LF.T (pJ p) a).1) != side) then -(2*st (pD p)) else 2*st (pD p)),LF.T (pJ p) a)
  let mt:V->V->V
    | Sum.inl (h,c),v=>mOld h c v
    | Sum.inr (q,side),v=>mNew q side v
  have hOA:∀ h c (d:Fin s) a,mOld h c (Sum.inl (h+st d,a)) =
      match fL d c a with | some p=>Sum.inr (p,false) | none=>Sum.inl (h - st d,LF.colInv a c):=by
    intro h c d a;have hne:h+st d≠h:=fun he=>hs0 d (by linear_combination he)
    have hdf:(h+st d - h).val=d.1+1:=by rw [show h+st d - h=st d by ring,hsv]
    have hle:(h+st d - h).val≤ s:=by omega
    dsimp only [mOld];rw [dif_neg hne,dif_pos hle,show (⟨(h+st d - h).val - 1,by omega⟩:Fin s)=d from Fin.ext (by dsimp;omega)]
    cases fL d c a with | some _=>rfl | none=>simp only [Sum.inl.injEq,Prod.mk.injEq,and_true];ring
  have hOS:∀ h c (d:Fin s) a,mOld h c (Sum.inl (h - st d,a)) =
      match fR d c a with | some p=>Sum.inr (p,true) | none=>Sum.inl (h+st d,LF.rowInv a c):=by
    intro h c d a;have hne:h - st d≠h:=fun he=>hs0 d (by linear_combination -he)
    have hdf:(h - st d - h).val=u - (d.1+1):=by rw [show h - st d - h=-st d by ring,hnv]
    have hgt:¬ (h - st d - h).val≤ s:=by omega
    dsimp only [mOld];rw [dif_neg hne,dif_neg hgt,show (⟨u - (h - st d - h).val - 1,by omega⟩:Fin s)=d from Fin.ext (by dsimp;omega)]
    cases fR d c a with | some _=>rfl | none=>simp only [Sum.inl.injEq,Prod.mk.injEq,and_true];ring
  have hD:∀ x h:ZMod u,x≠h->(∃ d:Fin s,x=h+st d)\/(∃ d:Fin s,x=h - st d):=by
    intro x h hx
    have hpos:0 < (x - h).val:=by by_contra h0;exact sub_ne_zero.mpr hx (ZMod.val_injective u (by rw [ZMod.val_zero];omega))
    have hlt:=ZMod.val_lt (x - h);by_cases hd:(x - h).val≤ s
    . left;exact ⟨⟨(x - h).val - 1,by omega⟩,by have h1:st ⟨(x - h).val - 1,by omega⟩=x - h:=ZMod.val_injective u (by rw [hsv];dsimp;omega);linear_combination -h1⟩
    . right;exact ⟨⟨u - (x - h).val - 1,by omega⟩,by have h1:-st ⟨u - (x - h).val - 1,by omega⟩=x - h:=ZMod.val_injective u (by rw [hnv];dsimp;omega);linear_combination -h1⟩
  have hInv:∀ p v,mt p (mt p v)=v:=by
    rintro (⟨h,c⟩ | ⟨q,side⟩) (⟨x,a⟩ | ⟨p,s'⟩)
    . dsimp only [mt];by_cases hx:x=h
      . simp [mOld,hx]
      . rcases hD x h hx with ⟨d,rfl⟩ | ⟨d,rfl⟩
        . rw [hOA];cases hL:fL d c a with
          | some p=>rcases (hfL d c a p).mp hL with ⟨hpd,hpa⟩;dsimp only [mOld];simp only [↓reduceIte,hpd,hpa]
          | none=>rw [hOS,<-hfLR,hL,LF.rowInv_colInv]
        . rw [hOS];cases hR:fR d c a with
          | some p=>rcases (hfR d c a p).mp hR with ⟨hpd,hpb⟩;dsimp only [mOld];simp only [Bool.true_eq_false,↓reduceIte,hpd,hpb]
          | none=>rw [hOA,<-hfRL,hR,LF.colInv_rowInv]
    . cases s'
      . have h1:mOld h c (Sum.inr (p,false))=Sum.inl (h+st (pD p),LF.transInv (pJ p) c):=by dsimp only [mOld];simp only [↓reduceIte]
        change mOld h c (mOld h c (Sum.inr (p,false)))=_;rw [h1,hOA,(hfL (pD p) c _ p).mpr ⟨rfl,rfl⟩]
      . have h1:mOld h c (Sum.inr (p,true))=Sum.inl (h - st (pD p),LF.T (pJ p) (LF.transInv (pJ p) c)):=by dsimp only [mOld];simp only [Bool.true_eq_false,↓reduceIte]
        change mOld h c (mOld h c (Sum.inr (p,true)))=_;rw [h1,hOS,(hfR (pD p) c _ p).mpr ⟨rfl,rfl⟩]
    . dsimp only [mt,mNew];set b:=LF.T (pJ q) a
      have hTb:LF.T (pJ q) b=a:=LF.T_invol (pJ q) a
      have hab:a.1≠b.1:=fun h=>LF.T_fpf (pJ q) a (Fin.ext h).symm
      have hlt:decide (b.1 < a.1)=!(decide (a.1 < b.1)):=by by_cases h:a.1 < b.1 <;> simp [h] <;> omega
      rw [hTb,hlt]
      cases side <;> cases decide (a.1 < b.1) <;>
        exact congrArg Sum.inl (Prod.ext (by simp) rfl)
    . rfl
  have hC1:∀ (p:Fin r) (side:Bool) (x:ZMod u) (a:Fin m),∃! q,mt q (Sum.inr (p,side))=Sum.inl (x,a):=by
    intro p side x a;cases side
    . refine ⟨Sum.inl (x - st (pD p),LF.L a (LF.T (pJ p) a)),
        by dsimp only [mt,mOld];simp only [↓reduceIte,LF.transInv_L,Sum.inl.injEq,Prod.mk.injEq,and_true];ring,?_⟩
      rintro (⟨h',c'⟩ | _) hq
      . dsimp only [mt,mOld] at hq;simp only [↓reduceIte] at hq;have hp:=Sum.inl.inj hq
        have hh:h'=x - st (pD p):=by linear_combination congrArg Prod.fst hp
        have ha':LF.transInv (pJ p) c'=a:=congrArg Prod.snd hp
        have hc:c'=LF.L a (LF.T (pJ p) a):=by have hL:=LF.L_transInv (pJ p) c';rw [ha'] at hL;exact hL.symm
        rw [hh,hc]
      . simp [mt,mNew] at hq
    . let b0:=LF.T (pJ p) a
      have hti0:LF.transInv (pJ p) (LF.L b0 a)=b0:=by
        have h1:LF.T (pJ p) b0=a:=LF.T_invol (pJ p) a;conv_lhs=>rw [<-h1];exact LF.transInv_L (pJ p) b0
      refine ⟨Sum.inl (x+st (pD p),LF.L b0 a),?_,?_⟩
      . dsimp only [mt,mOld];simp only [Bool.true_eq_false,↓reduceIte,hti0];dsimp only [b0];rw [LF.T_invol]
        exact congrArg Sum.inl (Prod.ext (by ring) rfl)
      . rintro (⟨h',c'⟩ | _) hq
        . dsimp only [mt,mOld] at hq;simp only [Bool.true_eq_false,↓reduceIte] at hq;have hp:=Sum.inl.inj hq
          have hh:h'=x+st (pD p):=by linear_combination congrArg Prod.fst hp
          have ha':LF.T (pJ p) (LF.transInv (pJ p) c')=a:=congrArg Prod.snd hp
          have hti:LF.transInv (pJ p) c'=b0:=by dsimp [b0];rw [<-ha',LF.T_invol]
          have hc:c'=LF.L b0 a:=by have hL:=LF.L_transInv (pJ p) c';rw [ha',hti] at hL;exact hL.symm
          rw [hh,hc]
        . simp [mt,mNew] at hq
  have hC2:∀ (x y:ZMod u) (a b:Fin m),x≠y->(x - (x+y)*((s+1:ℕ):ZMod u)).val≤ s ->
      ∃! q,mt q (Sum.inl (x,a))=Sum.inl (y,b):=by
    intro x y a b hxy hd
    let h0:ZMod u:=(x+y)*((s+1:ℕ):ZMod u)
    have hd':(x - h0).val≤ s:=hd
    have h2h0:2*h0=x+y:=z3 s (x+y)
    have hxh0:x≠h0:=fun h=>hxy (by rw [<-h] at h2h0;linear_combination h2h0)
    have hpos:0 < (x - h0).val:=by by_contra h0';exact sub_ne_zero.mpr hxh0 (ZMod.val_injective u (by rw [ZMod.val_zero];omega))
    set d:Fin s:=⟨(x - h0).val - 1,by omega⟩
    have hst:x=h0+st d:=by have h1:st d=x - h0:=ZMod.val_injective u (by rw [hsv];dsimp [d];omega);linear_combination -h1
    have hy:y=h0 - st d:=by linear_combination -h2h0 - hst
    have hxy_s:y - x=-(2*st d):=by linear_combination hy - hst
    let c0:=LF.L a b
    have hoE:∀ h' c',mOld h' c' (Sum.inl (x,a))=Sum.inl (y,b)->h'=h0/\fL d c0 a=none/\c'=c0:=by
      intro h' c' hq
      have hx':x≠h':=fun he=>by rw [he] at hq;simp only [mOld,↓reduceDIte] at hq;exact hxy (he.trans (Prod.mk.inj (Sum.inl.inj hq)).1)
      have hh':h'=h0:=by
        rcases hD x h' hx' with ⟨d',hxd⟩ | ⟨d',hxd⟩
        . rw [hxd,hOA] at hq;cases hL':fL d' c' a with
          | some _=>rw [hL'] at hq;simp at hq
          | none=>rw [hL'] at hq;have hy1:h' - st d'=y:=congrArg Prod.fst (Sum.inl.inj hq);exact z4 s h' h0 (by linear_combination -hxd+hy1 - h2h0)
        . rw [hxd,hOS] at hq;cases hR':fR d' c' a with
          | some _=>rw [hR'] at hq;simp at hq
          | none=>rw [hR'] at hq;have hy1:h' + st d'=y:=congrArg Prod.fst (Sum.inl.inj hq);exact z4 s h' h0 (by linear_combination -hxd+hy1 - h2h0)
      subst hh';rw [hst,hOA] at hq;cases hL':fL d c' a with
      | some _=>rw [hL'] at hq;simp at hq
      | none =>
        rw [hL'] at hq;have hb':LF.colInv a c'=b:=congrArg Prod.snd (Sum.inl.inj hq)
        have hc':c'=c0:=by dsimp [c0];rw [<-hb',LF.L_colInv]
        exact ⟨rfl,hc' ▸ hL',hc'⟩
    have hnE:∀ q side,mNew q side (Sum.inl (x,a))=Sum.inl (y,b)->fL d c0 a=some q/\side=!(decide (a.1 < b.1)):=by
      intro q side hq;dsimp only [mNew] at hq
      have hp:=Sum.inl.inj hq;have hdir:=congrArg Prod.fst hp;have hb':LF.T (pJ q) a=b:=congrArg Prod.snd hp
      dsimp only at hdir;split_ifs at hdir with hc
      . have hdq:=h2i (pD q) d (by linear_combination -hdir - hxy_s)
        refine ⟨(hfL d c0 a q).mpr ⟨hdq,by dsimp [c0];rw [<-hb'];exact LF.transInv_L (pJ q) a⟩,?_⟩
        rw [hb'] at hc;revert hc;cases decide (a.1 < b.1) <;> cases side <;> decide
      . exact absurd (by linear_combination hdir+hxy_s) (h2n (pD q) d)
    cases hL:fL d c0 a with
    | none =>
      refine ⟨Sum.inl (h0,c0),by dsimp only [mt];rw [hst,hOA,hL,<-hy];dsimp only [c0];rw [LF.colInv_L],?_⟩
      rintro (⟨h',c'⟩ | ⟨q,side⟩) hq
      . rcases hoE h' c' hq with ⟨hh,_,hc⟩;rw [hh,hc]
      . rcases hnE q side hq with ⟨hf,_⟩;rw [hL] at hf;exact absurd hf (by simp)
    | some p =>
      rcases (hfL d c0 a p).mp hL with ⟨hpd,hpa⟩
      have hTb:LF.T (pJ p) a=b:=by have h1:=LF.L_transInv (pJ p) c0;rw [hpa] at h1;exact LF.row_inj a _ _ h1
      refine ⟨Sum.inr (p,!(decide (a.1 < b.1))),?_,?_⟩
      . dsimp only [mt,mNew];rw [hTb,hpd]
        have hx:(decide (a.1 < b.1) != !(decide (a.1 < b.1)))=true:=by cases decide (a.1 < b.1) <;> rfl
        rw [if_pos hx];exact congrArg Sum.inl (Prod.ext (by rw [<-hxy_s];ring) rfl)
      . rintro (⟨h',c'⟩ | ⟨q,side⟩) hq
        . rcases hoE h' c' hq with ⟨_,hf,_⟩;rw [hL] at hf;exact absurd hf (by simp)
        . rcases hnE q side hq with ⟨hf,hs'⟩;rw [hL] at hf;cases Option.some.inj hf;rw [hs']
  { hole:=fun v=>match v with | Sum.inl (x,_)=>some x | Sum.inr _=>none
    mate:=mt
    mate_invol:=hInv
    mate_fix_hole:=fun p v hvp=>by
      rcases p with ⟨h,c⟩ | ⟨q,side⟩ <;> rcases v with ⟨x,a⟩ | ⟨p',s'⟩
      . simp [mt,mOld,Option.some.inj hvp]
      . simp at hvp
      . simp at hvp
      . rfl
    mate_cross:=fun p v hvp=>by
      rcases p with ⟨h,c⟩ | ⟨q,side⟩ <;> rcases v with ⟨x,a⟩ | ⟨p',s'⟩
      . have hx:x≠h:=fun he=>hvp (congrArg some he);dsimp only [mt]
        rcases hD x h hx with ⟨d,rfl⟩ | ⟨d,rfl⟩
        . rw [hOA];cases fL d c a with | some _=>simp | none=>intro he;exact h20 d (by linear_combination -Option.some.inj he)
        . rw [hOS];cases fR d c a with | some _=>simp | none=>intro he;exact h20 d (by linear_combination Option.some.inj he)
      . dsimp only [mt,mOld];split_ifs <;> simp
      . dsimp only [mt,mNew];intro he;have h1:=Option.some.inj he;split_ifs at h1
        . exact h20 (pD q) (by linear_combination -h1)
        . exact h20 (pD q) (by linear_combination h1)
      . exact absurd rfl hvp
    edge_cover:=fun v1 v2 hv12=>by
      have hfl:∀ a b,(∃! q,mt q a=b)->(∃! q,mt q b=a):=by
        rintro a b ⟨q0,hq0,hu⟩;exact ⟨q0,by dsimp only;rw [<-hq0];exact hInv q0 a,fun q hq=>hu q (by rw [<-hq];exact hInv q b)⟩
      rcases v1 with ⟨x,a⟩ | ⟨p,side⟩ <;> rcases v2 with ⟨y,b⟩ | ⟨q,side'⟩
      . have hxy:x≠y:=fun h=>hv12 (congrArg some h)
        let h0:ZMod u:=(x+y)*((s+1:ℕ):ZMod u)
        by_cases hd:(x - h0).val≤ s
        . exact hC2 x y a b hxy hd
        . refine hfl _ _ (hC2 y x b a hxy.symm ?_)
          have h2h0:2*h0=x+y:=z3 s (x+y)
          have hxh0:x - h0≠0:=sub_ne_zero.mpr (fun h=>hxy (by rw [<-h] at h2h0;linear_combination h2h0))
          have hlt:(x - h0).val < u:=ZMod.val_lt (x - h0)
          have hy_eq:y - (y+x)*((s+1:ℕ):ZMod u)=-(x - h0):=by
            rw [show (y+x)*((s+1:ℕ):ZMod u)=h0 by dsimp [h0];ring];linear_combination -h2h0
          rw [hy_eq,ZMod.neg_val,if_neg hxh0];omega
      . exact hfl _ _ (hC1 q side' x a)
      . exact hC1 p side y b
      . exact absurd rfl hv12 }
private def an0:ℕ->ℕ->ℕ
  | 0,x | x,0=>x | 1,1 | 2,2 | 3,3=>0 | 1,2 | 2,1=>3 | 1,3 | 3,1=>2 | _,_=>1
private def aj2:ℕ->ℕ | 0=>0 | 1=>2 | 2=>3 | _=>1
private lemma af9 {a b:ℕ} (ha:a < 4) (hb:b < 4):an0 a b < 4:=by interval_cases a <;> interval_cases b <;> decide
private lemma ag7 {a:ℕ} (ha:a < 4):aj2 a < 4:=by interval_cases a <;> decide
def i8:LatinFPF 12 9 where
  L a b:=⟨an0 (aj2 (a.1/3)) (b.1/3)*3+(2*(a.1 % 3)+b.1 % 3) % 3,by
    have h:=af9 (ag7 (by omega:a.1/3 < 4)) (by omega:b.1/3 < 4);omega⟩
  row_inj:=by decide
  col_inj:=by decide
  T j a:=⟨an0 (a.1/3) (j.1/3+1)*3+(j.1 % 3+3 - a.1 % 3) % 3,by
    have h:=af9 (by omega:a.1/3 < 4) (by omega:j.1/3+1 < 4);omega⟩
  T_invol:=by decide
  T_fpf:=by decide
  T_disj:=by decide
  T_trans:=by decide
private def al6:ℕ->ℕ->ℕ
  | 0,0=>2 | 0,1=>0 | 0,2=>1 | 0,3=>5 | 0,4=>4 | 0,_=>3
  | 1,0=>1 | 1,1=>4 | 1,2=>5 | 1,3=>3 | 1,4=>0 | 1,_=>2
  | 2,0=>3 | 2,1=>5 | 2,2=>4 | 2,3=>2 | 2,4=>1 | 2,_=>0
  | 3,0=>4 | 3,1=>1 | 3,2=>3 | 3,3=>0 | 3,4=>2 | 3,_=>5
  | 4,0=>5 | 4,1=>2 | 4,2=>0 | 4,3=>1 | 4,4=>3 | 4,_=>4
  | _,0=>0 | _,1=>3 | _,2=>2 | _,3=>4 | _,4=>5 | _,_=>1
private def al7:ℕ->ℕ->ℕ
  | 0,0=>1 | 0,1=>0 | 0,2=>3 | 0,3=>2 | 0,4=>5 | 0,_=>4
  | 1,0=>2 | 1,1=>4 | 1,2=>0 | 1,3=>5 | 1,4=>1 | 1,_=>3
  | 2,0=>3 | 2,1=>5 | 2,2=>4 | 2,3=>0 | 2,4=>2 | 2,_=>1
  | _,0=>4 | _,1=>3 | _,2=>5 | _,3=>1 | _,4=>0 | _,_=>2
private lemma aj3 {a b:ℕ} (ha:a < 6) (hb:b < 6):al6 a b < 6:=by interval_cases a <;> interval_cases b <;> decide
private lemma aj4 {j a:ℕ} (hj:j < 4) (ha:a < 6):al7 j a < 6:=by interval_cases j <;> interval_cases a <;> decide
def J4:LatinFPF 18 12 where
  L a b:=⟨al6 (a.1/3) (b.1/3)*3+(2*(a.1 % 3)+b.1 % 3) % 3,by
    have h:=aj3 (by omega:a.1/3 < 6) (by omega:b.1/3 < 6);omega⟩
  row_inj:=by decide
  col_inj:=by decide
  T j a:=⟨al7 (j.1/3) (a.1/3)*3+(j.1 % 3+3 - a.1 % 3) % 3,by
    have h:=aj4 (by omega:j.1/3 < 4) (by omega:a.1/3 < 6);omega⟩
  T_invol:=by decide
  T_fpf:=by decide
  T_disj:=by decide
  T_trans:=by decide
end S8Frames
section S8Glue
private lemma Y9 (f:Fin 15->ℂ) :
    ∑ k:Fin 15,f k=f ⟨0,by decide⟩+f ⟨1,by decide⟩+f ⟨2,by decide⟩+f ⟨3,by decide⟩ +
      f ⟨4,by decide⟩+f ⟨5,by decide⟩+f ⟨6,by decide⟩+f ⟨7,by decide⟩ +
      f ⟨8,by decide⟩+f ⟨9,by decide⟩+f ⟨10,by decide⟩+f ⟨11,by decide⟩ +
      f ⟨12,by decide⟩+f ⟨13,by decide⟩+f ⟨14,by decide⟩:=by simp [Fin.sum_univ_succ];ring
private lemma ao5 (n:ℕ) (t s:Fin n) (c:ℤ):a4 n (((t.1:ℤ) - (s.1:ℤ))*c)=a4 n (c*((t.1:ℤ) - (s.1:ℤ))):=by congr 1;ring
private lemma ao6 (n:ℕ) (t s:Fin n) (c:ℤ):a4 n ((t.1:ℤ)*c - (s.1:ℤ)*c)=a4 n (c*((t.1:ℤ) - (s.1:ℤ))):=by congr 1;ring
private lemma al8 (n:ℕ) (t s:Fin n) (c:ℤ):a4 n (-((t.1:ℤ)*c)+(s.1:ℤ)*c)=a4 n ((-c)*((t.1:ℤ) - (s.1:ℤ))):=by congr 1;ring
def A3 (i j:Fin 15):Bool :=
  if hi:i.1 < 11 then if hj:j.1 < 11 then r9 ⟨i.1,hi⟩ ⟨j.1,hj⟩ else false
  else if j.1 < 11 then false else f3 ⟨i.1 - 11,by omega⟩ ⟨j.1 - 11,by omega⟩
def A4 (i j:Fin 15):Bool :=
  if hi:i.1 < 11 then if hj:j.1 < 11 then s4 ⟨i.1,hi⟩ ⟨j.1,hj⟩ else false
  else if j.1 < 11 then false else d8 ⟨i.1 - 11,by omega⟩ ⟨j.1 - 11,by omega⟩
def V7 (i j:Fin 15):Prop:=A3 i j=true
def V8 (i j:Fin 15):Prop:=A4 i j=true
set_option maxHeartbeats 800000 in
noncomputable def ac3 (n:ℕ):TwoLayerGadget n 15 where
  suppA:=V7
  suppB:=V8
  suppA_symm i j:=by unfold V7;revert i j;decide
  suppB_symm i j:=by unfold V8;revert i j;decide
  freqA k:=match k.1 with
    | 0=>0 | 1=>2 | 2=>-2 | 3=>4 | 4=>-4 | 5=>8 | 6=>-8
    | 7=>12 | 8=>-12 | 9=>14 | 10=>-14 | 11=>17 | 12=>-17 | 13=>20 | _=>-20
  freqB k:=match k.1 with
    | 0=>0 | 1=>2 | 2=>-2 | 3=>3 | 4=>-3 | 5=>4 | 6=>-4
    | 7=>6 | 8=>-6 | 9=>8 | 10=>-8 | 11=>14 | 12=>-14 | 13=>20 | _=>-20
  matA t:=a6 (a6 (a6 (l4 n t) (f7 n 2 8 14 t)) (f7 n 14 17 20 t)) (f7 n 20 12 4 t)
  matB t:=a6 (a6 (a6 (m4 n t) (e8 n 2 6 14 t)) (c9 n 14 (-3) 20 t)) (c9 n 20 8 4 t)
  isSymmA t:=by
    have hA:∀ a b c,(f7 n a b c t).IsSymm:=fun a b c=>by ext i j;fin_cases i <;> fin_cases j <;> simp [f7]
    exact c5 (c5 (c5 (by ext i j;fin_cases i <;> fin_cases j <;> simp [l4]) (hA 2 8 14)) (hA 14 17 20)) (hA 20 12 4)
  isSymmB t:=by
    have hR:∀ a b c,(c9 n a b c t).IsSymm:=fun a b c=>by ext i j;fin_cases i <;> fin_cases j <;> simp [c9]
    exact c5 (c5 (c5 (by ext i j;fin_cases i <;> fin_cases j <;> simp [m4])
      (by ext i j;fin_cases i <;> fin_cases j <;> simp [e8])) (hR 14 (-3) 20)) (hR 20 8 4)
  isUnitaryA t:=b3 (b3 (b3
    (m5 n t) (k0 n 2 8 14 (by norm_num) t)) (k0 n 14 17 20 (by norm_num) t)) (k0 n 20 12 4 (by norm_num) t)
  isUnitaryB t:=b3 (b3 (b3
    (p5 n t) (q7 n 2 6 14 (by norm_num) t)) (o4 n 14 (-3) 20 (by norm_num) t)) (o4 n 20 8 4 (by norm_num) t)
  supportedA t:=by
    have hA:∀ a b c i j,¬ (f3 i j=true)->f7 n a b c t i j=0:=fun a b c i j h=>by
      fin_cases i <;> fin_cases j <;> simp [f3,f7] at h ⊢
    exact b7 (SM:=C9) (SN:=fun a b=>f3 a b=true)
      (b7 (SM:=r3) (SN:=fun a b=>f3 a b=true)
        (b7 (SM:=fun _ _=>True) (SN:=fun a b=>f3 a b=true)
          (fun _ _ h=>absurd trivial h) (hA 2 8 14)
          (fun i j hi hj _=>by simp [r3,n8,hi,hj])
          (fun i j hi hj h=>by simp [r3,n8,hi,hj,h]))
        (hA 14 17 20)
        (fun i j hi hj h=>by simp [C9,r9,r3,hi,hj] at h ⊢;exact h)
        (fun i j hi hj h=>by simp [C9,r9,r3,hi,hj] at h ⊢;exact h))
      (hA 20 12 4)
      (fun i j hi hj h=>by simp [V7,A3,C9,hi,hj] at h ⊢;exact h)
      (fun i j hi hj h=>by simp [V7,A3,C9,hi,hj] at h ⊢;exact h)
  supportedB t:=by
    have hR:∀ a b c i j,¬ (d8 i j=true)->c9 n a b c t i j=0:=fun a b c i j h=>by
      fin_cases i <;> fin_cases j <;> simp [d8,c9] at h ⊢
    exact b7 (SM:=D3) (SN:=fun a b=>d8 a b=true)
      (b7 (SM:=r4) (SN:=fun a b=>d8 a b=true)
        (b7 (SM:=fun _ _=>True) (SN:=fun a b=>d8 a b=true)
          (fun _ _ h=>absurd trivial h)
          (fun i j h=>by fin_cases i <;> fin_cases j <;> simp [d8,e8] at h ⊢)
          (fun i j hi hj _=>by simp [r4,n9,hi,hj])
          (fun i j hi hj h=>by simp [r4,n9,hi,hj,h]))
        (hR 14 (-3) 20)
        (fun i j hi hj h=>by simp [D3,s4,r4,hi,hj] at h ⊢;exact h)
        (fun i j hi hj h=>by simp [D3,s4,r4,hi,hj] at h ⊢;exact h))
      (hR 20 8 4)
      (fun i j hi hj h=>by simp [V8,A4,D3,hi,hj] at h ⊢;exact h)
      (fun i j hi hj h=>by simp [V8,A4,D3,hi,hj] at h ⊢;exact h)
  traceAA t s:=by
    rw [b4,b4,b4,w7,o5,o5,o5,Y9]
    simp only [mul_zero,j4,ao5,ao6,al8];ring
  traceBB t s:=by
    rw [b4,b4,b4,w8,w9,t5,t5,Y9]
    have hneg3:-(-3:ℤ)=3:=by norm_num
    simp only [mul_zero,j4,hneg3,ao5,ao6,al8];ring
  traceAB t s:=by
    rw [b4,b4,b4,u6,v3,r8,r8];ring
noncomputable def T9 (n:ℕ):OneLayerGadget n 3 :=
  G1 n 3 (fun k=>match k.1 with | 0=>0 | 1=>1 | _=>-1)
noncomputable def U1 (n:ℕ):OneLayerGadget n 7 :=
  G1 n 7 (fun k=>match k.1 with | 0=>0 | 1=>1 | 2=>-1 | 3=>2 | 4=>-2 | 5=>3 | _=>-3)
lemma q9 {v r R M N:ℕ} (hloc:v+4*r=2*M+1) (hN:2*M+1+4*R=N)
    (gfreq:Fin v->ℤ) (c4loc:Fin r->ℤ×ℤ) (hinj:Function.Injective (a5 gfreq c4loc))
    (hbnd:∀ y,-(M:ℤ)≤ a5 gfreq c4loc y/\a5 gfreq c4loc y≤(M:ℤ))
    (e:Fin N ≃ Fin v⊕(Fin (r+R)×Fin 4)) :
    let c4ext:Fin (r+R)->ℤ×ℤ:=fun p =>
      if h:p.1 < r then c4loc ⟨p.1,h⟩ else (((M+2*(p.1 - r)+1:ℕ):ℤ),((M+2*(p.1 - r)+2:ℕ):ℤ))
    Function.Bijective (fun x:Fin N=>(a5 gfreq c4ext (e x):ZMod N)):=by
  intro c4ext;haveI:NeZero N:=⟨by omega⟩
  set f:=a5 gfreq c4ext;set B:ℤ:=((M+2*R:ℕ):ℤ)
  have hcast:∀ a b:ℤ,-B≤ a->a≤ B->-B≤ b->b≤ B->(a:ZMod N)=(b:ZMod N)->a=b:=by
    intro a b ha1 ha2 hb1 hb2 h;rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h;rcases h with ⟨k,hk⟩
    by_cases hk0:k=0
    . subst hk0;omega
    . have hk1:=Int.one_le_abs hk0
      have h1:(N:ℤ)≤|(N:ℤ)*k|:=by rw [abs_mul,abs_of_nonneg (by omega:(0:ℤ)≤ N)];nlinarith
      rw [<-hk] at h1;have hba:|(b - a:ℤ)| < (N:ℤ):=by rw [abs_lt];constructor <;> omega
      omega
  let L:Fin v⊕(Fin (r+R)×Fin 4)->Prop | Sum.inl _=>True | Sum.inr (p,_)=>p.1 < r
  let tL:∀ y,L y->Fin v⊕(Fin r×Fin 4) | Sum.inl k,_=>Sum.inl k | Sum.inr (p,i),hp=>Sum.inr (⟨p.1,hp⟩,i)
  have hvL:∀ y (hy:L y),f y=a5 gfreq c4loc (tL y hy):=by
    rintro (k | ⟨p,i⟩) hy
    . rfl
    . dsimp [L] at hy;dsimp [f,a5,c4ext,tL];simp only [hy,↓reduceDIte]
  have htI:∀ y1 y2 (h1:L y1) (h2:L y2),tL y1 h1=tL y2 h2->y1=y2:=by
    rintro (k1 | ⟨p1,i1⟩) (k2 | ⟨p2,i2⟩) h1 h2 h
    . rw [Sum.inl.inj h]
    . exact absurd h (by simp [tL])
    . exact absurd h (by simp [tL])
    . have h':=Sum.inr.inj h
      have hp:p1=p2:=Fin.ext (congrArg (fun z:Fin r×Fin 4=>z.1.1) h')
      have hi:i1=i2:=congrArg Prod.snd h';rw [hp,hi]
  have hgt:∀ y,¬ L y->(M:ℤ) < |f y|/\|f y|≤ B:=by
    rintro (k | ⟨p,i⟩) hy
    . exact absurd trivial hy
    . dsimp [L] at hy;have hp2:=p.2;dsimp [f,a5,c4ext,B];simp only [hy,↓reduceDIte]
      fin_cases i <;> simp only [Fin.isValue] <;> exact ⟨by rw [lt_abs];omega,by rw [abs_le];constructor <;> omega⟩
  have hbE:∀ y,-B≤ f y/\f y≤ B:=fun y=>by
    by_cases hy:L y
    . rw [hvL y hy];have hb:=hbnd (tL y hy);omega
    . exact abs_le.mp (hgt y hy).2
  have hiE:Function.Injective f:=by
    intro y1 y2 heq;by_cases h1:L y1 <;> by_cases h2:L y2
    . rw [hvL y1 h1,hvL y2 h2] at heq;exact htI y1 y2 h1 h2 (hinj heq)
    . have hb1:=hbnd (tL y1 h1);rw [<-hvL y1 h1,heq] at hb1;have hg2:=(hgt y2 h2).1;rw [lt_abs] at hg2;omega
    . have hb2:=hbnd (tL y2 h2);rw [<-hvL y2 h2,<-heq] at hb2;have hg1:=(hgt y1 h1).1;rw [lt_abs] at hg1;omega
    . rcases y1 with _ | ⟨p1,i1⟩
      . exact absurd trivial h1
      rcases y2 with _ | ⟨p2,i2⟩
      . exact absurd trivial h2
      dsimp [L] at h1 h2;dsimp [f,a5,c4ext] at heq;simp only [h1,h2,↓reduceDIte] at heq
      fin_cases i1 <;> fin_cases i2 <;> simp only [Fin.isValue] at heq ⊢ <;> first | omega | (have hp:p1=p2:=Fin.ext (by omega);rw [hp])
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x1 x2 h=>?_,by simp [ZMod.card]⟩
  have hb1:=hbE (e x1);have hb2:=hbE (e x2);exact e.injective (hiE (hcast _ _ hb1.1 hb1.2 hb2.1 hb2.2 h))
structure C4Factor (α:Type) (R:ℕ) where
  equiv:α ≃ Fin R×Fin 4
def C4Factor.supp {α:Type} {R:ℕ} (F:C4Factor α R) (u v:α):Prop :=
  (F.equiv u).1=(F.equiv v).1/\m8 (F.equiv u).2 (F.equiv v).2
section FrameC4
variable {V H : Type}
private def MatchingFrame.mateCompl (F:MatchingFrame V H) (p:V) :
    {v:V // F.hole v≠F.hole p}->{v:V // F.hole v≠F.hole p}:=fun v=>⟨F.mate p v.1,F.mate_ne_hole p v.1 v.2⟩
private lemma MatchingFrame.mateCompl_invol (F:MatchingFrame V H) (p:V) :
    Function.Involutive (F.mateCompl p):=fun v=>Subtype.ext (F.mate_invol p v.1)
private lemma MatchingFrame.mateCompl_ne (F:MatchingFrame V H) (p:V) (v:{v:V // F.hole v≠F.hole p}) :
    F.mateCompl p v≠v:=fun h=>F.mate_cross p v.1 v.2 (congrArg F.hole (congrArg Subtype.val h))
private def y5:Bool×Bool ≃ Fin 4 where
  toFun ab:=match ab.1,ab.2 with | false,false=>0 | false,true=>1 | true,false=>2 | true,true=>3
  invFun i:=match i.1 with | 0=>(false,false) | 1=>(false,true) | 2=>(true,false) | _=>(true,true)
  left_inv:=fun ⟨a,b⟩=>by cases a <;> cases b <;> rfl
  right_inv i:=by fin_cases i <;> rfl
private noncomputable abbrev z5 [Fintype V] (F:MatchingFrame V H) (p v:V):Prop :=
  ((Fintype.equivFin V) v).1 < ((Fintype.equivFin V) (F.mate p v)).1
private noncomputable def MatchingFrame.pairEquiv [Fintype V] (F:MatchingFrame V H) (p:V) :
    {v:V // F.hole v≠F.hole p} ≃ {v:{v:V // F.hole v≠F.hole p} // z5 F p v.1}×Bool where
  toFun v:=if h:z5 F p v.1 then (⟨v,h⟩,false) else (⟨F.mateCompl p v,by
    have hne:((Fintype.equivFin V) v.1).1≠((Fintype.equivFin V) (F.mate p v.1)).1 :=
      fun he=>F.mateCompl_ne p v (Subtype.ext ((Fintype.equivFin V).injective (Fin.ext he))).symm
    dsimp only [z5,MatchingFrame.mateCompl] at h ⊢;rw [F.mate_invol];omega⟩,true)
  invFun pb:=if pb.2 then F.mateCompl p pb.1.1 else pb.1.1
  left_inv v:=by dsimp only;by_cases h:z5 F p v.1 <;> simp [h,F.mateCompl_invol p v]
  right_inv:=fun ⟨⟨v,hv⟩,b⟩=>by
    cases b
    . simp [hv]
    . simp only [↓reduceIte,F.mateCompl_invol p v]
      have hnl:¬ z5 F p (F.mateCompl p v).1:=by dsimp only [z5,MatchingFrame.mateCompl] at hv ⊢;rw [F.mate_invol];omega
      simp [hnl]
private lemma MatchingFrame.card_pairs_eq [Fintype V] [DecidableEq H] (F:MatchingFrame V H) (p:V) :
    Fintype.card {v:{v:V // F.hole v≠F.hole p} // z5 F p v.1}=Fintype.card {v:V // F.hole v≠F.hole p}/2:=by
  have h:=Fintype.card_congr (F.pairEquiv p);simp only [Fintype.card_prod,Fintype.card_bool] at h;omega
end FrameC4
noncomputable def MatchingFrame.c4Factor {V H:Type} [Fintype V] [Fintype H] [DecidableEq V] [DecidableEq H]
    (F:MatchingFrame V H) (p:V):C4Factor ({v:V // F.hole v≠F.hole p}×Bool) (Fintype.card {v:V // F.hole v≠F.hole p}/2) :=
  { equiv:=((F.pairEquiv p).prodCongr (Equiv.refl Bool)).trans
      ((Equiv.prodAssoc _ Bool Bool).trans (((Fintype.equivFin _).trans (finCongr (F.card_pairs_eq p))).prodCongr y5)) }
lemma MatchingFrame.c4Factor_supp_iff {V H:Type} [Fintype V] [Fintype H] [DecidableEq V] [DecidableEq H]
    (F:MatchingFrame V H) (p:V) (u v:{x:V // F.hole x≠F.hole p}) (bu bv:Bool) :
    (F.c4Factor p).supp (u,bu) (v,bv)↔F.mate p u.1=v.1:=by
  unfold C4Factor.supp MatchingFrame.c4Factor MatchingFrame.pairEquiv y5
  simp only [Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.refl_apply,Equiv.prodAssoc_apply,Prod.map_apply,Equiv.coe_fn_mk]
  constructor
  . rintro ⟨hp,hc4⟩
    by_cases hu:z5 F p u.1 <;> by_cases hv:z5 F p v.1 <;> simp only [hu,hv,↓reduceDIte] at hp hc4
    . cases bu <;> cases bv <;> simp [m8] at hc4
    . have h1:=congrArg (fun z=>z.1.1) ((Fintype.equivFin _).injective ((finCongr _).injective hp))
      dsimp only [MatchingFrame.mateCompl] at h1;rw [h1,F.mate_invol]
    . exact congrArg (fun z=>z.1.1) ((Fintype.equivFin _).injective ((finCongr _).injective hp))
    . cases bu <;> cases bv <;> simp [m8] at hc4
  . intro hm;have hfv:F.mateCompl p u=v:=Subtype.ext hm
    have hfu:F.mateCompl p v=u:=by rw [<-hfv,F.mateCompl_invol]
    have hm2:F.mate p v.1=u.1:=congrArg Subtype.val hfu
    have hne:((Fintype.equivFin V) u.1).1≠((Fintype.equivFin V) v.1).1:=fun h =>
      F.mateCompl_ne p u (hfv.trans (Subtype.ext ((Fintype.equivFin V).injective (Fin.ext h))).symm)
    by_cases hu:z5 F p u.1 <;> by_cases hv:z5 F p v.1
    . dsimp only [z5] at hu hv;rw [hm] at hu;rw [hm2] at hv;omega
    . simp only [hu,hv,↓reduceDIte]
      exact ⟨congrArg ((Fintype.equivFin _).trans (finCongr (F.card_pairs_eq p))) (Subtype.ext hfu.symm),by cases bu <;> cases bv <;> simp [m8]⟩
    . simp only [hu,hv,↓reduceDIte]
      exact ⟨congrArg ((Fintype.equivFin _).trans (finCongr (F.card_pairs_eq p))) (Subtype.ext hfv),by cases bu <;> cases bv <;> simp [m8]⟩
    . dsimp only [z5] at hu hv;rw [hm] at hu;rw [hm2] at hv;omega
structure LocalLayer1 (M:ℕ) where
  v:ℕ
  r:ℕ
  hvr:v+4*r=2*M+1
  gadget:∀ N:ℕ,OneLayerGadget N v
  hsupp_const:∀ N1 N2 i j,(gadget N1).supp i j↔(gadget N2).supp i j
  hfreq_const:∀ N1 N2 k,(gadget N1).freq k=(gadget N2).freq k
  c4loc:Fin r->ℤ×ℤ
  eloc:Fin (2*M+1) ≃ Fin v⊕(Fin r×Fin 4)
  hinj:Function.Injective (a5 (gadget 1).freq c4loc)
  hbnd:∀ y,-(M:ℤ)≤ a5 (gadget 1).freq c4loc y/\a5 (gadget 1).freq c4loc y≤(M:ℤ)
def LocalLayer1.supp {M:ℕ} (L:LocalLayer1 M) (i j:Fin (2*M+1)):Prop :=
  a8 (L.gadget 1).supp (L.eloc i) (L.eloc j)
structure LocalLayer2 (M:ℕ) where
  v:ℕ
  r:ℕ
  hvr:v+4*r=2*M+1
  gadget:∀ N:ℕ,TwoLayerGadget N v
  hsuppA_const:∀ N1 N2 i j,(gadget N1).suppA i j↔(gadget N2).suppA i j
  hsuppB_const:∀ N1 N2 i j,(gadget N1).suppB i j↔(gadget N2).suppB i j
  hfreqA_const:∀ N1 N2 k,(gadget N1).freqA k=(gadget N2).freqA k
  hfreqB_const:∀ N1 N2 k,(gadget N1).freqB k=(gadget N2).freqB k
  c4locA:Fin r->ℤ×ℤ
  c4locB:Fin r->ℤ×ℤ
  eA:Fin (2*M+1) ≃ Fin v⊕(Fin r×Fin 4)
  eB:Fin (2*M+1) ≃ Fin v⊕(Fin r×Fin 4)
  he_core:∀ k:Fin v,eA.symm (Sum.inl k)=eB.symm (Sum.inl k)
  hdisj_c4:∀ i j:Fin (2*M+1),
    (match eA i,eA j with | Sum.inr (p,a),Sum.inr (q,b)=>p=q/\m8 a b | _,_=>False) ->
    ¬ (match eB i,eB j with | Sum.inr (p,a),Sum.inr (q,b)=>p=q/\m8 a b | _,_=>False)
  hinjA:Function.Injective (a5 (gadget 1).freqA c4locA)
  hbndA:∀ y,-(M:ℤ)≤ a5 (gadget 1).freqA c4locA y/\a5 (gadget 1).freqA c4locA y≤(M:ℤ)
  hinjB:Function.Injective (a5 (gadget 1).freqB c4locB)
  hbndB:∀ y,-(M:ℤ)≤ a5 (gadget 1).freqB c4locB y/\a5 (gadget 1).freqB c4locB y≤(M:ℤ)
def LocalLayer2.supp {M:ℕ} (L:LocalLayer2 M) (i j:Fin (2*M+1)):Prop :=
  a8 (L.gadget 1).suppA (L.eA i) (L.eA j)\/a8 (L.gadget 1).suppB (L.eB i) (L.eB j)
def f8 {M v r R N:ℕ} {α:Type}
    (hsplit:Fin N ≃ Fin (2*M+1)⊕α) (eloc:Fin (2*M+1) ≃ Fin v⊕(Fin r×Fin 4)) (F:C4Factor α R) :
    Fin N ≃ Fin v⊕(Fin (r+R)×Fin 4) :=
  hsplit.trans ((eloc.sumCongr F.equiv).trans ((Equiv.sumAssoc (Fin v) (Fin r×Fin 4) (Fin R×Fin 4)).trans
    ((Equiv.refl (Fin v)).sumCongr ((Equiv.sumProdDistrib (Fin r) (Fin R) (Fin 4)).symm.trans (finSumFinEquiv.prodCongr (Equiv.refl (Fin 4)))))))
lemma r5 {M v r R N:ℕ} {α:Type} {S:Fin v->Fin v->Prop}
    (hsplit:Fin N ≃ Fin (2*M+1)⊕α) (eloc:Fin (2*M+1) ≃ Fin v⊕(Fin r×Fin 4)) (F:C4Factor α R) (i j:Fin N) :
    a8 S (f8 hsplit eloc F i) (f8 hsplit eloc F j) ↔
    match hsplit i,hsplit j with | Sum.inl x,Sum.inl y=>a8 S (eloc x) (eloc y) | Sum.inr x,Sum.inr y=>F.supp x y | _,_=>False:=by
  have hv:∀ k:Fin N,f8 hsplit eloc F k=match hsplit k with
      | Sum.inl x=>match eloc x with | Sum.inl a=>Sum.inl a | Sum.inr (p,c)=>Sum.inr (Fin.castAdd R p,c)
      | Sum.inr x=>Sum.inr (Fin.natAdd r (F.equiv x).1,(F.equiv x).2):=by
    intro k;unfold f8;cases hk:hsplit k with
    | inl x=>cases hx:eloc x with | inl _=>simp [hk,hx] | inr pc=>rcases pc with ⟨_,_⟩;simp [Equiv.sumProdDistrib,hk,hx]
    | inr x=>rcases hx:F.equiv x with ⟨_,_⟩;simp [Equiv.sumProdDistrib,hk,hx]
  rw [hv i,hv j];cases hsplit i with
  | inl x=>cases hsplit j with
    | inl y=>dsimp only;rcases eloc x with _ | ⟨_,_⟩ <;> rcases eloc y with _ | ⟨_,_⟩ <;> simp only [a8,Fin.ext_iff,Fin.val_castAdd]
    | inr y =>
      dsimp only;rcases eloc x with _ | ⟨p,_⟩
      . simp only [a8]
      . simp only [a8,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd,iff_false,not_and];intro _ _;have:=p.2;omega
  | inr x=>cases hsplit j with
    | inl y =>
      dsimp only;rcases eloc y with _ | ⟨p,_⟩
      . simp only [a8]
      . simp only [a8,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd,iff_false,not_and];intro _ _;have:=p.2;omega
    | inr y=>dsimp only;simp only [a8,C4Factor.supp,Fin.ext_iff,Fin.val_natAdd,add_right_inj]
noncomputable def LocalLayer1.extend {M R N:ℕ} {α:Type} (hN:2*M+1+4*R=N) (L:LocalLayer1 M)
    (hsplit:Fin N ≃ Fin (2*M+1)⊕α) (F:C4Factor α R):SupportBlock N :=
  let c4ext:Fin (L.r+R)->ℤ×ℤ:=fun p =>
    if h:p.1 < L.r then L.c4loc ⟨p.1,h⟩ else (((M+2*(p.1 - L.r)+1:ℕ):ℤ),((M+2*(p.1 - L.r)+2:ℕ):ℤ))
  let e:=f8 hsplit L.eloc F
  have hfeq:(L.gadget N).freq=(L.gadget 1).freq:=funext fun k=>L.hfreq_const N 1 k
  (L.gadget N).toSupportBlock (by omega) c4ext e (by rw [hfeq];exact q9 L.hvr hN (L.gadget 1).freq L.c4loc L.hinj L.hbnd e)
lemma LocalLayer1.extend_card {M R N:ℕ} {α:Type} (hN:2*M+1+4*R=N) (L:LocalLayer1 M)
    (hsplit:Fin N ≃ Fin (2*M+1)⊕α) (F:C4Factor α R):Fintype.card (L.extend hN hsplit F).idx=N:=by
  simp [LocalLayer1.extend,OneLayerGadget.toSupportBlock]
lemma LocalLayer1.extend_supp {M R N:ℕ} {α:Type} (hN:2*M+1+4*R=N) (L:LocalLayer1 M)
    (hsplit:Fin N ≃ Fin (2*M+1)⊕α) (F:C4Factor α R) (i j:Fin N) :
    (L.extend hN hsplit F).supp i j↔match hsplit i,hsplit j with | Sum.inl x,Sum.inl y=>L.supp x y | Sum.inr x,Sum.inr y=>F.supp x y | _,_=>False:=by
  change a8 (L.gadget N).supp (f8 hsplit L.eloc F i) (f8 hsplit L.eloc F j)↔_
  rw [r5];cases hsplit i <;> cases hsplit j <;> try exact Iff.rfl
  rename_i x y;unfold LocalLayer1.supp a8;cases L.eloc x <;> cases L.eloc y <;> simp [L.hsupp_const N 1]
noncomputable def LocalLayer2.extend {M R N:ℕ} {α:Type} (hN:2*M+1+4*R=N) (L:LocalLayer2 M)
    (hsplit:Fin N ≃ Fin (2*M+1)⊕α) (FA FB:C4Factor α R) (hdisjF:∀ x y:α,FA.supp x y->¬ FB.supp x y):SupportBlock N :=
  let c4extA:Fin (L.r+R)->ℤ×ℤ:=fun p =>
    if h:p.1 < L.r then L.c4locA ⟨p.1,h⟩ else (((M+2*(p.1 - L.r)+1:ℕ):ℤ),((M+2*(p.1 - L.r)+2:ℕ):ℤ))
  let c4extB:Fin (L.r+R)->ℤ×ℤ:=fun p =>
    if h:p.1 < L.r then L.c4locB ⟨p.1,h⟩ else (((M+2*(p.1 - L.r)+1:ℕ):ℤ),((M+2*(p.1 - L.r)+2:ℕ):ℤ))
  let eA:=f8 hsplit L.eA FA;let eB:=f8 hsplit L.eB FB
  have hfeqA:(L.gadget N).freqA=(L.gadget 1).freqA:=funext fun k=>L.hfreqA_const N 1 k
  have hfeqB:(L.gadget N).freqB=(L.gadget 1).freqB:=funext fun k=>L.hfreqB_const N 1 k
  (L.gadget N).toSupportBlock (by omega) c4extA c4extB eA eB
    (fun k=>by dsimp [eA,eB,f8];exact congrArg hsplit.symm (congrArg Sum.inl (L.he_core k)))
    (fun i j hA hB=>by
      have hA':a8 (fun _ _:Fin L.v=>False) (eA i) (eA j):=by cases h1:eA i <;> cases h2:eA j <;> simp_all [a8]
      have hB':a8 (fun _ _:Fin L.v=>False) (eB i) (eB j):=by cases h1:eB i <;> cases h2:eB j <;> simp_all [a8]
      rw [r5] at hA' hB'
      cases hi:hsplit i <;> cases hj:hsplit j <;> rw [hi,hj] at hA' hB' <;> try exact hA'
      . rename_i x y
        exact L.hdisj_c4 x y (by cases h1:L.eA x <;> cases h2:L.eA y <;> simp_all [a8])
          (by cases h1:L.eB x <;> cases h2:L.eB y <;> simp_all [a8])
      . exact hdisjF _ _ hA' hB')
    (by rw [hfeqA];exact q9 L.hvr hN (L.gadget 1).freqA L.c4locA L.hinjA L.hbndA eA)
    (by rw [hfeqB];exact q9 L.hvr hN (L.gadget 1).freqB L.c4locB L.hinjB L.hbndB eB)
lemma LocalLayer2.extend_card {M R N:ℕ} {α:Type} (hN:2*M+1+4*R=N) (L:LocalLayer2 M)
    (hsplit:Fin N ≃ Fin (2*M+1)⊕α) (FA FB:C4Factor α R) (hdisjF:∀ x y:α,FA.supp x y->¬ FB.supp x y) :
    Fintype.card (L.extend hN hsplit FA FB hdisjF).idx=2*N:=by simp [LocalLayer2.extend,TwoLayerGadget.toSupportBlock]
lemma LocalLayer2.extend_supp {M R N:ℕ} {α:Type} (hN:2*M+1+4*R=N) (L:LocalLayer2 M)
    (hsplit:Fin N ≃ Fin (2*M+1)⊕α) (FA FB:C4Factor α R) (hdisjF:∀ x y:α,FA.supp x y->¬ FB.supp x y) (i j:Fin N) :
    (L.extend hN hsplit FA FB hdisjF).supp i j ↔
    match hsplit i,hsplit j with | Sum.inl x,Sum.inl y=>L.supp x y | Sum.inr x,Sum.inr y=>FA.supp x y\/FB.supp x y | _,_=>False:=by
  change a8 (L.gadget N).suppA (f8 hsplit L.eA FA i) (f8 hsplit L.eA FA j) \/
         a8 (L.gadget N).suppB (f8 hsplit L.eB FB i) (f8 hsplit L.eB FB j)↔_
  rw [r5,r5];cases hsplit i <;> cases hsplit j <;> simp only [or_self]
  rename_i x y;unfold LocalLayer2.supp a8;refine or_congr ?_ ?_
  . cases L.eA x <;> cases L.eA y <;> simp [L.hsuppA_const N 1]
  . cases L.eB x <;> cases L.eB y <;> simp [L.hsuppB_const N 1]
structure CapTemplate (g0 c:ℕ) where
  hc:c % 4=3
  n1:ℕ
  n2:ℕ
  hn:n1+2*n2=g0
  m2:ℕ
  hm:2*m2=(c+1)/2
  f1:Fin n1->LocalLayer1 (g0+(c - 1)/2)
  f2:Fin n2->LocalLayer2 (g0+(c - 1)/2)
  c2:Fin m2->LocalLayer2 (g0+(c - 1)/2)
  disj_all :
    let suppOf:(Fin n1⊕Fin n2⊕Fin m2)->Fin (2*(g0+(c - 1)/2)+1)->Fin (2*(g0+(c - 1)/2)+1)->Prop
      | Sum.inl i=>(f1 i).supp
      | Sum.inr (Sum.inl i)=>(f2 i).supp
      | Sum.inr (Sum.inr i)=>(c2 i).supp
    ∀ a b,a≠b->∀ x y,¬ (suppOf a x y/\suppOf b x y)
structure HoleTemplate (g c:ℕ) where
  hc:c % 4=3
  hg:2 ∣ g
  n1:ℕ
  n2:ℕ
  hn:n1+2*n2=g
  f1:Fin n1->LocalLayer1 (g+(c - 1)/2)
  f2:Fin n2->LocalLayer2 (g+(c - 1)/2)
  leftover:Fin ((c+1)/2)->C4Factor (Fin (2*g)) (g/2)
  leftover_disj:∀ l1 l2,l1≠l2->∀ x y,¬ ((leftover l1).supp x y/\(leftover l2).supp x y)
  supp_blocks :
    let M:=g+(c - 1)/2
    let suppOf:(Fin n1⊕Fin n2)->Fin (2*M+1)->Fin (2*M+1)->Prop
      | Sum.inl i=>(f1 i).supp
      | Sum.inr i=>(f2 i).supp
    (∀ a b,a≠b->∀ x y,¬ (suppOf a x y/\suppOf b x y)) /\
    (∀ a (x y:Fin (2*M+1)),suppOf a x y->¬ (2*g≤ x.1/\2*g≤ y.1)) /\
    (∀ a (l:Fin ((c+1)/2)) (x y:Fin (2*g)),
      ¬ (suppOf a ⟨x.1,by omega⟩ ⟨y.1,by omega⟩/\(leftover l).supp x y))
private def i9:C4Factor PEmpty 0:={ equiv:=Equiv.equivOfIsEmpty PEmpty (Fin 0×Fin 4) }
theorem CapTemplate.toHasOBSU {g0 c:ℕ} (C:CapTemplate g0 c):HasOBSU (2*g0+c):=by
  have hc:=C.hc;set M:=g0+(c - 1)/2
  have hN:2*M+1+4*0=2*g0+c:=by omega
  have hM:2*M+1=2*g0+c:=by omega
  let hs:Fin (2*g0+c) ≃ Fin (2*M+1)⊕PEmpty:=(finCongr hM.symm).trans (Equiv.sumEmpty _ PEmpty).symm
  let B:=Fin C.n1⊕Fin C.n2⊕Fin C.m2
  let bl:B->SupportBlock (2*g0+c)
    | Sum.inl i=>(C.f1 i).extend hN hs i9
    | Sum.inr (Sum.inl i)=>(C.f2 i).extend hN hs i9 i9 (fun x=>x.elim)
    | Sum.inr (Sum.inr i)=>(C.c2 i).extend hN hs i9 i9 (fun x=>x.elim)
  refine k4 bl ?_ ?_
  . intro b1 b2 hne i j ⟨h1,h2⟩
    have hsp:∀ b:B,(bl b).supp i j ↔
        (match b with | Sum.inl k=>(C.f1 k).supp | Sum.inr (Sum.inl k)=>(C.f2 k).supp | Sum.inr (Sum.inr k)=>(C.c2 k).supp)
          (finCongr hM.symm i) (finCongr hM.symm j):=by
      rintro (k | (k | k))
      . simpa [bl,hs] using (C.f1 k).extend_supp hN hs i9 i j
      . simpa [bl,hs] using (C.f2 k).extend_supp hN hs i9 i9 (fun x=>x.elim) i j
      . simpa [bl,hs] using (C.c2 k).extend_supp hN hs i9 i9 (fun x=>x.elim) i j
    have h1':=(hsp b1).mp h1;have h2':=(hsp b2).mp h2
    rcases b1 with k1 | (k1 | k1) <;> rcases b2 with k2 | (k2 | k2) <;>
      exact C.disj_all _ _ hne (finCongr hM.symm i) (finCongr hM.symm j) ⟨h1',h2'⟩
  . have hsum:(∑ b:B,Fintype.card (bl b).idx)=(C.n1+2*C.n2+2*C.m2)*(2*g0+c):=by
      dsimp [B];rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
      simp only [bl,LocalLayer1.extend_card,LocalLayer2.extend_card,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul];ring
    have hhn:=C.hn;have hhm:=C.hm;have hc2:2*((c+1)/2)=c+1:=by omega
    rw [hsum,Nat.choose_two_right,Nat.add_sub_cancel]
    have h2:(2*g0+c+1)*(2*g0+c)=2*((C.n1+2*C.n2+2*C.m2)*(2*g0+c)):=by nlinarith
    rw [h2,Nat.mul_div_cancel_left _ (by decide)]
noncomputable def MatchingFrame.c4FactorAt {V H:Type} [Fintype V] [Fintype H] [DecidableEq V] [DecidableEq H]
    (F:MatchingFrame V H) {h:H} (p:{v:V // F.hole v=h}) :
    C4Factor ({x:V // F.hole x≠h}×Bool) (Fintype.card {x:V // F.hole x≠h}/2):=p.2 ▸ F.c4Factor p.1
lemma MatchingFrame.c4FactorAt_supp_iff {V H:Type} [Fintype V] [Fintype H] [DecidableEq V] [DecidableEq H]
    (F:MatchingFrame V H) {h:H} (p:{v:V // F.hole v=h}) (u v:{x:V // F.hole x≠h}) (bu bv:Bool) :
    (F.c4FactorAt p).supp (u,bu) (v,bv)↔F.mate p.1 u.1=v.1:=by rcases p with ⟨p,rfl⟩;exact F.c4Factor_supp_iff p u v bu bv
lemma MatchingFrame.card_compl_hole_even {V H:Type} [Fintype V] [Fintype H] [DecidableEq V] [DecidableEq H]
    (F:MatchingFrame V H) {h:H} (p:{v:V // F.hole v=h}):2 ∣ Fintype.card {x:V // F.hole x≠h}:=by
  rcases p with ⟨p,rfl⟩;have hc:=Fintype.card_congr (F.pairEquiv p);simp only [Fintype.card_prod,Fintype.card_bool] at hc
  exact ⟨_,by rw [hc,mul_comm]⟩
private def M3 (m:ℕ):Fin m×Bool ≃ Fin (2*m) where
  toFun kb:=⟨if kb.2 then kb.1.1+m else kb.1.1,by have h:=kb.1.2;split_ifs <;> omega⟩
  invFun x:=if hx:x.1 < m then (⟨x.1,hx⟩,false) else (⟨x.1 - m,by have h:=x.2;omega⟩,true)
  left_inv:=fun ⟨k,b⟩=>by
    cases b
    . simp [k.2]
    . have h:¬ k.1+m < m:=by omega
      simp [h]
  right_inv x:=by
    dsimp only;by_cases hx:x.1 < m
    . simp [hx]
    . ext;simp [hx];omega
private def E7 {V H:Type} (F:MatchingFrame V H) (h0:H) :
    {v:V // F.hole v≠h0} ≃ Σ h:{h:H // h≠h0},{v:V // F.hole v=h.1} where
  toFun v:=⟨⟨F.hole v.1,v.2⟩,⟨v.1,rfl⟩⟩
  invFun hv:=⟨hv.2.1,by rw [hv.2.2];exact hv.1.2⟩
  left_inv _:=rfl
  right_inv:=fun ⟨⟨_,_⟩,⟨_,hv⟩⟩=>by dsimp only at hv ⊢;cases hv;rfl
private def E8 {V H:Type} (F:MatchingFrame V H) (h0:H) (g:H->ℕ) (hfib:∀ h:H,{v:V // F.hole v=h} ≃ Fin (g h)) :
    {v:V // F.hole v≠h0}×Bool ≃ Σ h:{h:H // h≠h0},Fin (2*g h.1) :=
  ((E7 F h0).prodCongr (Equiv.refl Bool)).trans <| (Equiv.sigmaProdDistrib _ Bool).trans <|
    Equiv.sigmaCongrRight fun h=>((hfib h.1).prodCongr (Equiv.refl Bool)).trans (M3 (g h.1))
private lemma F8 {V H:Type} [Fintype V] [Fintype H] [DecidableEq H]
    (F:MatchingFrame V H) (h0:H) (c:ℕ) (g:H->ℕ) (holes:∀ h:{h:H // h≠h0},HoleTemplate (g h.1) c)
    (hfib:∀ h:H,{v:V // F.hole v=h} ≃ Fin (g h)) (l:Fin ((c+1)/2)) :
    Fintype.card (Σ h:{h:H // h≠h0},Fin (g h.1/2))=Fintype.card {v:V // F.hole v≠h0}/2:=by
  let e2:(Σ h:{h:H // h≠h0},Fin (2*g h.1)) ≃ (Σ h:{h:H // h≠h0},Fin (g h.1/2))×Fin 4 :=
    (Equiv.sigmaCongrRight fun h=>(holes h).leftover l |>.equiv).trans (Equiv.sigmaProdDistrib _ (Fin 4)).symm
  have hS2:=Fintype.card_congr ((E8 F h0 g hfib).trans e2);simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hS2;omega
noncomputable def s7 {V H:Type} [Fintype V] [Fintype H] [DecidableEq V] [DecidableEq H]
    (F:MatchingFrame V H) (h0:H) (c:ℕ) (g:H->ℕ) (_hg:∀ h,Fintype.card {v:V // F.hole v=h}=g h)
    (holes:∀ h:{h:H // h≠h0},HoleTemplate (g h.1) c) (hfib:∀ h:H,{v:V // F.hole v=h} ≃ Fin (g h)) (l:Fin ((c+1)/2)) :
    C4Factor ({v:V // F.hole v≠h0}×Bool) (Fintype.card {v:V // F.hole v≠h0}/2) :=
  { equiv:=((E8 F h0 g hfib).trans ((Equiv.sigmaCongrRight fun h=>(holes h).leftover l |>.equiv).trans
      (Equiv.sigmaProdDistrib (fun h:{h:H // h≠h0}=>Fin (g h.1/2)) (Fin 4)).symm)).trans
      (((Fintype.equivFin _).trans (finCongr (F8 F h0 c g holes hfib l))).prodCongr (Equiv.refl (Fin 4))) }
lemma m9 {V H:Type} [Fintype V] [Fintype H] [DecidableEq V] [DecidableEq H]
    (F:MatchingFrame V H) (h0:H) (c:ℕ) (g:H->ℕ) (hg:∀ h,Fintype.card {v:V // F.hole v=h}=g h)
    (holes:∀ h:{h:H // h≠h0},HoleTemplate (g h.1) c) (hfib:∀ h:H,{v:V // F.hole v=h} ≃ Fin (g h))
    (l:Fin ((c+1)/2)) (x y:{v:V // F.hole v≠h0}×Bool) :
    (s7 F h0 c g hg holes hfib l).supp x y ↔
    ∃ (h:{h:H // h≠h0}) (hx:F.hole x.1.1=h.1) (hy:F.hole y.1.1=h.1),
      ((holes h).leftover l).supp
        ⟨if x.2 then (hfib h.1 ⟨x.1.1,hx⟩).1+g h.1 else (hfib h.1 ⟨x.1.1,hx⟩).1,by have h1:=(hfib h.1 ⟨x.1.1,hx⟩).2;split_ifs <;> omega⟩
        ⟨if y.2 then (hfib h.1 ⟨y.1.1,hy⟩).1+g h.1 else (hfib h.1 ⟨y.1.1,hy⟩).1,by have h1:=(hfib h.1 ⟨y.1.1,hy⟩).2;split_ifs <;> omega⟩:=by
  unfold C4Factor.supp s7;rcases x with ⟨⟨ux,hux⟩,bx⟩;rcases y with ⟨⟨uy,huy⟩,by_⟩
  simp only [Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.refl_apply,Prod.map_apply,Equiv.sigmaCongrRight_apply,
    Equiv.sigmaProdDistrib_symm_apply,Equiv.sigmaProdDistrib_apply,E8,E7,M3,Equiv.coe_fn_mk,Equiv.apply_eq_iff_eq]
  let hl (h:{h:H // h≠h0}):=(holes h).leftover l
  let ix (h:{h:H // h≠h0}) (v:V) (hv:F.hole v=h.1) (b:Bool):Fin (2*g h.1) :=
    ⟨if b then (hfib h.1 ⟨v,hv⟩).1+g h.1 else (hfib h.1 ⟨v,hv⟩).1,by have h1:=(hfib h.1 ⟨v,hv⟩).2;split_ifs <;> omega⟩
  have hs:∀ (h1 h2:{h:H // h≠h0}) (he:h1=h2) (hx:F.hole ux=h1.1) (hy:F.hole uy=h2.1),
      ((⟨h1,((hl h1).equiv (ix h1 ux hx bx)).1⟩:Σ h:{h:H // h≠h0},Fin (g h.1/2))=⟨h2,((hl h2).equiv (ix h2 uy hy by_)).1⟩ /\
       m8 ((hl h1).equiv (ix h1 ux hx bx)).2 ((hl h2).equiv (ix h2 uy hy by_)).2) ↔
      (hl h1).supp (ix h1 ux hx bx) (ix h1 uy (hy.trans (congrArg Subtype.val he.symm)) by_):=by rintro h1 _ rfl hx hy;simp [C4Factor.supp]
  constructor
  . rintro ⟨hsig,hc4⟩;have he:(⟨F.hole ux,hux⟩:{h:H // h≠h0})=⟨F.hole uy,huy⟩:=Subtype.ext (congrArg (fun z=>z.1.1) hsig)
    exact ⟨⟨F.hole ux,hux⟩,rfl,(congrArg Subtype.val he).symm,(hs _ _ he rfl rfl).mp ⟨hsig,hc4⟩⟩
  . rintro ⟨h,hx,hy,hsp⟩;have h1:(⟨F.hole ux,hux⟩:{h:H // h≠h0})=h:=Subtype.ext hx
    have h2:(⟨F.hole uy,huy⟩:{h:H // h≠h0})=h:=Subtype.ext hy;subst h;exact (hs _ _ h2.symm rfl rfl).mpr hsp
private def x5 {V H:Type} [DecidableEq H] (F:MatchingFrame V H) (h:H) (g c:ℕ)
    (hc:c % 4=3) (hf:{v:V // F.hole v=h} ≃ Fin g) :
    (V×Bool)⊕Fin c ≃ Fin (2*(g+(c - 1)/2)+1)⊕({v:V // F.hole v≠h}×Bool) where
  toFun
    | Sum.inl (v,b)=>if hv:F.hole v=h then
        Sum.inl ⟨if b then (hf ⟨v,hv⟩).1+g else (hf ⟨v,hv⟩).1,by have h1:=(hf ⟨v,hv⟩).2;split_ifs <;> omega⟩
      else Sum.inr (⟨v,hv⟩,b)
    | Sum.inr k=>Sum.inl ⟨2*g+k.1,by have hk:=k.2;omega⟩
  invFun
    | Sum.inl x=>if hx:x.1 < 2*g then
        if h1:x.1 < g then Sum.inl ((hf.symm ⟨x.1,h1⟩).1,false) else Sum.inl ((hf.symm ⟨x.1 - g,by omega⟩).1,true)
      else Sum.inr ⟨x.1 - 2*g,by have hx2:=x.2;omega⟩
    | Sum.inr (v,b)=>Sum.inl (v.1,b)
  left_inv
    | Sum.inl (v,b)=>by
      dsimp only;by_cases hv:F.hole v=h
      . have hlt:=(hf ⟨v,hv⟩).2;simp only [hv,↓reduceDIte];cases b
        . simp only [Bool.false_eq_true,↓reduceIte,show (hf ⟨v,hv⟩).1 < 2*g by omega,hlt,↓reduceDIte,Fin.eta,Equiv.symm_apply_apply]
        . simp only [↓reduceIte,show (hf ⟨v,hv⟩).1+g < 2*g by omega,show ¬ (hf ⟨v,hv⟩).1+g < g by omega,↓reduceDIte,Nat.add_sub_cancel,Fin.eta,Equiv.symm_apply_apply]
      . simp only [hv,↓reduceDIte]
    | Sum.inr k=>by dsimp only;rw [dif_neg (by omega:¬ 2*g+k.1 < 2*g)];exact congrArg Sum.inr (Fin.ext (by dsimp;omega))
  right_inv
    | Sum.inl x=>by
      dsimp only;by_cases hx:x.1 < 2*g
      . rw [dif_pos hx];by_cases h1:x.1 < g
        . rw [dif_pos h1];dsimp only;rw [dif_pos (hf.symm ⟨x.1,h1⟩).2]
          refine congrArg Sum.inl (Fin.ext ?_);dsimp only;rw [if_neg Bool.false_ne_true]
          change (hf (hf.symm ⟨x.1,h1⟩)).1=x.1;rw [hf.apply_symm_apply]
        . rw [dif_neg h1];dsimp only;rw [dif_pos (hf.symm ⟨x.1 - g,by omega⟩).2]
          refine congrArg Sum.inl (Fin.ext ?_);dsimp only;rw [if_pos rfl]
          change (hf (hf.symm ⟨x.1 - g,by omega⟩)).1+g=x.1;rw [hf.apply_symm_apply];dsimp only;omega
      . rw [dif_neg hx];dsimp only;exact congrArg Sum.inl (Fin.ext (by dsimp;omega))
    | Sum.inr (v,_)=>by dsimp only;rw [dif_neg v.2]
set_option maxHeartbeats 800000 in
theorem E9 {V H:Type} [Fintype V] [Fintype H] [DecidableEq V] [DecidableEq H]
    (F:MatchingFrame V H) (h0:H) (c:ℕ) (hc:c % 4=3)
    (g:H->ℕ) (hg:∀ h,Fintype.card {v:V // F.hole v=h}=g h)
    (cap:CapTemplate (g h0) c) (holes:∀ h:{h:H // h≠h0},HoleTemplate (g h.1) c) :
    HasOBSU (2*Fintype.card V+c):=by
  set N:=2*Fintype.card V+c;let H':={h:H // h≠h0}
  let hf:∀ h:H,{v:V // F.hole v=h} ≃ Fin (g h):=fun h=>(Fintype.equivFin _).trans (finCongr (hg h))
  let eg:Fin N ≃ (V×Bool)⊕Fin c:=(finCongr (show N=Fintype.card ((V×Bool)⊕Fin c) by
    simp [N,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin];ring)).trans (Fintype.equivFin _).symm
  let sp (h:H):=eg.trans (x5 F h (g h) c hc (hf h))
  have hSL:∀ (h:H) (i:Fin N) (v:V) (b:Bool) (hv:F.hole v=h),eg i=Sum.inl (v,b) ->
      sp h i=Sum.inl ⟨if b then (hf h ⟨v,hv⟩).1+g h else (hf h ⟨v,hv⟩).1,by have h1:=(hf h ⟨v,hv⟩).2;split_ifs <;> omega⟩:=by
    intro h i v b hv hi;dsimp only [sp,x5];simp only [Equiv.trans_apply,hi,Equiv.coe_fn_mk,hv,↓reduceDIte]
  have hSR:∀ (h:H) (i:Fin N) (v:V) (b:Bool) (hv:F.hole v≠h),eg i=Sum.inl (v,b)->sp h i=Sum.inr (⟨v,hv⟩,b):=by
    intro h i v b hv hi;dsimp only [sp,x5];simp only [Equiv.trans_apply,hi,Equiv.coe_fn_mk,hv,↓reduceDIte]
  have hSC:∀ (h:H) (i:Fin N) (k:Fin c),eg i=Sum.inr k->sp h i=Sum.inl ⟨2*g h+k.1,by have hk:=k.2;omega⟩:=by
    intro h i k hi;dsimp only [sp,x5];simp only [Equiv.trans_apply,hi,Equiv.coe_fn_mk]
  have hcc:∀ h:H,Fintype.card {v:V // F.hole v≠h}+g h=Fintype.card V:=fun h=>by
    have h1:Fintype.card {v:V // F.hole v≠h}=Fintype.card V - g h:=by rw [<-hg h];exact Fintype.card_subtype_compl (fun v:V=>F.hole v=h)
    have h2:g h≤ Fintype.card V:=by rw [<-hg h];exact Fintype.card_subtype_le (fun v:V=>F.hole v=h)
    omega
  have hce0:2 ∣ Fintype.card {v:V // F.hole v≠h0}:=by
    rw [Fintype.card_congr (E7 F h0),Fintype.card_sigma];exact Finset.dvd_sum fun h _=>by rw [hg h.1];exact (holes h).hg
  have hN_at:∀ h:H,2 ∣ Fintype.card {v:V // F.hole v≠h}->2*(g h+(c - 1)/2)+1+4*(Fintype.card {v:V // F.hole v≠h}/2)=N :=
    fun h ⟨t,ht⟩=>by have hc1:=hcc h;omega
  let chl:=s7 F h0 c g hg holes hf
  let pC1 (i:Fin cap.n1):=(hf h0).symm ⟨i.1,by have h1:=cap.hn;have h2:=i.2;omega⟩
  let pC2A (i:Fin cap.n2):=(hf h0).symm ⟨cap.n1+2*i.1,by have h1:=cap.hn;have h2:=i.2;omega⟩
  let pC2B (i:Fin cap.n2):=(hf h0).symm ⟨cap.n1+2*i.1+1,by have h1:=cap.hn;have h2:=i.2;omega⟩
  let pH1 (h:H') (i:Fin (holes h).n1):=(hf h.1).symm ⟨i.1,by have h1:=(holes h).hn;have h2:=i.2;omega⟩
  let pH2A (h:H') (i:Fin (holes h).n2):=(hf h.1).symm ⟨(holes h).n1+2*i.1,by have h1:=(holes h).hn;have h2:=i.2;omega⟩
  let pH2B (h:H') (i:Fin (holes h).n2):=(hf h.1).symm ⟨(holes h).n1+2*i.1+1,by have h1:=(holes h).hn;have h2:=i.2;omega⟩
  have hpn:∀ {h:H} (a b:Fin (g h)),a.1≠b.1->(hf h).symm a≠(hf h).symm b:=fun a b h he=>h (congrArg Fin.val ((hf _).symm.injective he))
  have hc4d:∀ {h:H} (p1 p2:{v:V // F.hole v=h}),p1≠p2 ->
      ∀ x y:{v:V // F.hole v≠h}×Bool,(F.c4FactorAt p1).supp x y->¬ (F.c4FactorAt p2).supp x y:=by
    intro h p1 p2 hne ⟨u,_⟩ ⟨v,_⟩ h1 h2;rw [F.c4FactorAt_supp_iff] at h1 h2
    have hcr:F.hole u.1≠F.hole v.1:=by have h3:=F.mate_cross p1.1 u.1 (by rw [p1.2];exact u.2);rw [h1] at h3;exact h3.symm
    obtain ⟨_,_,hu⟩:=F.edge_cover u.1 v.1 hcr;exact hne (Subtype.ext ((hu p1.1 h1).trans (hu p2.1 h2).symm))
  have hlod:∀ l1 l2:Fin ((c+1)/2),l1≠l2->∀ x y,(chl l1).supp x y->¬ (chl l2).supp x y:=by
    intro l1 l2 hne x y h1 h2;dsimp only [chl] at h1 h2;rw [m9] at h1 h2
    rcases h1 with ⟨h1,hx1,_,hs1⟩;rcases h2 with ⟨h2,hx2,_,hs2⟩
    have hh:h1=h2:=Subtype.ext (hx1.symm.trans hx2);subst hh;exact (holes h1).leftover_disj l1 l2 hne _ _ ⟨hs1,hs2⟩
  let BCap:=Fin cap.n1⊕Fin cap.n2⊕Fin cap.m2;let BHole (h:H'):=Fin (holes h).n1⊕Fin (holes h).n2
  let B:=BCap⊕(Σ h:H',BHole h)
  let owner:B->H | Sum.inl _=>h0 | Sum.inr ⟨h,_⟩=>h.1
  let capS:BCap->Fin (2*(g h0+(c - 1)/2)+1)->Fin (2*(g h0+(c - 1)/2)+1)->Prop
    | Sum.inl k=>(cap.f1 k).supp | Sum.inr (Sum.inl k)=>(cap.f2 k).supp | Sum.inr (Sum.inr k)=>(cap.c2 k).supp
  let holeS (h:H'):BHole h->Fin (2*(g h.1+(c - 1)/2)+1)->Fin (2*(g h.1+(c - 1)/2)+1)->Prop
    | Sum.inl k=>((holes h).f1 k).supp | Sum.inr k=>((holes h).f2 k).supp
  let blocks:B->SupportBlock N
    | Sum.inl (Sum.inl i)=>(cap.f1 i).extend (hN_at h0 hce0) (sp h0) (F.c4FactorAt (pC1 i))
    | Sum.inl (Sum.inr (Sum.inl i))=>(cap.f2 i).extend (hN_at h0 hce0) (sp h0) (F.c4FactorAt (pC2A i)) (F.c4FactorAt (pC2B i)) (hc4d _ _ (hpn _ _ (by dsimp;omega)))
    | Sum.inl (Sum.inr (Sum.inr i))=>(cap.c2 i).extend (hN_at h0 hce0) (sp h0) (chl ⟨2*i.1,by have h1:=cap.hm;have h2:=i.2;omega⟩) (chl ⟨2*i.1+1,by have h1:=cap.hm;have h2:=i.2;omega⟩) (hlod _ _ (by intro he;simp [Fin.ext_iff] at he))
    | Sum.inr ⟨h,Sum.inl i⟩=>((holes h).f1 i).extend (hN_at h.1 (F.card_compl_hole_even (pH1 h i))) (sp h.1) (F.c4FactorAt (pH1 h i))
    | Sum.inr ⟨h,Sum.inr i⟩=>((holes h).f2 i).extend (hN_at h.1 (F.card_compl_hole_even (pH2A h i))) (sp h.1) (F.c4FactorAt (pH2A h i)) (F.c4FactorAt (pH2B h i)) (hc4d _ _ (hpn _ _ (by dsimp;omega)))
  refine k4 blocks ?_ ?_
  . have hLC:∀ (bc:BCap) (i j:Fin N) (lx ly:Fin (2*(g h0+(c - 1)/2)+1)),
        sp h0 i=Sum.inl lx->sp h0 j=Sum.inl ly->(blocks (Sum.inl bc)).supp i j->capS bc lx ly:=by
      rintro (k | (k | k)) i j lx ly hi hj hs <;> dsimp only [blocks] at hs <;>
        first | (rw [LocalLayer1.extend_supp,hi,hj] at hs;exact hs) | (rw [LocalLayer2.extend_supp,hi,hj] at hs;exact hs)
    have hLH:∀ (h:H') (bh:BHole h) (i j:Fin N) (lx ly:Fin (2*(g h.1+(c - 1)/2)+1)),
        sp h.1 i=Sum.inl lx->sp h.1 j=Sum.inl ly->(blocks (Sum.inr ⟨h,bh⟩)).supp i j->holeS h bh lx ly:=by
      rintro h (k | k) i j lx ly hi hj hs <;> dsimp only [blocks] at hs <;>
        first | (rw [LocalLayer1.extend_supp,hi,hj] at hs;exact hs) | (rw [LocalLayer2.extend_supp,hi,hj] at hs;exact hs)
    have hSO:∀ (b1 b2:B) (i j:Fin N),b1≠b2->owner b1=owner b2 ->
        (∃ lx ly,sp (owner b1) i=Sum.inl lx/\sp (owner b1) j=Sum.inl ly)->¬ ((blocks b1).supp i j/\(blocks b2).supp i j):=by
      rintro (c1 | ⟨h1,bh1⟩) (c2 | ⟨h2,bh2⟩) i j hne ho ⟨lx,ly,hi,hj⟩ ⟨hs1,hs2⟩
      . have h1:=hLC c1 i j lx ly hi hj hs1;have h2:=hLC c2 i j lx ly hi hj hs2
        rcases c1 with k1 | (k1 | k1) <;> rcases c2 with k2 | (k2 | k2) <;>
          (dsimp only [capS] at h1 h2;exact cap.disj_all _ _ (fun h=>hne (congrArg Sum.inl h)) lx ly ⟨h1,h2⟩)
      . exact h2.2 ho.symm
      . exact h1.2 ho
      . have hh:h1=h2:=Subtype.ext ho;subst hh
        have hs1':=hLH h1 bh1 i j lx ly hi hj hs1;have hs2':=hLH h1 bh2 i j lx ly hi hj hs2
        rcases bh1 with k1 | k1 <;> rcases bh2 with k2 | k2 <;>
          (dsimp only [holeS] at hs1' hs2';exact (holes h1).supp_blocks.1 _ _ (fun h=>hne (congrArg (fun x:BHole h1=>(Sum.inr (Sigma.mk h1 x):B)) h)) lx ly ⟨hs1',hs2'⟩)
    have hBO:∀ (b:B) (i j:Fin N) (u:V) (bu:Bool) (kc:Fin c),
        ((eg i=Sum.inl (u,bu)/\eg j=Sum.inr kc)\/(eg i=Sum.inr kc/\eg j=Sum.inl (u,bu))) ->
        (blocks b).supp i j->owner b=F.hole u:=by
      have hss:∀ (b:B) (i j:Fin N),(blocks b).supp i j ->
          match sp (owner b) i,sp (owner b) j with | Sum.inl _,Sum.inl _=>True | Sum.inr _,Sum.inr _=>True | _,_=>False:=by
        rintro ((k | (k | k)) | ⟨h',k | k⟩) i j hs <;> dsimp only [blocks,owner] at hs ⊢ <;>
          (first | rw [LocalLayer1.extend_supp] at hs | rw [LocalLayer2.extend_supp] at hs) <;>
          (cases hsi:sp _ i <;> cases hsj:sp _ j <;> simp only [hsi,hsj] at hs ⊢ <;> first | exact trivial | exact hs)
      intro b i j u bu kc hor hs;by_contra hne;have hm:=hss b i j hs
      rcases hor with ⟨hi,hj⟩ | ⟨hi,hj⟩
      . rw [hSR (owner b) i u bu (Ne.symm hne) hi,hSC (owner b) j kc hj] at hm;exact hm
      . rw [hSC (owner b) i kc hi,hSR (owner b) j u bu (Ne.symm hne) hj] at hm;exact hm
    let inSlot (n1 n2:ℕ):(Fin n1⊕Fin n2)->ℕ->Prop | Sum.inl k,m=>m=k.1 | Sum.inr k,m=>m=n1+2*k.1\/m=n1+2*k.1+1
    have hSI:∀ {n1 n2} (a b:Fin n1⊕Fin n2) m,inSlot n1 n2 a m->inSlot n1 n2 b m->a=b:=by
      rintro n1 n2 (a | a) (b | b) m ha hb <;> dsimp only [inSlot] at ha hb
      . exact congrArg Sum.inl (Fin.ext (by omega))
      . rcases hb with _ | _ <;> omega
      . rcases ha with _ | _ <;> omega
      . rcases ha with _ | _ <;> rcases hb with _ | _ <;> first | omega | exact congrArg Sum.inr (Fin.ext (by omega))
    let slotOf:∀ b:B,{x:V // F.hole x=owner b}->Prop
      | Sum.inl (Sum.inl k),p=>inSlot cap.n1 cap.n2 (Sum.inl k) (hf h0 p).1
      | Sum.inl (Sum.inr (Sum.inl k)),p=>inSlot cap.n1 cap.n2 (Sum.inr k) (hf h0 p).1
      | Sum.inl (Sum.inr (Sum.inr _)),_=>False
      | Sum.inr ⟨h,bh⟩,p=>inSlot (holes h).n1 (holes h).n2 bh (hf h.1 p).1
    have hXC:∀ (h:H) (i j:Fin N) (u v:V) (bu bv:Bool),eg i=Sum.inl (u,bu)->eg j=Sum.inl (v,bv)->F.hole u≠F.hole v ->
        (∃ x y,sp h i=Sum.inl x/\sp h j=Sum.inr y) \/
        (∃ x y,sp h i=Sum.inr x/\sp h j=Sum.inl y) \/
        (∃ (hu:F.hole u≠h) (hv:F.hole v≠h),sp h i=Sum.inr (⟨u,hu⟩,bu)/\sp h j=Sum.inr (⟨v,hv⟩,bv)):=by
      intro h i j u v bu bv hi hj huv;by_cases hu:F.hole u=h
      . exact Or.inl ⟨_,_,hSL h i u bu hu hi,hSR h j v bv (fun hv=>huv (hu.trans hv.symm)) hj⟩
      . by_cases hv:F.hole v=h
        . exact Or.inr (Or.inl ⟨_,_,hSR h i u bu hu hi,hSL h j v bv hv hj⟩)
        . exact Or.inr (Or.inr ⟨hu,hv,hSR h i u bu hu hi,hSR h j v bv hv hj⟩)
    have hCr:∀ (b:B) (i j:Fin N) (u v:V) (bu bv:Bool),eg i=Sum.inl (u,bu)->eg j=Sum.inl (v,bv)->F.hole u≠F.hole v ->
        (blocks b).supp i j->∃ p:{x:V // F.hole x=owner b},F.mate p.1 u=v/\slotOf b p:=by
      rintro ((k | (k | k)) | ⟨h,k | k⟩) i j u v bu bv hi hj huv hs <;> dsimp only [blocks] at hs
      . rw [LocalLayer1.extend_supp] at hs
        rcases hXC h0 i j u v bu bv hi hj huv with ⟨_,_,h1,h2⟩ | ⟨_,_,h1,h2⟩ | ⟨_,_,h1,h2⟩
        . rw [h1,h2] at hs;exact False.elim hs
        . rw [h1,h2] at hs;exact False.elim hs
        . rw [h1,h2] at hs;dsimp only at hs
          exact ⟨pC1 k,(F.c4FactorAt_supp_iff _ _ _ _ _).mp hs,by simp [slotOf,inSlot,pC1]⟩
      . rw [LocalLayer2.extend_supp] at hs
        rcases hXC h0 i j u v bu bv hi hj huv with ⟨_,_,h1,h2⟩ | ⟨_,_,h1,h2⟩ | ⟨_,_,h1,h2⟩
        . rw [h1,h2] at hs;exact False.elim hs
        . rw [h1,h2] at hs;exact False.elim hs
        . rw [h1,h2] at hs;dsimp only at hs
          exact hs.elim (fun hA=>⟨pC2A k,(F.c4FactorAt_supp_iff _ _ _ _ _).mp hA,Or.inl (by simp [pC2A])⟩)
            (fun hB=>⟨pC2B k,(F.c4FactorAt_supp_iff _ _ _ _ _).mp hB,Or.inr (by simp [pC2B])⟩)
      . have hcn:∀ l (hu:F.hole u≠h0) (hv:F.hole v≠h0),¬ (chl l).supp (⟨u,hu⟩,bu) (⟨v,hv⟩,bv):=fun l hu hv hq=>by
          dsimp only [chl] at hq;rw [m9] at hq;rcases hq with ⟨_,hx,hy,_⟩;exact huv (hx.trans hy.symm)
        rw [LocalLayer2.extend_supp] at hs
        rcases hXC h0 i j u v bu bv hi hj huv with ⟨_,_,h1,h2⟩ | ⟨_,_,h1,h2⟩ | ⟨_,_,h1,h2⟩
        . rw [h1,h2] at hs;exact False.elim hs
        . rw [h1,h2] at hs;exact False.elim hs
        . rw [h1,h2] at hs;dsimp only at hs
          exact False.elim (hs.elim (hcn _ _ _) (hcn _ _ _))
      . rw [LocalLayer1.extend_supp] at hs
        rcases hXC h.1 i j u v bu bv hi hj huv with ⟨_,_,h1,h2⟩ | ⟨_,_,h1,h2⟩ | ⟨_,_,h1,h2⟩
        . rw [h1,h2] at hs;exact False.elim hs
        . rw [h1,h2] at hs;exact False.elim hs
        . rw [h1,h2] at hs;dsimp only at hs
          exact ⟨pH1 h k,(F.c4FactorAt_supp_iff _ _ _ _ _).mp hs,by simp [slotOf,inSlot,pH1]⟩
      . rw [LocalLayer2.extend_supp] at hs
        rcases hXC h.1 i j u v bu bv hi hj huv with ⟨_,_,h1,h2⟩ | ⟨_,_,h1,h2⟩ | ⟨_,_,h1,h2⟩
        . rw [h1,h2] at hs;exact False.elim hs
        . rw [h1,h2] at hs;exact False.elim hs
        . rw [h1,h2] at hs;dsimp only at hs
          exact hs.elim (fun hA=>⟨pH2A h k,(F.c4FactorAt_supp_iff _ _ _ _ _).mp hA,Or.inl (by simp [pH2A])⟩)
            (fun hB=>⟨pH2B h k,(F.c4FactorAt_supp_iff _ _ _ _ _).mp hB,Or.inr (by simp [pH2B])⟩)
    rintro b1 b2 hne i j ⟨hs1,hs2⟩
    cases hi:eg i with
    | inr kc1=>cases hj:eg j with
      | inr kc2 =>
        have hnh:∀ (h:H') (bh:BHole h),¬ (blocks (Sum.inr ⟨h,bh⟩)).supp i j:=fun h bh hs=>by
          have h1:=hLH h bh i j _ _ (hSC h.1 i kc1 hi) (hSC h.1 j kc2 hj) hs
          rcases bh with k | k
          . dsimp only [holeS] at h1;exact (holes h).supp_blocks.2.1 (Sum.inl k) _ _ h1 ⟨by dsimp;omega,by dsimp;omega⟩
          . dsimp only [holeS] at h1;exact (holes h).supp_blocks.2.1 (Sum.inr k) _ _ h1 ⟨by dsimp;omega,by dsimp;omega⟩
        rcases b1 with c1 | ⟨h1,bh1⟩
        . rcases b2 with c2 | ⟨h2,bh2⟩
          . exact hSO (Sum.inl c1) (Sum.inl c2) i j hne rfl ⟨_,_,hSC h0 i kc1 hi,hSC h0 j kc2 hj⟩ ⟨hs1,hs2⟩
          . exact hnh h2 bh2 hs2
        . exact hnh h1 bh1 hs1
      | inl vb =>
        rcases vb with ⟨v,bv⟩
        have h1:=hBO b1 i j v bv kc1 (Or.inr ⟨hi,hj⟩) hs1;have h2:=hBO b2 i j v bv kc1 (Or.inr ⟨hi,hj⟩) hs2
        exact hSO b1 b2 i j hne (h1.trans h2.symm) ⟨_,_,hSC (owner b1) i kc1 hi,hSL (owner b1) j v bv h1.symm hj⟩ ⟨hs1,hs2⟩
    | inl ub =>
      rcases ub with ⟨u,bu⟩;cases hj:eg j with
      | inr kc2 =>
        have h1:=hBO b1 i j u bu kc2 (Or.inl ⟨hi,hj⟩) hs1;have h2:=hBO b2 i j u bu kc2 (Or.inl ⟨hi,hj⟩) hs2
        exact hSO b1 b2 i j hne (h1.trans h2.symm) ⟨_,_,hSL (owner b1) i u bu h1.symm hi,hSC (owner b1) j kc2 hj⟩ ⟨hs1,hs2⟩
      | inl vb =>
        rcases vb with ⟨v,bv⟩;by_cases huv:F.hole u=F.hole v
        . have hno_c4:∀ (h':H) (p:{x:V // F.hole x=h'}) (hu':F.hole u≠h') (hv':F.hole v≠h'),
              ¬ (F.c4FactorAt p).supp (⟨u,hu'⟩,bu) (⟨v,hv'⟩,bv):=fun h' p hu' hv' hc4=>by
            rw [F.c4FactorAt_supp_iff] at hc4;exact F.mate_cross p.1 u (by rw [p.2];exact hu') (by rw [hc4,huv])
          have hno_h:∀ (h:H') (hu':F.hole u≠h.1) (bh:BHole h),¬ (blocks (Sum.inr ⟨h,bh⟩)).supp i j:=by
            intro h hu' bh hs;have hv':F.hole v≠h.1:=by rw [<-huv];exact hu'
            rcases bh with k | k <;> dsimp only [blocks] at hs
            . rw [LocalLayer1.extend_supp,hSR h.1 i u bu hu' hi,hSR h.1 j v bv hv' hj] at hs;exact hno_c4 h.1 (pH1 h k) hu' hv' hs
            . rw [LocalLayer2.extend_supp,hSR h.1 i u bu hu' hi,hSR h.1 j v bv hv' hj] at hs
              rcases hs with hA | hB
              . exact hno_c4 h.1 (pH2A h k) hu' hv' hA
              . exact hno_c4 h.1 (pH2B h k) hu' hv' hB
          by_cases hu0:F.hole u=h0
          . have hv0:F.hole v=h0:=huv.symm.trans hu0
            rcases b1 with c1 | ⟨h1,bh1⟩
            . rcases b2 with c2 | ⟨h2,bh2⟩
              . exact hSO (Sum.inl c1) (Sum.inl c2) i j hne rfl ⟨_,_,hSL h0 i u bu hu0 hi,hSL h0 j v bv hv0 hj⟩ ⟨hs1,hs2⟩
              . exact hno_h h2 (by rw [hu0];exact h2.2.symm) bh2 hs2
            . exact hno_h h1 (by rw [hu0];exact h1.2.symm) bh1 hs1
          . let hu_h:H':=⟨F.hole u,hu0⟩;have hv0:F.hole v≠h0:=by rw [<-huv];exact hu0
            let idx (w:V) (hw:F.hole w=hu_h.1) (bw:Bool):Fin (2*g hu_h.1) :=
              ⟨if bw then (hf hu_h.1 ⟨w,hw⟩).1+g hu_h.1 else (hf hu_h.1 ⟨w,hw⟩).1,by have h1:=(hf hu_h.1 ⟨w,hw⟩).2;split_ifs <;> omega⟩
            let ux0:=idx u rfl bu;let vy0:=idx v huv.symm bv
            have hcls:∀ (b:B),(blocks b).supp i j ->
                (∃ (k:Fin cap.m2) (l:Fin ((c+1)/2)),b=Sum.inl (Sum.inr (Sum.inr k)) /\
                  (l.1=2*k.1\/l.1=2*k.1+1)/\((holes hu_h).leftover l).supp ux0 vy0) \/
                (∃ bh:BHole hu_h,b=Sum.inr ⟨hu_h,bh⟩/\holeS hu_h bh ⟨ux0.1,by have h1:=ux0.2;omega⟩ ⟨vy0.1,by have h1:=vy0.2;omega⟩):=by
              rintro ((k | (k | k)) | ⟨h,bh⟩) hs
              . dsimp only [blocks] at hs;rw [LocalLayer1.extend_supp,hSR h0 i u bu hu0 hi,hSR h0 j v bv hv0 hj] at hs
                exact False.elim (hno_c4 h0 (pC1 k) hu0 hv0 hs)
              . dsimp only [blocks] at hs;rw [LocalLayer2.extend_supp,hSR h0 i u bu hu0 hi,hSR h0 j v bv hv0 hj] at hs
                rcases hs with hA | hB
                . exact False.elim (hno_c4 h0 (pC2A k) hu0 hv0 hA)
                . exact False.elim (hno_c4 h0 (pC2B k) hu0 hv0 hB)
              . left;dsimp only [blocks] at hs;rw [LocalLayer2.extend_supp,hSR h0 i u bu hu0 hi,hSR h0 j v bv hv0 hj] at hs
                have hlo:∀ l,(chl l).supp (⟨u,hu0⟩,bu) (⟨v,hv0⟩,bv)->((holes hu_h).leftover l).supp ux0 vy0:=fun l hl=>by
                  dsimp only [chl] at hl;rw [m9] at hl;rcases hl with ⟨h',hx',_,hs'⟩
                  have hh':h'=hu_h:=Subtype.ext hx'.symm;subst hh';exact hs'
                rcases hs with hA | hB
                . exact ⟨k,⟨2*k.1,by have h1:=cap.hm;have h2:=k.2;omega⟩,rfl,Or.inl rfl,hlo _ hA⟩
                . exact ⟨k,⟨2*k.1+1,by have h1:=cap.hm;have h2:=k.2;omega⟩,rfl,Or.inr rfl,hlo _ hB⟩
              . by_cases hh:h=hu_h
                . subst hh;exact Or.inr ⟨bh,rfl,hLH hu_h bh i j ⟨ux0.1,by have h1:=ux0.2;omega⟩ ⟨vy0.1,by have h1:=vy0.2;omega⟩ (hSL hu_h.1 i u bu rfl hi) (hSL hu_h.1 j v bv huv.symm hj) hs⟩
                . exact False.elim (hno_h h (fun he=>hh (Subtype.ext he.symm)) bh hs)
            rcases hcls b1 hs1 with ⟨k1,l1,rfl,hl1,hls1⟩ | ⟨bh1,rfl,hls1⟩ <;> rcases hcls b2 hs2 with ⟨k2,l2,rfl,hl2,hls2⟩ | ⟨bh2,rfl,hls2⟩
            . have hk_ne:k1.1≠k2.1:=fun he=>hne (congrArg (fun x=>Sum.inl (Sum.inr (Sum.inr x))) (Fin.ext he))
              have hl_ne:l1≠l2:=fun he=>by have h1:=congrArg Fin.val he;rcases hl1 with _ | _ <;> rcases hl2 with _ | _ <;> omega
              exact (holes hu_h).leftover_disj l1 l2 hl_ne _ _ ⟨hls1,hls2⟩
            . rcases bh2 with k | k
              . dsimp only [holeS] at hls2;exact (holes hu_h).supp_blocks.2.2 (Sum.inl k) l1 ux0 vy0 ⟨hls2,hls1⟩
              . dsimp only [holeS] at hls2;exact (holes hu_h).supp_blocks.2.2 (Sum.inr k) l1 ux0 vy0 ⟨hls2,hls1⟩
            . rcases bh1 with k | k
              . dsimp only [holeS] at hls1;exact (holes hu_h).supp_blocks.2.2 (Sum.inl k) l2 ux0 vy0 ⟨hls1,hls2⟩
              . dsimp only [holeS] at hls1;exact (holes hu_h).supp_blocks.2.2 (Sum.inr k) l2 ux0 vy0 ⟨hls1,hls2⟩
            . rcases bh1 with k1 | k1 <;> rcases bh2 with k2 | k2 <;>
                (dsimp only [holeS] at hls1 hls2;exact (holes hu_h).supp_blocks.1 _ _ (fun h=>hne (congrArg (fun x:BHole hu_h=>(Sum.inr (Sigma.mk hu_h x):B)) h)) _ _ ⟨hls1,hls2⟩)
        . obtain ⟨p1,hp1,hs1'⟩:=hCr b1 i j u v bu bv hi hj huv hs1
          obtain ⟨p2,hp2,hs2'⟩:=hCr b2 i j u v bu bv hi hj huv hs2
          obtain ⟨_,_,hu⟩:=F.edge_cover u v huv
          have hpv:p1.1=p2.1:=(hu p1.1 hp1).trans (hu p2.1 hp2).symm
          have ho:owner b1=owner b2:=p1.2.symm.trans (hpv ▸ p2.2)
          rcases b1 with (k1 | (k1 | k1)) | ⟨h1,bh1⟩ <;> rcases b2 with (k2 | (k2 | k2)) | ⟨h2,bh2⟩
          all_goals try exact False.elim hs1'
          all_goals try exact False.elim hs2'
          all_goals try exact h2.2 ho.symm
          all_goals try exact h1.2 ho
          . have hp:p1=p2:=Subtype.ext hpv;subst hp;cases Sum.inl.inj (hSI (n2:=cap.n2) (Sum.inl k1) (Sum.inl k2) (hf h0 p1).1 hs1' hs2');exact hne rfl
          . have hp:p1=p2:=Subtype.ext hpv;subst hp;exact absurd (hSI (Sum.inl k1) (Sum.inr k2) (hf h0 p1).1 hs1' hs2') (by simp)
          . have hp:p1=p2:=Subtype.ext hpv;subst hp;exact absurd (hSI (Sum.inr k1) (Sum.inl k2) (hf h0 p1).1 hs1' hs2') (by simp)
          . have hp:p1=p2:=Subtype.ext hpv;subst hp;cases Sum.inr.inj (hSI (n1:=cap.n1) (Sum.inr k1) (Sum.inr k2) (hf h0 p1).1 hs1' hs2');exact hne rfl
          . have hh:h1=h2:=Subtype.ext ho;subst hh;have hp:p1=p2:=Subtype.ext hpv;subst hp
            have hbe:=hSI bh1 bh2 (hf h1.1 p1).1 hs1' hs2';exact hne (by subst hbe;rfl)
  . have hsumV:g h0 + ∑ h:H',g h.1=Fintype.card V:=by
      have h1:Fintype.card V=∑ h:H,g h:=by
        rw [Fintype.card_congr (Equiv.sigmaFiberEquiv F.hole).symm,Fintype.card_sigma];exact Finset.sum_congr rfl fun h _=>hg h
      rw [h1,<-Finset.add_sum_erase _ _ (Finset.mem_univ h0)];congr 1
      exact Finset.sum_bij (fun (h:H') _=>h.1) (fun h _=>Finset.mem_erase.mpr ⟨h.2,Finset.mem_univ _⟩)
        (fun _ _ _ _ hab=>Subtype.ext hab) (fun h hh=>⟨⟨h,(Finset.mem_erase.mp hh).1⟩,Finset.mem_univ _,rfl⟩) (fun _ _=>rfl)
    have hsumB:(∑ b:B,Fintype.card (blocks b).idx) =
        (cap.n1+2*cap.n2+2*cap.m2 + ∑ h:H',((holes h).n1+2*(holes h).n2))*N:=by
      dsimp only [B,BCap,BHole];rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sigma]
      simp only [blocks,Fintype.sum_sum_type,LocalLayer1.extend_card,LocalLayer2.extend_card,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      have hsh:(∑ h:H',((holes h).n1*N+(holes h).n2*(2*N)))=(∑ h:H',((holes h).n1+2*(holes h).n2))*N:=by
        rw [Finset.sum_mul];exact Finset.sum_congr rfl fun h _=>by ring
      rw [hsh];ring
    have hhs:(∑ h:H',((holes h).n1+2*(holes h).n2))=∑ h:H',g h.1:=Finset.sum_congr rfl fun h _=>(holes h).hn
    have hcn:=cap.hn;have hcm:=cap.hm
    have htot:cap.n1+2*cap.n2+2*cap.m2 + ∑ h:H',g h.1=Fintype.card V+(c+1)/2:=by omega
    rw [hsumB,hhs,htot,Nat.choose_two_right,Nat.add_sub_cancel]
    have hc2:2*((c+1)/2)=c+1:=by omega
    have hNd:N=2*Fintype.card V+c:=rfl
    have h2:(N+1)*N=2*((Fintype.card V+(c+1)/2)*N):=by nlinarith
    rw [h2,Nat.mul_div_cancel_left _ (by decide)]
end S8Glue
section S8Certs
def G5 (m j:ℕ):Bool:=(m/(2 ^ j)) % 2 == 1
lemma an1 (j:ℕ):G5 0 j=false:=by simp [G5]
lemma s8 {m j k:ℕ} (h0:(m/2 ^ j) % 2=0) :
    G5 (m+2 ^ j) k=(decide (k=j) || G5 m k):=by
  unfold G5
  rcases lt_trichotomy k j with hlt | rfl | hgt
  . have hne:decide (k=j)=false:=decide_eq_false (Nat.ne_of_lt hlt)
    rw [hne,Bool.false_or]
    have hpow:2 ^ j=2 ^ k*(2*2 ^ (j - k - 1)):=by
      rw [<-mul_assoc,<-pow_succ,<-pow_add];congr 1;omega
    rw [hpow,mul_comm (2 ^ k),Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
    have hev:(m/2 ^ k+2*2 ^ (j - k - 1)) % 2=(m/2 ^ k) % 2:=by omega
    rw [hev]
  . simp only [decide_true,Bool.true_or,beq_iff_eq]
    rw [Nat.add_div_right _ (Nat.two_pow_pos k)]
    omega
  . have hne:decide (k=j)=false:=decide_eq_false (Nat.ne_of_gt hgt)
    rw [hne,Bool.false_or]
    have hpow:2 ^ k=2 ^ j*2 ^ (k - j):=by rw [<-pow_add];congr 1;omega
    have hq_lt:(m % 2 ^ k)/2 ^ j < 2 ^ (k - j):=by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j),mul_comm,<-hpow]
      exact Nat.mod_lt m (Nat.two_pow_pos k)
    have hev2:∃ t,2 ^ (k - j)=2*t:=⟨2 ^ (k - j - 1),by rw [<-pow_succ'];congr 1;omega⟩
    rcases hev2 with ⟨t,ht⟩
    have hq_mod:((m % 2 ^ k)/2 ^ j) % 2=0:=by
      have hdiv_eq:m/2 ^ j=2 ^ (k - j)*(m/2 ^ k)+(m % 2 ^ k)/2 ^ j:=by
        rw [<-Nat.mul_add_div (Nat.two_pow_pos j),<-mul_assoc,<-hpow,Nat.div_add_mod]
      rw [hdiv_eq,ht,mul_assoc] at h0;omega
    have hq1:(m % 2 ^ k)/2 ^ j+1 < 2 ^ (k - j):=by omega
    have hrem_lt:m % 2 ^ k+2 ^ j < 2 ^ k:=by
      have hsplit:=Nat.div_add_mod (m % 2 ^ k) (2 ^ j)
      have hrm:=Nat.mod_lt (m % 2 ^ k) (Nat.two_pow_pos j)
      have hmul:((m % 2 ^ k)/2 ^ j+1)*2 ^ j≤(2 ^ (k - j) - 1)*2 ^ j :=
        Nat.mul_le_mul_right _ (by omega)
      have h1:(2 ^ (k - j) - 1)*2 ^ j+2 ^ j=2 ^ k:=by
        rw [<-Nat.add_one_mul,Nat.sub_add_cancel Nat.one_le_two_pow,mul_comm,<-hpow]
      nlinarith
    have hdiv_same:(m+2 ^ j)/2 ^ k=m/2 ^ k:=by
      have h1:m+2 ^ j=2 ^ k*(m/2 ^ k)+(m % 2 ^ k+2 ^ j):=by
        have:=Nat.div_add_mod m (2 ^ k);omega
      rw [h1,Nat.mul_add_div (Nat.two_pow_pos k),Nat.div_eq_of_lt hrem_lt,add_zero]
    rw [hdiv_same]
inductive RTree
  | leaf (m:ℕ)
  | node (a b c c3:RTree)
def RTree.empty:ℕ->RTree
  | 0=>.leaf 0
  | d+1=>let t:=RTree.empty d;.node t t t t
def RTree.wf:ℕ->RTree->Prop
  | 0,.leaf _=>True
  | d+1,.node a b c c3=>a.wf d/\b.wf d/\c.wf d/\c3.wf d
  | _,_=>False
lemma RTree.empty_wf:∀ d,(RTree.empty d).wf d
  | 0=>trivial
  | d+1=>⟨RTree.empty_wf d,RTree.empty_wf d,RTree.empty_wf d,RTree.empty_wf d⟩
def RTree.get:ℕ->ℕ->ℕ->RTree->Bool
  | 0,_,j,.leaf m=>G5 m j
  | 0,_,_,.node _ _ _ _=>false
  | _+1,_,_,.leaf _=>false
  | d+1,i,j,.node a b c c3 =>
    match i % 4 with
    | 0=>RTree.get d (i/4) j a
    | 1=>RTree.get d (i/4) j b
    | 2=>RTree.get d (i/4) j c
    | _=>RTree.get d (i/4) j c3
def RTree.set:ℕ->ℕ->ℕ->RTree->RTree
  | 0,_,j,.leaf m =>
    let p:=2 ^ j
    if (m/p) % 2 == 0 then .leaf (m+p) else .leaf m
  | 0,_,_,t=>t
  | _+1,_,_,.leaf m=>.leaf m
  | d+1,i,j,.node a b c c3 =>
    match i % 4 with
    | 0=>.node (RTree.set d (i/4) j a) b c c3
    | 1=>.node a (RTree.set d (i/4) j b) c c3
    | 2=>.node a b (RTree.set d (i/4) j c) c3
    | _=>.node a b c (RTree.set d (i/4) j c3)
lemma RTree.set_wf {d i j:ℕ} {t:RTree} (hwf:t.wf d):(t.set d i j).wf d:=by
  induction d generalizing i t with
  | zero =>
    cases t with
    | leaf m=>unfold RTree.set;dsimp only;split_ifs <;> trivial
    | node=>cases hwf
  | succ d ih =>
    cases t with
    | leaf=>cases hwf
    | node a b c c3 =>
      rcases hwf with ⟨ha,hb,hc,hd⟩
      unfold RTree.set
      have h4:i % 4=0\/i % 4=1\/i % 4=2\/i % 4=3:=by omega
      rcases h4 with h | h | h | h <;> rw [h]
      . exact ⟨ih ha,hb,hc,hd⟩
      . exact ⟨ha,ih hb,hc,hd⟩
      . exact ⟨ha,hb,ih hc,hd⟩
      . exact ⟨ha,hb,hc,ih hd⟩
lemma RTree.get_set {d i j i' j':ℕ} {t:RTree} (hwf:t.wf d)
    (hi:i < 4 ^ d) (hi':i' < 4 ^ d) :
    (t.set d i j).get d i' j'=(decide (i'=i/\j'=j) || t.get d i' j'):=by
  induction d generalizing i i' t with
  | zero =>
    cases t with
    | node=>cases hwf
    | leaf m =>
      have hi0:i'=i:=by simp at hi hi';omega
      unfold RTree.set
      dsimp only
      split_ifs with h0
      . simp only [RTree.get,s8 (beq_iff_eq.mp h0),hi0,true_and]
      . simp only [RTree.get,hi0,true_and]
        by_cases hj:j'=j
        . subst hj
          have hm1:G5 m j'=true:=by
            unfold G5;simp only [beq_iff_eq] at h0 ⊢;omega
          simp [hm1]
        . simp [hj]
  | succ d ih =>
    cases t with
    | leaf=>cases hwf
    | node a b c c3 =>
      rcases hwf with ⟨ha,hb,hc,hd⟩
      have hqi:i/4 < 4 ^ d:=by rw [pow_succ'] at hi;omega
      have hqi':i' / 4 < 4 ^ d:=by rw [pow_succ'] at hi';omega
      unfold RTree.set
      have h4:i % 4=0\/i % 4=1\/i % 4=2\/i % 4=3:=by omega
      have h4':i' % 4=0\/i' % 4=1\/i' % 4=2\/i' % 4=3:=by omega
      rcases h4 with h | h | h | h <;> rcases h4' with h' | h' | h' | h' <;>
        simp only [h,RTree.get,h']
      all_goals
        first
        | (rw [ih ha hqi hqi'];congr 1;exact decide_eq_decide.mpr (by omega))
        | (rw [ih hb hqi hqi'];congr 1;exact decide_eq_decide.mpr (by omega))
        | (rw [ih hc hqi hqi'];congr 1;exact decide_eq_decide.mpr (by omega))
        | (rw [ih hd hqi hqi'];congr 1;exact decide_eq_decide.mpr (by omega))
        | (have hne:¬ (i'=i/\j'=j):=fun ⟨he,_⟩=>by omega
           rw [decide_eq_false hne,Bool.false_or])
def RTree.setList (t:RTree) (ps:List (ℕ×ℕ)):RTree :=
  ps.foldl (fun acc p=>acc.set 4 p.1 p.2) t
lemma RTree.setList_wf {t:RTree} (hwf:t.wf 4) (ps:List (ℕ×ℕ)) :
    (t.setList ps).wf 4:=by
  unfold RTree.setList
  induction ps generalizing t with
  | nil=>exact hwf
  | cons p tl ih=>exact ih (RTree.set_wf hwf)
lemma RTree.get_setList_mono {t:RTree} (hwf:t.wf 4) (ps:List (ℕ×ℕ))
    (hps:∀ p ∈ ps,p.1 < 256) {i j:ℕ} (hi:i < 256) (hg:t.get 4 i j=true) :
    (t.setList ps).get 4 i j=true:=by
  unfold RTree.setList
  induction ps generalizing t with
  | nil=>exact hg
  | cons p tl ih =>
    apply ih (RTree.set_wf hwf) (fun q hq=>hps q (List.mem_cons_of_mem _ hq))
    rw [RTree.get_set hwf (hps p List.mem_cons_self) hi,hg,Bool.or_true]
lemma RTree.get_setList_mem {t:RTree} (hwf:t.wf 4) {ps:List (ℕ×ℕ)}
    (hps:∀ p ∈ ps,p.1 < 256) {i j:ℕ} (hmem:(i,j) ∈ ps) :
    (t.setList ps).get 4 i j=true:=by
  unfold RTree.setList
  induction ps generalizing t with
  | nil=>cases hmem
  | cons p tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    . apply RTree.get_setList_mono (RTree.set_wf hwf) tl
        (fun q hq=>hps q (List.mem_cons_of_mem _ hq)) (hps _ List.mem_cons_self)
      rw [RTree.get_set hwf (hps _ List.mem_cons_self) (hps _ List.mem_cons_self)]
      simp
    . exact ih (RTree.set_wf hwf) (fun q hq=>hps q (List.mem_cons_of_mem _ hq)) htl
def k8 (t:RTree):List (List (ℕ×ℕ))->Bool
  | []=>true
  | ps :: rest =>
    ps.all (fun p=>decide (p.1 < 256) && !t.get 4 p.1 p.2) &&
    k8 (t.setList ps) rest
lemma x6 {t:RTree} (hwf:t.wf 4) {L:List (List (ℕ×ℕ))}
    (h:k8 t L=true) (a:Fin L.length) {i j:ℕ} (hmem:(i,j) ∈ L[a.1]) :
    i < 256/\t.get 4 i j=false:=by
  induction L generalizing t with
  | nil=>exact Fin.elim0 a
  | cons ps tl ih =>
    unfold k8 at h
    simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a',rfl⟩
    . exact h.1 (i,j) hmem
    . have hps:∀ p ∈ ps,p.1 < 256:=fun p hp=>(h.1 p hp).1
      have hres:=ih (RTree.setList_wf hwf ps) h.2 a' hmem
      refine ⟨hres.1,?_⟩
      by_contra hne
      have htr:t.get 4 i j=true:=by cases hg:t.get 4 i j <;> simp_all
      have htr':=RTree.get_setList_mono hwf ps hps hres.1 htr
      rw [hres.2] at htr';cases htr'
lemma f6 {t:RTree} (hwf:t.wf 4) {L:List (List (ℕ×ℕ))}
    (h:k8 t L=true) (a b:Fin L.length) (hab:a≠b) {i j:ℕ} :
    ¬ ((i,j) ∈ L[a.1]/\(i,j) ∈ L[b.1]):=by
  intro ⟨ha,hb⟩
  induction L generalizing t with
  | nil=>exact Fin.elim0 a
  | cons ps tl ih =>
    unfold k8 at h
    simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
    have hps:∀ p ∈ ps,p.1 < 256:=fun p hp=>(h.1 p hp).1
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a',rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b',rfl⟩
    . exact hab rfl
    . have ht1:=RTree.get_setList_mem hwf hps ha
      have ht2:=(x6 (RTree.setList_wf hwf ps) h.2 b' hb).2
      rw [ht2] at ht1;cases ht1
    . have ht1:=RTree.get_setList_mem hwf hps hb
      have ht2:=(x6 (RTree.setList_wf hwf ps) h.2 a' ha).2
      rw [ht2] at ht1;cases ht1
    . exact ih (RTree.setList_wf hwf ps) h.2 a' b' (fun he=>hab (by rw [he])) ha hb
def A5 (n seen:ℕ):List ℕ->Bool
  | []=>true
  | x :: xs =>
    let p:=2 ^ x
    decide (x < n) && ((seen/p) % 2 == 0) && A5 n (seen+p) xs
def f4 (n:ℕ) (p:List ℕ):Bool :=
  p.length == n && A5 n 0 p
lemma q5 {n:ℕ} {p:List ℕ} (hp:f4 n p=true):p.length=n:=by
  unfold f4 at hp;simp only [Bool.and_eq_true,beq_iff_eq] at hp;exact hp.1
private lemma S7 {n seen:ℕ} {p:List ℕ}
    (h:A5 n seen p=true) :
    (∀ i (hi:i < p.length),p[i] < n/\G5 seen p[i]=false) /\
    (∀ i j (hi:i < p.length) (hj:j < p.length),i≠j->p[i]≠p[j]):=by
  induction p generalizing seen with
  | nil=>exact ⟨fun i hi=>by simp at hi,fun i _ hi=>by simp at hi⟩
  | cons x xs ih =>
    unfold A5 at h
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rcases h with ⟨⟨hxlt,hxseen⟩,htl⟩
    have hxbit:G5 seen x=false:=by
      unfold G5;simp only [beq_eq_false_iff_ne];omega
    obtain ⟨h1,h2⟩:=ih htl
    have htl_ne:∀ j (hj:j < xs.length),xs[j]≠x:=fun j hj heq=>by
      have hb:=(h1 j hj).2
      rw [s8 hxseen,heq] at hb
      simp at hb
    refine ⟨fun i hi=>?_,fun i j hi hj hij=>?_⟩
    . cases i with
      | zero=>exact ⟨hxlt,hxbit⟩
      | succ i' =>
        have h':=h1 i' (by simpa using hi)
        refine ⟨h'.1,?_⟩
        have hb:=h'.2
        rw [s8 hxseen,Bool.or_eq_false_iff] at hb
        exact hb.2
    . cases i with
      | zero =>
        cases j with
        | zero=>exact absurd rfl hij
        | succ j'=>exact (htl_ne j' (by simpa using hj)).symm
      | succ i' =>
        cases j with
        | zero=>exact htl_ne i' (by simpa using hi)
        | succ j'=>exact h2 i' j' (by simpa using hi) (by simpa using hj) (by omega)
noncomputable def g9 (n:ℕ) (p:List ℕ) (hp:f4 n p=true):Fin n ≃ Fin n:=by
  have hlen:=q5 hp
  have hgo:A5 n 0 p=true:=by
    unfold f4 at hp;simp only [Bool.and_eq_true] at hp;exact hp.2
  have hsp:=S7 hgo
  let f:Fin n->Fin n:=fun s=>⟨p[s.1]'(by omega),(hsp.1 s.1 (by omega)).1⟩
  have hinj:Function.Injective f:=fun s t hst=>by
    by_contra hne
    exact hsp.2 s.1 t.1 (by omega) (by omega) (fun h=>hne (Fin.ext h)) (congrArg Fin.val hst)
  exact (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)).symm
lemma v6 {n:ℕ} {p:List ℕ} (hp:f4 n p=true)
    (s:Fin n) (hs:s.1 < p.length):((g9 n p hp).symm s).1=p[s.1]'hs:=by
  unfold g9;simp only [Equiv.symm_symm,Equiv.ofBijective_apply]
lemma k9 {n:ℕ} {p:List ℕ} (hp:f4 n p=true) (i:Fin n)
    (hi:((g9 n p hp) i).1 < p.length):p[((g9 n p hp) i).1]'hi=i.1:=by
  rw [<-v6 hp ((g9 n p hp) i) hi,Equiv.symm_apply_apply]
def f5 {n v r:ℕ} (hvr:v+4*r=n):Fin n ≃ Fin v⊕(Fin r×Fin 4) where
  toFun s :=
    if h:s.1 < v then Sum.inl ⟨s.1,h⟩
    else Sum.inr (⟨(s.1 - v)/4,by omega⟩,⟨(s.1 - v) % 4,by omega⟩)
  invFun x :=
    match x with
    | Sum.inl k=>⟨k.1,by omega⟩
    | Sum.inr (q,t)=>⟨v+4*q.1+t.1,by omega⟩
  left_inv s:=by
    dsimp only;split_ifs with h
    . rfl
    . ext;dsimp only;omega
  right_inv x:=by
    cases x with
    | inl k=>simp [k.2]
    | inr qt =>
      rcases qt with ⟨q,t⟩
      have hnot:¬ (v+4*q.1+t.1 < v):=by omega
      simp only [hnot,↓reduceDIte,Sum.inr.injEq,Prod.mk.injEq,Fin.ext_iff]
      omega
def U2 {g:ℕ} (hg:2 ∣ g):Fin (2*g) ≃ Fin (g/2)×Fin 4 where
  toFun s:=(⟨s.1/4,by omega⟩,⟨s.1 % 4,by omega⟩)
  invFun qt:=⟨4*qt.1.1+qt.2.1,by omega⟩
  left_inv s:=Fin.ext (by dsimp only;omega)
  right_inv qt:=by
    rcases qt with ⟨q,t⟩
    simp only [Prod.mk.injEq,Fin.ext_iff]
    omega
def v7 (a b:ℕ):Bool :=
  (a < 2 && 2≤ b && b < 4) || (2≤ a && a < 4 && b < 2)
lemma F3 (a b:Fin 4):v7 a.1 b.1=true↔m8 a b:=by
  fin_cases a <;> fin_cases b <;> simp [v7,m8]
noncomputable def P2 {g:ℕ} (hg:2 ∣ g) (p:List ℕ) (hp:f4 (2*g) p=true) :
    C4Factor (Fin (2*g)) (g/2) :=
  { equiv:=(g9 (2*g) p hp).trans (U2 hg) }
def j3 (M:ℕ) (usedPos:List ℕ):List (ℤ×ℤ) :=
  let avail:=((List.range M).map (· + 1)).filter fun k=>!(usedPos.contains k)
  let rec go:List ℕ->List (ℤ×ℤ)
    | a :: b :: rest=>((a:ℤ),(b:ℤ)) :: go rest
    | _=>[]
  go avail
def w1 (v:ℕ) (gFreq:Fin v->ℤ) (c4loc:List (ℤ×ℤ)):List ℤ :=
  ((List.range v).attach.map fun ⟨k,hk⟩=>gFreq ⟨k,List.mem_range.mp hk⟩) ++
  (c4loc.flatMap fun p=>[p.1,-p.1,p.2,-p.2])
def D6 (M seen:ℕ):List ℤ->Bool
  | []=>true
  | z :: zs =>
    let p:=2 ^ (z+(M:ℤ)).toNat
    decide (-(M:ℤ)≤ z/\z≤(M:ℤ)) && ((seen/p) % 2 == 0) &&
    D6 M (seen+p) zs
def M4 (M:ℕ) (allF:List ℤ):Bool :=
  allF.length == 2*M+1 && D6 M 0 allF
def m6 (M v r:ℕ) (gFreq:Fin v->ℤ) (c4loc:List (ℤ×ℤ)):Bool :=
  c4loc.length == r && M4 M (w1 v gFreq c4loc)
private lemma R2 {M seen:ℕ} {zs:List ℤ} (h:D6 M seen zs=true) :
    (∀ z ∈ zs,(-(M:ℤ)≤ z/\z≤(M:ℤ))/\G5 seen (z+(M:ℤ)).toNat=false) /\
    zs.Nodup:=by
  induction zs generalizing seen with
  | nil=>exact ⟨(fun _ hz=>by cases hz),List.nodup_nil⟩
  | cons z tl ih =>
    unfold D6 at h
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rcases h with ⟨⟨hbnd,hseen⟩,htl⟩
    have hzbit:G5 seen (z+(M:ℤ)).toNat=false:=by
      unfold G5;simp only [beq_eq_false_iff_ne];omega
    obtain ⟨h1,h2⟩:=ih htl
    refine ⟨fun w hw=>?_,List.nodup_cons.mpr ⟨?_,h2⟩⟩
    . rcases List.mem_cons.mp hw with rfl | hmem
      . exact ⟨hbnd,hzbit⟩
      . have hw':=h1 w hmem
        refine ⟨hw'.1,?_⟩
        have hb:=hw'.2
        rw [s8 hseen,Bool.or_eq_false_iff] at hb
        exact hb.2
    . intro hmem
      have hb:=(h1 z hmem).2
      rw [s8 hseen] at hb
      simp at hb
private lemma n5 {M v r:ℕ} (hvr:v+4*r=2*M+1)
    (gFreq:Fin v->ℤ) (c4loc:List (ℤ×ℤ)) (hf:m6 M v r gFreq c4loc=true) :
    let c4f:Fin r->ℤ×ℤ:=fun q=>c4loc.getD q.1 (0,0)
    Function.Injective (a5 gFreq c4f) /\
    (∀ y,-(M:ℤ)≤ a5 gFreq c4f y/\a5 gFreq c4f y≤(M:ℤ)):=by
  unfold m6 M4 at hf
  simp only [Bool.and_eq_true,beq_iff_eq] at hf
  rcases hf with ⟨hlen,htot,hgo⟩
  obtain ⟨hbnd,hnodup⟩:=R2 hgo
  let c4f:Fin r->ℤ×ℤ:=fun q=>c4loc.getD q.1 (0,0)
  have hval:∀ (y:Fin v⊕(Fin r×Fin 4)),
      (w1 v gFreq c4loc)[(f5 hvr).symm y |>.1]'(by rw [htot];exact ((f5 hvr).symm y).2) =
      a5 gFreq c4f y:=by
    intro y
    cases y with
    | inl k =>
      simp only [w1,f5,Equiv.coe_fn_symm_mk,a5]
      rw [List.getElem_append_left (by simp [k.2])]
      simp [List.getElem_map]
    | inr qt =>
      rcases qt with ⟨q,t⟩
      simp only [w1,f5,Equiv.coe_fn_symm_mk,a5]
      rw [List.getElem_append_right (by simp;omega)]
      have hidx:v+4*q.1+t.1 - ((List.range v).attach.map fun x=>gFreq ⟨x.1,List.mem_range.mp x.2⟩).length=4*q.1+t.1:=by
        simp;omega
      simp only [hidx]
      have hflat:∀ (L:List (ℤ×ℤ)) (q0:ℕ) (t0:ℕ) (hq:q0 < L.length) (ht:t0 < 4)
          (hbd:4*q0+t0 < (L.flatMap fun p=>[p.1,-p.1,p.2,-p.2]).length),
          (L.flatMap fun p=>[p.1,-p.1,p.2,-p.2])[4*q0+t0]'hbd =
          match t0 with | 0=>(L.getD q0 (0,0)).1 | 1=>-(L.getD q0 (0,0)).1 | 2=>(L.getD q0 (0,0)).2 | _=>-(L.getD q0 (0,0)).2:=by
        intro L
        induction L with
        | nil=>intro _ _ hq;simp at hq
        | cons hd tl ih =>
          intro q0 t0 hq ht hbd
          cases q0 with
          | zero =>
            simp only [Nat.mul_zero,zero_add,List.flatMap_cons,List.getD_cons_zero]
            interval_cases t0 <;> rfl
          | succ q' =>
            simp only [List.flatMap_cons,List.getD_cons_succ]
            rw [List.getElem_append_right (by simp;omega)]
            have hsub:4*(q' + 1)+t0 - ([hd.1,-hd.1,hd.2,-hd.2]:List ℤ).length=4*q' + t0:=by simp;omega
            simp only [hsub]
            exact ih q' t0 (by simpa using hq) ht _
      have hqlt:q.1 < c4loc.length:=by rw [hlen];exact q.2
      rw [hflat c4loc q.1 t.1 hqlt t.2 _]
  constructor
  . intro y1 y2 heq
    have h1:=hval y1;have h2:=hval y2
    rw [heq] at h1
    have hi:=(List.nodup_iff_injective_getElem.mp hnodup)
      (a₁:=⟨((f5 hvr).symm y1).1,by rw [htot];exact ((f5 hvr).symm y1).2⟩)
      (a₂:=⟨((f5 hvr).symm y2).1,by rw [htot];exact ((f5 hvr).symm y2).2⟩)
      (h1.trans h2.symm)
    have hval_eq:((f5 hvr).symm y1).1=((f5 hvr).symm y2).1:=by
      simpa using congrArg (fun z:Fin (w1 v gFreq c4loc).length=>z.1) hi
    exact (f5 hvr).symm.injective (Fin.ext hval_eq)
  . intro y
    have hmem:a5 gFreq c4f y ∈ w1 v gFreq c4loc:=by
      rw [<-hval y];exact List.getElem_mem _
    exact (hbnd _ hmem).1
def G6 (v:ℕ) (pA pB:List ℕ):Bool :=
  (List.range v).all fun k=>pA.getD k 0 == pB.getD k 0
def u8:List ℕ->List (ℕ×ℕ)
  | x0 :: x1 :: x2 :: x3 :: rest =>
      (x0,x2) :: (x0,x3) :: (x1,x2) :: (x1,x3) ::
      (x2,x0) :: (x2,x1) :: (x3,x0) :: (x3,x1) :: u8 rest
  | _=>[]
lemma G7 {L:List ℕ} (h4:4 ∣ L.length) {a b:ℕ} (ha:a < L.length) (hb:b < L.length)
    (hdiv:a/4=b/4) (hsup:v7 (a % 4) (b % 4)=true) :
    (L[a]'ha,L[b]'hb) ∈ u8 L:=by
  match L with
  | []=>simp at ha
  | [_]=>simp at h4
  | [_,_]=>simp at h4
  | [_,_,_]=>simp at h4
  | x0 :: x1 :: x2 :: x3 :: rest =>
    by_cases hlt:a < 4
    . have hb4:b < 4:=by omega
      simp only [Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt hb4,v7] at hsup
      unfold u8
      interval_cases a <;> interval_cases b <;> simp at hsup ⊢
    . have hbge:4≤ b:=by omega
      have ha':a - 4 < rest.length:=by simp at ha;omega
      have hb':b - 4 < rest.length:=by simp at hb;omega
      have h4':4 ∣ rest.length:=by
        rcases h4 with ⟨q,hq⟩;simp at hq;exact ⟨q - 1,by omega⟩
      have hsub:=G7 h4' ha' hb' (by omega) (by
        have h1:(a - 4) % 4=a % 4:=by omega
        have h2:(b - 4) % 4=b % 4:=by omega
        rw [h1,h2];exact hsup)
      have hga:(x0 :: x1 :: x2 :: x3 :: rest)[a]'ha=rest[a - 4]'ha':=by
        rcases a with _ | _ | _ | _ | a' <;> first | omega | rfl
      have hgb:(x0 :: x1 :: x2 :: x3 :: rest)[b]'hb=rest[b - 4]'hb':=by
        rcases b with _ | _ | _ | _ | b' <;> first | omega | rfl
      rw [hga,hgb]
      unfold u8
      simp [hsub]
lemma p8 {g:ℕ} (hg:2 ∣ g) (p:List ℕ) (hp:f4 (2*g) p=true)
    (i j:Fin (2*g)) (hs:(P2 hg p hp).supp i j) :
    (i.1,j.1) ∈ u8 p:=by
  have hplen:=q5 hp
  unfold C4Factor.supp P2 U2 at hs
  simp only [Equiv.trans_apply,Equiv.coe_fn_mk,Fin.ext_iff] at hs
  set si:=g9 (2*g) p hp i
  set sj:=g9 (2*g) p hp j
  have hpi:p[si.1]'(by omega)=i.1:=k9 hp i (by omega)
  have hpj:p[sj.1]'(by omega)=j.1:=k9 hp j (by omega)
  have h4:4 ∣ p.length:=by rcases hg with ⟨q,rfl⟩;exact ⟨q,by omega⟩
  have hsup:v7 (si.1 % 4) (sj.1 % 4)=true :=
    (F3 ⟨si.1 % 4,by omega⟩ ⟨sj.1 % 4,by omega⟩).mpr hs.2
  have hmem:=G7 h4 (by omega:si.1 < p.length) (by omega:sj.1 < p.length) hs.1 hsup
  rwa [hpi,hpj] at hmem
private lemma A6 {n v r:ℕ} (hvr:v+4*r=n) (p:List ℕ) (hp:f4 n p=true)
    (i j:Fin n)
    (hs:match ((g9 n p hp).trans (f5 hvr)) i,((g9 n p hp).trans (f5 hvr)) j with
      | Sum.inr (p,a),Sum.inr (q,b)=>p=q/\m8 a b
      | _,_=>False) :
    (i.1,j.1) ∈ u8 (p.drop v):=by
  have hplen:=q5 hp
  set si:=g9 n p hp i
  set sj:=g9 n p hp j
  have hpi:p[si.1]'(by omega)=i.1:=k9 hp i (by omega)
  have hpj:p[sj.1]'(by omega)=j.1:=k9 hp j (by omega)
  unfold f5 at hs
  simp only [Equiv.trans_apply,Equiv.coe_fn_mk] at hs
  by_cases hi:si.1 < v
  . rw [dif_pos hi] at hs;exact False.elim hs
  . by_cases hj:sj.1 < v
    . rw [dif_neg hi,dif_pos hj] at hs;exact False.elim hs
    . rw [dif_neg hi,dif_neg hj] at hs
      dsimp only at hs
      have hdiv:(si.1 - v)/4=(sj.1 - v)/4:=congrArg Fin.val hs.1
      have hsup:v7 ((si.1 - v) % 4) ((sj.1 - v) % 4)=true :=
        (F3 ⟨(si.1 - v) % 4,by omega⟩ ⟨(sj.1 - v) % 4,by omega⟩).mpr hs.2
      have ha:si.1 - v < (p.drop v).length:=by simp [hplen];omega
      have hb:sj.1 - v < (p.drop v).length:=by simp [hplen];omega
      have h4:4 ∣ (p.drop v).length:=⟨r,by simp [hplen];omega⟩
      have hmem:=G7 h4 ha hb hdiv hsup
      have hda:(p.drop v)[si.1 - v]'ha=i.1:=by
        rw [List.getElem_drop]
        calc p[v+(si.1 - v)]=p[si.1]'(by omega):=by congr 1;omega
          _=i.1:=hpi
      have hdb:(p.drop v)[sj.1 - v]'hb=j.1:=by
        rw [List.getElem_drop]
        calc p[v+(sj.1 - v)]=p[sj.1]'(by omega):=by congr 1;omega
          _=j.1:=hpj
      rwa [hda,hdb] at hmem
def M5 (_n v:ℕ) (pA pB:List ℕ):Bool :=
  k8 (RTree.empty 4) [u8 (pA.drop v),u8 (pB.drop v)]
noncomputable def O2 {M v:ℕ}
    (gadget:∀ N:ℕ,OneLayerGadget N v)
    (gSupp:Fin v->Fin v->Bool)
    (hgSupp:∀ N i j,(gadget N).supp i j↔gSupp i j=true)
    (hfreq_const:∀ N1 N2 k,(gadget N1).freq k=(gadget N2).freq k)
    (r:ℕ) (hvr:v+4*r=2*M+1)
    (p:List ℕ) (c4loc:List (ℤ×ℤ))
    (hp:f4 (2*M+1) p=true)
    (hf:m6 M v r (gadget 1).freq c4loc=true) :
    LocalLayer1 M where
  v:=v
  r:=r
  hvr:=hvr
  gadget:=gadget
  hsupp_const:=fun N1 N2 i j=>by rw [hgSupp N1,hgSupp N2]
  hfreq_const:=hfreq_const
  c4loc:=fun q=>c4loc.getD q.1 (0,0)
  eloc:=(g9 (2*M+1) p hp).trans (f5 hvr)
  hinj:=(n5 hvr _ c4loc hf).1
  hbnd:=(n5 hvr _ c4loc hf).2
noncomputable def O3 {M v:ℕ}
    (gadget:∀ N:ℕ,TwoLayerGadget N v)
    (gSuppA gSuppB:Fin v->Fin v->Bool)
    (hgSuppA:∀ N i j,(gadget N).suppA i j↔gSuppA i j=true)
    (hgSuppB:∀ N i j,(gadget N).suppB i j↔gSuppB i j=true)
    (hfreqA_const:∀ N1 N2 k,(gadget N1).freqA k=(gadget N2).freqA k)
    (hfreqB_const:∀ N1 N2 k,(gadget N1).freqB k=(gadget N2).freqB k)
    (r:ℕ) (hvr:v+4*r=2*M+1)
    (pA pB:List ℕ) (c4A c4B:List (ℤ×ℤ))
    (hpA:f4 (2*M+1) pA=true)
    (hpB:f4 (2*M+1) pB=true)
    (hcore:G6 v pA pB=true)
    (hdisj:M5 (2*M+1) v pA pB=true)
    (hfA:m6 M v r (gadget 1).freqA c4A=true)
    (hfB:m6 M v r (gadget 1).freqB c4B=true) :
    LocalLayer2 M where
  v:=v
  r:=r
  hvr:=hvr
  gadget:=gadget
  hsuppA_const:=fun N1 N2 i j=>by rw [hgSuppA N1,hgSuppA N2]
  hsuppB_const:=fun N1 N2 i j=>by rw [hgSuppB N1,hgSuppB N2]
  hfreqA_const:=hfreqA_const
  hfreqB_const:=hfreqB_const
  c4locA:=fun q=>c4A.getD q.1 (0,0)
  c4locB:=fun q=>c4B.getD q.1 (0,0)
  eA:=(g9 (2*M+1) pA hpA).trans (f5 hvr)
  eB:=(g9 (2*M+1) pB hpB).trans (f5 hvr)
  he_core:=fun k=>by
    unfold G6 at hcore
    simp only [List.all_eq_true,List.mem_range,beq_iff_eq] at hcore
    have hk:=hcore k.1 k.2
    have hlenA:=q5 hpA
    have hlenB:=q5 hpB
    apply Fin.ext
    simp only [Equiv.symm_trans_apply,f5,Equiv.coe_fn_symm_mk]
    rw [v6 hpA ⟨k.1,by omega⟩ (by omega),
        v6 hpB ⟨k.1,by omega⟩ (by omega)]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega:k.1 < pA.length),
      List.getElem?_eq_getElem (by omega:k.1 < pB.length),Option.getD_some] at hk
    exact hk
  hdisj_c4:=fun i j hA hB =>
    f6 (RTree.empty_wf 4) hdisj ⟨0,by simp⟩ ⟨1,by simp⟩ (by simp)
      ⟨A6 hvr pA hpA i j hA,A6 hvr pB hpB i j hB⟩
  hinjA:=(n5 hvr _ c4A hfA).1
  hbndA:=(n5 hvr _ c4A hfA).2
  hinjB:=(n5 hvr _ c4B hfB).1
  hbndB:=(n5 hvr _ c4B hfB).2
end S8Certs
section S8Templates
def u5 (V H:ℕ) (hole:Fin V->Fin H) (mate:Fin V->Fin V->Fin V):Bool :=
  (List.finRange V).all fun p =>
    ((List.finRange V).all fun v =>
      (mate p (mate p v) == v) &&
      (if hole v == hole p then mate p v == v
       else hole (mate p v) != hole v)) &&
    ((List.finRange V).all fun u =>
      if hole p != hole u then
        ((List.finRange V).filter fun q=>mate q p == u).length == 1
      else true)
def X4 (V H:ℕ) (hole:Fin V->Fin H) (mate:Fin V->Fin V->Fin V)
    (hchk:u5 V H hole mate=true):MatchingFrame (Fin V) (Fin H) where
  hole:=hole
  mate:=mate
  mate_invol p v:=by
    unfold u5 at hchk
    simp only [List.all_eq_true,List.mem_finRange,true_implies,Bool.and_eq_true,beq_iff_eq] at hchk
    exact ((hchk p).1 v).1
  mate_fix_hole p v hv:=by
    unfold u5 at hchk
    simp only [List.all_eq_true,List.mem_finRange,true_implies,Bool.and_eq_true] at hchk
    have h:=((hchk p).1 v).2
    rw [if_pos (beq_iff_eq.mpr hv)] at h
    exact beq_iff_eq.mp h
  mate_cross p v hv:=by
    unfold u5 at hchk
    simp only [List.all_eq_true,List.mem_finRange,true_implies,Bool.and_eq_true] at hchk
    have h:=((hchk p).1 v).2
    rw [if_neg (by simpa [beq_iff_eq] using hv)] at h
    exact bne_iff_ne.mp h
  edge_cover u v huv:=by
    unfold u5 at hchk
    simp only [List.all_eq_true,List.mem_finRange,true_implies,Bool.and_eq_true] at hchk
    have h:=(hchk u).2 v
    rw [if_pos (by simpa [bne_iff_ne] using huv)] at h
    rw [beq_iff_eq] at h
    rcases List.length_eq_one_iff.mp h with ⟨q,hq⟩
    have hmem:q ∈ (List.finRange V).filter fun q=>mate q u == v:=by rw [hq];simp
    have hqeq:mate q u=v:=beq_iff_eq.mp (List.mem_filter.mp hmem).2
    refine ⟨q,hqeq,fun q' hq'=>?_⟩
    have hmem':q' ∈ (List.finRange V).filter fun q=>mate q u == v :=
      List.mem_filter.mpr ⟨List.mem_finRange q',beq_iff_eq.mpr hq'⟩
    rw [hq,List.mem_singleton] at hmem'
    exact hmem'
def b9 (H stride s:ℕ) (p:List ℕ):List ℕ :=
  p.map fun v=>if v < H then (v+s*stride) % H else v
def X5 (c:ℕ):ℕ :=
  if c == 0 then 0 else 1+((c - 1)/3)*3+((c - 1) % 3+1) % 3
def ao7 (a b v:ℕ):ℕ :=
  let c0:=v/7
  let x0:=(v % 7+b) % 7
  match a with
  | 0=>c0*7+x0
  | 1=>X5 c0*7+(2*x0) % 7
  | _=>X5 (X5 c0)*7+(4*x0) % 7
def I3 (a b:ℕ) (p:List ℕ):List ℕ:=p.map (ao7 a b)
def Z0 (v:ℕ) (gSupp:Fin v->Fin v->Bool) (p:List ℕ):List (ℕ×ℕ) :=
  (List.finRange v).flatMap fun a =>
    ((List.finRange v).filter fun b=>gSupp a b).map fun b =>
      (p.getD a.1 0,p.getD b.1 0)
def F4 (v:ℕ) (gSupp:Fin v->Fin v->Bool) (p:List ℕ):List (ℕ×ℕ) :=
  Z0 v gSupp p ++ u8 (p.drop v)
private lemma l6 {n v r:ℕ} (hvr:v+4*r=n)
    (gSupp:Fin v->Fin v->Bool) (p:List ℕ) (hp:f4 n p=true) (i j:Fin n)
    (hs:a8 (fun a b=>gSupp a b=true)
      (((g9 n p hp).trans (f5 hvr)) i)
      (((g9 n p hp).trans (f5 hvr)) j)) :
    (i.1,j.1) ∈ F4 v gSupp p:=by
  have hplen:=q5 hp
  set si:=g9 n p hp i
  set sj:=g9 n p hp j
  have hpi:p[si.1]'(by omega)=i.1:=k9 hp i (by omega)
  have hpj:p[sj.1]'(by omega)=j.1:=k9 hp j (by omega)
  unfold a8 f5 at hs
  simp only [Equiv.trans_apply,Equiv.coe_fn_mk] at hs
  unfold F4
  rw [List.mem_append]
  by_cases hi:si.1 < v
  . by_cases hj:sj.1 < v
    . left
      rw [dif_pos hi,dif_pos hj] at hs
      unfold Z0
      rw [List.mem_flatMap]
      refine ⟨⟨si.1,hi⟩,List.mem_finRange _,?_⟩
      rw [List.mem_map]
      refine ⟨⟨sj.1,hj⟩,List.mem_filter.mpr ⟨List.mem_finRange _,hs⟩,?_⟩
      simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega:si.1 < p.length),
        List.getElem?_eq_getElem (by omega:sj.1 < p.length),Option.getD_some,hpi,hpj]
    . rw [dif_pos hi,dif_neg hj] at hs;exact False.elim hs
  . by_cases hj:sj.1 < v
    . rw [dif_neg hi,dif_pos hj] at hs;exact False.elim hs
    . right
      rw [dif_neg hi,dif_neg hj] at hs
      dsimp only at hs
      have hdiv:(si.1 - v)/4=(sj.1 - v)/4:=congrArg Fin.val hs.1
      have hsup:v7 ((si.1 - v) % 4) ((sj.1 - v) % 4)=true :=
        (F3 ⟨(si.1 - v) % 4,by omega⟩ ⟨(sj.1 - v) % 4,by omega⟩).mpr hs.2
      have ha:si.1 - v < (p.drop v).length:=by simp [hplen];omega
      have hb:sj.1 - v < (p.drop v).length:=by simp [hplen];omega
      have h4d:4 ∣ (p.drop v).length:=⟨r,by simp [hplen];omega⟩
      have hmem:=G7 h4d ha hb hdiv hsup
      have hda:(p.drop v)[si.1 - v]'ha=i.1:=by
        rw [List.getElem_drop]
        calc p[v+(si.1 - v)]=p[si.1]'(by omega):=by congr 1;omega
          _=i.1:=hpi
      have hdb:(p.drop v)[sj.1 - v]'hb=j.1:=by
        rw [List.getElem_drop]
        calc p[v+(sj.1 - v)]=p[sj.1]'(by omega):=by congr 1;omega
          _=j.1:=hpj
      rwa [hda,hdb] at hmem
def C2:ℕ->ℕ
  | 0=>3
  | _+1=>7
def o1:ℕ->ℕ
  | 0=>11
  | 1=>15
  | 2=>7
  | 3=>11
  | _+4=>15
def v8:(k:ℕ)->Fin (C2 k)->Fin (C2 k)->Bool
  | 0=>fun i j=>decide (i=j)
  | _+1=>fun i j=>decide (i=j)
def A7:(k:ℕ)->Fin (o1 k)->Fin (o1 k)->Bool
  | 0=>G2
  | 1=>A3
  | 2=>n8
  | 3=>r9
  | _+4=>A3
def A8:(k:ℕ)->Fin (o1 k)->Fin (o1 k)->Bool
  | 0=>G3
  | 1=>A4
  | 2=>n9
  | 3=>s4
  | _+4=>A4
def aj5:(k:ℕ)->Fin (C2 k)->ℤ
  | 0=>fun x=>match x.1 with | 0=>0 | 1=>1 | _=>-1
  | _+1=>fun x=>match x.1 with | 0=>0 | 1=>1 | 2=>-1 | 3=>2 | 4=>-2 | 5=>3 | _=>-3
def ag0:(k:ℕ)->Fin (o1 k)->ℤ
  | 0=>fun x=>match x.1 with
      | 0=>0 | 1=>2 | 2=>-2 | 3=>3 | 4=>-3 | 5=>4 | 6=>-4
      | 7=>5 | 8=>-5 | 9=>7 | _=>-7
  | 2=>fun x=>match x.1 with
      | 0=>0 | 1=>2 | 2=>-2 | 3=>3 | 4=>-3 | 5=>4 | _=>-4
  | 3=>fun x=>match x.1 with
      | 0=>0 | 1=>2 | 2=>-2 | 3=>4 | 4=>-4 | 5=>8 | 6=>-8
      | 7=>9 | 8=>-9 | 9=>14 | _=>-14
  | 1=>fun x=>match x.1 with
      | 0=>0 | 1=>2 | 2=>-2 | 3=>4 | 4=>-4 | 5=>8 | 6=>-8
      | 7=>12 | 8=>-12 | 9=>14 | 10=>-14 | 11=>17 | 12=>-17 | 13=>20 | _=>-20
  | _+4=>fun x=>match x.1 with
      | 0=>0 | 1=>2 | 2=>-2 | 3=>4 | 4=>-4 | 5=>8 | 6=>-8
      | 7=>12 | 8=>-12 | 9=>14 | 10=>-14 | 11=>17 | 12=>-17 | 13=>20 | _=>-20
def ag1:(k:ℕ)->Fin (o1 k)->ℤ
  | 0=>fun x=>match x.1 with
      | 0=>0 | 1=>2 | 2=>-2 | 3=>3 | 4=>-3 | 5=>4 | 6=>-4
      | 7=>5 | 8=>-5 | 9=>7 | _=>-7
  | 2=>fun x=>match x.1 with
      | 0=>0 | 1=>1 | 2=>-1 | 3=>2 | 4=>-2 | 5=>4 | _=>-4
  | 3=>fun x=>match x.1 with
      | 0=>0 | 1=>2 | 2=>-2 | 3=>4 | 4=>-4 | 5=>5 | 6=>-5
      | 7=>6 | 8=>-6 | 9=>14 | _=>-14
  | 1=>fun x=>match x.1 with
      | 0=>0 | 1=>2 | 2=>-2 | 3=>3 | 4=>-3 | 5=>4 | 6=>-4
      | 7=>6 | 8=>-6 | 9=>8 | 10=>-8 | 11=>14 | 12=>-14 | 13=>20 | _=>-20
  | _+4=>fun x=>match x.1 with
      | 0=>0 | 1=>2 | 2=>-2 | 3=>3 | 4=>-3 | 5=>4 | 6=>-4
      | 7=>6 | 8=>-6 | 9=>8 | 10=>-8 | 11=>14 | 12=>-14 | 13=>20 | _=>-20
def S8:ℕ->List ℕ
  | 0=>[1]
  | _+1=>[1,2,3]
def P3:ℕ->List ℕ
  | 0=>[2,3,4,5,7]
  | 2=>[2,3,4]
  | 3=>[2,4,8,9,14]
  | 1 | _+4=>[2,4,8,12,14,17,20]
def P4:ℕ->List ℕ
  | 0=>[2,3,4,5,7]
  | 2=>[1,2,4]
  | 3=>[2,4,5,6,14]
  | 1 | _+4=>[2,3,4,6,8,14,20]
noncomputable def F5:(k n:ℕ)->OneLayerGadget n (C2 k)
  | 0,n=>T9 n
  | _+1,n=>U1 n
noncomputable def x7:(k n:ℕ)->TwoLayerGadget n (o1 k)
  | 0,n=>ah5 n
  | 1,n=>ac3 n
  | 2,n=>ah6 n
  | 3,n=>ah7 n
  | _+4,n=>ac3 n
lemma X6:∀ (k n:ℕ) (i j:Fin (C2 k)),
    (F5 k n).supp i j↔v8 k i j=true
  | 0,_,_,_=>by simp [F5,v8,T9,G1];exact Iff.rfl
  | _+1,_,_,_=>by simp [F5,v8,U1,G1];exact Iff.rfl
lemma S9:∀ (k n:ℕ),(F5 k n).freq=aj5 k
  | 0,_=>rfl
  | _+1,_=>rfl
lemma U3:∀ (k n:ℕ) (i j:Fin (o1 k)),
    (x7 k n).suppA i j↔A7 k i j=true
  | 0,_,_,_ | 1,_,_,_ | 2,_,_,_ | 3,_,_,_ | _+4,_,_,_=>Iff.rfl
lemma U4:∀ (k n:ℕ) (i j:Fin (o1 k)),
    (x7 k n).suppB i j↔A8 k i j=true
  | 0,_,_,_ | 1,_,_,_ | 2,_,_,_ | 3,_,_,_ | _+4,_,_,_=>Iff.rfl
lemma P5:∀ (k n:ℕ),(x7 k n).freqA=ag0 k
  | 0,_ | 1,_ | 2,_ | 3,_ | _+4,_=>rfl
lemma P6:∀ (k n:ℕ),(x7 k n).freqB=ag1 k
  | 0,_ | 1,_ | 2,_ | 3,_ | _+4,_=>rfl
def j5 (M:ℕ) (sp:ℕ×List ℕ):Bool :=
  let v:=C2 sp.1
  let n:=2*M+1
  let r:=(n - v)/4
  (v+4*r == n) &&
  f4 n sp.2 &&
  m6 M v r (aj5 sp.1) (j3 M (S8 sp.1))
def g6 (M:ℕ) (sp:ℕ×List ℕ×List ℕ):Bool :=
  let v:=o1 sp.1
  let n:=2*M+1
  let r:=(n - v)/4
  (v+4*r == n) &&
  f4 n sp.2.1 &&
  f4 n sp.2.2 &&
  G6 v sp.2.1 sp.2.2 &&
  M5 n v sp.2.1 sp.2.2 &&
  m6 M v r (ag0 sp.1) (j3 M (P3 sp.1)) &&
  m6 M v r (ag1 sp.1) (j3 M (P4 sp.1))
def g2 (sp:ℕ×List ℕ):List (ℕ×ℕ) :=
  F4 (C2 sp.1) (v8 sp.1) sp.2
def g3 (sp:ℕ×List ℕ×List ℕ):List (ℕ×ℕ) :=
  F4 (o1 sp.1) (A7 sp.1) sp.2.1 ++
  F4 (o1 sp.1) (A8 sp.1) sp.2.2
private lemma y6 {M:ℕ} {sp:ℕ×List ℕ} (h:j5 M sp=true) :
    (C2 sp.1+4*((2*M+1 - C2 sp.1)/4)=2*M+1) /\
    f4 (2*M+1) sp.2=true /\
    m6 M (C2 sp.1) ((2*M+1 - C2 sp.1)/4)
      (F5 sp.1 1).freq (j3 M (S8 sp.1))=true:=by
  unfold j5 at h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  rw [S9]
  exact ⟨h.1.1,h.1.2,h.2⟩
private lemma y7 {M:ℕ} {sp:ℕ×List ℕ×List ℕ} (h:g6 M sp=true) :
    (o1 sp.1+4*((2*M+1 - o1 sp.1)/4)=2*M+1) /\
    f4 (2*M+1) sp.2.1=true /\
    f4 (2*M+1) sp.2.2=true /\
    G6 (o1 sp.1) sp.2.1 sp.2.2=true /\
    M5 (2*M+1) (o1 sp.1) sp.2.1 sp.2.2=true /\
    m6 M (o1 sp.1) ((2*M+1 - o1 sp.1)/4)
      (x7 sp.1 1).freqA (j3 M (P3 sp.1))=true /\
    m6 M (o1 sp.1) ((2*M+1 - o1 sp.1)/4)
      (x7 sp.1 1).freqB (j3 M (P4 sp.1))=true:=by
  unfold g6 at h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  rw [P5,P6]
  exact ⟨h.1.1.1.1.1.1,h.1.1.1.1.1.2,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩
noncomputable def G8 (M:ℕ) (sp:ℕ×List ℕ) (h:j5 M sp=true) :
    LocalLayer1 M :=
  have h':=y6 h
  O2 (F5 sp.1) (v8 sp.1) (X6 sp.1)
    (fun _ _ _=>by rw [S9,S9])
    ((2*M+1 - C2 sp.1)/4) h'.1 sp.2 (j3 M (S8 sp.1))
    h'.2.1 h'.2.2
private lemma n6 {M:ℕ} {sp:ℕ×List ℕ} (h:j5 M sp=true)
    (i j:Fin (2*M+1)) (hs:(G8 M sp h).supp i j) :
    (i.1,j.1) ∈ g2 sp:=by
  have h':=y6 h
  unfold G8 LocalLayer1.supp O2 at hs
  have h1:(F5 sp.1 1).supp=fun a b=>v8 sp.1 a b=true :=
    funext fun a=>funext fun b=>propext (X6 sp.1 1 a b)
  dsimp only at hs
  rw [h1] at hs
  exact l6 h'.1 (v8 sp.1) sp.2 h'.2.1 i j hs
noncomputable def A9 (M:ℕ) (sp:ℕ×List ℕ×List ℕ) (h:g6 M sp=true) :
    LocalLayer2 M :=
  have h':=y7 h
  O3 (x7 sp.1) (A7 sp.1) (A8 sp.1)
    (U3 sp.1) (U4 sp.1)
    (fun _ _ _=>by rw [P5,P5])
    (fun _ _ _=>by rw [P6,P6])
    ((2*M+1 - o1 sp.1)/4) h'.1 sp.2.1 sp.2.2
    (j3 M (P3 sp.1))
    (j3 M (P4 sp.1))
    h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.1 h'.2.2.2.2.2.1 h'.2.2.2.2.2.2
private lemma j6 {M:ℕ} {sp:ℕ×List ℕ×List ℕ} (h:g6 M sp=true)
    (i j:Fin (2*M+1)) (hs:(A9 M sp h).supp i j) :
    (i.1,j.1) ∈ g3 sp:=by
  have h':=y7 h
  unfold A9 LocalLayer2.supp O3 at hs
  have h1:(x7 sp.1 1).suppA=fun a b=>A7 sp.1 a b=true :=
    funext fun a=>funext fun b=>propext (U3 sp.1 1 a b)
  have h2:(x7 sp.1 1).suppB=fun a b=>A8 sp.1 a b=true :=
    funext fun a=>funext fun b=>propext (U4 sp.1 1 a b)
  dsimp only at hs
  rw [h1,h2] at hs
  unfold g3
  rw [List.mem_append]
  rcases hs with hA | hB
  . exact Or.inl (l6 h'.1 (A7 sp.1) sp.2.1 h'.2.1 i j hA)
  . exact Or.inr (l6 h'.1 (A8 sp.1) sp.2.2 h'.2.2.1 i j hB)
def R3 (h c:ℕ):List (ℕ×ℕ) :=
  (List.range c).flatMap fun a=>(List.range c).map fun b=>(h+a,h+b)
private lemma ac4 {h c i j:ℕ} (hi:h≤ i) (hi':i < h+c)
    (hj:h≤ j) (hj':j < h+c):(i,j) ∈ R3 h c:=by
  unfold R3
  rw [List.mem_flatMap]
  refine ⟨i - h,List.mem_range.mpr (by omega),?_⟩
  rw [List.mem_map]
  refine ⟨j - h,List.mem_range.mpr (by omega),?_⟩
  ext <;> dsimp <;> omega
def O4 (g c:ℕ) (f1s:List (ℕ×List ℕ)) (f2s:List (ℕ×List ℕ×List ℕ))
    (los:List (List ℕ)):Bool :=
  let M:=g+(c - 1)/2
  let h:=2*g
  (f1s.length+2*f2s.length == g) &&
  (los.length == (c+1)/2) &&
  (f1s.all (j5 M)) &&
  (f2s.all (g6 M)) &&
  (los.all (f4 h)) &&
  k8 (RTree.empty 4)
    (R3 h c :: (f1s.map g2 ++ f2s.map g3 ++ los.map u8))
noncomputable def z6 (g c:ℕ) (hc:c % 4=3) (hg:2 ∣ g)
    (f1s:List (ℕ×List ℕ)) (f2s:List (ℕ×List ℕ×List ℕ)) (los:List (List ℕ))
    (hchk:O4 g c f1s f2s los=true):HoleTemplate g c:=by
  let M:=g+(c - 1)/2
  have hn_eq:2*M+1=2*g+c:=by omega
  unfold O4 at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true,beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hlen12,hlen_lo⟩,hf1_raw⟩,hf2_raw⟩,hlo_raw⟩,hpw⟩
  have hf1_all:∀ k:Fin f1s.length,j5 M f1s[k.1]=true:=fun k =>
    (List.all_eq_true.mp hf1_raw) _ (List.getElem_mem _)
  have hf2_all:∀ k:Fin f2s.length,g6 M f2s[k.1]=true:=fun k =>
    (List.all_eq_true.mp hf2_raw) _ (List.getElem_mem _)
  have hlo_all:∀ l:Fin los.length,f4 (2*g) los[l.1]=true:=fun l =>
    (List.all_eq_true.mp hlo_raw) _ (List.getElem_mem _)
  set L:List (List (ℕ×ℕ)) :=
    R3 (2*g) c :: (f1s.map g2 ++ f2s.map g3 ++ los.map u8)
  have hL_len:L.length=1+f1s.length+f2s.length+los.length:=by simp [L];omega
  have hL_cc:L[0]'(by omega)=R3 (2*g) c:=rfl
  have hL_f1:∀ (k:Fin f1s.length) (hk:1+k.1 < L.length),
      L[1+k.1]'hk=g2 f1s[k.1]:=fun k hk=>by
    have h1:k.1 < (f1s.map g2).length:=by simp
    have h2:k.1 < (f1s.map g2 ++ f2s.map g3).length:=by simp;omega
    have hidx:1+k.1=k.1+1:=by omega
    simp only [hidx,L,List.getElem_cons_succ,List.getElem_append_left h2,List.getElem_append_left h1,List.getElem_map]
  have hL_f2:∀ (k:Fin f2s.length) (hk:1+f1s.length+k.1 < L.length),
      L[1+f1s.length+k.1]'hk=g3 f2s[k.1]:=fun k hk=>by
    have h1:(f1s.map g2).length≤ f1s.length+k.1:=by simp
    have h2:f1s.length+k.1 < (f1s.map g2 ++ f2s.map g3).length:=by simp
    have hidx:1+f1s.length+k.1=(f1s.length+k.1)+1:=by omega
    simp only [hidx,L,List.getElem_cons_succ,List.getElem_append_left h2,List.getElem_append_right h1,
      List.length_map,Nat.add_sub_cancel_left,List.getElem_map]
  have hL_lo:∀ (l:Fin los.length) (hl:1+f1s.length+f2s.length+l.1 < L.length),
      L[1+f1s.length+f2s.length+l.1]'hl=u8 los[l.1]:=fun l hl=>by
    have h1:(f1s.map g2 ++ f2s.map g3).length≤ f1s.length+f2s.length+l.1:=by simp
    have hidx:1+f1s.length+f2s.length+l.1=(f1s.length+f2s.length+l.1)+1:=by omega
    simp only [hidx,L,List.getElem_cons_succ,List.getElem_append_right h1,List.length_append,
      List.length_map,Nat.add_sub_cancel_left,List.getElem_map]
  refine
    { hc:=hc
      hg:=hg
      n1:=f1s.length
      n2:=f2s.length
      hn:=hlen12
      f1:=fun k=>G8 M f1s[k.1] (hf1_all k)
      f2:=fun k=>A9 M f2s[k.1] (hf2_all k)
      leftover:=fun l=>P2 hg (los[l.1]'(by omega)) (hlo_all ⟨l.1,by omega⟩)
      leftover_disj:=fun l1 l2 hne x y ⟨h1,h2⟩=>by
        have hm1:(x.1,y.1) ∈ L[1+f1s.length+f2s.length+l1.1]'(by omega):=by
          rw [hL_lo ⟨l1.1,by omega⟩];exact p8 hg _ (hlo_all ⟨l1.1,by omega⟩) x y h1
        have hm2:(x.1,y.1) ∈ L[1+f1s.length+f2s.length+l2.1]'(by omega):=by
          rw [hL_lo ⟨l2.1,by omega⟩];exact p8 hg _ (hlo_all ⟨l2.1,by omega⟩) x y h2
        exact f6 (RTree.empty_wf 4) hpw
          ⟨1+f1s.length+f2s.length+l1.1,by omega⟩
          ⟨1+f1s.length+f2s.length+l2.1,by omega⟩
          (by intro he;exact hne (Fin.ext (by have:=congrArg Fin.val he;dsimp at this;omega)))
          ⟨hm1,hm2⟩
      supp_blocks:=⟨?_,?_,?_⟩ }
  . intro a b hab x y ⟨h1,h2⟩
    let idxOf:Fin f1s.length⊕Fin f2s.length->Fin L.length
      | Sum.inl k=>⟨1+k.1,by omega⟩
      | Sum.inr k=>⟨1+f1s.length+k.1,by omega⟩
    have hidx_inj:Function.Injective idxOf:=by
      intro u v huv;have hv:=congrArg Fin.val huv
      rcases u with k1 | k1 <;> rcases v with k2 | k2 <;> dsimp only [idxOf] at hv <;>
        first | omega | (congr 1;exact Fin.ext (by omega))
    have ha:(x.1,y.1) ∈ L[(idxOf a).1]:=by
      rcases a with k | k
      . dsimp only [idxOf];rw [hL_f1 k];exact n6 (hf1_all k) x y h1
      . dsimp only [idxOf];rw [hL_f2 k];exact j6 (hf2_all k) x y h1
    have hb:(x.1,y.1) ∈ L[(idxOf b).1]:=by
      rcases b with k | k
      . dsimp only [idxOf];rw [hL_f1 k];exact n6 (hf1_all k) x y h2
      . dsimp only [idxOf];rw [hL_f2 k];exact j6 (hf2_all k) x y h2
    exact f6 (RTree.empty_wf 4) hpw (idxOf a) (idxOf b) (fun he=>hab (hidx_inj he)) ⟨ha,hb⟩
  . intro a x y hs ⟨hx,hy⟩
    have hcc:(x.1,y.1) ∈ L[0]'(by omega):=by
      rw [hL_cc];exact ac4 hx (by omega) hy (by omega)
    rcases a with k | k
    . have ha:(x.1,y.1) ∈ L[1+k.1]'(by omega):=by
        rw [hL_f1 k];exact n6 (hf1_all k) x y hs
      exact f6 (RTree.empty_wf 4) hpw ⟨0,by omega⟩ ⟨1+k.1,by omega⟩
        (fun he=>by have:=congrArg Fin.val he;dsimp at this;omega) ⟨hcc,ha⟩
    . have ha:(x.1,y.1) ∈ L[1+f1s.length+k.1]'(by omega):=by
        rw [hL_f2 k];exact j6 (hf2_all k) x y hs
      exact f6 (RTree.empty_wf 4) hpw ⟨0,by omega⟩ ⟨1+f1s.length+k.1,by omega⟩
        (fun he=>by have:=congrArg Fin.val he;dsimp at this;omega) ⟨hcc,ha⟩
  . intro a l x y ⟨h1,h2⟩
    have h2':(x.1,y.1) ∈ L[1+f1s.length+f2s.length+l.1]'(by omega):=by
      rw [hL_lo ⟨l.1,by omega⟩];exact p8 hg _ (hlo_all ⟨l.1,by omega⟩) x y h2
    rcases a with k | k
    . have h1':(x.1,y.1) ∈ L[1+k.1]'(by omega):=by
        rw [hL_f1 k];exact n6 (hf1_all k) ⟨x.1,by omega⟩ ⟨y.1,by omega⟩ h1
      exact f6 (RTree.empty_wf 4) hpw ⟨1+k.1,by omega⟩
        ⟨1+f1s.length+f2s.length+l.1,by omega⟩
        (fun he=>by have:=congrArg Fin.val he;dsimp at this;omega) ⟨h1',h2'⟩
    . have h1':(x.1,y.1) ∈ L[1+f1s.length+k.1]'(by omega):=by
        rw [hL_f2 k];exact j6 (hf2_all k) ⟨x.1,by omega⟩ ⟨y.1,by omega⟩ h1
      exact f6 (RTree.empty_wf 4) hpw ⟨1+f1s.length+k.1,by omega⟩
        ⟨1+f1s.length+f2s.length+l.1,by omega⟩
        (fun he=>by have:=congrArg Fin.val he;dsimp at this;omega) ⟨h1',h2'⟩
def R4 (g0 c:ℕ) (f1s:List (ℕ×List ℕ))
    (f2s c2s:List (ℕ×List ℕ×List ℕ)):Bool :=
  let M:=g0+(c - 1)/2
  (f1s.length+2*f2s.length == g0) &&
  (2*c2s.length == (c+1)/2) &&
  (f1s.all (j5 M)) &&
  (f2s.all (g6 M)) &&
  (c2s.all (g6 M)) &&
  k8 (RTree.empty 4) (f1s.map g2 ++ f2s.map g3 ++ c2s.map g3)
noncomputable def I4 (g0 c:ℕ) (hc:c % 4=3)
    (f1s:List (ℕ×List ℕ)) (f2s c2s:List (ℕ×List ℕ×List ℕ))
    (hchk:R4 g0 c f1s f2s c2s=true):CapTemplate g0 c:=by
  let M:=g0+(c - 1)/2
  unfold R4 at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true,beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hlen12,hlen_c2⟩,hf1_raw⟩,hf2_raw⟩,hc2_raw⟩,hpw⟩
  have hf1_all:∀ k:Fin f1s.length,j5 M f1s[k.1]=true:=fun k =>
    (List.all_eq_true.mp hf1_raw) _ (List.getElem_mem _)
  have hf2_all:∀ k:Fin f2s.length,g6 M f2s[k.1]=true:=fun k =>
    (List.all_eq_true.mp hf2_raw) _ (List.getElem_mem _)
  have hc2_all:∀ k:Fin c2s.length,g6 M c2s[k.1]=true:=fun k =>
    (List.all_eq_true.mp hc2_raw) _ (List.getElem_mem _)
  set L:List (List (ℕ×ℕ)) :=
    f1s.map g2 ++ f2s.map g3 ++ c2s.map g3
  have hL_len:L.length=f1s.length+f2s.length+c2s.length:=by simp [L];omega
  have hL_f1:∀ (k:Fin f1s.length) (hk:k.1 < L.length),
      L[k.1]'hk=g2 f1s[k.1]:=fun k hk=>by
    have h1:k.1 < (f1s.map g2).length:=by simp
    have h2:k.1 < (f1s.map g2 ++ f2s.map g3).length:=by simp;omega
    simp only [L,List.getElem_append_left h2,List.getElem_append_left h1,List.getElem_map]
  have hL_f2:∀ (k:Fin f2s.length) (hk:f1s.length+k.1 < L.length),
      L[f1s.length+k.1]'hk=g3 f2s[k.1]:=fun k hk=>by
    have h1:(f1s.map g2).length≤ f1s.length+k.1:=by simp
    have h2:f1s.length+k.1 < (f1s.map g2 ++ f2s.map g3).length:=by simp
    simp only [L,List.getElem_append_left h2,List.getElem_append_right h1,List.length_map,
      Nat.add_sub_cancel_left,List.getElem_map]
  have hL_c2:∀ (k:Fin c2s.length) (hk:f1s.length+f2s.length+k.1 < L.length),
      L[f1s.length+f2s.length+k.1]'hk=g3 c2s[k.1]:=fun k hk=>by
    have h1:(f1s.map g2 ++ f2s.map g3).length≤ f1s.length+f2s.length+k.1:=by simp
    simp only [L,List.getElem_append_right h1,List.length_append,List.length_map,
      Nat.add_sub_cancel_left,List.getElem_map]
  refine
    { hc:=hc
      n1:=f1s.length
      n2:=f2s.length
      m2:=c2s.length
      hn:=hlen12
      hm:=hlen_c2
      f1:=fun k=>G8 M f1s[k.1] (hf1_all k)
      f2:=fun k=>A9 M f2s[k.1] (hf2_all k)
      c2:=fun k=>A9 M c2s[k.1] (hc2_all k)
      disj_all:=?_ }
  dsimp only
  intro a b hab x y ⟨h1,h2⟩
  let idxOf:Fin f1s.length⊕Fin f2s.length⊕Fin c2s.length->Fin L.length
    | Sum.inl k=>⟨k.1,by omega⟩
    | Sum.inr (Sum.inl k)=>⟨f1s.length+k.1,by omega⟩
    | Sum.inr (Sum.inr k)=>⟨f1s.length+f2s.length+k.1,by omega⟩
  have hidx_inj:Function.Injective idxOf:=by
    intro u v huv
    have hv:=congrArg Fin.val huv
    rcases u with k1 | (k1 | k1) <;> rcases v with k2 | (k2 | k2) <;>
      dsimp only [idxOf] at hv <;> first | omega | (congr 1;exact Fin.ext (by omega)) | (congr 2;exact Fin.ext (by omega))
  have ha:(x.1,y.1) ∈ L[(idxOf a).1]:=by
    rcases a with k | (k | k)
    . dsimp only [idxOf];rw [hL_f1 k];exact n6 (hf1_all k) x y h1
    . dsimp only [idxOf];rw [hL_f2 k];exact j6 (hf2_all k) x y h1
    . dsimp only [idxOf];rw [hL_c2 k];exact j6 (hc2_all k) x y h1
  have hb:(x.1,y.1) ∈ L[(idxOf b).1]:=by
    rcases b with k | (k | k)
    . dsimp only [idxOf];rw [hL_f1 k];exact n6 (hf1_all k) x y h2
    . dsimp only [idxOf];rw [hL_f2 k];exact j6 (hf2_all k) x y h2
    . dsimp only [idxOf];rw [hL_c2 k];exact j6 (hc2_all k) x y h2
  exact f6 (RTree.empty_wf 4) hpw (idxOf a) (idxOf b) (fun he=>hab (hidx_inj he)) ⟨ha,hb⟩
set_option maxRecDepth 4096 in
noncomputable def ag8:HoleTemplate 12 3 :=
  z6 12 3 (by decide) (by decide +kernel)
    ((List.range 4).map fun s=>(0,b9 24 6 s [2,5,1,20,6,22,3,4,10,13,14,12,8,17,18,7,24,0,15,21,11,26,19,9,16,23,25]))
    ((List.range 4).map fun s=>(0,b9 24 6 s [6,16,9,23,12,10,15,4,1,21,3,20,11,14,13,2,17,0,18,5,8,19,25,24,26,7,22],b9 24 6 s [6,16,9,23,12,10,15,4,1,21,3,25,20,0,19,17,7,13,2,8,5,11,24,26,22,18,14]))
    [[8,14,3,9,15,21,20,2,22,10,23,11,0,6,1,19,12,18,13,7,5,17,4,16],[7,18,19,6,16,23,4,11,13,12,0,1,20,21,9,8,22,5,10,17,3,14,2,15]]
    (by decide +kernel)
set_option maxRecDepth 4096 in
noncomputable def ag9:HoleTemplate 18 3 :=
  z6 18 3 (by decide) (by decide +kernel)
    ((List.range 6).map fun s=>(0,b9 36 6 s [1,3,0,23,14,35,38,29,13,15,27,19,33,9,16,30,28,26,4,21,25,12,24,17,10,37,36,6,18,20,22,8,34,5,2,31,32,7,11]))
    ((List.range 6).map fun s=>(0,b9 36 6 s [16,2,11,25,9,6,35,29,18,36,26,23,37,19,24,32,28,20,27,4,31,10,17,21,13,34,8,14,1,30,7,22,0,5,15,3,38,33,12],b9 36 6 s [16,2,11,25,9,6,35,29,18,36,26,20,14,21,1,7,31,3,12,30,10,15,24,22,17,33,19,4,13,5,38,34,28,0,8,37,23,27,32]))
    [[12,19,30,1,20,27,2,9,6,24,32,14,11,29,3,21,22,4,31,13,0,7,18,25,33,26,8,15,28,35,10,17,23,16,34,5],[28,10,19,1,26,8,0,18,27,9,35,17,5,23,33,15,34,16,25,7,4,11,29,22,14,21,3,32,31,24,13,6,2,20,30,12]]
    (by decide +kernel)
set_option maxRecDepth 4096 in
noncomputable def ah0:HoleTemplate 12 7 :=
  z6 12 7 (by decide) (by decide +kernel)
    ((List.range 4).map fun s=>(0,b9 24 6 s [1,3,0,27,14,19,8,22,18,21,28,10,6,15,12,9,11,7,29,26,30,16,17,25,2,4,13,5,24,23,20]))
    ((List.range 4).map fun s=>(0,b9 24 6 s [14,22,5,16,10,24,6,13,21,3,20,15,0,26,30,25,23,18,2,11,7,8,1,29,27,12,4,28,19,9,17],b9 24 6 s [14,22,5,16,10,24,6,13,21,3,20,9,17,25,27,23,4,12,0,8,1,29,26,7,2,28,30,18,19,15,11]))
    [[4,5,16,17,19,12,0,7,1,18,13,6,22,11,23,10,14,3,15,2,9,8,20,21],[21,6,20,2,12,18,14,8,17,11,15,22,19,7,10,16,0,4,1,13,3,9,23,5],[20,2,15,18,10,4,23,5,17,11,3,21,22,6,19,7,0,9,8,14,16,12,1,13],[13,1,10,22,2,20,0,12,6,3,14,8,18,4,7,19,11,17,16,9,15,21,5,23]]
    (by decide +kernel)
set_option maxRecDepth 4096 in
noncomputable def ah1:HoleTemplate 18 7 :=
  z6 18 7 (by decide) (by decide +kernel)
    ((List.range 6).map fun s=>(0,b9 36 6 s [2,3,1,34,33,37,27,4,31,32,26,19,41,29,7,11,21,38,25,28,24,9,39,5,15,13,6,18,22,40,10,20,16,14,36,12,23,17,0,8,42,30,35]))
    ((List.range 6).map fun s=>(0,b9 36 6 s [12,29,22,28,6,9,23,40,14,38,13,19,18,16,33,42,15,27,7,36,32,11,25,34,35,2,3,4,31,0,20,26,5,37,30,1,17,24,39,41,21,10,8],b9 36 6 s [12,29,22,28,6,9,23,40,14,38,13,15,37,18,25,36,4,24,27,11,33,26,34,41,30,0,21,35,8,31,32,1,5,7,17,2,3,39,19,42,10,16,20]))
    [[31,24,13,6,7,0,25,18,29,22,4,11,27,20,2,9,5,34,23,16,1,30,12,19,28,35,10,17,15,8,26,33,32,3,14,21],[33,16,17,35,0,21,20,2,34,30,13,31,3,10,11,29,23,5,22,4,27,9,26,8,12,15,14,32,25,7,24,6,28,18,19,1],[6,24,32,14,1,19,22,4,11,29,9,21,18,0,26,8,33,15,23,5,17,35,27,34,7,25,28,10,16,12,31,13,20,2,3,30],[1,19,0,10,24,6,8,26,32,14,30,33,4,22,31,13,34,16,7,25,12,18,2,20,15,9,17,35,21,3,23,5,29,11,28,27]]
    (by decide +kernel)
set_option maxRecDepth 4096 in
noncomputable def af3:HoleTemplate 12 11 :=
  z6 12 11 (by decide) (by decide +kernel)
    ((List.range 4).map fun s=>(0,b9 24 6 s [4,23,0,30,28,20,21,32,11,5,1,8,24,14,16,9,10,3,33,25,34,22,17,27,26,15,6,29,12,7,18,2,13,31,19]))
    ((List.range 4).map fun s=>(0,b9 24 6 s [21,1,20,7,15,18,30,4,5,24,6,29,22,2,3,28,16,23,10,0,9,31,32,33,26,8,17,34,25,14,13,11,19,27,12],b9 24 6 s [21,1,20,7,15,18,30,4,5,24,6,16,8,32,27,31,29,10,23,11,9,14,2,12,3,34,25,33,28,13,0,19,22,26,17]))
    [[11,23,6,9,17,3,0,15,10,8,20,18,1,2,14,13,5,4,16,12,21,19,22,7],[2,14,5,6,22,10,1,13,0,12,8,20,11,4,19,7,16,23,3,15,18,17,9,21],[22,18,11,7,0,16,2,13,6,10,8,19,12,5,1,15,20,21,23,9,14,17,3,4],[1,12,17,2,22,6,20,18,3,15,11,4,19,7,9,16,0,13,5,14,23,21,8,10],[16,12,14,0,6,9,22,10,20,23,7,18,17,3,13,5,4,15,2,1,11,19,21,8],[10,8,22,7,4,15,0,13,5,6,21,9,23,20,11,19,1,12,16,3,17,18,2,14]]
    (by decide +kernel)
set_option maxRecDepth 4096 in
noncomputable def af4:HoleTemplate 18 11 :=
  z6 18 11 (by decide) (by decide +kernel)
    ((List.range 6).map fun s=>(0,b9 36 6 s [8,11,28,42,25,3,31,20,23,16,43,22,13,36,44,33,6,0,40,14,7,37,19,27,35,1,34,38,45,12,26,46,2,9,10,18,5,32,39,24,21,41,15,30,17,4,29]))
    ((List.range 6).map fun s=>(0,b9 36 6 s [25,18,33,34,6,19,39,26,15,43,1,20,0,32,17,45,37,27,22,16,44,2,21,36,13,24,29,8,23,41,9,46,40,14,7,38,5,11,31,30,35,42,3,12,4,10,28],b9 36 6 s [25,18,33,34,6,19,39,26,15,43,1,2,28,42,17,44,37,29,30,11,24,0,46,8,10,21,31,22,23,40,32,45,12,13,5,16,27,38,3,9,20,36,14,35,41,7,4]))
    [[0,1,18,19,6,7,24,25,12,13,30,31,2,3,20,21,8,9,26,27,14,15,32,33,4,5,22,23,10,11,28,29,16,17,34,35],[1,19,28,20,27,9,10,25,22,4,21,3,15,33,34,16,23,5,18,2,31,30,32,14,12,13,17,35,0,24,8,26,11,29,7,6],[27,8,7,6,29,11,25,9,18,1,3,21,23,5,20,0,13,12,15,33,34,16,32,31,26,24,28,10,14,30,35,17,2,19,22,4],[34,16,14,12,7,6,26,9,11,29,27,24,31,32,17,35,1,13,4,22,30,23,15,33,19,5,21,3,10,28,8,25,20,2,18,0],[21,3,11,23,0,31,22,4,34,16,7,25,24,28,9,27,8,26,29,18,32,14,6,13,1,19,5,10,35,17,15,33,2,20,30,12],[27,9,17,35,29,0,21,3,19,1,2,23,10,28,7,6,26,8,25,11,12,24,14,32,18,20,22,4,16,34,13,30,5,31,33,15]]
    (by decide +kernel)
private def t_aj6:List (ℕ×List ℕ×List ℕ):=[(4,[48,49,50,0,24,1,25,8,32,9,33,16,40,17,41,29,5,46,22,21,20,45,44,31,7,3,27,38,39,15,14,36,12,2,26,34,35,11,10,18,42,4,28,43,19,23,47,6,30,37,13],[48,49,50,0,24,1,25,8,32,9,33,16,40,17,41,45,21,38,14,31,30,7,6,23,22,46,47,28,29,4,5,12,13,36,37,2,3,27,26,43,42,18,19,39,15,11,35,20,44,10,34])] ++ ((List.range 6).map fun s=>(0,b9 48 8 s [5,26,27,21,17,35,36,25,3,8,37,16,45,43,4,6,12,39,50,13,1,47,46,2,9,23,38,18,15,0,20,32,24,30,28,33,19,22,10,48,29,34,31,7,14,49,44,42,40,41,11],b9 48 8 s [5,26,27,21,17,35,36,25,3,8,37,40,11,49,45,39,6,1,20,28,24,48,41,23,42,7,31,33,22,15,12,18,0,14,34,16,46,44,19,13,32,10,4,30,29,47,38,9,43,2,50])) ++ ((List.range 6).map fun s=>(0,b9 48 8 s [46,7,4,45,26,13,23,17,3,9,24,2,12,42,49,15,50,40,21,35,30,48,31,25,1,33,20,37,18,38,29,43,41,6,14,5,47,11,8,36,44,27,28,16,22,0,10,19,39,32,34],b9 48 8 s [46,7,4,45,26,13,23,17,3,9,24,41,32,43,15,35,40,30,22,8,47,18,0,37,11,36,19,5,28,16,25,10,34,14,1,42,27,20,39,48,49,21,33,2,31,50,44,6,12,29,38]))
set_option maxRecDepth 4096 in
private lemma c_aj6:R4 24 3 [] (t_aj6.drop 1) (t_aj6.take 1)=true:=by decide +kernel
noncomputable def aj6:CapTemplate 24 3:=I4 24 3 (by decide) [] (t_aj6.drop 1) (t_aj6.take 1) c_aj6
private def t_Z1:List (ℕ×List ℕ×List ℕ):=[(3,[32,33,34,0,16,9,25,1,8,24,17,12,20,5,13,21,29,28,4,30,14,31,15,2,10,3,27,18,26,19,11,7,23,6,22],[32,33,34,0,16,9,25,1,8,24,17,11,26,27,10,22,31,6,15,19,18,2,3,28,29,13,12,30,7,14,23,5,20,4,21])] ++ ((List.range 4).map fun s=>(0,b9 32 8 s [2,11,12,10,34,31,7,28,16,5,17,4,0,8,22,20,1,25,15,23,14,29,18,24,32,6,3,30,13,26,33,21,19,9,27],b9 32 8 s [2,11,12,10,34,31,7,28,16,5,17,26,3,20,15,24,30,25,18,1,13,14,22,27,32,4,23,8,9,6,33,21,0,19,29])) ++ ((List.range 4).map fun s=>(0,b9 32 8 s [21,14,23,32,26,7,1,29,19,5,24,0,6,4,3,18,12,9,20,27,30,22,34,13,33,10,31,28,25,15,8,16,17,11,2],b9 32 8 s [21,14,23,32,26,7,1,29,19,5,24,34,25,12,16,33,22,3,28,18,15,8,17,31,6,0,27,13,11,9,4,10,20,30,2]))
set_option maxRecDepth 4096 in
private lemma c_Z1:R4 12 11 [] (t_Z1.drop 3) (t_Z1.take 3)=true:=by decide +kernel
noncomputable def Z1:CapTemplate 12 11:=I4 12 11 (by decide) [] (t_Z1.drop 3) (t_Z1.take 3) c_Z1
private def f1_ac5:List (ℕ×List ℕ):=(List.range 4).map fun s=>(0,b9 24 6 s [0,21,13,12,26,11,10,3,6,9,7,1,19,2,16,4,23,17,20,14,22,25,24,8,5,18,15])
private def f2_ac5:List (ℕ×List ℕ×List ℕ):=(List.range 4).map fun s=>(0,b9 24 6 s [22,2,17,21,7,26,20,0,15,23,24,11,16,6,13,25,10,3,18,4,1,9,5,14,19,12,8],b9 24 6 s [22,2,17,21,7,26,20,0,15,23,24,12,10,9,16,19,14,6,4,13,5,8,25,3,11,1,18])
private def c2_ac5:List (ℕ×List ℕ×List ℕ):=[(0,[24,25,26,0,6,1,19,13,7,12,18,22,17,10,5,4,23,16,11,3,2,15,14,9,8,21,20],[24,25,26,0,6,1,19,13,7,12,18,11,4,15,2,17,10,21,8,23,16,3,14,5,22,9,20])]
set_option maxRecDepth 4096 in
private lemma c_ac5:R4 12 3 f1_ac5 f2_ac5 c2_ac5=true:=by decide +kernel
noncomputable def ac5:CapTemplate 12 3:=I4 12 3 (by decide) f1_ac5 f2_ac5 c2_ac5 c_ac5
private def f1_aj7:List (ℕ×List ℕ):=(List.range 2).map fun s=>(0,b9 28 14 s [20,4,12,18,21,2,26,25,19,28,22,5,30,9,0,14,15,23,13,24,17,1,8,27,11,7,29,3,10,16,6])
private def t_aj7:List (ℕ×List ℕ×List ℕ):=[(2,[28,29,30,0,14,1,15,23,19,9,5,8,7,22,21,25,4,11,18,27,12,13,26,17,2,3,16,24,20,10,6],[28,29,30,0,14,1,15,3,22,27,23,2,20,4,7,5,26,25,24,17,8,13,9,16,6,18,21,19,12,11,10])] ++ ((List.range 2).map fun s=>(0,b9 28 14 s [24,22,16,20,28,0,23,1,2,26,8,10,6,30,17,21,11,27,14,9,18,3,13,4,5,29,7,25,19,12,15],b9 28 14 s [24,22,16,20,28,0,23,1,2,26,8,5,11,18,30,17,21,29,12,19,6,27,13,10,3,14,25,15,9,4,7])) ++ ((List.range 2).map fun s=>(0,b9 28 14 s [13,23,11,8,30,7,3,28,10,27,16,17,6,25,5,26,22,4,14,12,21,15,9,1,2,20,29,24,0,18,19],b9 28 14 s [13,23,11,8,30,7,3,28,10,27,16,21,6,4,0,2,18,19,9,12,22,5,1,29,17,26,14,25,15,20,24])) ++ ((List.range 2).map fun s=>(0,b9 28 14 s [17,19,7,4,1,16,0,13,26,30,3,18,21,10,22,12,29,23,20,8,14,6,25,9,27,28,24,11,5,2,15],b9 28 14 s [17,19,7,4,1,16,0,13,26,30,3,23,2,6,25,12,14,8,24,21,5,20,11,18,15,28,27,29,9,22,10]))
set_option maxRecDepth 4096 in
private lemma c_aj7:R4 12 7 f1_aj7 (t_aj7.drop 2) (t_aj7.take 2)=true:=by decide +kernel
noncomputable def aj7:CapTemplate 12 7:=I4 12 7 (by decide) f1_aj7 (t_aj7.drop 2) (t_aj7.take 2) c_aj7
private def f1_aj8:List (ℕ×List ℕ):=
  let c4b0:=[47,81,21,64]
  let pFix0:=List.range 7 ++ ((List.range 3).flatMap fun a=>(List.range 7).flatMap fun b=>I3 a b c4b0)
  let pFix1:=[7,8,9,10,11,12,13] ++ ([[27,72,57,3],[42,34,64,36],[17,55,90,80]].flatMap fun c =>
    let cb:=match c with | [x0,x1,x2,x3]=>[x0,x2,x1,x3] | _=>[]
    (List.range 7).flatMap fun b=>I3 0 b cb)
  [(1,pFix0)] ++ ((List.range 3).map fun a=>(1,I3 a 0 pFix1))
private def t_aj8:List (ℕ×List ℕ×List ℕ):=(List.range 3).flatMap fun a=>(List.range 7).map fun b =>
  (0,I3 a b [37,69,88,72,13,70,52,73,18,43,62,51,45,63,80,5,25,61,49,4,22,8,54,86,15,7,36,9,21,40,74,64,89,57,48,10,65,32,83,35,60,17,28,79,0,75,81,19,39,76,41,27,30,11,34,56,1,85,55,84,77,2,46,24,38,90,53,50,6,33,47,42,82,78,59,31,87,67,44,66,68,23,71,29,26,58,14,20,12,16,3],I3 a b [37,69,88,72,13,70,52,73,18,43,62,77,60,35,84,48,11,54,87,81,42,75,9,38,71,79,32,51,10,56,50,6,2,30,67,4,57,82,85,66,65,61,64,12,28,39,59,24,0,5,14,34,17,53,83,47,80,68,16,78,1,45,44,36,74,90,26,29,22,46,25,86,31,33,15,3,8,40,21,89,20,76,19,49,63,7,23,41,58,27,55])
set_option maxRecDepth 8192 in
private lemma c_aj8:R4 42 7 f1_aj8 (t_aj8.drop 2) (t_aj8.take 2)=true:=by decide +kernel
noncomputable def aj8:CapTemplate 42 7:=I4 42 7 (by decide) f1_aj8 (t_aj8.drop 2) (t_aj8.take 2) c_aj8
private def an2 (v:Fin 30):Fin 7 :=
  if h:v.1 < 24 then ⟨v.1/4,by omega⟩ else ⟨6,by omega⟩
private def ap0 (s:ℕ) (v:ℕ):ℕ :=
  if v < 24 then (v+4*s) % 24 else 24+(v - 24+s) % 6
private def al1:Array (Array ℕ) :=
  #[#[0,1,2,3,17,8,12,9,5,7,24,15,6,28,26,11,23,4,22,27,25,29,18,16,10,20,14,19,13,21],#[0,1,2,3,21,13,14,10,18,25,7,19,27,5,6,28,22,26,8,11,24,4,16,29,20,9,17,12,15,23],#[0,1,2,3,28,15,8,16,6,18,19,12,11,17,29,5,7,13,9,10,27,26,24,25,22,23,21,20,4,14],#[0,1,2,3,24,20,28,18,13,22,15,29,16,8,27,10,12,23,7,26,5,25,9,17,4,21,19,14,6,11]]
private def ah2:Array (Array ℕ) :=
  #[#[12,13,21,16,15,19,23,17,22,14,20,18,0,1,9,4,3,7,11,5,10,2,8,6],#[8,19,14,15,23,22,9,13,0,6,17,16,20,7,2,3,11,10,21,1,12,18,5,4]]
private def an3 (p v:Fin 30):Fin 30 :=
  if p.1 < 24 then
    let s:=p.1/4
    let j:=p.1 % 4
    let v0:=if v.1 < 24 then (v.1+24 - 4*s) % 24 else 24+(v.1 - 24+6 - s) % 6
    let w0:=(al1.getD j #[]).getD v0 v0
    ⟨ap0 s w0 % 30,Nat.mod_lt _ (by decide)⟩
  else if v.1 < 24 then
    let idx:=(p.1 - 24)/3
    let s:=(p.1 - 24) % 3
    let v0:=(v.1+24 - 4*s) % 24
    let w0:=(ah2.getD idx #[]).getD v0 v0
    ⟨(w0+4*s) % 24,by omega⟩
  else v
private lemma c_O5:u5 30 7 an2 an3=true:=by decide +kernel
def O5:MatchingFrame (Fin 30) (Fin 7):=X4 30 7 an2 an3 c_O5
private def an4 (v:Fin 38):Fin 9 :=
  if h:v.1 < 32 then ⟨v.1/4,by omega⟩ else ⟨8,by omega⟩
private def ah3:Array (Array ℕ) :=
  #[#[0,1,2,3,26,36,12,29,35,23,17,22,6,19,37,30,28,10,27,13,24,33,11,9,20,34,4,18,16,7,15,32,31,21,25,8,5,14],#[0,1,2,3,17,27,33,32,28,36,21,31,29,25,26,18,30,4,15,23,34,10,37,19,35,13,14,5,8,12,16,11,7,6,20,24,9,22],#[0,1,2,3,14,12,30,33,24,17,28,35,5,26,4,19,27,9,21,15,37,18,32,34,8,31,13,16,10,36,6,25,22,7,23,11,29,20],#[0,1,2,3,24,8,10,17,5,18,6,28,20,32,35,21,25,7,9,33,12,15,30,31,4,16,36,37,11,34,22,23,13,19,29,14,26,27],#[26,24,29,13,4,5,6,7,32,31,15,20,16,3,17,10,12,14,36,35,11,25,33,27,1,21,0,23,34,2,37,9,8,22,28,19,18,30],#[18,33,12,34,4,5,6,7,30,28,36,15,2,24,16,11,14,26,0,21,32,19,29,25,13,23,17,35,9,22,8,37,20,1,3,27,10,31],#[19,34,9,36,4,5,6,7,15,2,18,17,25,27,28,8,22,11,10,0,26,32,16,37,31,12,20,13,14,33,35,24,21,29,1,30,3,23],#[32,9,26,31,4,5,6,7,37,1,16,12,11,28,25,23,10,33,34,27,29,30,35,15,36,14,2,19,13,20,21,3,0,17,18,22,24,8],#[7,4,30,27,1,14,26,0,8,9,10,11,23,29,5,31,35,34,20,36,18,37,28,12,33,32,6,3,22,13,2,15,25,24,17,16,19,21],#[30,20,6,24,35,29,2,12,8,9,10,11,7,21,34,32,31,37,28,25,1,13,27,36,3,19,33,22,18,5,0,16,15,26,14,4,23,17],#[12,37,24,35,36,34,25,30,8,9,10,11,0,23,18,17,32,15,14,22,33,29,19,13,2,6,31,28,27,21,7,26,16,20,5,3,4,1],#[17,14,27,25,23,15,19,31,8,9,10,11,37,33,1,5,21,0,24,6,30,16,34,4,18,3,35,2,36,32,20,7,29,13,22,26,28,12],#[29,21,35,19,20,31,32,10,22,16,7,34,12,13,14,15,9,28,26,3,4,1,8,24,23,37,18,33,17,0,36,5,6,27,11,2,30,25],#[23,7,11,26,33,30,28,1,18,32,34,2,12,13,14,15,20,24,8,37,16,36,25,0,17,22,3,31,6,35,5,27,9,4,10,29,21,19],#[5,10,31,8,16,0,18,26,3,20,1,27,12,13,14,15,4,35,6,34,9,28,36,32,37,29,7,11,21,25,33,2,23,30,19,17,22,24],#[6,28,19,10,37,24,0,8,7,22,3,32,12,13,14,15,26,29,23,2,36,34,9,18,5,33,16,30,1,17,27,35,11,25,21,31,20,4],#[24,12,32,15,29,22,13,34,26,37,20,36,1,6,23,3,16,17,18,19,10,27,5,14,0,30,8,21,35,4,25,33,2,31,7,28,11,9],#[37,32,14,9,12,25,11,36,23,3,22,6,4,30,2,33,16,17,18,19,35,31,10,8,34,5,28,29,26,27,13,21,1,15,24,20,7,0],#[8,26,21,30,27,20,35,22,0,33,24,23,32,34,29,37,16,17,18,19,5,2,7,11,10,28,1,4,25,14,3,36,12,9,13,6,31,15],#[34,35,25,37,8,13,36,15,4,30,31,29,27,5,32,7,16,17,18,19,28,26,24,33,22,2,21,12,20,11,9,10,14,23,0,1,6,3],#[27,36,7,18,34,32,17,2,14,25,12,26,10,31,8,35,33,6,3,30,20,21,22,23,29,9,11,0,37,24,19,13,5,16,4,15,1,28],#[13,5,34,4,3,1,24,35,25,29,32,30,19,0,33,28,36,27,31,12,20,21,22,23,6,8,37,17,15,9,11,18,10,14,2,7,16,26],#[28,17,13,33,15,26,34,11,29,19,35,7,30,2,31,4,24,1,37,9,20,21,22,23,16,36,5,32,0,8,12,14,27,3,6,10,25,18],#[35,31,10,17,13,11,8,25,6,27,2,5,34,4,24,36,37,3,29,32,20,21,22,23,14,7,30,9,33,18,26,1,19,28,12,0,15,16],#[36,18,33,21,10,9,37,16,34,5,4,14,31,35,11,29,7,22,1,20,19,3,17,28,24,25,26,27,23,15,32,12,30,2,8,13,0,6],#[20,29,36,28,11,19,22,18,16,15,30,4,33,37,21,9,8,32,7,5,0,14,6,35,24,25,26,27,3,1,10,34,17,12,31,23,2,13],#[9,23,18,32,28,35,29,37,20,0,33,16,21,17,36,22,11,13,2,31,8,12,15,1,24,25,26,27,4,6,34,19,3,10,30,5,14,7],#[31,22,20,6,30,17,3,21,36,13,14,19,35,9,10,34,23,5,33,11,2,7,1,16,24,25,26,27,32,37,4,0,28,18,15,12,8,29],#[16,8,15,22,18,33,14,23,1,35,25,37,36,20,6,2,0,21,4,26,13,17,3,7,32,10,19,34,28,29,30,31,24,5,27,9,12,11],#[25,6,22,11,19,21,1,24,33,12,37,3,9,36,20,27,34,23,35,4,14,5,2,17,7,0,32,15,28,29,30,31,26,8,16,18,13,10],#[4,25,17,23,0,37,16,20,13,34,26,33,22,8,19,24,6,2,32,14,7,35,12,3,15,1,10,36,28,29,30,31,18,11,9,21,27,5],#[33,11,37,5,32,3,23,19,12,14,13,1,8,10,9,16,15,36,22,7,27,24,18,6,21,35,34,20,28,29,30,31,4,0,26,25,17,2],#[15,19,8,12,31,16,20,27,2,21,23,25,3,18,22,0,5,30,13,1,6,9,14,10,28,11,29,7,24,26,17,4,32,33,34,35,36,37],#[22,16,28,14,25,18,9,13,31,6,27,21,24,7,3,26,1,20,5,29,17,11,0,30,12,4,15,10,2,19,23,8,32,33,34,35,36,37],#[11,13,5,16,21,2,27,28,19,24,29,0,18,1,30,20,3,25,12,8,15,4,31,26,9,17,23,6,7,10,14,22,32,33,34,35,36,37],#[10,15,23,7,22,28,31,3,21,26,0,13,17,11,27,1,29,12,30,24,25,8,4,2,19,20,9,14,5,16,18,6,32,33,34,35,36,37],#[21,30,16,20,9,10,15,14,27,4,5,24,26,22,7,6,2,31,25,28,3,0,13,29,11,18,12,8,19,23,1,17,32,33,34,35,36,37],#[14,27,4,29,2,23,21,9,17,7,19,18,28,16,0,25,13,8,11,10,31,6,26,5,30,15,22,1,12,3,24,20,32,33,34,35,36,37]]
private def an5 (p v:Fin 38):Fin 38 :=
  ⟨((ah3.getD p.1 #[]).getD v.1 v.1) % 38,Nat.mod_lt _ (by decide)⟩
private lemma c_O6:u5 38 9 an4 an5=true:=by decide +kernel
def O6:MatchingFrame (Fin 38) (Fin 9):=X4 38 9 an4 an5 c_O6
private lemma o7 {V H:Type} [Fintype V] [DecidableEq H] [LinearOrder H]
    (F:MatchingFrame V H) (m:ℕ) [NeZero m] (h:H) :
    Fintype.card {v:V×ZMod m // (F.blowup m).hole v=h} =
    Fintype.card {v:V // F.hole v=h}*m:=by
  have heq:{v:V×ZMod m // (F.blowup m).hole v=h} ≃ {v:V // F.hole v=h}×ZMod m :=
    { toFun:=fun ⟨⟨v,a⟩,hv⟩=>(⟨v,hv⟩,a)
      invFun:=fun ⟨⟨v,hv⟩,a⟩=>⟨(v,a),hv⟩
      left_inv:=fun ⟨⟨_,_⟩,_⟩=>rfl
      right_inv:=fun ⟨⟨_,_⟩,_⟩=>rfl }
  rw [Fintype.card_congr heq,Fintype.card_prod,ZMod.card]
private lemma g4 {m k:ℕ} (hk:0 < k) (s:ℕ) [NeZero (2*s+1)] (hs:1≤ s)
    (LF:LatinFPF m k) (r:ℕ) (hr:r≤ k*s) (a:ZMod (2*s+1)) :
    Fintype.card {v // (MatchingFrame.prolongOdd hk s hs LF r hr).hole v=some a}=m:=by
  have heq:{v // (MatchingFrame.prolongOdd hk s hs LF r hr).hole v=some a} ≃ Fin m :=
    { toFun:=fun ⟨v,hv⟩=>match v,hv with
        | Sum.inl (_,c),_=>c
        | Sum.inr _,hv=>absurd hv (by simp [MatchingFrame.prolongOdd])
      invFun:=fun c=>⟨Sum.inl (a,c),rfl⟩
      left_inv:=fun ⟨v,hv⟩=>by
        rcases v with ⟨x,c⟩ | ⟨q,b⟩
        . have hx:x=a:=Option.some.inj hv
          subst hx;rfl
        . exact absurd hv (by simp [MatchingFrame.prolongOdd])
      right_inv:=fun _=>rfl }
  rw [Fintype.card_congr heq,Fintype.card_fin]
private lemma g5 {m k:ℕ} (hk:0 < k) (s:ℕ) [NeZero (2*s+1)] (hs:1≤ s)
    (LF:LatinFPF m k) (r:ℕ) (hr:r≤ k*s) :
    Fintype.card {v // (MatchingFrame.prolongOdd hk s hs LF r hr).hole v=none}=2*r:=by
  have heq:{v // (MatchingFrame.prolongOdd hk s hs LF r hr).hole v=none} ≃ Fin r×Bool :=
    { toFun:=fun ⟨v,hv⟩=>match v,hv with
        | Sum.inr p,_=>p
        | Sum.inl _,hv=>absurd hv (by simp [MatchingFrame.prolongOdd])
      invFun:=fun p=>⟨Sum.inr p,rfl⟩
      left_inv:=fun ⟨v,hv⟩=>by
        rcases v with ⟨x,c⟩ | p
        . exact absurd hv (by simp [MatchingFrame.prolongOdd])
        . rfl
      right_inv:=fun _=>rfl }
  rw [Fintype.card_congr heq,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool];ring
private lemma G9 {V H V' H':Type} [Fintype V] [DecidableEq H] [DecidableEq H']
    (F:MatchingFrame V H) (h0:H) (F':MatchingFrame V' H')
    (e:V' ≃ {v:V // F.hole v=h0}) (h1:{h:H // h≠h0}) :
    Fintype.card {v:V // (F.fillHole h0 F' e).hole v=Sum.inl h1} =
    Fintype.card {v:V // F.hole v=h1.1}:=by
  apply Fintype.card_congr
  refine
    { toFun:=fun ⟨v,hv⟩=>⟨v,?_⟩
      invFun:=fun ⟨v,hv⟩=>⟨v,?_⟩
      left_inv:=fun ⟨_,_⟩=>rfl
      right_inv:=fun ⟨_,_⟩=>rfl }
  . dsimp only [MatchingFrame.fillHole] at hv
    by_cases hEq:F.hole v=h0
    . rw [dif_pos hEq] at hv;cases hv
    . rw [dif_neg hEq] at hv;exact congrArg (fun x:{h:H // h≠h0}=>x.1) (Sum.inl.inj hv)
  . dsimp only [MatchingFrame.fillHole]
    have hne:F.hole v≠h0:=by rw [hv];exact h1.2
    rw [dif_neg hne]
    exact congrArg Sum.inl (Subtype.ext hv)
private lemma R5 {V H V' H':Type} [Fintype V] [Fintype V'] [DecidableEq H] [DecidableEq H']
    (F:MatchingFrame V H) (h0:H) (F':MatchingFrame V' H')
    (e:V' ≃ {v:V // F.hole v=h0}) (h2:H') :
    Fintype.card {v:V // (F.fillHole h0 F' e).hole v=Sum.inr h2} =
    Fintype.card {v':V' // F'.hole v'=h2}:=by
  apply Fintype.card_congr
  refine
    { toFun:=fun ⟨v,hv⟩ =>
        have hEq:F.hole v=h0:=by
          dsimp only [MatchingFrame.fillHole] at hv
          split_ifs at hv with h <;> first | exact h | cases hv
        ⟨e.symm ⟨v,hEq⟩,by
          dsimp only [MatchingFrame.fillHole] at hv
          rw [dif_pos hEq] at hv
          exact Sum.inr.inj hv⟩
      invFun:=fun ⟨v',hv'⟩=>⟨(e v').1,by
        dsimp only [MatchingFrame.fillHole]
        rw [dif_pos (e v').2]
        have:e.symm ⟨(e v').1,(e v').2⟩=v':=e.symm_apply_apply v'
        rw [this,hv']⟩
      left_inv:=fun ⟨v,hv⟩=>by
        dsimp only
        have hEq:F.hole v=h0:=by
          dsimp only [MatchingFrame.fillHole] at hv
          split_ifs at hv with h <;> first | exact h | cases hv
        exact Subtype.ext (congrArg (fun p:{v:V // F.hole v=h0}=>p.1) (e.apply_symm_apply ⟨v,hEq⟩))
      right_inv:=fun ⟨v',hv'⟩=>by
        dsimp only
        exact Subtype.ext (e.symm_apply_apply v') }
private lemma e4 {V H:Type} [Fintype V] [Fintype H] [DecidableEq V] [DecidableEq H]
    {c:ℕ} (hc:c % 4=3)
    (F:MatchingFrame V H) (h0:H)
    (hsize:∀ h:H,Fintype.card {v:V // F.hole v=h}=12\/Fintype.card {v:V // F.hole v=h}=18)
    (h0_12:Fintype.card {v:V // F.hole v=h0}=12)
    (cap12:CapTemplate 12 c) (hole12:HoleTemplate 12 c) (hole18:HoleTemplate 18 c)
    {n:ℕ} (hn:2*Fintype.card V+c=n):HasOBSU n:=by
  subst hn
  let gFun:H->ℕ:=fun h=>Fintype.card {v:V // F.hole v=h}
  have hg_hole:∀ h:H,Fintype.card {v:V // F.hole v=h}=gFun h:=fun _=>rfl
  have h0_g:gFun h0=12:=h0_12
  let capF:CapTemplate (gFun h0) c:=h0_g.symm ▸ cap12
  let holeF:∀ h:{h:H // h≠h0},HoleTemplate (gFun h.1) c:=fun h =>
    if h12:gFun h.1=12 then h12.symm ▸ hole12
    else
      have h18:gFun h.1=18:=(hsize h.1).resolve_left h12
      h18.symm ▸ hole18
  exact E9 F h0 c hc gFun hg_hole capF holeF
theorem n3 {c:ℕ} (hc:c % 4=3)
    (cap12:CapTemplate 12 c) (hole12:HoleTemplate 12 c) (hole18:HoleTemplate 18 c)
    (V:ℕ) (hV6:V % 6=0) (hVge:36≤ V) (hVne:V≠42):HasOBSU (2*V+c):=by
  have hmod24:V % 24=0\/V % 24=6\/V % 24=12\/V % 24=18:=by omega
  rcases hmod24 with hm0 | hm6 | hm12 | hm18
  ·
    let s:=V/24 - 1
    have hs:1≤ s:=by omega
    have hr:6≤9*s:=by omega
    haveI:NeZero (2*s+1):=⟨by omega⟩
    let F:=MatchingFrame.prolongOdd (by omega:0 < 9) s hs i8 6 hr
    have hcard:Fintype.card ((ZMod (2*s+1)×Fin 12)⊕(Fin 6×Bool))=V:=by
      simp [Fintype.card_sum,Fintype.card_prod,ZMod.card];omega
    exact e4 hc F none
      (fun h=>by
        rcases h with _ | a
        . left;exact g5 (by omega) s hs i8 6 hr
        . left;exact g4 (by omega) s hs i8 6 hr a)
      (g5 (by omega) s hs i8 6 hr)
      cap12 hole12 hole18 (by omega)
  ·
    let s:=V/24 - 1
    have hs:1≤ s:=by omega
    have hr:9≤9*s:=by omega
    haveI:NeZero (2*s+1):=⟨by omega⟩
    let F:=MatchingFrame.prolongOdd (by omega:0 < 9) s hs i8 9 hr
    have hcard:Fintype.card ((ZMod (2*s+1)×Fin 12)⊕(Fin 9×Bool))=V:=by
      simp [Fintype.card_sum,Fintype.card_prod,ZMod.card];omega
    exact e4 hc F (some 0)
      (fun h=>by
        rcases h with _ | a
        . right;exact g5 (by omega) s hs i8 9 hr
        . left;exact g4 (by omega) s hs i8 9 hr a)
      (g4 (by omega) s hs i8 9 hr 0)
      cap12 hole12 hole18 (by omega)
  ·
    let s:=V/24
    haveI:NeZero (2*s+1):=⟨by omega⟩
    letI:LinearOrder (ZMod (2*s+1)):=inferInstanceAs (LinearOrder (Fin (2*s+1)))
    let F:=(MatchingFrame.oneOdd s).blowup 12
    have hcard:Fintype.card (ZMod (2*s+1)×ZMod 12)=V:=by
      simp [Fintype.card_prod,ZMod.card];omega
    have hhole:∀ h:ZMod (2*s+1),Fintype.card {v:ZMod (2*s+1)×ZMod 12 // F.hole v=h}=12:=fun h=>by
      rw [o7]
      have h1:Fintype.card {v:ZMod (2*s+1) // (MatchingFrame.oneOdd s).hole v=h}=1:=by
        have heq:{v:ZMod (2*s+1) // (MatchingFrame.oneOdd s).hole v=h} ≃ Unit :=
          { toFun:=fun _=>(),invFun:=fun _=>⟨h,rfl⟩,
            left_inv:=fun ⟨_,hv⟩=>Subtype.ext hv.symm,right_inv:=fun _=>rfl }
        rw [Fintype.card_congr heq,Fintype.card_unit]
      rw [h1,one_mul]
    exact e4 hc F 0
      (fun h=>Or.inl (hhole h)) (hhole 0)
      cap12 hole12 hole18 (by omega)
  ·
    by_cases h66:V=66
    . subst h66
      let F:=MatchingFrame.prolongOdd (by omega:0 < 12) 1 (by omega) J4 6 (by omega)
      have hcard:Fintype.card ((ZMod (2*1+1)×Fin 18)⊕(Fin 6×Bool))=66:=by
        simp [Fintype.card_sum,Fintype.card_prod,ZMod.card]
      exact e4 hc F none
        (fun h=>by
          rcases h with _ | a
          . left;exact g5 (by omega) 1 (by omega) J4 6 (by omega)
          . right;exact g4 (by omega) 1 (by omega) J4 6 (by omega) a)
        (g5 (by omega) 1 (by omega) J4 6 (by omega))
        cap12 hole12 hole18 (by omega)
    . by_cases h90:V=90
      . subst h90
        let F:=O5.blowup 3
        have hcard:Fintype.card (Fin 30×ZMod 3)=90:=by simp [Fintype.card_prod,ZMod.card]
        have hhole30:∀ h:Fin 7,Fintype.card {v:Fin 30 // O5.hole v=h}=if h.1 < 6 then 4 else 6:=by
          intro h;fin_cases h <;> decide
        exact e4 hc F ⟨0,by decide⟩
          (fun h=>by
            rw [o7,hhole30 h]
            split_ifs <;> simp)
          (by rw [o7,hhole30 ⟨0,by decide⟩];simp)
          cap12 hole12 hole18 (by omega)
      . by_cases h114:V=114
        . subst h114
          let F:=O6.blowup 3
          have hcard:Fintype.card (Fin 38×ZMod 3)=114:=by simp [Fintype.card_prod,ZMod.card]
          have hhole38:∀ h:Fin 9,Fintype.card {v:Fin 38 // O6.hole v=h}=if h.1 < 8 then 4 else 6:=by
            intro h;fin_cases h <;> decide
          exact e4 hc F ⟨0,by decide⟩
            (fun h=>by
              rw [o7,hhole38 h]
              split_ifs <;> simp)
            (by rw [o7,hhole38 ⟨0,by decide⟩];simp)
            cap12 hole12 hole18 (by omega)
        ·
          let s:=(V - 66)/24
          have hs:3≤ s:=by omega
          have hs1:1≤ s:=by omega
          have hr:27≤9*s:=by omega
          haveI:NeZero (2*s+1):=⟨by omega⟩
          let F1:=MatchingFrame.prolongOdd (by omega:0 < 9) s hs1 i8 27 hr
          let F2:=MatchingFrame.prolongOdd (by omega:0 < 9) 1 (by omega) i8 9 (by omega)
          have hcard54_1:Fintype.card {v // F1.hole v=none}=54 :=
            g5 (by omega) s hs1 i8 27 hr
          have hcard54_2:Fintype.card ((ZMod (2*1+1)×Fin 12)⊕(Fin 9×Bool))=54:=by
            simp [Fintype.card_sum,Fintype.card_prod,ZMod.card]
          let e54:((ZMod (2*1+1)×Fin 12)⊕(Fin 9×Bool)) ≃ {v // F1.hole v=none} :=
            Fintype.equivOfCardEq (by omega)
          let F:=F1.fillHole none F2 e54
          have hcardV:Fintype.card ((ZMod (2*s+1)×Fin 12)⊕(Fin 27×Bool))=V:=by
            simp [Fintype.card_sum,Fintype.card_prod,ZMod.card];omega
          exact e4 hc F (Sum.inl ⟨some 0,by simp⟩)
            (fun h=>by
              rcases h with ⟨h1,hh1⟩ | h2
              . rw [G9]
                rcases h1 with _ | a
                . exact absurd rfl hh1
                . left;exact g4 (by omega) s hs1 i8 27 hr a
              . rw [R5]
                rcases h2 with _ | a
                . right;exact g5 (by omega) 1 (by omega) i8 9 (by omega)
                . left;exact g4 (by omega) 1 (by omega) i8 9 (by omega) a)
            (by
              rw [G9]
              exact g4 (by omega) s hs1 i8 27 hr 0)
            cap12 hole12 hole18 (by omega)
end S8Templates
theorem T0 (n:ℕ) (h:n % 4=3):HasOBSU n:=by
  by_cases h75:n < 75
  . have hcases:n=3\/n=7\/n=11\/n=15\/n=19\/n=23\/n=27\/n=31\/n=35 \/
      n=39\/n=43\/n=47\/n=51\/n=55\/n=59\/n=63\/n=67\/n=71:=by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    . exact ag3
    . exact ag4
    . exact ae8
    . exact ac7
    . exact ae9
    . exact ad0
    . exact ac5.toHasOBSU
    . exact ac8
    . exact Z1.toHasOBSU
    . exact ad1
    . exact af0
    . exact ad2
    . exact aj6.toHasOBSU
    . exact ad3
    . exact af1
    . exact ac9
    . exact af2
    . exact ad4
  . by_cases h87:n=87
    . subst h87;exact ad5
    . by_cases h91:n=91
      . subst h91;exact aj8.toHasOBSU
      . by_cases h95:n=95
        . subst h95;exact ad6
        . have h12:n % 12=3\/n % 12=7\/n % 12=11:=by omega
          rcases h12 with h3 | h7 | h11
          . have heq:2*((n - 3)/2)+3=n:=by omega
            rw [<-heq];exact n3 (by decide) ac5 ag8 ag9 _ (by omega) (by omega) (by omega)
          . have heq:2*((n - 7)/2)+7=n:=by omega
            rw [<-heq];exact n3 (by decide) aj7 ah0 ah1 _ (by omega) (by omega) (by omega)
          . have heq:2*((n - 11)/2)+11=n:=by omega
            rw [<-heq];exact n3 (by decide) Z1 af3 af4 _ (by omega) (by omega) (by omega)
theorem solve_main :
    ∀ n:ℕ,0 < n ->
      ∃ U:Fin ((n+1).choose 2)->SquareMatrix n,
        (∀ i,U i ∈ Matrix.unitaryGroup (Fin n) ℂ) /\
        LinearIndependent ℂ U /\
        (∀ A:SquareMatrix n,
          A.IsSymm↔A ∈ Submodule.span ℂ (Set.range U)) /\
        ∀ i j,i≠j->Matrix.trace (U i*(U j).conjTranspose)=0:=by
  intro n hn
  apply K3 n hn
  by_cases h2:n % 2=0
  . have heq:2*(n/2)=n:=by omega
    rw [<-heq];exact Z2 (n/2) (by omega)
  . by_cases h4:n % 4=1
    . have heq:4*(n/4)+1=n:=by omega
      rw [<-heq];exact S6 (n/4)
    . exact T0 n (by omega)
end OMA.S_mo_316985_Proof

theorem OMA.solution : type_of% @OMA.S_mo_316985.main := OMA.S_mo_316985_Proof.solve_main
