import OMAStatements.S_arxiv_2212_04444
open scoped BigOperators
noncomputable section
namespace FV
abbrev Zhr:=List (List ℕ × ℚ)
noncomputable def eval (v:ℕ → ℝ) (p:Zhr):ℝ:=
 (p.map fun t=>(t.2:ℝ)*(t.1.map v).prod).sum
@[simp] lemma eval_nil (v:ℕ → ℝ):eval v []=0:=rfl
@[simp] lemma eval_cons (v:ℕ → ℝ) (a:List ℕ × ℚ) (p:Zhr) :
   eval v (a::p)=(a.2:ℝ)*(a.1.map v).prod+eval v p:=rfl
@[simp] lemma eval_append (v:ℕ → ℝ) (p q:Zhr) :
   eval v (p++q)=eval v p+eval v q:=by simp [eval]
noncomputable def encode (xs:List ℕ):ℕ:=xs.foldr (fun i n=>i+1+64*n) 0
noncomputable def merge:ℕ → Zhr → Zhr → Zhr
 | 0,p,q=>p++q
 | _+1,[],q=>q
 | _+1,p,[]=>p
 | fuel+1,a::p,b::q=>
     if a.1=b.1 then (a.1,a.2+b.2)::merge fuel p q
     else if encode a.1<encode b.1 then a::merge fuel p (b::q)
     else b::merge fuel (a::p) q
abbrev eval_merge (v:ℕ → ℝ) (fuel:ℕ) (p q:Zhr) :
   eval v (merge fuel p q)=eval v p+eval v q:=by
 induction fuel generalizing p q with
 | zero=>simp [merge]
 | succ fuel ih=>
   cases p with
   | nil=>simp [merge]
   | cons a p=>
     cases q with
     | nil=>simp [merge]
     | cons b q=>
       by_cases heq:a.1=b.1
       · simp only [merge,heq,if_true,eval_cons,ih,Rat.cast_add]
         ring
       · by_cases hlt:encode a.1<encode b.1
         · simp only [merge,heq,hlt,if_false,if_true,eval_cons,ih]
           ring
         · simp only [merge,heq,hlt,if_false,eval_cons,ih]
           ring
noncomputable def add (p q:Zhr):Zhr:=merge (p.length+q.length) p q
abbrev eval_add (v:ℕ → ℝ) (p q:Zhr) :
   eval v (add p q)=eval v p+eval v q:=eval_merge v _ p q
noncomputable def scale (c:ℚ) (p:Zhr):Zhr:=p.map fun t=>(t.1,c*t.2)
abbrev eval_scale (v:ℕ → ℝ) (c:ℚ) (p:Zhr) :
   eval v (scale c p)=(c:ℝ)*eval v p:=by
 induction p with
 | nil=>simp [scale]
 | cons a p ih=>
   simp only [scale] at ih
   simp only [scale,List.map_cons,eval_cons,ih,Rat.cast_mul]
   ring
noncomputable def subCode (p q:Zhr):Zhr:=add p (scale (-1) q)
abbrev Z3n (v:ℕ → ℝ) (p q:Zhr) :
   eval v (subCode p q)=eval v p-eval v q:=by
 rw [subCode,eval_add,eval_scale]
 norm_num
 ring
noncomputable def trim:Zhr → Zhr
 | []=> []
 | a::p=>if a.2=0 then trim p else a::trim p
abbrev eval_trim (v:ℕ → ℝ) (p:Zhr):eval v (trim p)=eval v p:=by
 induction p with
 | nil=>rfl
 | cons a p ih=>
   by_cases h:a.2=0
   · simp only [trim,h,if_true,eval_cons,Rat.cast_zero,zero_mul,zero_add,ih]
   · simp only [trim,h,if_false,eval_cons,ih]
abbrev eval_fold (v:ℕ → ℝ) (ps:List Zhr) (acc:Zhr) :
   eval v (ps.foldl add acc)=eval v acc+(ps.map (eval v)).sum:=by
 induction ps generalizing acc with
 | nil=>simp
 | cons p ps ih=>
   simp only [List.foldl_cons,ih,eval_add,List.map_cons,List.sum_cons]
   ring
end FV
namespace FV
noncomputable def pairCodes:List Zhr → List Zhr
 | []=> []
 | [p]=> [p]
 | p::q::ps=>add p q::pairCodes ps
abbrev Z3d (v:ℕ → ℝ) : ∀ ps:List Zhr,
   ((pairCodes ps).map (eval v)).sum=(ps.map (eval v)).sum
 | []=>by simp [pairCodes]
 | [p]=>by simp [pairCodes]
 | p::q::ps=>by
   simp only [pairCodes,List.map_cons,List.sum_cons,eval_add,Z3d v ps]
   ring
noncomputable def treeSum:ℕ → List Zhr → Zhr
 | 0,ps=>ps.foldl add []
 | _+1,[]=> []
 | _+1,[p]=>p
 | fuel+1,p::q::ps=>treeSum fuel (pairCodes (p::q::ps))
abbrev Z3q (v:ℕ → ℝ) (fuel:ℕ) (ps:List Zhr) :
   eval v (treeSum fuel ps)=(ps.map (eval v)).sum:=by
 induction fuel generalizing ps with
 | zero=>simp [treeSum,eval_fold]
 | succ fuel ih=>
   cases ps with
   | nil=>simp [treeSum]
   | cons p ps=>
     cases ps with
     | nil=>simp [treeSum]
     | cons q ps=>
       rw [treeSum,ih,Z3d]
noncomputable def Zj (ps:List Zhr):Zhr:=trim (treeSum ps.length ps)
abbrev Z2x (v:ℕ → ℝ) (ps:List Zhr) :
   eval v (Zj ps)=(ps.map (eval v)).sum:=by
 rw [Zj,eval_trim,Z3q]
end FV
namespace FV
noncomputable def monomMerge:ℕ → List ℕ → List ℕ → List ℕ
 | 0,a,b=>a++b
 | _+1,[],b=>b
 | _+1,a,[]=>a
 | fuel+1,a::as,b::bs=>
     if a ≤ b then a::monomMerge fuel as (b::bs)
     else b::monomMerge fuel (a::as) bs
abbrev Zcc (v:ℕ → ℝ) (fuel:ℕ) (a b:List ℕ) :
   ((monomMerge fuel a b).map v).prod=(a.map v).prod*(b.map v).prod:=by
 induction fuel generalizing a b with
 | zero=>simp [monomMerge]
 | succ fuel ih=>
   cases a with
   | nil=>simp [monomMerge]
   | cons a as=>
     cases b with
     | nil=>simp [monomMerge]
     | cons b bs=>
       by_cases h:a ≤ b
       · simp only [monomMerge,h,if_true,List.map_cons,List.prod_cons,ih]
         ring
       · simp only [monomMerge,h,if_false,List.map_cons,List.prod_cons,ih]
         ring
noncomputable def monomMul (a b:List ℕ):List ℕ:=monomMerge (a.length+b.length) a b
abbrev Zcd (v:ℕ → ℝ) (a b:List ℕ) :
   ((monomMul a b).map v).prod=(a.map v).prod*(b.map v).prod:=
 Zcc v _ a b
noncomputable def rowProducts (a:List ℕ × ℚ) (q:Zhr):List Zhr:=
 q.map fun b=> [(monomMul a.1 b.1,a.2*b.2)]
abbrev Z3l (v:ℕ → ℝ) (a:List ℕ × ℚ) (q:Zhr) :
   ((rowProducts a q).map (eval v)).sum=
     ((a.2:ℝ)*(a.1.map v).prod)*eval v q:=by
 induction q with
 | nil=>simp [rowProducts]
 | cons b q ih=>
   change eval v [(monomMul a.1 b.1,a.2*b.2)]+
     ((rowProducts a q).map (eval v)).sum=
     ((a.2:ℝ)*(a.1.map v).prod)*((b.2:ℝ)*(b.1.map v).prod+eval v q)
   rw [ih]
   simp only [eval_cons,eval_nil,add_zero,Rat.cast_mul,Zcd]
   ring
noncomputable def rawProducts:Zhr → Zhr → List Zhr
 | [],_=> []
 | a::p,q=>rowProducts a q++rawProducts p q
abbrev Z3g (v:ℕ → ℝ) (p q:Zhr) :
   ((rawProducts p q).map (eval v)).sum=eval v p*eval v q:=by
 induction p with
 | nil=>simp [rawProducts]
 | cons a p ih=>
   simp only [rawProducts,List.map_append,List.sum_append,Z3l,ih,eval_cons]
   ring
noncomputable def mul (p q:Zhr):Zhr:=Zj (rawProducts p q)
abbrev eval_mul (v:ℕ → ℝ) (p q:Zhr) :
   eval v (mul p q)=eval v p*eval v q:=by
 rw [mul,Z2x,Z3g]
end FV
namespace FV
noncomputable def gramCode {n r:ℕ} (R:Fin n → Fin r → ℤ) (M:Fin n → Fin n → Zhr):Zhr:=
 Zj ((List.ofFn fun i:Fin n=>List.ofFn fun j:Fin n=>
   if (∑ k,R i k*R j k:ℤ)=0 then [] else
     scale ((∑ k,R i k*R j k:ℤ):ℚ) (M i j)).flatten)
abbrev Z37 {n r:ℕ} (v:ℕ → ℝ)
   (R:Fin n → Fin r → ℤ) (M:Fin n → Fin n → Zhr) :
   eval v (gramCode R M)=
     ∑ i,∑ j,(∑ k,(R i k:ℝ)*(R j k:ℝ))*eval v (M i j):=by
 have hskip (a:ℤ) (p:Zhr) :
     eval v (if a=0 then [] else scale (a:ℚ) p)=(a:ℝ)*eval v p:=by
   by_cases h:a=0 <;> simp [h,eval_scale]
 simp only [gramCode,Z2x,List.map_flatten,List.sum_flatten,
   List.map_ofFn,List.sum_ofFn,Function.comp_apply,hskip]
 push_cast <;> rfl
abbrev Z4o {n r:ℕ} (v:ℕ → ℝ)
   (R:Fin n → Fin r → ℤ) (M:Fin n → Fin n → Zhr)
   (hM : ∀ a:Fin n → ℝ,0 ≤ ∑ i,∑ j,a i*a j*eval v (M i j)) :
   0 ≤ eval v (gramCode R M):=by
 rw [Z37]
 simp_rw [Finset.sum_mul]
 have heq:(∑ i:Fin n,∑ j:Fin n,∑ k:Fin r,
     (R i k:ℝ)*(R j k:ℝ)*eval v (M i j)) =
     ∑ k:Fin r,∑ i:Fin n,∑ j:Fin n,
     (R i k:ℝ)*(R j k:ℝ)*eval v (M i j):=by
   calc
     _ = ∑ i:Fin n,∑ k:Fin r,∑ j:Fin n,
         (R i k:ℝ)*(R j k:ℝ)*eval v (M i j):=
       Finset.sum_congr rfl (fun i _=>Finset.sum_comm)
     _ = _:=Finset.sum_comm
 rw [heq]
 exact Finset.sum_nonneg (fun k _=>hM (fun i=>(R i k:ℝ)))
end FV
namespace FR
set_option maxHeartbeats 1000000 in
noncomputable def energy {n:ℕ} (s:ℝ) (x:Fin n → ℝ):ℝ:=
 (s+∑ i,x i)^2+∑ i,(1-(x i)^2)
set_option maxHeartbeats 1000000 in
abbrev Z9x (n:ℕ) : ∀ (s:ℝ) (x:Fin n → ℝ),
   (∀ i,-1 ≤ x i ∧ x i ≤ 1) →
   ∃ v:Fin n → ℝ,(∀ i,v i = -1 ∨ v i = 1) ∧ energy s v ≤ energy s x:=by
 induction n with
 | zero=>
   intro s x hx
   exact ⟨x,fun i=>Fin.elim0 i,le_rfl⟩
 | succ n ih=>
   intro s x hx
   let y:Fin n → ℝ:=fun i=>x i.succ
   let T:ℝ:=s+∑ i,y i
   by_cases hT:0 ≤ T
   · obtain ⟨v,hv,hvle⟩ :=ih (s-1) y (fun i=>hx i.succ)
     refine ⟨Fin.cons (-1) v,?_,?_⟩
     · intro i
       refine Fin.cases ?_ (fun j=> ?_) i
       · simp
       · simpa only [Fin.cons_succ] using hv j
     · have hm:0 ≤ 2*T*(x 0+1):=
         mul_nonneg (by linarith) (by linarith [(hx 0).1])
       have hhead:energy (s-1) y ≤ energy s x:=by
         unfold energy
         rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
         change (s-1+∑ i,y i)^2+∑ i,(1-(y i)^2) ≤
           (s+(x 0+∑ i,y i))^2+(1-(x 0)^2+∑ i,(1-(y i)^2))
         dsimp [T] at hm
         nlinarith
       have hround:energy s (Fin.cons (-1) v) = energy (s-1) v:=by
         simp only [energy,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
         ring
       rw [hround]
       exact hvle.trans hhead
   · obtain ⟨v,hv,hvle⟩ :=ih (s+1) y (fun i=>hx i.succ)
     refine ⟨Fin.cons 1 v,?_,?_⟩
     · intro i
       refine Fin.cases ?_ (fun j=> ?_) i
       · simp
       · simpa only [Fin.cons_succ] using hv j
     · have hm:0 ≤ 2*(-T)*(1-x 0):=
         mul_nonneg (by linarith) (by linarith [(hx 0).2])
       have hhead:energy (s+1) y ≤ energy s x:=by
         unfold energy
         rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
         change (s+1+∑ i,y i)^2+∑ i,(1-(y i)^2) ≤
           (s+(x 0+∑ i,y i))^2+(1-(x 0)^2+∑ i,(1-(y i)^2))
         dsimp [T] at hm
         nlinarith
       have hround:energy s (Fin.cons 1 v) = energy (s+1) v:=by
         simp only [energy,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
         ring
       rw [hround]
       exact hvle.trans hhead
set_option maxHeartbeats 1000000 in
abbrev Zch {n:ℕ} (hn:Odd n) (v:Fin n → ℝ)
   (hv : ∀ i,v i = -1 ∨ v i = 1):1 ≤ energy 0 v:=by
 classical
 let S:=Finset.univ.filter (fun i:Fin n=>v i = 1)
 have hpoint (i:Fin n):v i = 2*(if v i = 1 then (1:ℝ) else 0)-1:=by
   rcases hv i with h | h <;> norm_num [h]
 have hsum : ∑ i,v i = 2*(S.card:ℝ)-(n:ℝ):=by
   calc
     ∑ i,v i = ∑ i,(2*(if v i = 1 then (1:ℝ) else 0)-1):=
       Finset.sum_congr rfl (fun i _=>hpoint i)
     _ = 2*(∑ i,(if v i = 1 then (1:ℝ) else 0))-(n:ℝ):=by
       rw [Finset.sum_sub_distrib,← Finset.mul_sum]
       simp
     _ = 2*(S.card:ℝ)-(n:ℝ):=by
       simp [Finset.sum_ite,S]
 have hneq:(2*(S.card:ℤ)-(n:ℤ)) ≠ 0:=by
   rcases hn with ⟨k,hk⟩
   omega
 have hInt:(1:ℤ) ≤ (2*(S.card:ℤ)-(n:ℤ))^2:=by
   have hcases:2*(S.card:ℤ)-(n:ℤ) ≤ -1 ∨ 1 ≤ 2*(S.card:ℤ)-(n:ℤ):=by omega
   rcases hcases with h | h <;> nlinarith
 have hReal:(1:ℝ) ≤ (2*(S.card:ℝ)-(n:ℝ))^2:=by exact_mod_cast hInt
 have hzero:(∑ i,(1-(v i)^2)) = 0:=by
   apply Finset.sum_eq_zero
   intro i hi
   rcases hv i with h | h <;> norm_num [h]
 simpa only [energy,zero_add,hzero,add_zero,hsum] using hReal
set_option maxHeartbeats 1000000 in
abbrev Z6q {n:ℕ} (hn:Odd n) (x:Fin n → ℝ)
   (hx : ∀ i,-1 ≤ x i ∧ x i ≤ 1) :
   1 ≤ (∑ i,x i)^2+∑ i,(1-(x i)^2):=by
 obtain ⟨v,hv,h⟩ :=Z9x n 0 x hx
 simpa only [energy,zero_add] using (Zch hn v hv).trans h
end FR
namespace FQ
structure Data (n:ℕ) where
 x:Fin n → ℝ
 y:Fin n → ℝ
 sigma:Fin n → ℝ
 circle : ∀ i,(x i)^2+(y i)^2=1
 signs : ∀ i,sigma i = -1 ∨ sigma i=1
 alignment : ∀ i,0 ≤ sigma i*x i
 population : ∑ i,sigma i=1
 centered : ∑ i,x i*y i=0
 odd:Odd n
 first:(∑ i,x i)^2+(∑ i,y i)^2 ≤ 1
 minor : ∑ i,(y i)^2 ≤ 3/2
namespace Data
variable {n:ℕ} (c:Data n)
set_option maxHeartbeats 1000000 in
noncomputable def K:ℝ:= ∑ i,(c.y i)^2
set_option maxHeartbeats 1000000 in
noncomputable def X:ℝ:= ∑ i,c.x i
set_option maxHeartbeats 1000000 in
noncomputable def Y:ℝ:= ∑ i,c.y i
set_option maxHeartbeats 1000000 in
noncomputable def u (i:Fin n):ℝ:=c.sigma i-c.x i
set_option maxHeartbeats 1000000 in
abbrev Z2:0 ≤ c.K:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
set_option maxHeartbeats 1000000 in
abbrev K_le:c.K ≤ 3/2:=c.minor
set_option maxHeartbeats 1000000 in
abbrev Z7l (i:Fin n) : -1 ≤ c.x i ∧ c.x i ≤ 1:=by
 constructor <;> nlinarith [c.circle i,sq_nonneg (c.y i),
   sq_nonneg (c.x i-1),sq_nonneg (c.x i+1)]
set_option maxHeartbeats 1000000 in
abbrev Z7m (i:Fin n) : -1 ≤ c.y i ∧ c.y i ≤ 1:=by
 constructor <;> nlinarith [c.circle i,sq_nonneg (c.x i),
   sq_nonneg (c.y i-1),sq_nonneg (c.y i+1)]
set_option maxHeartbeats 1000000 in
abbrev abs_x (i:Fin n) : |c.x i| ≤ 1:=abs_le.mpr (c.Z7l i)
set_option maxHeartbeats 1000000 in
abbrev abs_y (i:Fin n) : |c.y i| ≤ 1:=abs_le.mpr (c.Z7m i)
set_option maxHeartbeats 1000000 in
abbrev abs_X : |c.X| ≤ 1:=by
 have h:=c.first
 change c.X^2+c.Y^2 ≤ 1 at h
 nlinarith [sq_abs c.X,sq_nonneg c.Y,sq_nonneg (|c.X|-1)]
set_option maxHeartbeats 1000000 in
abbrev abs_Y : |c.Y| ≤ 1:=by
 have h:=c.first
 change c.X^2+c.Y^2 ≤ 1 at h
 nlinarith [sq_abs c.Y,sq_nonneg c.X,sq_nonneg (|c.Y|-1)]
set_option maxHeartbeats 1000000 in
abbrev Y_square_le:c.Y^2 ≤ c.K:=by
 have h:=FR.Z6q c.odd c.x c.Z7l
 have hf:=c.first
 change c.X^2+c.Y^2 ≤ 1 at hf
 change 1 ≤ c.X^2+∑ i,(1-(c.x i)^2) at h
 have hsum:(∑ i,(1-(c.x i)^2))=c.K:=by
   apply Finset.sum_congr rfl
   intro i hi
   nlinarith [c.circle i]
 rw [hsum] at h
 linarith
set_option maxHeartbeats 1000000 in
abbrev Z9z (i:Fin n) : |c.u i| ≤ (c.y i)^2:=by
 have hx:=c.Z7l i
 have ha:=c.alignment i
 rcases c.signs i with hs | hs
 · have hn:c.x i ≤ 0:=by rw [hs] at ha; linarith
   have hp:0 ≤ (-c.x i)*(1+c.x i):=
     mul_nonneg (by linarith) (by linarith [hx.1])
   dsimp [u]
   rw [hs,abs_of_nonpos (by linarith [hx.1] : -1-c.x i ≤ 0)]
   nlinarith [c.circle i]
 · have hn:0 ≤ c.x i:=by rw [hs] at ha; simpa using ha
   have hp:0 ≤ c.x i*(1-c.x i):=
     mul_nonneg hn (by linarith [hx.2])
   dsimp [u]
   rw [hs,abs_of_nonneg (by linarith [hx.2]:0 ≤ 1-c.x i)]
   nlinarith [c.circle i]
set_option maxHeartbeats 1000000 in
abbrev Za1 (i:Fin n) :
   (c.u i)^2=(c.y i)^2-2*c.x i*c.u i:=by
 rcases c.signs i with hs | hs <;> dsimp [u] <;> rw [hs] <;> nlinarith [c.circle i]
set_option maxHeartbeats 1000000 in
abbrev Zd4 (i:Fin n):0 ≤ c.x i*c.u i:=by
 have hx:=c.Z7l i
 have ha:=c.alignment i
 rcases c.signs i with hs | hs
 · have hn:c.x i ≤ 0:=by rw [hs] at ha; linarith
   dsimp [u];rw [hs]
   exact mul_nonneg_of_nonpos_of_nonpos hn (by linarith [hx.1])
 · have hn:0 ≤ c.x i:=by rw [hs] at ha;simpa using ha
   dsimp [u];rw [hs]
   exact mul_nonneg hn (by linarith [hx.2])
set_option maxHeartbeats 1000000 in
abbrev sum_u:(∑ i,c.u i)=1-c.X:=by
 simp only [u,Finset.sum_sub_distrib,c.population,X]
set_option maxHeartbeats 1000000 in
abbrev Z8 (f:Fin n → ℝ) (hf : ∀ i,|f i| ≤ (c.y i)^2) :
   |∑ i,f i| ≤ c.K:=by
 exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _=>hf i))
set_option maxHeartbeats 1000000 in
abbrev Z7i (a b:ℕ) (hb:2 ≤ b) (i:Fin n) :
   |(c.x i)^a*(c.y i)^b| ≤ (c.y i)^2:=by
 obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hb
 have hp : |c.x i|^a ≤ 1:=pow_le_one₀ (abs_nonneg _) (c.abs_x i)
 have hq : |c.y i|^d ≤ 1:=pow_le_one₀ (abs_nonneg _) (c.abs_y i)
 calc
   |(c.x i)^a*(c.y i)^(2+d)|=|c.x i|^a*(c.y i)^2*|c.y i|^d:=by
     rw [abs_mul,abs_pow,abs_pow,pow_add,sq_abs]
     ring
   _ ≤ 1*(c.y i)^2*1:=by
     exact mul_le_mul (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) hq
       (pow_nonneg (abs_nonneg _) _) (by positivity)
   _ = (c.y i)^2:=by ring
set_option maxHeartbeats 1000000 in
abbrev Z66 (a b:ℕ) (hb:2 ≤ b) :
   |∑ i,(c.x i)^a*(c.y i)^b| ≤ c.K:=
 c.Z8 _ (c.Z7i a b hb)
set_option maxHeartbeats 1000000 in
abbrev Z7k (a b:ℕ) (i:Fin n) :
   |(c.x i)^a*(c.y i)^b*c.u i| ≤ (c.y i)^2:=by
 have hp : |c.x i|^a ≤ 1:=pow_le_one₀ (abs_nonneg _) (c.abs_x i)
 have hq : |c.y i|^b ≤ 1:=pow_le_one₀ (abs_nonneg _) (c.abs_y i)
 rw [abs_mul,abs_mul,abs_pow,abs_pow]
 calc
   |c.x i|^a*|c.y i|^b*|c.u i| ≤ (1*1)*(c.y i)^2:=
     mul_le_mul (mul_le_mul hp hq (pow_nonneg (abs_nonneg _) _) (by norm_num))
       (c.Z9z i) (abs_nonneg _) (by norm_num)
   _ = (c.y i)^2:=by ring
set_option maxHeartbeats 1000000 in
abbrev Za0 (a b:ℕ) :
   |∑ i,(c.x i)^a*(c.y i)^b*c.u i| ≤ c.K:=
 c.Z8 _ (c.Z7k a b)
end Data
export Data (K X Y u Z2 K_le Z7l Z7m abs_x abs_y abs_X abs_Y Y_square_le Z9z Za1 Zd4 sum_u Z8 Z7i Z66 Z7k Za0)
end FQ
namespace FT
abbrev Z22 {a b:ℝ} (h:a^2+b^2=1) :
   (a^2-b^2)^2+(2*a*b)^2=1:=by
 have hid:(a^2-b^2)^2+(2*a*b)^2=(a^2+b^2)^2:=by ring
 rw [hid,h]
 norm_num
abbrev doubled_dot {a b c d:ℝ} (hab:a^2+b^2=1) (hcd:c^2+d^2=1) :
   (a^2-b^2)*(c^2-d^2)+(2*a*b)*(2*c*d)=2*(a*c+b*d)^2-1:=by
 have hid:(a^2-b^2)*(c^2-d^2)+(2*a*b)*(2*c*d)=
     2*(a*c+b*d)^2-(a^2+b^2)*(c^2+d^2):=by ring
 rw [hid,hab,hcd]
 ring
abbrev Z1z {a b c d:ℝ} (hab:a^2+b^2=1) (hcd:c^2+d^2=1) :
   |a*c+b*d| ≤ 1:=by
 have hc:(a*c+b*d)^2 ≤ 1:=by
   have hid:(a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2=(a*d-b*c)^2:=by ring
   rw [hab,hcd] at hid
   nlinarith [sq_nonneg (a*d-b*c)]
 nlinarith [sq_abs (a*c+b*d),sq_nonneg (|a*c+b*d|-1)]
abbrev Za3 {a p:ℝ} : (a^2)^(p/2)=|a|^p:=by
 rw [←sq_abs a,←Real.rpow_natCast |a| 2,←Real.rpow_mul (abs_nonneg a)]
 congr 1
 ring
abbrev Z4s (A:ℂ) :
   ∃ w:ℂ,‖w‖=1 ∧ w^2*A=(‖A‖:ℂ):=by
 let w:ℂ:=Complex.exp (((-Complex.arg A/2:ℝ):ℂ)*Complex.I)
 have hw : ‖w‖=1:=Complex.norm_exp_ofReal_mul_I _
 have he:w^2*Complex.exp ((Complex.arg A:ℂ)*Complex.I)=1:=by
   dsimp [w]
   rw [pow_two,←Complex.exp_add,←Complex.exp_add]
   convert Complex.exp_zero using 1 <;> congr 1 <;> push_cast <;> ring
 refine ⟨w,hw,?_⟩
 calc
   w^2*A=w^2*((‖A‖:ℂ)*Complex.exp ((Complex.arg A:ℂ)*Complex.I)):=
     congrArg (fun z:ℂ=>w^2*z) (Complex.norm_mul_exp_arg_mul_I A).symm
   _ = (‖A‖:ℂ)*(w^2*Complex.exp ((Complex.arg A:ℂ)*Complex.I)):=by ring
   _ = (‖A‖:ℂ):=by rw [he,mul_one]
abbrev Z10 {n:ℕ} (z:Fin n → ℂ) (hz : ∀ i,‖z i‖=1) :
   ∃ w:ℂ,‖w‖=1 ∧
     (∀ i,((w*z i).re)^2+((w*z i).im)^2=1) ∧
     (∑ i,(w*z i).re*(w*z i).im)=0 ∧
     (∑ i,((w*z i).im)^2) ≤ (n:ℝ)/2:=by
 obtain ⟨w,hw,hA⟩:=Z4s (∑ i,(z i)^2)
 have hs:(∑ i,(w*z i)^2)=((‖∑ i,(z i)^2‖:ℝ):ℂ):=by
   simpa only [mul_pow,←Finset.mul_sum] using hA
 have hc (i:Fin n):((w*z i).re)^2+((w*z i).im)^2=1:=by
   have hn : ‖w*z i‖=1:=by rw [norm_mul,hw,hz i,one_mul]
   have he:=Complex.sq_norm (w*z i)
   rw [hn] at he
   simpa only [Complex.normSq_apply,one_pow,pow_two,one_mul] using he.symm
 have him:=congrArg Complex.im hs
 have hre:=congrArg Complex.re hs
 have himsum:(∑ i,(w*z i)^2).im=∑ i,((w*z i)^2).im:=
   map_sum Complex.imAddGroupHom _ _
 have hresum:(∑ i,(w*z i)^2).re=∑ i,((w*z i)^2).re:=
   map_sum Complex.reAddGroupHom _ _
 have himpoint (a:ℂ):(a^2).im=2*(a.re*a.im):=by
   simp only [pow_two,Complex.mul_im]
   ring
 have hrepoint (a:ℂ):(a^2).re=a.re^2-a.im^2:=by
   simp only [pow_two,Complex.mul_re]
 have hcross:(∑ i,(w*z i).re*(w*z i).im)=0:=by
   rw [himsum] at him
   simp only [himpoint,Complex.ofReal_im] at him
   rw [←Finset.mul_sum] at him
   linarith
 have hsum:(∑ i,((w*z i).re)^2)+(∑ i,((w*z i).im)^2)=(n:ℝ):=by
   rw [←Finset.sum_add_distrib]
   simp only [hc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
 have hd:0 ≤ (∑ i,((w*z i).re)^2)-(∑ i,((w*z i).im)^2):=by
   have he:(∑ i,((w*z i).re)^2)-(∑ i,((w*z i).im)^2)=
       ‖∑ i,(z i)^2‖ :=by
     rw [hresum] at hre
     simpa only [hrepoint,Complex.ofReal_re,Finset.sum_sub_distrib] using hre
   rw [he]
   exact norm_nonneg _
 exact ⟨w,hw,hc,hcross,by linarith⟩
abbrev Z9v (w z q:ℂ) (hw : ‖w‖=1) :
   (w*z).re*(w*q).re+(w*z).im*(w*q).im=z.re*q.re+z.im*q.im:=by
 have hn:=Complex.sq_norm w
 rw [hw] at hn
 have hn':w.re^2+w.im^2=1:=by
   simpa only [Complex.normSq_apply,one_pow,pow_two,one_mul] using hn.symm
 simp only [Complex.mul_re,Complex.mul_im]
 calc
   _ = (w.re^2+w.im^2)*(z.re*q.re+z.im*q.im):=by ring
   _ = z.re*q.re+z.im*q.im:=by rw [hn',one_mul]
end FT
namespace FQ
namespace Data
variable {n:ℕ}
set_option maxHeartbeats 1000000 in
noncomputable def moment (c:Data n) (a b d:ℕ):ℝ:=
 ∑ i,(c.x i)^a*(c.y i)^b*(c.u i)^d
set_option maxHeartbeats 1000000 in
abbrev Z6a (c:Data n) (a b d:ℕ) :
   c.moment (a+2) b d=c.moment a b d-c.moment a (b+2) d:=by
 unfold moment
 rw [←Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 calc
   _ = ((c.x i)^2+(c.y i)^2)*(c.x i)^a*(c.y i)^b*(c.u i)^d-
       (c.x i)^a*(c.y i)^(b+2)*(c.u i)^d:=by
     simp only [pow_add,pow_two]
     ring
   _ = _:=by rw [c.circle i];ring
set_option maxHeartbeats 1000000 in
abbrev Z69 (c:Data n) (a b d:ℕ) :
   c.moment a b (d+2)=c.moment a (b+2) d-2*c.moment (a+1) b (d+1):=by
 unfold moment
 rw [Finset.mul_sum,←Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 rw [show (c.u i)^(d+2)=(c.u i)^d*(c.u i)^2 by rw [pow_add],c.Za1]
 simp only [pow_add,pow_one,pow_two]
 ring
set_option maxHeartbeats 1000000 in
abbrev Z6b (c:Data n) (b:ℕ) :
   c.moment 0 (b+2) 0=c.moment 0 b 0-c.moment 2 b 0:=by
 have h:=c.Z6a 0 b 0
 norm_num only [zero_add] at h
 linarith
set_option maxHeartbeats 1000000 in
abbrev moment_zero (c:Data n):c.moment 0 0 0=(n:ℝ):=by
 simp [moment]
set_option maxHeartbeats 1000000 in
abbrev Z67 (c:Data n):c.moment 1 1 0=0:=by
 simpa only [moment,pow_one,pow_zero,mul_one] using c.centered
set_option maxHeartbeats 1000000 in
abbrev Z68 (c:Data n):c.moment 0 0 1=1-c.moment 1 0 0:=by
 simpa only [moment,pow_one,pow_zero,one_mul,mul_one,X] using c.sum_u
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def raw (c:Data n):ℕ → ℝ
 | 0=>c.moment 0 2 0
 | 1=>1-c.moment 1 0 0
 | 2=>c.moment 0 1 0
 | 3=>c.moment 1 2 0
 | 4=>c.moment 0 3 0
 | 5=>c.moment 2 2 0
 | 6=>c.moment 2 4 0
 | 7=>c.moment 2 6 0
 | 8=>c.moment 1 3 0
 | 9=>c.moment 1 5 0
 | 10=>c.moment 1 7 0
 | 11=>c.moment 1 4 0
 | 12=>c.moment 1 6 0
 | 13=>c.moment 0 5 0
 | 14=>c.moment 0 7 0
 | 15=>c.moment 0 1 1
 | 16=>c.moment 0 2 1
 | 17=>c.moment 0 3 1
 | 18=>c.moment 0 4 1
 | 19=>c.moment 0 5 1
 | 20=>c.moment 0 6 1
 | 21=>c.moment 0 7 1
 | 22=>c.moment 1 0 1
 | 23=>c.moment 1 1 1
 | 24=>c.moment 1 2 1
 | 25=>c.moment 1 3 1
 | 26=>c.moment 1 4 1
 | 27=>c.moment 1 5 1
 | 28=>c.moment 1 6 1
 | 29=>n
 | _=>0
set_option maxHeartbeats 1000000 in
abbrev raw_K (c:Data n):c.raw 0=c.K:=by
 simp only [raw,moment,pow_zero,one_mul,mul_one,K]
set_option maxHeartbeats 1000000 in
abbrev raw_Y (c:Data n):c.raw 2=c.Y:=by
 simp only [raw,moment,pow_zero,pow_one,one_mul,mul_one,Y]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
abbrev raw_bound (c:Data n) (i:ℕ) (hi:i<29) (hY:i ≠ 2) :
   |c.raw i| ≤ c.K:=by
 have hm (a b:ℕ) (hb:2 ≤ b) : |c.moment a b 0| ≤ c.K:=by
   simpa only [moment,pow_zero,mul_one] using c.Z66 a b hb
 have hu (a b:ℕ) : |c.moment a b 1| ≤ c.K:=by
   simpa only [moment,pow_one] using c.Za0 a b
 have ht : |1-c.moment 1 0 0| ≤ c.K:=by
   rw [←c.Z68]
   exact hu 0 0
 interval_cases i <;>
   first
   | contradiction
   | exact ht
   | simpa only [raw] using hm 0 2 (by norm_num)
   | simpa only [raw] using hm 1 2 (by norm_num)
   | simpa only [raw] using hm 0 3 (by norm_num)
   | simpa only [raw] using hm 2 2 (by norm_num)
   | simpa only [raw] using hm 2 4 (by norm_num)
   | simpa only [raw] using hm 2 6 (by norm_num)
   | simpa only [raw] using hm 1 3 (by norm_num)
   | simpa only [raw] using hm 1 5 (by norm_num)
   | simpa only [raw] using hm 1 7 (by norm_num)
   | simpa only [raw] using hm 1 4 (by norm_num)
   | simpa only [raw] using hm 1 6 (by norm_num)
   | simpa only [raw] using hm 0 5 (by norm_num)
   | simpa only [raw] using hm 0 7 (by norm_num)
   | simpa only [raw] using hu 0 1
   | simpa only [raw] using hu 0 2
   | simpa only [raw] using hu 0 3
   | simpa only [raw] using hu 0 4
   | simpa only [raw] using hu 0 5
   | simpa only [raw] using hu 0 6
   | simpa only [raw] using hu 0 7
   | simpa only [raw] using hu 1 0
   | simpa only [raw] using hu 1 1
   | simpa only [raw] using hu 1 2
   | simpa only [raw] using hu 1 3
   | simpa only [raw] using hu 1 4
   | simpa only [raw] using hu 1 5
   | simpa only [raw] using hu 1 6
end Data
export Data (moment Z6a Z69 Z6b moment_zero Z67 Z68 raw raw_K raw_Y raw_bound)
end FQ
namespace FP
open FV FQ
set_option maxHeartbeats 1000000 in
noncomputable def varCode (i:ℕ):Zhr:= [([i],1)]
set_option maxHeartbeats 1000000 in
noncomputable def constCode (q:ℚ):Zhr:= [([],q)]
@[simp] lemma eval_var (v:ℕ → ℝ) (i:ℕ):eval v (varCode i)=v i:=by
 simp [varCode,eval]
@[simp] lemma eval_const (v:ℕ → ℝ) (q:ℚ):eval v (constCode q)=(q:ℝ):=by
 simp [constCode,eval]
set_option maxHeartbeats 1000000 in
noncomputable def baseCode (a b d:ℕ):Zhr:=
 match a,d with
 | 0,0=>match b with
   | 0=>varCode 29
   | 1=>varCode 2
   | 2=>varCode 0
   | 3=>varCode 4
   | 4=>add (varCode 0) (scale (-1) (varCode 5))
   | 5=>varCode 13
   | 6=>add (add (varCode 0) (scale (-1) (varCode 5))) (scale (-1) (varCode 6))
   | 7=>varCode 14
   | 8=>add (add (add (varCode 0) (scale (-1) (varCode 5)))
       (scale (-1) (varCode 6))) (scale (-1) (varCode 7))
   | _=> []
 | 1,0=>match b with
   | 0=>add (constCode 1) (scale (-1) (varCode 1))
   | 1=> []
   | 2=>varCode 3
   | 3=>varCode 8
   | 4=>varCode 11
   | 5=>varCode 9
   | 6=>varCode 12
   | 7=>varCode 10
   | _=> []
 | 0,1=>if b=0 then varCode 1 else varCode (14+b)
 | 1,1=>varCode (22+b)
 | _,_=> []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev eval_base {n:ℕ} (c:Data n) (a b d:ℕ)
   (ha:a ≤ 1) (hd:d ≤ 1) (ht:a+b+d ≤ 8) :
   eval c.raw (baseCode a b d)=c.moment a b d:=by
 have h4:c.moment 0 4 0=c.moment 0 2 0-c.moment 2 2 0:=c.Z6b 2
 have h6:c.moment 0 6 0=c.moment 0 2 0-c.moment 2 2 0-c.moment 2 4 0:=by
   have h:=c.Z6b 4
   rw [h4] at h
   exact h
 have h8:c.moment 0 8 0=c.moment 0 2 0-c.moment 2 2 0-
     c.moment 2 4 0-c.moment 2 6 0:=by
   have h:=c.Z6b 6
   rw [h6] at h
   exact h
 have hb:b ≤ 8:=by omega
 interval_cases a <;> interval_cases d <;> interval_cases b <;>
   first | omega | (simp [baseCode,eval_add,eval_scale,raw,h4,h6,h8,
     moment_zero,Z67,Z68] <;> ring)
set_option maxHeartbeats 1000000 in
noncomputable def Zf4:ℕ → ℕ → ℕ → ℕ → Zhr
 | 0,a,b,d=>baseCode a b d
 | fuel+1,a,b,d=>
     if 2 ≤ d then
       add (Zf4 fuel a (b+2) (d-2))
         (scale (-2) (Zf4 fuel (a+1) b (d-1)))
     else if 2 ≤ a then
       add (Zf4 fuel (a-2) b d)
         (scale (-1) (Zf4 fuel (a-2) (b+2) d))
     else baseCode a b d
set_option maxHeartbeats 1000000 in
noncomputable def reduceCode (a b d:ℕ):Zhr:=Zf4 (a+2*d+1) a b d
set_option maxHeartbeats 1000000 in
abbrev Zf5 {n:ℕ} (c:Data n) (fuel a b d:ℕ)
   (hw:a+2*d<fuel) (ht:a+b+d ≤ 8) :
   eval c.raw (Zf4 fuel a b d)=c.moment a b d:=by
 induction fuel generalizing a b d with
 | zero=>omega
 | succ fuel ih=>
   simp only [Zf4]
   split_ifs with hd ha
   · rw [eval_add,eval_scale,
       ih a (b+2) (d-2) (by omega) (by omega),
       ih (a+1) b (d-1) (by omega) (by omega)]
     have h:=c.Z69 a b (d-2)
     have h0:d-2+2=d:=by omega
     have h1:d-2+1=d-1:=by omega
     rw [h0,h1] at h
     norm_num
     linarith
   · rw [eval_add,eval_scale,
       ih (a-2) b d (by omega) (by omega),
       ih (a-2) (b+2) d (by omega) (by omega)]
     have h:=c.Z6a (a-2) b d
     have h0:a-2+2=a:=by omega
     rw [h0] at h
     norm_num
     linarith
   · exact eval_base c a b d (by omega) (by omega) ht
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev eval_reduce {n:ℕ} (c:Data n) (a b d:ℕ) (ht:a+b+d ≤ 8) :
   eval c.raw (reduceCode a b d)=c.moment a b d:=by
 exact Zf5 c (a+2*d+1) a b d (by omega) ht
end FP
namespace FV
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z1u (v:ℕ → ℝ) {K:ℝ}
   (hK:0 ≤ K) (hK1:K ≤ 3/2)
   (hY : |v 2| ≤ 1) (hY2:(v 2)^2 ≤ K)
   (m:List ℕ) (hdegree:m.length ≤ 3) (hnil:m ≠ []) (hYsingle:m ≠ [2])
   (hraw : ∀ i ∈ m,i ≠ 2 → |v i| ≤ K) :
   |(m.map v).prod| ≤ (9/4:ℝ) * K:=by
 have hwide (i:ℕ) (hi:i ∈ m) : |v i| ≤ 3/2:=by
   by_cases he:i=2
   · subst i
     exact hY.trans (by norm_num)
   · exact (hraw i hi he).trans hK1
 have hYY : |v 2| * |v 2| ≤ K:=by simpa only [←pow_two,sq_abs] using hY2
 have hC:K ≤ (9/4:ℝ) * K:=by
   simpa only [one_mul] using
     mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 9/4 by norm_num) hK
 have hC15:(3/2:ℝ) * K ≤ (9/4:ℝ) * K:=
   mul_le_mul_of_nonneg_right (by norm_num) hK
 have hKsq:K * K ≤ (3/2:ℝ) * K:=mul_le_mul_of_nonneg_right hK1 hK
 cases m with
 | nil=>contradiction
 | cons a m=>
   cases m with
   | nil=>
     have ha:a ≠ 2:=by intro ha;subst a;exact hYsingle rfl
     simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
       using (hraw a (by simp) ha).trans hC
   | cons b m=>
     cases m with
     | nil=>
       simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,abs_mul]
       by_cases ha:a=2
       · subst a
         by_cases hb:b=2
         · subst b
           exact hYY.trans hC
         · calc
             |v 2| * |v b| ≤ 1 * K:=
               mul_le_mul hY (hraw b (by simp) hb) (abs_nonneg _) (by norm_num)
             _ = K:=one_mul K
             _ ≤ (9/4:ℝ) * K:=hC
       · calc
           |v a| * |v b| ≤ K * (3/2):=
             mul_le_mul (hraw a (by simp) ha) (hwide b (by simp)) (abs_nonneg _) hK
           _ = (3/2:ℝ) * K:=mul_comm _ _
           _ ≤ (9/4:ℝ) * K:=hC15
     | cons d m=>
       have hm:m=[]:=by
         cases m with
         | nil=>rfl
         | cons e es=>simp only [List.length_cons] at hdegree;omega
       subst m
       simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,abs_mul]
       by_cases ha:a=2
       · subst a
         by_cases hb:b=2
         · subst b
           by_cases hd:d=2
           · subst d
             calc
               |v 2| * (|v 2| * |v 2|) = (|v 2| * |v 2|) * |v 2| :=(mul_assoc _ _ _).symm
               _ ≤ K * 1:=mul_le_mul hYY hY (abs_nonneg _) hK
               _ = K:=mul_one K
               _ ≤ (9/4:ℝ) * K:=hC
           · calc
               |v 2| * (|v 2| * |v d|) = (|v 2| * |v 2|) * |v d| :=(mul_assoc _ _ _).symm
               _ ≤ K * K:=mul_le_mul hYY (hraw d (by simp) hd) (abs_nonneg _) hK
               _ ≤ (3/2:ℝ) * K:=hKsq
               _ ≤ (9/4:ℝ) * K:=hC15
         · calc
             |v 2| * (|v b| * |v d|) = (|v 2| * |v b|) * |v d| :=(mul_assoc _ _ _).symm
             _ ≤ (1 * K) * (3/2):=
               mul_le_mul
                 (mul_le_mul hY (hraw b (by simp) hb) (abs_nonneg _) (by norm_num))
                 (hwide d (by simp)) (abs_nonneg _) (by simpa only [one_mul] using hK)
             _ = (3/2:ℝ) * K:=by ring
             _ ≤ (9/4:ℝ) * K:=hC15
       · calc
           |v a| * (|v b| * |v d|) ≤ K * ((3/2) * (3/2)):=
             mul_le_mul (hraw a (by simp) ha)
               (mul_le_mul (hwide b (by simp)) (hwide d (by simp)) (abs_nonneg _) (by norm_num))
               (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hK
           _ = (9/4:ℝ) * K:=by ring
noncomputable def Z1h (p:Zhr):ℚ:=(p.map fun a=> |a.2|).sum
abbrev Z9r (v:ℕ → ℝ) {K:ℝ}
   (hK:0 ≤ K) (hK1:K ≤ 3/2)
   (hY : |v 2| ≤ 1) (hY2:(v 2)^2 ≤ K)
   (p:Zhr)
   (hp : ∀ a ∈ p,a.1.length ≤ 3 ∧ a.1 ≠ [] ∧ a.1 ≠ [2] ∧
     ∀ i ∈ a.1,i ≠ 2 → |v i| ≤ K) :
   |eval v p| ≤ (Z1h p:ℝ) * ((9/4:ℝ) * K):=by
 revert hp
 induction p with
 | nil=>intro hp;simp [Z1h]
 | cons a p ih=>
   intro hp
   have ha:=hp a (by simp)
   have hm:=Z1u v hK hK1 hY hY2 a.1 ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
   have ht:=ih (fun b hb=>hp b (by simp [hb]))
   have he:=abs_add_le ((a.2:ℝ) * (a.1.map v).prod) (eval v p)
   have hmul:=mul_le_mul_of_nonneg_left hm (abs_nonneg (a.2:ℝ))
   rw [eval_cons]
   simp only [abs_mul] at he
   have hmass:(Z1h (a::p):ℝ)=abs (a.2:ℝ)+(Z1h p:ℝ):=by
     simp [Z1h,Rat.cast_abs]
   rw [hmass]
   calc
     _ ≤ abs (a.2:ℝ) * |(a.1.map v).prod|+|eval v p| :=he
     _ ≤ abs (a.2:ℝ) * ((9/4:ℝ) * K)+(Z1h p:ℝ) * ((9/4:ℝ) * K):=
       add_le_add hmul ht
     _ = (abs (a.2:ℝ)+(Z1h p:ℝ)) * ((9/4:ℝ) * K):=
       (add_mul _ _ _).symm
end FV
namespace FU
open FV FQ FP
structure Zht where
 a:ℕ
 b:ℕ
 d:ℕ
deriving DecidableEq,Repr
noncomputable def Zht.degree (e:Zht):ℕ:=e.a+e.b+e.d
noncomputable def Zht.add (e f:Zht):Zht:= ⟨e.a+f.a,e.b+f.b,e.d+f.d⟩
noncomputable def Zht.value {n:ℕ} (c:Data n) (i:Fin n) (e:Zht):ℝ:=
 (c.x i)^e.a*(c.y i)^e.b*(c.u i)^e.d
abbrev Zht.value_add {n:ℕ} (c:Data n) (i:Fin n) (e f:Zht) :
   (e.add f).value c i=e.value c i*f.value c i:=by
 simp only [Zht.add,Zht.value,pow_add]
 ring
abbrev Zhu:=List (ℚ × Zht)
noncomputable def pointValue {n:ℕ} (c:Data n) (i:Fin n) (w:Zhu):ℝ:=
 (w.map fun a=>(a.1:ℝ)*a.2.value c i).sum
noncomputable def shift (w:Zhu) (e:Zht):Zhu:=
 w.map fun a=>(a.1,a.2.add e)
abbrev Z7h {n:ℕ} (c:Data n) (i:Fin n) (w:Zhu) (e:Zht) :
   pointValue c i (shift w e)=pointValue c i w*e.value c i:=by
 induction w with
 | nil=>simp [pointValue,shift]
 | cons a w ih=>
   simp only [shift,List.map_cons,pointValue,List.sum_cons,List.map_map,
     Function.comp_apply] at ih ⊢
   simp only [Zht.value_add]
   rw [ih]
   ring
noncomputable def pointScale (q:ℚ) (w:Zhu):Zhu:=w.map fun a=>(q*a.1,a.2)
abbrev Z7g {n:ℕ} (c:Data n) (i:Fin n) (q:ℚ) (w:Zhu) :
   pointValue c i (pointScale q w)=(q:ℝ)*pointValue c i w:=by
 induction w with
 | nil=>simp [pointValue,pointScale]
 | cons a w ih=>
   simp only [pointScale,List.map_cons,pointValue,List.sum_cons,Rat.cast_mul] at ih ⊢
   rw [ih]
   ring
noncomputable def pointMul (p q:Zhu):Zhu:=
 p.flatMap fun a=>pointScale a.1 (shift q a.2)
abbrev Z7f {n:ℕ} (c:Data n) (i:Fin n) (p q:Zhu) :
   pointValue c i (pointMul p q)=pointValue c i p*pointValue c i q:=by
 induction p with
 | nil=>simp [pointMul,pointValue]
 | cons a p ih=>
   have happ (s t:Zhu):pointValue c i (s++t)=pointValue c i s+pointValue c i t:=by
     simp [pointValue]
   rw [pointMul,List.flatMap_cons,happ,Z7g,Z7h]
   change (a.1:ℝ)*(pointValue c i q*a.2.value c i)+pointValue c i (pointMul p q)=_
   rw [ih]
   simp only [pointValue,List.map_cons,List.sum_cons]
   ring
noncomputable def integral (w:Zhu):Zhr:=
 Zj (w.map fun a=>scale a.1 (reduceCode a.2.a a.2.b a.2.d))
abbrev eval_integral {n:ℕ} (c:Data n) (w:Zhu)
   (hw : ∀ a ∈ w,a.2.degree ≤ 8) :
   eval c.raw (integral w)=∑ i,pointValue c i w:=by
 rw [integral,Z2x]
 revert hw
 induction w with
 | nil=>intro hw;simp [pointValue]
 | cons a w ih=>
   intro hw
   have ha:=hw a (by simp)
   have ht:=ih (fun b hb=>hw b (by simp [hb]))
   simp only [List.map_cons,List.sum_cons,eval_scale]
   rw [eval_reduce c a.2.a a.2.b a.2.d ha,ht]
   simp only [pointValue,List.map_cons,List.sum_cons,Finset.sum_add_distrib,
     moment,Zht.value,←Finset.mul_sum]
abbrev Z38 {n:ℕ} (c:Data n) (w:Zhu) (e:Zht)
   (hw : ∀ a ∈ shift w e,a.2.degree ≤ 8) :
   eval c.raw (integral (shift w e))=∑ i,pointValue c i w*e.value c i:=by
 rw [eval_integral c _ hw]
 exact Finset.sum_congr rfl (fun i _=>Z7h c i w e)
noncomputable def gramMatrix {r:ℕ} (w:Zhu) (f:Fin r → Zht) :
   Fin r → Fin r → Zhr:=fun i j=>integral (shift w ((f i).add (f j)))
abbrev Z8x {ι κ:Type*} [Fintype ι] [Fintype κ]
   (w:ι → ℝ) (f:κ → ι → ℝ) (a:κ → ℝ) :
   (∑ i,∑ j,a i*a j*(∑ k,w k*f i k*f j k))=
     ∑ k,w k*(∑ i,a i*f i k)^2:=by
 simp_rw [Finset.mul_sum]
 calc
   _ = ∑ i,∑ k,∑ j,a i*a j*(w k*f i k*f j k):=
     Finset.sum_congr rfl (fun i _=>Finset.sum_comm)
   _ = ∑ k,∑ i,∑ j,a i*a j*(w k*f i k*f j k):=Finset.sum_comm
   _ = _:=by
     apply Finset.sum_congr rfl
     intro k hk
     rw [pow_two,Finset.sum_mul_sum,Finset.mul_sum]
     apply Finset.sum_congr rfl
     intro i hi
     rw [Finset.mul_sum]
     exact Finset.sum_congr rfl (fun j _=>by ring)
abbrev Z4p {n r:ℕ} (c:Data n) (w:Zhu)
   (f:Fin r → Zht) (hw : ∀ i,0 ≤ pointValue c i w)
   (hdegree : ∀ i j,∀ a ∈ shift w ((f i).add (f j)),a.2.degree ≤ 8)
   (a:Fin r → ℝ) :
   0 ≤ ∑ i,∑ j,a i*a j*eval c.raw (gramMatrix w f i j):=by
 have he (i j:Fin r):eval c.raw (gramMatrix w f i j)=
     ∑ k,pointValue c k w*(f i).value c k*(f j).value c k:=by
   rw [gramMatrix,Z38 c w _ (hdegree i j)]
   exact Finset.sum_congr rfl (fun k _=>by rw [Zht.value_add];ring)
 simp_rw [he]
 rw [Z8x]
 exact Finset.sum_nonneg (fun i _=>mul_nonneg (hw i) (sq_nonneg _))
noncomputable def Zb0:Fin 13 → Zhu
 | ⟨0,_⟩ => [(1,⟨0,0,0⟩)]
 | ⟨1,_⟩ => [(1,⟨2,0,0⟩)]
 | ⟨2,_⟩ => [(1,⟨0,0,0⟩),(1,⟨1,0,0⟩)]
 | ⟨3,_⟩ => [(1,⟨0,0,0⟩),(-1,⟨1,0,0⟩)]
 | ⟨4,_⟩ => [(1,⟨0,0,0⟩),(1,⟨0,1,0⟩)]
 | ⟨5,_⟩ => [(1,⟨0,0,0⟩),(-1,⟨0,1,0⟩)]
 | ⟨6,_⟩ => [(1,⟨0,2,0⟩)]
 | ⟨7,_⟩ => [(1,⟨0,0,0⟩),(1,⟨1,0,0⟩),(1,⟨0,0,1⟩)]
 | ⟨8,_⟩ => [(1,⟨0,0,0⟩),(-1,⟨1,0,0⟩),(-1,⟨0,0,1⟩)]
 | ⟨9,_⟩ => [(1,⟨1,0,1⟩)]
 | ⟨10,_⟩ => [(1,⟨0,2,0⟩),(-1,⟨1,0,1⟩)]
 | ⟨11,_⟩ => [(1/2,⟨0,0,1⟩),(1/2,⟨0,2,0⟩),(-1/2,⟨1,0,1⟩)]
 | ⟨12,_⟩ => [(-1/2,⟨0,0,1⟩),(1/2,⟨0,2,0⟩),(-1/2,⟨1,0,1⟩)]
abbrev Zb1 {n:ℕ} (c:Data n) (j:Fin 13) (i:Fin n) :
   0 ≤ pointValue c i (Zb0 j):=by
 have hx:=c.Z7l i
 have hy:=c.Z7m i
 have hr:=c.Za1 i
 have hu:=c.Zd4 i
 have hdplus:0 ≤ (c.u i+(c.y i)^2-c.x i*c.u i)/2:=by
   rcases c.signs i with hs | hs <;> dsimp [u] <;> rw [hs] <;> nlinarith [c.circle i]
 have hdminus:0 ≤ (-c.u i+(c.y i)^2-c.x i*c.u i)/2:=by
   rcases c.signs i with hs | hs <;> dsimp [u] <;> rw [hs] <;> nlinarith [c.circle i]
 have hsp:0 ≤ 1+c.x i+c.u i:=by
   dsimp [u]
   rcases c.signs i with hs | hs <;> rw [hs] <;> linarith
 have hsm:0 ≤ 1-c.x i-c.u i:=by
   dsimp [u]
   rcases c.signs i with hs | hs <;> rw [hs] <;> linarith
 fin_cases j <;> norm_num [Zb0,pointValue,Zht.value] <;>
   nlinarith [sq_nonneg (c.x i),sq_nonneg (c.y i),sq_nonneg (c.u i)]
end FU
namespace FV
abbrev Bounded (b:ℕ) (p:Zhr):Prop:= ∀ a ∈ p,∀ i ∈ a.1,i<b
abbrev bounded_nil (b:ℕ):Bounded b []:=by simp [Bounded]
abbrev Zr (b:ℕ) (a:List ℕ × ℚ) (p:Zhr) :
   Bounded b (a::p) ↔ (∀ i ∈ a.1,i<b) ∧ Bounded b p:=by simp [Bounded]
abbrev Zp {b:ℕ} {p q:Zhr} (hp:Bounded b p) (hq:Bounded b q) :
   Bounded b (p++q):=by
 intro a ha
 rcases List.mem_append.mp ha with ha | ha
 · exact hp a ha
 · exact hq a ha
abbrev Zs (b fuel:ℕ) (p q:Zhr) (hp:Bounded b p) (hq:Bounded b q) :
   Bounded b (merge fuel p q):=by
 induction fuel generalizing p q with
 | zero=>exact Zp hp hq
 | succ fuel ih=>
   cases p with
   | nil=>exact hq
   | cons a p=>
     obtain ⟨ha,hp⟩:=(Zr b a p).mp hp
     cases q with
     | nil=>exact (Zr b a p).mpr ⟨ha,hp⟩
     | cons c q=>
       obtain ⟨hc,hq⟩:=(Zr b c q).mp hq
       by_cases he:a.1=c.1
       · simp only [merge,he,if_true]
         apply (Zr _ _ _).mpr
         exact ⟨by simpa only [he] using ha,ih p q hp hq⟩
       · by_cases hl:encode a.1<encode c.1
         · simp only [merge,he,hl,if_false,if_true]
           apply (Zr _ _ _).mpr
           exact ⟨ha,ih p (c::q) hp ((Zr _ _ _).mpr ⟨hc,hq⟩)⟩
         · simp only [merge,he,hl,if_false]
           apply (Zr _ _ _).mpr
           exact ⟨hc,ih (a::p) q ((Zr _ _ _).mpr ⟨ha,hp⟩) hq⟩
abbrev bounded_add {b:ℕ} {p q:Zhr} (hp:Bounded b p) (hq:Bounded b q) :
   Bounded b (add p q):=Zs b _ p q hp hq
abbrev Zv {b:ℕ} (r:ℚ) {p:Zhr} (hp:Bounded b p) :
   Bounded b (scale r p):=by
 intro a ha
 obtain ⟨c,hc,rfl⟩:=List.mem_map.mp ha
 exact hp c hc
abbrev Z33 (v w:ℕ → ℝ) (b:ℕ) (p:Zhr)
   (hv : ∀ i,i<b → v i=w i) (hp:Bounded b p):eval v p=eval w p:=by
 revert hp
 induction p with
 | nil=>intro hp;rfl
 | cons a p ih=>
   intro hp
   obtain ⟨ha,hp⟩:=(Zr b a p).mp hp
   have hm:a.1.map v=a.1.map w:=List.map_congr_left (fun i hi=>hv i (ha i hi))
   rw [eval_cons,eval_cons,hm,ih hp]
end FV
namespace FP
open FV FQ
abbrev Zq (a b d:ℕ) (ha:a ≤ 1) (hd:d ≤ 1) (ht:a+b+d ≤ 8) :
   Bounded 30 (baseCode a b d):=by
 have hb:b ≤ 8:=by omega
 interval_cases a <;> interval_cases d <;> interval_cases b <;>
   first | omega | decide +kernel
abbrev Zf6 (fuel a b d:ℕ)
   (hw:a+2*d<fuel) (ht:a+b+d ≤ 8):Bounded 30 (Zf4 fuel a b d):=by
 induction fuel generalizing a b d with
 | zero=>omega
 | succ fuel ih=>
   simp only [Zf4]
   split_ifs with hd ha
   · exact bounded_add (ih a (b+2) (d-2) (by omega) (by omega))
       (Zv (-2) (ih (a+1) b (d-1) (by omega) (by omega)))
   · exact bounded_add (ih (a-2) b d (by omega) (by omega))
       (Zv (-1) (ih (a-2) (b+2) d (by omega) (by omega)))
   · exact Zq a b d (by omega) (by omega) ht
abbrev Zu (a b d:ℕ) (ht:a+b+d ≤ 8):Bounded 30 (reduceCode a b d):=by
 exact Zf6 (a+2*d+1) a b d (by omega) ht
abbrev Z3i {n:ℕ} (c:Data n) (v:ℕ → ℝ)
   (hv : ∀ i,i<30 → v i=c.raw i) (a b d:ℕ) (ht:a+b+d ≤ 8) :
   eval v (reduceCode a b d)=c.moment a b d:=by
 rw [Z33 v c.raw 30 _ hv (Zu a b d ht)]
 exact eval_reduce c a b d ht
end FP
namespace Fg
open FV FP FQ FU
abbrev Z5 (r:ℕ):=Fin r → Zht
abbrev Zhs (r:ℕ):=List (Zhr × Z5 r)
noncomputable def Z89:List Zhr → Zhr
 | []=>constCode 1
 | p::ps=>mul p (Z89 ps)
abbrev Z3f (v:ℕ → ℝ) (ps:List Zhr) :
   eval v (Z89 ps)=(ps.map (eval v)).prod:=by
 induction ps with
 | nil=>simp [Z89]
 | cons p ps ih=>simp only [Z89,eval_mul,ih,List.map_cons,List.prod_cons]
noncomputable def Z6d {n r:ℕ} (c:Data n) (x:Fin r → Fin n)
   (e:Z5 r):ℝ:= ∏ j,(e j).value c (x j)
noncomputable def value {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (p:Zhs r):ℝ:=
 (p.map fun a=>eval v a.1*Z6d c x a.2).sum
noncomputable def Z6c {r:ℕ} (e:Z5 r):Zhr:=
 Z89 (List.ofFn fun j=>reduceCode (e j).a (e j).b (e j).d)
abbrev Z3b {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (hv : ∀ i,i<30 → v i=c.raw i) (e:Z5 r)
   (he : ∀ j,(e j).degree ≤ 8) :
   eval v (Z6c e)=∑ x:Fin r → Fin n,Z6d c x e:=by
 have hmoment (j:Fin r) :
     eval v (reduceCode (e j).a (e j).b (e j).d)=∑ i,(e j).value c i:=by
   rw [Z3i c v hv _ _ _ (he j)]
   rfl
 simp only [Z6c,Z3f,List.map_ofFn,List.prod_ofFn,
   Function.comp_apply,hmoment]
 exact Fintype.prod_sum (fun j i=>(e j).value c i)
noncomputable def integral {r:ℕ} (p:Zhs r):Zhr:=
 Zj (p.map fun a=>mul a.1 (Z6c a.2))
abbrev eval_integral {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (hv : ∀ i,i<30 → v i=c.raw i) (p:Zhs r)
   (hp : ∀ a ∈ p,∀ j,(a.2 j).degree ≤ 8) :
   eval v (integral p)=∑ x:Fin r → Fin n,value c v x p:=by
 rw [integral,Z2x]
 revert hp
 induction p with
 | nil=>intro hp;simp [value]
 | cons a p ih=>
   intro hp
   have ha:=hp a (by simp)
   have ht:=ih (fun b hb=>hp b (by simp [hb]))
   simp only [List.map_cons,List.sum_cons,eval_mul]
   rw [Z3b c v hv a.2 ha,ht]
   simp only [value,List.map_cons,List.sum_cons,Finset.sum_add_distrib,←Finset.mul_sum]
noncomputable def Z26 (j:ℕ) (e:Zht):List ℕ:=
 List.replicate e.a (31+3*j)++List.replicate e.b (32+3*j)++List.replicate e.d (33+3*j)
noncomputable def Z27 {r:ℕ} (e:Z5 r):List ℕ:=
 (List.ofFn fun j=>Z26 j.val (e j)).flatten
noncomputable def encode {r:ℕ} (p:Zhs r):Zhr:=
 Zj (p.map fun a=>mul a.1 [(Z27 a.2,1)])
noncomputable def environment {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (i:ℕ):ℝ:=
 if i<31 then v i else
   if hj:(i-31)/3<r then
     match (i-31)%3 with
     | 0=>c.x (x ⟨(i-31)/3,hj⟩)
     | 1=>c.y (x ⟨(i-31)/3,hj⟩)
     | _=>c.u (x ⟨(i-31)/3,hj⟩)
   else 0
abbrev Z2t {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (i:ℕ) (hi:i<31):environment c v x i=v i:=by
 simp only [environment,if_pos hi]
abbrev Z2u {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (j:Fin r):environment c v x (31+3*j.val)=c.x (x j):=by
 have hn : ¬31+3*j.val<31:=by omega
 have hd:(31+3*j.val-31)/3=j.val:=by omega
 have hm:(31+3*j.val-31)%3=0:=by omega
 simp only [environment,if_neg hn,hd,hm,dif_pos j.isLt]
abbrev Z2v {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (j:Fin r):environment c v x (32+3*j.val)=c.y (x j):=by
 have hn : ¬32+3*j.val<31:=by omega
 have hd:(32+3*j.val-31)/3=j.val:=by omega
 have hm:(32+3*j.val-31)%3=1:=by omega
 simp only [environment,if_neg hn,hd,hm,dif_pos j.isLt]
abbrev environment_u {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (j:Fin r):environment c v x (33+3*j.val)=c.u (x j):=by
 have hn : ¬33+3*j.val<31:=by omega
 have hd:(33+3*j.val-31)/3=j.val:=by omega
 have hm:(33+3*j.val-31)%3=2:=by omega
 simp only [environment,if_neg hn,hd,hm,dif_pos j.isLt]
abbrev Z29 {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (j:Fin r) (e:Zht) :
   ((Z26 j.val e).map (environment c v x)).prod=e.value c (x j):=by
 simp only [Z26,List.map_append,List.prod_append,List.map_replicate,
   List.prod_replicate,Z2u,Z2v,environment_u,Zht.value]
abbrev Z2b {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (e:Z5 r) :
   ((Z27 e).map (environment c v x)).prod=Z6d c x e:=by
 simp only [Z27,List.map_flatten,List.prod_flatten,List.map_map,
   List.map_ofFn,List.prod_ofFn,Function.comp_apply,Z29,Z6d]
abbrev eval_encode {n r:ℕ} (c:Data n) (v:ℕ → ℝ) (x:Fin r → Fin n)
   (p:Zhs r) (hp : ∀ a ∈ p,Bounded 31 a.1) :
   eval (environment c v x) (encode p)=value c v x p:=by
 rw [encode,Z2x]
 simp only [List.map_map,Function.comp_apply]
 unfold value
 congr 1
 apply List.map_congr_left
 intro a ha
 change eval (environment c v x) (mul a.1 [(Z27 a.2,1)])=
   eval v a.1*Z6d c x a.2
 have hc:eval (environment c v x) a.1=eval v a.1:=
   Z33 _ _ 31 _ (fun i hi=>Z2t c v x i hi) (hp a ha)
 rw [eval_mul,hc]
 simp only [eval_cons,eval_nil,Rat.cast_one,one_mul,add_zero,Z2b]
abbrev Z5d {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (hv : ∀ i,i<30 → v i=c.raw i) (p:Zhs r) (q:Zhr)
   (hdegree : ∀ a ∈ p,∀ j,(a.2 j).degree ≤ 8)
   (hcoefficients : ∀ a ∈ p,Bounded 31 a.1) (hcheck:encode p=q) :
   eval v (integral p)=∑ x:Fin r → Fin n,eval (environment c v x) q:=by
 rw [eval_integral c v hv p hdegree]
 apply Finset.sum_congr rfl
 intro x hx
 rw [←hcheck,eval_encode c v x p hcoefficients]
end Fg
namespace FV
open FP
noncomputable def bind (ρ:ℕ → Zhr) (p:Zhr):Zhr:=
 Zj (p.map fun a=>scale a.2 (Fg.Z89 (a.1.map ρ)))
abbrev eval_bind (v:ℕ → ℝ) (ρ:ℕ → Zhr) (p:Zhr) :
   eval v (bind ρ p)=eval (fun i=>eval v (ρ i)) p:=by
 rw [bind,Z2x]
 simp only [List.map_map,Function.comp_apply]
 change (p.map (fun a=>eval v (scale a.2 (Fg.Z89 (a.1.map ρ))))).sum=
   (p.map (fun a=>(a.2:ℝ)*(a.1.map (fun i=>eval v (ρ i))).prod)).sum
 congr 1
 apply List.map_congr_left
 intro a ha
 rw [eval_scale,Fg.Z3f]
 simp only [List.map_map,Function.comp_apply]
 rfl
noncomputable def bindAt (i:ℕ) (replacement:Zhr) (p:Zhr):Zhr:=
 bind (fun j=>if j=i then replacement else varCode j) p
abbrev eval_bindAt (v:ℕ → ℝ) (i:ℕ) (replacement p:Zhr) :
   eval v (bindAt i replacement p)=eval (Function.update v i (eval v replacement)) p:=by
 rw [bindAt,eval_bind]
 congr 1
 funext j
 by_cases hj:j=i
 · subst j;simp
 · simp [hj]
end FV
namespace FQ
noncomputable def Z6z {n:ℕ} (c:Data n) (inverse:ℝ):ℕ → ℝ:=
 Function.update c.raw 30 inverse
abbrev Z72 {n:ℕ} (c:Data n) (inverse:ℝ) (i:ℕ) (hi:i<30) :
   Z6z c inverse i=c.raw i:=by
 simp [Z6z,ne_of_lt hi]
abbrev Z70 {n:ℕ} (c:Data n) (inverse:ℝ) :
   Z6z c inverse 29=(n:ℝ):=by simp [Z6z,raw]
abbrev Z71 {n:ℕ} (c:Data n) (inverse:ℝ) :
   Z6z c inverse 30=inverse:=by simp [Z6z]
abbrev Z73 {n:ℕ} (c:Data n) (hn:0 < n) :
   Z6z c (1/(n:ℝ)) 29*Z6z c (1/(n:ℝ)) 30=1:=by
 rw [Z70,Z71]
 exact mul_one_div_cancel (by exact_mod_cast hn.ne':(n:ℝ) ≠ 0)
abbrev Z36 (c:Data 7) (p:FV.Zhr) :
   FV.eval c.raw (FV.bindAt 29 (FP.constCode 7) p)=
     FV.eval c.raw p:=by
 rw [FV.eval_bindAt,FP.eval_const]
 have he:Function.update c.raw 29 ((7:ℚ):ℝ)=c.raw:=by
   funext i
   by_cases hi:i=29
   · subst i;simp [raw]
   · simp [hi]
 rw [he]
end FQ
namespace FK
open FV FP
noncomputable def powerCode (p:Zhr):ℕ → Zhr
 | 0=>constCode 1
 | k+1=>mul (powerCode p k) p
abbrev Z3e (v:ℕ → ℝ) (p:Zhr) (k:ℕ) :
   eval v (powerCode p k)=(eval v p)^k:=by
 induction k with
 | zero=>simp [powerCode]
 | succ k ih=>rw [powerCode,eval_mul,ih,pow_succ]
noncomputable def risingCode (d:Zhr):ℕ → Zhr
 | 0=>constCode 1
 | k+1=>scale (1/(k+1:ℚ)) (mul (risingCode d k) (add d (constCode k)))
noncomputable def risingValue (d:ℝ):ℕ → ℝ
 | 0=>1
 | k+1=>(1/(k+1:ℝ))*(risingValue d k*(d+k))
abbrev Z3k (v:ℕ → ℝ) (d:Zhr) (k:ℕ) :
   eval v (risingCode d k)=risingValue (eval v d) k:=by
 induction k with
 | zero=>simp [risingCode,risingValue]
 | succ k ih=>
   rw [risingCode,eval_scale,eval_mul,eval_add,eval_const,ih,risingValue]
   push_cast
   ring
noncomputable def Zn (d t:Zhr) (order:ℕ):Zhr:=
 mul t (Zj ((List.range (order+1)).map fun (j:ℕ)=>
   mul (risingCode d j) (powerCode (subCode (constCode 1) t) j)))
noncomputable def logFiveCode (t:Zhr):Zhr:=
 mul t (Zj ((List.range 5).map fun (j:ℕ)=>
   scale (1/((j:ℚ)+1)) (powerCode (subCode (constCode 1) t) (j+1))))
noncomputable def Z14 {r:ℕ} (i j:Fin r):Zhr:=
 scale (1/2) (Zj [constCode 1,
   mul (varCode (31+3*i.val)) (varCode (31+3*j.val)),
   mul (varCode (32+3*i.val)) (varCode (32+3*j.val))])
end FK
namespace FD
noncomputable def wordBytes:ℕ → ℕ → List ℕ
 | 0,_=> []
 | k+1,w=>w%256 :: wordBytes k (w/256)
noncomputable def Zgz:ℕ → ℕ → List ℕ → List ℕ
 | _,_,[]=> []
 | value,place,b::bs=>
     let v:=value+(b%128)*place
     if b<128 then v::Zgz 0 1 bs
     else Zgz v (128*place) bs
noncomputable def decodeWords (ws:Array ℕ):List ℕ:=
 Zgz 0 1 (ws.toList.flatMap (wordBytes 128))
noncomputable def signed (a:ℕ):ℤ:=if a%2=0 then (a/2:ℕ) else -((a/2:ℕ):ℤ)-1
end FD
namespace Fh
open FV FU FP Fg FK
noncomputable def qSeven:Zhs 2:= [([([],(1104996844982809217/2048000000000000000))],![⟨0,0,0⟩,⟨0,0,0⟩]),([([],(492303774337355249/1024000000000000000))],![⟨0,1,0⟩,⟨0,1,0⟩]),([([],(-28817242548569981/1024000000000000000))],![⟨0,2,0⟩,⟨0,2,0⟩]),([([],(13369878569661581/1024000000000000000))],![⟨0,3,0⟩,⟨0,3,0⟩]),([([],(-18166470131029/2048000000000000))],![⟨0,4,0⟩,⟨0,4,0⟩]),([([],(5649772210750019/1024000000000000000))],![⟨0,5,0⟩,⟨0,5,0⟩]),([([],(-2516344551018419/1024000000000000000))],![⟨0,6,0⟩,⟨0,6,0⟩]),([([],(676574882233151/1024000000000000000))],![⟨0,7,0⟩,⟨0,7,0⟩]),([([],(-163200652603417/2048000000000000000))],![⟨0,8,0⟩,⟨0,8,0⟩]),([([],(492303774337355249/1024000000000000000))],![⟨1,0,0⟩,⟨1,0,0⟩]),([([],(-28817242548569981/512000000000000000))],![⟨1,1,0⟩,⟨1,1,0⟩]),([([],(40109635708984743/1024000000000000000))],![⟨1,2,0⟩,⟨1,2,0⟩]),([([],(-18166470131029/512000000000000))],![⟨1,3,0⟩,⟨1,3,0⟩]),([([],(5649772210750019/204800000000000000))],![⟨1,4,0⟩,⟨1,4,0⟩]),([([],(-7549033653055257/512000000000000000))],![⟨1,5,0⟩,⟨1,5,0⟩]),([([],(4736024175632057/1024000000000000000))],![⟨1,6,0⟩,⟨1,6,0⟩]),([([],(-163200652603417/256000000000000000))],![⟨1,7,0⟩,⟨1,7,0⟩]),([([],(-28817242548569981/1024000000000000000))],![⟨2,0,0⟩,⟨2,0,0⟩]),([([],(40109635708984743/1024000000000000000))],![⟨2,1,0⟩,⟨2,1,0⟩]),([([],(-54499410393087/1024000000000000))],![⟨2,2,0⟩,⟨2,2,0⟩]),([([],(5649772210750019/102400000000000000))],![⟨2,3,0⟩,⟨2,3,0⟩]),([([],(-7549033653055257/204800000000000000))],![⟨2,4,0⟩,⟨2,4,0⟩]),([([],(14208072526896171/1024000000000000000))],![⟨2,5,0⟩,⟨2,5,0⟩]),([([],(-1142404568223919/512000000000000000))],![⟨2,6,0⟩,⟨2,6,0⟩]),([([],(13369878569661581/1024000000000000000))],![⟨3,0,0⟩,⟨3,0,0⟩]),([([],(-18166470131029/512000000000000))],![⟨3,1,0⟩,⟨3,1,0⟩]),([([],(5649772210750019/102400000000000000))],![⟨3,2,0⟩,⟨3,2,0⟩]),([([],(-2516344551018419/51200000000000000))],![⟨3,3,0⟩,⟨3,3,0⟩]),([([],(4736024175632057/204800000000000000))],![⟨3,4,0⟩,⟨3,4,0⟩]),([([],(-1142404568223919/256000000000000000))],![⟨3,5,0⟩,⟨3,5,0⟩]),([([],(-18166470131029/2048000000000000))],![⟨4,0,0⟩,⟨4,0,0⟩]),([([],(5649772210750019/204800000000000000))],![⟨4,1,0⟩,⟨4,1,0⟩]),([([],(-7549033653055257/204800000000000000))],![⟨4,2,0⟩,⟨4,2,0⟩]),([([],(4736024175632057/204800000000000000))],![⟨4,3,0⟩,⟨4,3,0⟩]),([([],(-1142404568223919/204800000000000000))],![⟨4,4,0⟩,⟨4,4,0⟩]),([([],(5649772210750019/1024000000000000000))],![⟨5,0,0⟩,⟨5,0,0⟩]),([([],(-7549033653055257/512000000000000000))],![⟨5,1,0⟩,⟨5,1,0⟩]),([([],(14208072526896171/1024000000000000000))],![⟨5,2,0⟩,⟨5,2,0⟩]),([([],(-1142404568223919/256000000000000000))],![⟨5,3,0⟩,⟨5,3,0⟩]),([([],(-2516344551018419/1024000000000000000))],![⟨6,0,0⟩,⟨6,0,0⟩]),([([],(4736024175632057/1024000000000000000))],![⟨6,1,0⟩,⟨6,1,0⟩]),([([],(-1142404568223919/512000000000000000))],![⟨6,2,0⟩,⟨6,2,0⟩]),([([],(676574882233151/1024000000000000000))],![⟨7,0,0⟩,⟨7,0,0⟩]),([([],(-163200652603417/256000000000000000))],![⟨7,1,0⟩,⟨7,1,0⟩]),([([],(-163200652603417/2048000000000000000))],![⟨8,0,0⟩,⟨8,0,0⟩])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z8h : ∀ a ∈ qSeven,∀ j,(a.2 j).degree ≤ 8:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z8g : ∀ a ∈ qSeven,Bounded 31 a.1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z8k : ∀ a ∈ qSeven,∀ j,(a.2 j).d=0:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z8i:Fg.encode qSeven=Zn (constCode (11/100)) (Z14 (0:Fin 2) 1) 7:=by
 decide +kernel
noncomputable def logFive:Zhs 2:= [([([],(661/1920))],![⟨0,0,0⟩,⟨0,0,0⟩]),([([],(-269/1920))],![⟨0,1,0⟩,⟨0,1,0⟩]),([([],(-9/32))],![⟨0,2,0⟩,⟨0,2,0⟩]),([([],(23/192))],![⟨0,3,0⟩,⟨0,3,0⟩]),([([],(-23/384))],![⟨0,4,0⟩,⟨0,4,0⟩]),([([],(13/640))],![⟨0,5,0⟩,⟨0,5,0⟩]),([([],(-1/320))],![⟨0,6,0⟩,⟨0,6,0⟩]),([([],(-269/1920))],![⟨1,0,0⟩,⟨1,0,0⟩]),([([],(-9/16))],![⟨1,1,0⟩,⟨1,1,0⟩]),([([],(23/64))],![⟨1,2,0⟩,⟨1,2,0⟩]),([([],(-23/96))],![⟨1,3,0⟩,⟨1,3,0⟩]),([([],(13/128))],![⟨1,4,0⟩,⟨1,4,0⟩]),([([],(-3/160))],![⟨1,5,0⟩,⟨1,5,0⟩]),([([],(-9/32))],![⟨2,0,0⟩,⟨2,0,0⟩]),([([],(23/64))],![⟨2,1,0⟩,⟨2,1,0⟩]),([([],(-23/64))],![⟨2,2,0⟩,⟨2,2,0⟩]),([([],(13/64))],![⟨2,3,0⟩,⟨2,3,0⟩]),([([],(-3/64))],![⟨2,4,0⟩,⟨2,4,0⟩]),([([],(23/192))],![⟨3,0,0⟩,⟨3,0,0⟩]),([([],(-23/96))],![⟨3,1,0⟩,⟨3,1,0⟩]),([([],(13/64))],![⟨3,2,0⟩,⟨3,2,0⟩]),([([],(-1/16))],![⟨3,3,0⟩,⟨3,3,0⟩]),([([],(-23/384))],![⟨4,0,0⟩,⟨4,0,0⟩]),([([],(13/128))],![⟨4,1,0⟩,⟨4,1,0⟩]),([([],(-3/64))],![⟨4,2,0⟩,⟨4,2,0⟩]),([([],(13/640))],![⟨5,0,0⟩,⟨5,0,0⟩]),([([],(-3/160))],![⟨5,1,0⟩,⟨5,1,0⟩]),([([],(-1/320))],![⟨6,0,0⟩,⟨6,0,0⟩])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z5u : ∀ a ∈ logFive,∀ j,(a.2 j).degree ≤ 8:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z5t : ∀ a ∈ logFive,Bounded 31 a.1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z5x : ∀ a ∈ logFive,∀ j,(a.2 j).d=0:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z5v:Fg.encode logFive=logFiveCode (Z14 (0:Fin 2) 1):=by
 decide +kernel
noncomputable def jTwo:Zhs 2:= [([([],(1/8))],![⟨0,0,0⟩,⟨0,0,0⟩]),([([],(-1/8))],![⟨0,1,0⟩,⟨0,1,0⟩]),([([],(-1/8))],![⟨0,2,0⟩,⟨0,2,0⟩]),([([],(1/8))],![⟨0,3,0⟩,⟨0,3,0⟩]),([([],(-1/8))],![⟨1,0,0⟩,⟨1,0,0⟩]),([([],(-1/4))],![⟨1,1,0⟩,⟨1,1,0⟩]),([([],(3/8))],![⟨1,2,0⟩,⟨1,2,0⟩]),([([],(-1/8))],![⟨2,0,0⟩,⟨2,0,0⟩]),([([],(3/8))],![⟨2,1,0⟩,⟨2,1,0⟩]),([([],(1/8))],![⟨3,0,0⟩,⟨3,0,0⟩])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev jTwo_degree : ∀ a ∈ jTwo,∀ j,(a.2 j).degree ≤ 8:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z5g : ∀ a ∈ jTwo,Bounded 31 a.1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z5j : ∀ a ∈ jTwo,∀ j,(a.2 j).d=0:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z5h:Fg.encode jTwo=mul (Z14 (0:Fin 2) 1) (powerCode (subCode (constCode 1) (Z14 (0:Fin 2) 1)) 2):=by
 decide +kernel
noncomputable def qFive:Zhs 2:= [([([],(1/2)),([30],(661/2880)),([30,30],(11/216)),([30,30,30],(35/5184)),([30,30,30,30],(1/1944)),([30,30,30,30,30],(1/58320))],![⟨0,0,0⟩,⟨0,0,0⟩]),([([],(1/2)),([30],(-269/2880)),([30,30],(-149/1728)),([30,30,30],(-1/54)),([30,30,30,30],(-7/3888)),([30,30,30,30,30],(-1/14580))],![⟨0,1,0⟩,⟨0,1,0⟩]),([([30],(-3/16)),([30,30],(-1/1728)),([30,30,30],(59/5184)),([30,30,30,30],(7/3888)),([30,30,30,30,30],(1/11664))],![⟨0,2,0⟩,⟨0,2,0⟩]),([([30],(23/288)),([30,30],(59/864)),([30,30,30],(7/648)),([30,30,30,30],(1/1944))],![⟨0,3,0⟩,⟨0,3,0⟩]),([([30],(-23/576)),([30,30],(-41/864)),([30,30,30],(-29/1728)),([30,30,30,30],(-1/486)),([30,30,30,30,30],(-1/11664))],![⟨0,4,0⟩,⟨0,4,0⟩]),([([30],(13/960)),([30,30],(31/1728)),([30,30,30],(5/648)),([30,30,30,30],(5/3888)),([30,30,30,30,30],(1/14580))],![⟨0,5,0⟩,⟨0,5,0⟩]),([([30],(-1/480)),([30,30],(-5/1728)),([30,30,30],(-7/5184)),([30,30,30,30],(-1/3888)),([30,30,30,30,30],(-1/58320))],![⟨0,6,0⟩,⟨0,6,0⟩]),([([],(1/2)),([30],(-269/2880)),([30,30],(-149/1728)),([30,30,30],(-1/54)),([30,30,30,30],(-7/3888)),([30,30,30,30,30],(-1/14580))],![⟨1,0,0⟩,⟨1,0,0⟩]),([([30],(-3/8)),([30,30],(-1/864)),([30,30,30],(59/2592)),([30,30,30,30],(7/1944)),([30,30,30,30,30],(1/5832))],![⟨1,1,0⟩,⟨1,1,0⟩]),([([30],(23/96)),([30,30],(59/288)),([30,30,30],(7/216)),([30,30,30,30],(1/648))],![⟨1,2,0⟩,⟨1,2,0⟩]),([([30],(-23/144)),([30,30],(-41/216)),([30,30,30],(-29/432)),([30,30,30,30],(-2/243)),([30,30,30,30,30],(-1/2916))],![⟨1,3,0⟩,⟨1,3,0⟩]),([([30],(13/192)),([30,30],(155/1728)),([30,30,30],(25/648)),([30,30,30,30],(25/3888)),([30,30,30,30,30],(1/2916))],![⟨1,4,0⟩,⟨1,4,0⟩]),([([30],(-1/80)),([30,30],(-5/288)),([30,30,30],(-7/864)),([30,30,30,30],(-1/648)),([30,30,30,30,30],(-1/9720))],![⟨1,5,0⟩,⟨1,5,0⟩]),([([30],(-3/16)),([30,30],(-1/1728)),([30,30,30],(59/5184)),([30,30,30,30],(7/3888)),([30,30,30,30,30],(1/11664))],![⟨2,0,0⟩,⟨2,0,0⟩]),([([30],(23/96)),([30,30],(59/288)),([30,30,30],(7/216)),([30,30,30,30],(1/648))],![⟨2,1,0⟩,⟨2,1,0⟩]),([([30],(-23/96)),([30,30],(-41/144)),([30,30,30],(-29/288)),([30,30,30,30],(-1/81)),([30,30,30,30,30],(-1/1944))],![⟨2,2,0⟩,⟨2,2,0⟩]),([([30],(13/96)),([30,30],(155/864)),([30,30,30],(25/324)),([30,30,30,30],(25/1944)),([30,30,30,30,30],(1/1458))],![⟨2,3,0⟩,⟨2,3,0⟩]),([([30],(-1/32)),([30,30],(-25/576)),([30,30,30],(-35/1728)),([30,30,30,30],(-5/1296)),([30,30,30,30,30],(-1/3888))],![⟨2,4,0⟩,⟨2,4,0⟩]),([([30],(23/288)),([30,30],(59/864)),([30,30,30],(7/648)),([30,30,30,30],(1/1944))],![⟨3,0,0⟩,⟨3,0,0⟩]),([([30],(-23/144)),([30,30],(-41/216)),([30,30,30],(-29/432)),([30,30,30,30],(-2/243)),([30,30,30,30,30],(-1/2916))],![⟨3,1,0⟩,⟨3,1,0⟩]),([([30],(13/96)),([30,30],(155/864)),([30,30,30],(25/324)),([30,30,30,30],(25/1944)),([30,30,30,30,30],(1/1458))],![⟨3,2,0⟩,⟨3,2,0⟩]),([([30],(-1/24)),([30,30],(-25/432)),([30,30,30],(-35/1296)),([30,30,30,30],(-5/972)),([30,30,30,30,30],(-1/2916))],![⟨3,3,0⟩,⟨3,3,0⟩]),([([30],(-23/576)),([30,30],(-41/864)),([30,30,30],(-29/1728)),([30,30,30,30],(-1/486)),([30,30,30,30,30],(-1/11664))],![⟨4,0,0⟩,⟨4,0,0⟩]),([([30],(13/192)),([30,30],(155/1728)),([30,30,30],(25/648)),([30,30,30,30],(25/3888)),([30,30,30,30,30],(1/2916))],![⟨4,1,0⟩,⟨4,1,0⟩]),([([30],(-1/32)),([30,30],(-25/576)),([30,30,30],(-35/1728)),([30,30,30,30],(-5/1296)),([30,30,30,30,30],(-1/3888))],![⟨4,2,0⟩,⟨4,2,0⟩]),([([30],(13/960)),([30,30],(31/1728)),([30,30,30],(5/648)),([30,30,30,30],(5/3888)),([30,30,30,30,30],(1/14580))],![⟨5,0,0⟩,⟨5,0,0⟩]),([([30],(-1/80)),([30,30],(-5/288)),([30,30,30],(-7/864)),([30,30,30,30],(-1/648)),([30,30,30,30,30],(-1/9720))],![⟨5,1,0⟩,⟨5,1,0⟩]),([([30],(-1/480)),([30,30],(-5/1728)),([30,30,30],(-7/5184)),([30,30,30,30],(-1/3888)),([30,30,30,30,30],(-1/58320))],![⟨6,0,0⟩,⟨6,0,0⟩])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z8c : ∀ a ∈ qFive,∀ j,(a.2 j).degree ≤ 8:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z8b : ∀ a ∈ qFive,Bounded 31 a.1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z8d:Fg.encode qFive=Zn (scale (2/3) (varCode 30)) (Z14 (0:Fin 2) 1) 5:=by
 decide +kernel
noncomputable def weight:Zhs 2:= [([([],(1/4))],![⟨0,0,0⟩,⟨0,0,0⟩]),([([],(-1/2))],![⟨0,1,0⟩,⟨0,1,0⟩]),([([],(1/4))],![⟨0,2,0⟩,⟨0,2,0⟩]),([([],(-1/2))],![⟨1,0,0⟩,⟨1,0,0⟩]),([([],(1/2))],![⟨1,1,0⟩,⟨1,1,0⟩]),([([],(1/4))],![⟨2,0,0⟩,⟨2,0,0⟩])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zcj : ∀ a ∈ weight,∀ j,(a.2 j).degree ≤ 8:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zci : ∀ a ∈ weight,Bounded 31 a.1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zck:Fg.encode weight=powerCode (subCode (constCode 1) (Z14 (0:Fin 2) 1)) 2:=by
 decide +kernel
noncomputable def liftTwo (i j:Fin 3) (p:Zhs 2):Zhs 3:=
 p.map fun a=>(a.1,fun k=>if k=i then a.2 0 else if k=j then a.2 1 else ⟨0,0,0⟩)
noncomputable def tensorProduct {r:ℕ} (p q:Zhs r):Zhs r:=
 p.flatMap fun a=>q.map fun b=>(FV.mul a.1 b.1,fun j=>(a.2 j).add (b.2 j))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
noncomputable def Zcn:Zhs 2:=tensorProduct weight qFive
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zcq : ∀ a ∈ Zcn,∀ j,(a.2 j).degree ≤ 8:=by decide +kernel
noncomputable def Zcu:Zhs 3:=
 tensorProduct (liftTwo 0 1 weight) ((liftTwo 0 2 qFive)++(liftTwo 1 2 qFive))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zcx : ∀ a ∈ Zcu,∀ j,(a.2 j).degree ≤ 8:=by decide +kernel
end Fh
namespace Fh
open FV FQ FU Fg
abbrev Zdp {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (p q:Zhs r) :
   value c v x (p++q)=value c v x p+value c v x q:=by
 simp [value]
abbrev Zdq {n r:ℕ} (c:Data n) (x:Fin r → Fin n)
   (e f:Z5 r) :
   Z6d c x (fun j=>(e j).add (f j))=
     Z6d c x e*Z6d c x f:=by
 simp only [Z6d,Zht.value_add,Finset.prod_mul_distrib]
abbrev Zdr {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (p q:Zhs r) :
   value c v x (tensorProduct p q)=value c v x p*value c v x q:=by
 have hterm (a b:Zhr × Z5 r) :
     eval v (mul a.1 b.1)*Z6d c x (fun j=>(a.2 j).add (b.2 j))=
       (eval v a.1*Z6d c x a.2)*(eval v b.1*Z6d c x b.2):=by
   rw [eval_mul,Zdq]
   ring
 have hrow (a:Zhr × Z5 r) :
     value c v x (q.map fun b=>(mul a.1 b.1,fun j=>(a.2 j).add (b.2 j)))=
       (eval v a.1*Z6d c x a.2)*value c v x q:=by
   induction q with
   | nil=>simp [value]
   | cons b q ih=>
     change eval v (mul a.1 b.1)*Z6d c x (fun j=>(a.2 j).add (b.2 j))+
         value c v x (q.map fun b=>(mul a.1 b.1,fun j=>(a.2 j).add (b.2 j)))=
       (eval v a.1*Z6d c x a.2)*(eval v b.1*Z6d c x b.2+value c v x q)
     rw [hterm a b,ih,mul_add]
 induction p with
 | nil=>simp [tensorProduct,value]
 | cons a p ih=>
   change value c v x ((q.map fun b=>
     (mul a.1 b.1,fun j=>(a.2 j).add (b.2 j)))++tensorProduct p q)=
       value c v x (a::p)*value c v x q
   rw [Zdp,hrow,ih]
   simp only [value,List.map_cons,List.sum_cons,add_mul]
set_option maxHeartbeats 1000000 in
abbrev Zds {n:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin 3 → Fin n) (p:Zhs 2) (i j:Fin 3) (hij:i≠j) :
   value c v x (liftTwo i j p)=value c v ![x i,x j] p:=by
 unfold value
 simp only [liftTwo,List.map_map]
 apply congrArg List.sum
 apply List.map_congr_left
 intro a ha
 change eval v a.1*Z6d c x
     (fun k=>if k=i then a.2 0 else if k=j then a.2 1 else ⟨0,0,0⟩)=
   eval v a.1*Z6d c ![x i,x j] a.2
 apply congrArg (fun w:ℝ=>eval v a.1*w)
 have hpoint (k:Fin 3) :
     (if k=i then a.2 0 else if k=j then a.2 1 else ⟨0,0,0⟩).value c (x k)=
       (if k=i then (a.2 0).value c (x i) else 1)*
         (if k=j then (a.2 1).value c (x j) else 1):=by
   by_cases hki:k=i
   · subst k
     simp only [if_neg hij,if_true,mul_one]
   · by_cases hkj:k=j
     · subst k
       simp only [if_neg hki,if_true,one_mul]
     · simp only [if_neg hki,if_neg hkj,Zht.value,pow_zero,mul_one]
 calc
   _ = ∏ k:Fin 3,
       ((if k=i then (a.2 0).value c (x i) else 1)*
         (if k=j then (a.2 1).value c (x j) else 1)):=by
     unfold Z6d
     exact Finset.prod_congr rfl (fun k hk=>hpoint k)
   _ = (a.2 0).value c (x i)*(a.2 1).value c (x j):=by
     rw [Finset.prod_mul_distrib]
     simp
   _ = _:=by
     simp only [Z6d,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
end Fh
namespace Fh
open FV FP FU Fg
abbrev Zhi {r:ℕ} (v:ℕ → ℝ) (q:ℚ)
   (F:Z5 r → Zhr) (p:Zhs r) :
   eval v (Zj
     ((tensorProduct [(constCode q,fun _=>(⟨0,0,0⟩:Zht))] p).map
       (fun a=>mul a.1 (F a.2))))=
     (q:ℝ)*eval v (Zj (p.map (fun a=>mul a.1 (F a.2)))):=by
 have hz (e:Z5 r) :
     (fun j=>(⟨0,0,0⟩:Zht).add (e j))=e:=by
   funext j
   cases e j with
   | mk a b d=>simp only [Zht.add,Nat.zero_add]
 have hc:eval v (constCode q)=(q:ℝ):=by simp [constCode,eval]
 simp only [tensorProduct,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_map,
   Function.comp_def,hz,Z2x,eval_mul,hc]
 simpa only [mul_assoc] using
   (List.sum_map_mul_left p (fun a=>eval v a.1*eval v (F a.2)) (q:ℝ))
end Fh
namespace FX
open FV FP Fg FK
noncomputable def qSevenRaw:Zhr:=Fg.integral Fh.qSeven
abbrev Z8j:Fg.integral Fh.qSeven=qSevenRaw:=by delta qSevenRaw <;> rfl
noncomputable def logFiveRaw:Zhr:=Fg.integral Fh.logFive
abbrev Z5w:Fg.integral Fh.logFive=logFiveRaw:=by delta logFiveRaw <;> rfl
noncomputable def jTwoRaw:Zhr:=Fg.integral Fh.jTwo
abbrev Z5i:Fg.integral Fh.jTwo=jTwoRaw:=by delta jTwoRaw <;> rfl
noncomputable def weightRaw:Zhr:=Fg.integral Fh.weight
abbrev Zcl:Fg.integral Fh.weight=weightRaw:=by delta weightRaw <;> rfl
noncomputable def Zd6:ℕ → ℕ → List ℕ
 | 0,_=> []
 | n+1,k=>k%32 :: Zd6 n (k/32)
noncomputable def Zd7 (keys ds:Array ℕ):ℕ → ℕ → List ℕ → Zhr
 | 0,_,_=> []
 | n+1,prev,a::b::xs=>
     let q:=((prev:ℤ)+FD.signed a).toNat
     let k:=keys.getD (q/6) 0
     (Zd6 (k%4) (k/4) ++ List.replicate (q%6) 30,
       (FD.signed b:ℚ)/((ds.getD (q%6) 1:ℕ):ℚ)) :: Zd7 keys ds n q xs
 | _,_,_=> []
noncomputable def Zd8:Array ℕ:= #[0,1,5,13,21,25,29,45,49,117,2,130,134,266,386,390,398,522,530,642,646,654,662,770,774,782,790,794,898,918,922,926,1034,1042,1058,1162,1170,1186,1190,1314,1318,1322,1410,1414,1422,1430,1434,1454,1538,1542,1550,1558,1562,1582,1586,1674,1682,1698,1702,1718,1802,1810,1826,1830,1846,1850,3714,3718,3726,3734,3738,3742,3758,3762,3830,3,4227,8451,12419,12675,16643,16899,20483,20615,20747,20871,21003,21123,24579,24711,24843,24967,25099,25219,25347,28675,29315,29443,33031,33163,33287,33795,37127,37259,37383,37891,38019,41987,42115,45187,45443,45703,45831,46091,46219,46467,49283,49539,49799,49927,50187,50315,50563,53507,53763,53899,54027,54279,54407,54915,57603,57859,57995,58123,58375,58503,59011,118787,118919,119051,119175,119183,119307,119315,119427,119447,119555,119575,119579,119683,119703,119707,119843,119971,119975,120099,120103,120199,120207,120239,120327,120335,120367,120459,120467,120503,120587,120595,120631,122499,122519,122523,122527,122615]
noncomputable def Zh0 (d k:ℕ):ℕ → ℕ → List ℕ → Zhr
 | 0,_,_=> []
 | n+1,prev,a::b::xs=>
     let q:=((prev:ℤ)+FD.signed a).toNat
     let key:=Zd8.getD q 0
     (Zd6 (key%4) (key/4)++List.replicate k 30,
       (FD.signed b:ℚ)/(d:ℚ))::Zh0 d k n q xs
 | _,_,_=> []
noncomputable def Zh1:ℕ → Array ℕ
 | 0=>#[8,11520,6912,20736,15552,233280]
 | 1=>#[8,11520,6912,20736,15552,233280]
 | 2=>#[1,1152,6912,20736,15552,46656]
 | 3=>#[1,11520,6912,20736,15552,233280]
 | 4=>#[8,11520,6912,20736,15552,233280]
 | 5=>#[8,5760,3456,10368,7776,116640]
 | 6=>#[4,2880,1728,5184,3888,58320]
 | 7=>#[8,5760,3456,10368,7776,116640]
 | 8=>#[4,2880,1728,5184,3888,58320]
 | 9=>#[4,2880,1728,5184,3888,58320]
 | 10=>#[8,5760,3456,10368,7776,116640]
 | 11=>#[4,5760,3456,10368,7776,116640]
 | 12=>#[8,5760,3456,10368,7776,116640]
 | 13=>#[4,5760,3456,10368,7776,116640]
 | 14=>#[8,11520,6912,20736,15552,233280]
 | 15=>#[4,5760,3456,10368,7776,116640]
 | 17=>#[5760,17280,51840,31104,466560,116640,116640]
 | 18=>#[4,5760,17280,10368,31104,116640,116640]
 | 19=>#[1,5760,8640,10368,15552,116640,58320]
 | 20=>#[1,5760,8640,10368,15552,116640,58320]
 | 21=>#[1,480,8640,5184,15552,58320,58320]
 | 22=>#[1,1,2880,1728,5184,3888,58320]
 | 23=>#[1,1,2880,1728,5184,3888,58320]
 | 24=>#[1,1,2880,1728,5184,3888,58320]
 | 25=>#[2,1440,864,2592,1944,29160]
 | 26=>#[5760,17280,10368,31104,116640,116640]
 | _=>#[]
noncomputable def Zh2:ℕ → Array (Array ℕ)
 | 0=>#[#[0x2080336010602040272020601019a0f07,0x3cc360b020b020c0401e50a01e60c08b80203cb02049906049a019a1c0a],#[0,0xaaa0814d3024d064e0203cb1a0c020c020b0401e60201e50408b70203cc02049a060499040aaa024e0e4d02822d11],#[0,0,0xa020a02090401a40201a304010201ec0202aa0602a90401b0023e0e3d0a01ec36090209020a0401a30a01a40c020201eb0202a90602aa019a3916],#[0,0,0x1b00802df023d063e0201eb02c80e05,0xd020d020e0401ad0a01ae0c75026f0201bf0601c0019a1709],#[0,0,0,0x18b024f0650026f1a0e020e020d0401ae0201ad047602700201c00601bf044602500e4f0a7001f82811],#[0,0,0,0x4602da0301,0x4020e060d0404020a0e090a04360102010202040f0a100c0d0203020d060e019a2110],#[0,0,0,0,0x408070209060a02031a02020202010410020f040e02a0170b,0x10201020204090a0a0c0904070608019a1108],#[0,0,0,0,0,0x20803020706081c0202020201040a0209040a04080607040202080e0702821f0f]]
 | 1=>#[#[0x2040278010401100102036a0206040402100102140a,0x3860e03850a0ae4044704480207970807982608b8060ae302049a04049a0208b80e049a0208b46a04990608b304049910049a023412,0x2a91002aa020602],#[0,0x8b70608b80219a80e0385060386020ae3044804470207980207971010ef060ae40204990404990219a702922c0f,0x2aa0204d46a02a90604d3160c04,0x1bf1001c0020602],#[0,0,0x30605c40202a90402a902051e02b60e02b50a05c4043b043c02058f08059026020605c30202aa0402aa020201962e11],#[0,0,0x1060202060e02b50602b60205c3043c043b02059002058f02b01a0a,0x540205b70805b826750602cf0201c00401c002750e01c00203806a01bf0602ff16210c,0xd100e020402],#[0,0,0,0x750202e10e038f0603900202cf045404530205b80205b71001ec0602d00201bf0401bf0202e21e03900e038f0a02d0045301d83312],#[0,0,0,0x7602da0301,0xc020d040d022a1e320e310a0c040b040c023f0840260d060b020e040e020d0e0e021c6a0d061b162814,0x71008020402],#[0,0,0,0,0xe060d02290e310632020b040c040b0240023f101c02a0170b,0x2826090808040802090e0802106a07060f161209],#[0,0,0,0,0,0xa0609021d0e270628060c040b02280227101408070407021e1e280e270e0b040c022701d22512]]
 | 2=>#[#[0,0x2f4020189024e0a4d04019b0a0298022e085b0801b8081106120201890c018a0c02e102039e0201a9020189020189022d082e080189025b322d38018a065c042e102d02441b,0x1ec1001eb020602],#[0,0x4d024e04019c0202f302018a024d024e04019c020297022d085c0201b70212061102018a0401890402e202039d0201aa02018a02018a022e044e0a4d04019b02824119,0x1ec0805c30203d73201eb3805c40603d8161206,0x70106f020402],#[0,0,0x1960601950207d80407d7040ff40210cb0208c40205c40205c40201ec0404ec0a04eb0409d70a14880205c30204ec0a04eb0409d70a10b00201ec08058f080aa00801950601960207d70c07d80c0ff30210cc0208c30205c30205c30201eb01986120],#[0,0,0x4eb0204ec0409d80214870205c40204eb0204ec0409d80210af0201eb080590020a9f02b0250c,0x5b7080af00801d10601d20208930c08940c0bbf0207f00207ff0202cf0202cf026f08700802cf0201df326f3802d00601e0163312,0x41003020402],#[0,0,0,0x69f0206a0040cc00215af0202d002069f0206a0040cc00213cf026f0805b8020aef0201d20601d1020894040893040bc00207ef0208800202d00202d002700406a00a069f040cbf0a15b00202cf0206a00a069f040cbf0a13d0027001da5e20],#[0,0,0,0,0x7c0223026c020c020c020404640a630401c70a02b8020b02640a630401c70a02b00204083f080180081d061e025f0c600c7b0224026b020b020b02030804080b02073203380c0608164922],#[0,0,0,0,0x6302640401c80202b7020c026302640401c80202af02030840027f021e061d0260045f02a22510,0x1008050606020b0c0c0c0f040f019e0f07],#[0,0,0,0,0,0xf02100420022f040f02100420022f0a08020f02060605020c040b041004100a100a0f041f0a3004100a0f041f0a300a0701d23319]]
 | 3=>#[#[0,0x1bb6020c97024e0a019b024d0201e90a05be0202b80202b70203800205b8020ad70805a00801bf0201cc020c02038c0206ed0a02950205c80a05ee0212a3020f9e0203d3020385020385024d0201f2044d0202b808038502019b264e0c02b738038606019c044e104d026a26,0x3e103d020402],#[0,0x1f1020c0202950205ee0205d602038502068c020385020992021bb5020c98024d02019c024e0201ea0205bd0202b70202b80202ff0205b7020ad802059f0201c00201cb021702038b0206ee0204ac0205c7020bdb0212a4020f9d0203d4020386020386024e0205d50203860a068b02038602099102827729,0x3d0201f80802b5027b263e0c01f73802b6067c161408,0x50104f020402],#[0,0,0x1a00201a902130202c90205c00203980204990208bb020ec4020c8d0202f40202b60202b6023e0204890202b60a04eb0202b60207a10a15e60209d7023e0a7b023d0201b90a04ae0201f80202830202c00204c40208f30804b008019f0201aa020a0202ca0205bf0a01cb02049a0a049e020ec3020c8e0202f30202b50202b5023d0201ae0196872f],#[0,0,0x1ad020a0201cb02049e02048a0202b50204ec0202b50207a20215e50209d8023d027c023e0201ba0204ad0201f70202840202bf0204c30208f40204af02b03f16,0x3c00206ac020cbb0806900801df0201ee020e0203ce0207a10a01e50205820a04d00212df020fd00203df02038f02038f024f0201bc044f0202c008038f02019f26500c02bf3803900601a0164d1b,0xa1009020402],#[0,0,0,0xe0201e50204d00204b402038f0206a002038f0209b0021c8f020cc0024f0201a002500201f00205cf0202bf0202ec0203bf0206ab020cbc02068f0201e00201ed021b0203cd0207a20203cc02058102099f0212e0020fcf0203e002039002039002500204b30203900a069f0203900209af0a1c90020cbf02500a019f024f0201ef0a05d00202c00202eb01d88d31],#[0,0,0,0x1bb02da0401,0x2ac0201f9023c02320232020a023502320a6302320201950a03c20201c7020a0a130209021d0a5a02280233024002740201e30870081f022202020242027b0a17024a0a3a0202ab0201fa023b02310231020902120409022808310213260a0c273832061416662f,0x81007020402],#[0,0,0,0,0x1102020217023a02360231026402310201960203c10201c802090214020a021e025902270234023f02730201e4026f0220022102030241027c02300249027302a0411e,0x70081f02220202024202750a11023e0a280201ef0201c8022f022702270207020c040702200827020f26080c1f38280610163218],#[0,0,0,0,0,0xb020202110228022402270250022702780202e70201a002070210020802180247021f0234023f02730201e4026f022002210203024102760224023d024f0201f00201c70230022802280208022302280a4f022802770a02e802019f02080a0f020702170a4802200233024002740201e301d27335]]
 | 4=>#[#[0x20803360104020202020202027202040102010201100102036a02060404021001022211,0x3c8a0216fb0209e00a07a7024d0211870a26920206840202ff020380020680021987081ae80802ff0201c002180204c00213b70a2f0210ac0a16de0231c3022bb0021bdb0209cf0209cf040aaa044d0206840809cf284e0c06833809d01c5e21],#[0,0xc020295020ea6020aaa0209df020c980203850215f8023c890216fc0209df0207a8024e0211880226910206830203800202ff0205ff021988021ae70203800201bf02230204bf0213b80202c60210ab0225830231c4022baf021bdc0209d00209d00414d30209e00a0c970203860215f702827327,0x3d0203e40805cf283e0c03e33805d01c1006],#[0,0,0x2c002019f021d0203df020ebc0201f4020bf10208c10220a4021aaf0210fc0205d00205d00402df0207e00a09d70202b60211b70a2bda020f9b0207e00a05e7023d020dc70a1aa20203e40202bf0202c00205800213930813e00802bf0201a002140203e0020ebb0a27020bf20a04a20220a3021ab00210fb0205cf0205cf0401b00196842d],#[0,0,0xa0201cb0204a00201b00207df0209d80202b50211b8022bd9020f9c0207df0205e8023e020dc8021aa10203e30202c00202bf0204ff0213940213df02b03e15,0x3c00207800217ab0816b80803bf0201e0021c0205a00210e30a37020d960a02e4021f8f021680020eaf02049f02049f0446044f0203b008049f28500c03af3804a01c4318],#[0,0,0,0xe0201e50203da02460209ff020cc002038f0216c00232af020f900209ff0207c002500211c0021bef0203af0203c00203bf0206ff0217ac0216b70203c00201df022902059f0210e402029e020d950206bd021f900215ff020eb00204a00204a004018b020a800a0cbf0203900216bf0a32b0020f8f020a800a07bf024f0211bf0a1bf00203b00203bf01d88c30],#[0,0,0,0,0x3ac02028f0201b40230023004070201a00a01c702320202e70a05fe0201d30201a00a7702090202970a0396022c023f02400201800202e30802b0083f0220020402600201eb0a070201aa0a1e0203ab0202900201b3022f022f04040409022c082f280a0c2b38301c692b],#[0,0,0,0,0x20217022c020402019f0201c802310202e80205fd0201d402019f0278020a020298020395022b0240023f027f0202e40202af0240021f0205025f0201ec02200201a9024902a0471d,0x1e8083f0220020402600201bb0a07027a0a140202bf0201c0027f021f021f040204070220081f28080c1f38201c2e15],#[0,0,0,0,0,0x20211021e0202027f0201a002270202a00204d70201a0027f026002080201e00202b7021f0240023f027f0202b40201e70240021f0205025f0201bc021a027902310202c00201bf0201800220022004030201800a019f022802029f0a04d802019f0201800a5f02070201df0a02b80220023f02400201800202b301d27d33]]
 | 5=>#[#[0x27a02020214030402000a05,0x38006099f0e01bf0201c0061802088f060b0210aa0210ef020bba0204e80404e8060aa9064e0804e7062a0f],#[0,0xb0201fe060aaa0e04f0060c970203861004f00607a7024d0a01bf4c1c0a,0x78a0202e80402e80601af063e0802e7061106],#[0,0,0x2b61003f00605e7023d0a019f0202c00606eb0e019f0201a006140205f30609020afa020aaf22270e],#[0,0,0x90201b80601b00e03f00609d7700e05,0x1df0201e0061c0206c3060d020b900208ef0206900202900402900645065008028f06230d],#[0,0,0,0xd0201ca06460e0580060cbf0203901005800607bf024f0a01df0203c00607eb44210c,0x3060a0817060603],#[0,0,0,0,0x50067702090a1f0240066b0e1f022006040253060102019e026f024e021804181a2110],#[0,0,0,0,0x1021406040e500601c702326e0d06,0x1f02200604023b06010278024f02380210041006010608080f061a0d],#[0,0,0,0,0,0x1020e06020e4006019f02281040065f02070a1f0240065344190c]]
 | 6=>#[#[0x10601140402,0x7a8060bb90e04ef0202b8064e02098106049a0212c6020ca7020ca8201d0a],#[0,0x1c00204bf0601d8020b020b9006128302028a0201c00202ff06480609a00608a70c04ef4c250d,0x2e8200301],#[0,0,0x1c20201a00202bf063c0606ec0606870c03ef0205e80607890e03ef0201f8063e0205910602aa0207ae0202e7222e10],#[0,0,0x1a00203df0601b402090208b4060da5701106,0x4ff0202c006500203cf0601c002079802028f020290201708],#[0,0,0,0x1e002059f0601fc020d020a84060f910201d80201e00203bf06540607ec0606df0c04ff0207c006068f442b0f],#[0,0,0,0,0x3f060c066c06570c4f0278064d0e4f0228060a0225060e025a02170218201e0f],#[0,0,0,0,0x20025f062402010201940601cd021602206c1208,0x3f02200608021706080240020f0210201008],#[0,0,0,0,0,0x20025f06240201027c06019d02100220023f060c0654063f0c3f02600637441f0f]]
 | 7=>#[#[0x204020c02140603,0x8a8060ca70601bf0201c00217020c02088f020c0601f2020aa9060aaa0204e824210c],#[0,0x4f0020c970603860410aa0610ef0404f00207a7064e060bba0604e70601bf020380024702099f4c280e],#[0,0,0x3f00205e7063e06078a0602e706019f0202c0023b0206eb0206880602e706019f0201a00213020a0205f3020a0601ae0201af0601b00202e8243a15],#[0,0,0x3f00209d70602b6040afa060aaf700f05,0x1df0201e0021b020e0206c3020e0601bc0245064602029024190a],#[0,0,0,0x580020cbf060390040b900608ef0405800207bf065006069006028f0601df0203c002530207eb0206e006028f442e10],#[0,0,0,0,0x77060a064e0617061f0240020b026b02580617061f022002030202025302020612020306040218242814],#[0,0,0,0,0x500201c7063204019e066f04506c0e06,0x30202023b0202060c020106020210241008],#[0,0,0,0,0,0x4002019f06280478064f0440025f06080638060f061f0240020b02530240060f061f02203c2512]]
 | 8=>#[#[0x110046c01040110040401000c06,0xc980610a90e04ef0207a8064e020bb90604e7021df00220f70212c6020ca8040ca80a0b02028a080ca7062b0f],#[0,0x4d0204e80801c00205ff0603c80247020de0061eaf0208f00201c00204bf0601d8020c040b900612830202890a04ef4c3011,0x7ae0202e80402e80a090201c20802e7061106],#[0,0,0x6c40201a00203df0601b4020a0408b4060da50201c10a03ef0209d8060af90e03ef0205e8063e0207890602e7020fdc020bd7223412],#[0,0,0x3d0202e80801a00204ff0602fc023b020acc0616db701608,0x4ff0207c0065002068f06028f0210dc020aff0207980202900402900a0d0201d808028f06250d],#[0,0,0,0x4f0202900801e00206ff0604940253020d8c061acb0207b40201e002059f0601fc020e040a84060f910201d70a04ff020cc0060b8f443613,0x102160817060603],#[0,0,0,0,0x5f062402020401940601cd02150a4f0201c806019d0e4f0278060a024d06170201dc020187025a021804181a2c13],#[0,0,0,0,0x902180820027f064c020b0201cc0602fb026402206c160a,0x3f026006080237060f0201a4025f0240021004100a010210080f061b0d],#[0,0,0,0,0,0x702100820027f064c020b0201b40602b3024c0220025f06240202047c06019d020f0a3f0201a00677442a13]]
 | 9=>#[#[0x20203020206021a0804,0x12840612c50601bf020380024704099f0208a8080ca70810a20204e70204e820200b],#[0,0x4f00211870607f6024d0217d20623d10205b60204f0020c970603860610aa0610ef0601bf0204c00201d7020b8f4c2f10,0x2e8200301],#[0,0,0x3a60203f00209d70602b6060afa060aaf06019f0203e00201b30208b3020da60607ad06019f0202c0023b0406eb0206880802e70809f20202e7223b14],#[0,0,0x3f0020dc70606a6023d0210e20617a1701106,0x1df0203c002530407eb0206e008028f0808a002028f020290201a09],#[0,0,0,0x5800211bf060890024f0212d00616bf0202e0020580020cbf060390060b900608ef0601df0205a00201fb020a83020f92060797443512],#[0,0,0,0,0x1c7063206019e066f061f026002230201930201ce0659061f0240020b046b02580817086602170218202a13],#[0,0,0,0,0x5002029706018202090202960602b5022202506c1408,0xb04530240080f0848020f0210200e07],#[0,0,0,0,0,0x400201df066802070201d80601e70218024002019f06280678064f061f02600223027b02019e063f061f02403c2d14]]
 | 10=>#[#[0x2100360020203020202040402020204020e030203040200180c,0x1eb0061def0601bf0204c00201d7020b020b8f02128406028a0212c5060ca7022682021abf0210a20204e80404e80a4d0205b60804e7063713],#[0,0xc020289020ca80804f00215f7060f9e0203850221b20640e10213f60204f00211870607f6024e0417d20623d10205b50401bf0206800203c7020ddf4c3d15,0x9f20202e80402e80a3d0203a60802e7061106],#[0,0,0xce60203f0020dc70606a6023e0410e20617a10203a504019f0205800202fb020acb0216dc060fdb06019f0203e00201b302090208b3020da60601c20207ad0602e7021892020fff224919],#[0,0,0xa0201c10202e80803f00211b7060c8e0202b50218c2062cb1701a09,0x1df0205a00201fb020d020a83020f920601d802079706028f021690020d8f0208a00202900402900a4f0202e008028f063111],#[0,0,0,0xe0201d70202900805800216bf060fd002038f021cd0062edf020c800205800211bf06089002500412d00616bf0202df0401df020780020493020d8b021acc0610db444317,0x902220817060603],#[0,0,0,0,0x297060182020a0402960602b50221041f020180024b0201cb0202fc0601db061f0260022302010201930201ce0616025906170202a602019f0266021804181a401a],#[0,0,0,0,0x20215021808500202e70601fa02310203b60605a50201a202506c1b0b,0x230201027b02019e0610023f060f0201d8026f0248021004100a070218080f06200f],#[0,0,0,0,0,0x2020f0210084002029f0601c802270202d8060487027802400201df066802080401d80601e70217041f020180024b0201b30202b40601a3061f02603c3d19]]
 | 11=>#[#[0x26004020502040202040206010e01061008,0x74e00601908b0605ff020c800202ff043adf0237e00606cc0266c70603a50201bcc402018fbf0263880222a00422a0060aa90465020a9808229f063b13],#[0,0xc0203b10217f6060aaa0219c002599f062cd00205c9020197d0060285f50237dc0219c0023fdf06139002660471b006018699020a970405ff0212800207bf02429f4c4316,0x2af8020ba0040ba00601af04510206e8080b9f061407],#[0,0,0x25f40214c002339f060fb00252045090065bad0206e70404ff020f8002069f0232ff0258f0064c930604ff020a800202bf042cdf022aa00604fc022cd90602bd0267ec023cff224718],#[0,0,0xa0202c70209f00601b00214c00247df0623f00204bd026ef00601b781701e0a,0x6ff020e800203bf0435ff0232c00605f00226810602f70263d80234bf0225a00208c00408c00645046b0206e00808bf063111],#[0,0,0,0xe0203850207fa0646021b80025ebf062fa00205f3020180a00601c4cb0226e8021b800243bf0614a0026c0457e0065dd30206df0406ff0215800208df023edf026b90064bc7444718,0x3040d0258085f060804],#[0,0,0,0,0x8df0602d0020e0409f00609f10257047f02038002019f0207bf020cb00607eb067f020280023f04069f0205e006540203c90629020a940204ff0203c8026004601a4219],#[0,0,0,0,0x2022b025c06040203c0020c9f0606900261020f900615dd02048c0203c06c1f0c,0x3f0404ff0204c006400202bd061f0207b80203bf0202c0024004400601040b0240083f06240f],#[0,0,0,0,0,0x20221023e0602020380020abf0605a00253020ca00610eb0203880203800207bf0602a0020c0407e00607b3023f047f02038002019f02069f0209f00605e7067f0202803c451a]]
 | 12=>#[#[0x244020202018e037402120b05,0x1802088f020b0210aa0210ef020bba0204e80204e8040aa901824e0804e70188200b],#[0,0xb0201fe020aaa0804f0020c970203860804f00207a7024d0601bf02038002099f0801bf0201c002a6290e,0x3e0802e701880602],#[0,0,0x5e7023d06019f0202c00206eb08019f0201a002140205f30209020afa020aaf02078a0202e80202e80401af02922e10],#[0,0,0x90201b80201b00803f00209d70202b60803f002be1507,0x6c3020d020b900208ef020690020290020290044501825008028f01881d0a],#[0,0,0,0xd0201ca0246080580020cbf0203900805800207bf024f0601df0203c00207eb0801df0201e0021c02a42a0f,0x1701880301],#[0,0,0,0,0x9061f0240026b081f022002040253020102019e026f024e02180218040301820a01902310],#[0,0,0,0,0x10214020408500201c702320850027702bc1208,0x78024f0238021002100401018208080f01881208],#[0,0,0,0,0,0x1020e0202084002019f02280840025f0207061f02400253081f02200204023b020102a02411]]
 | 13=>#[#[0x17c01019a0502,0x19e81407f0024e061f9b0204e70c0def0403920824e8040fe708119406068f544d0604e840250d],#[0,0xb06028a2a0ca71202ff0201c00418080ea002149704710403800202ff0c0cdf01e4220c,0x7e067a543d0602e8400904],#[0,0,0x14080bc0020eff045b0402c00202bf0c0a9f0213c01406a4023e06149b0202e70c0b8b0402c008188e0409b101a82e10],#[0,0,0x90601c22a02e71202bf0201a002880f05,0x500612ff02028f0c0ebb04039e0816f60407a9082a067a544f060290401d0b],#[0,0,0,0xd0601d82a028f1203bf0201e0041c080fa00211a704790403c00203bf0c0dbf02179814089401ce280e,0x90618400402],#[0,0,0,0,0x1ef040f0440023f0c01df0202d0140184020a0601f302170c01eb043408029e04510806060a019a2810],#[0,0,0,0,0x106162a17123f0220040408028001fc1007,0xf0c01c3042a0801ca04350806060654070610401409],#[0,0,0,0,0,0x106102a0f123f022004040801e00201b7040d0440023f0c01bf020288146c02080601af01c62610]]
 | 14=>#[#[0x2720204010180021c0904,0x3800203800213870808a80802ff0201c002180201c00210b70c0c0a16c60210ef0209d00204e7080aa9364e0c04e7543011],#[0,0xb0601fe040aa90e0aaa0209e00a0c97020386020c970a23da0210ef0209e00a07a7024d0207a70a17c20204e80202ff01d83211,0x5d00202e70801af363e0c02e7540e05],#[0,0,0x9d70a18aa020aaf0207e00a05e7023d0205e70a0ed20202e80202bf0202c00202c0020e930806880802bf0201a002140201a0020bfb0c0a0a048e020aaf01a24016],#[0,0,0x90601b80401af0e01b00207e00a09d70202b602841507,0x10ab0806e00803bf0201e0021c0201e0020da30c0e0a02c80208ef0204a002028f084536500c028f54290f],#[0,0,0,0xd0601ca04450e46020a800a0cbf020390020cbf0a19b00208ef020a800a07bf024f0207bf0a0cf00202900203bf0203c00203c001d43613,0xa0c17540402],#[0,0,0,0,0x1a00a77020902770a01a60218023f024002400201e30858083f0220020402200201ab0c020a1a026f02300217080301963116],#[0,0,0,0,0x1061404030e040201a00a01c702320201c70a02ee026f01f6190a,0x2002040220027b0c020a10024f0220020f080136080c0f54180c],#[0,0,0,0,0,0x1060e04010e020201800a019f022802019f0a0298024f0201800a5f0207025f0a780210023f024002400201b30840083f01c23316]]
 | 15=>#[#[0x37c021208700304031002020c06,0x7bf0a02ff0203800803df0209a70a02ff0201c0061804059f020ab7062a0c08d00202bd0405eb0208c80e05d00201840606c70205d30c0ff80614d40c410202ea060aa9024518],#[0,0xc0601bb2207c00a03800202ff0c03e00209a81003800201bf04170805a0020ab804290a08cf0402be0405ec0408c70e05cf04410806c80402ea0a0ff7040aa9060b0201bc01904719,0x20602e00c330201b00601af020d05],#[0,0,0x4a70e04b304330802a20401b00a010401af06090201841202bf0202c00802df0206bf0a02bf0201a006140403ff02079f06200c06dc0201f90402930204a80e04b402680602a10202df284b1b,0x4102460645020603],#[0,0,0xa0601832c02c00202bf0c02e00206c01002c002019f04130804800207a0041f0a06db0401fa04029401c82b0f,0x1e0061c0404df0207a706260c08ac0202bb04180202900e05c4020184067602018b0c7506018c16280f],#[0,0,0,0x3c00203bf0c03800206d81003c00201df041b0804e00207a804250a08ab0402bc041704028f0e05c30441087504460a760445060d0201881203bf0203c00802ff0206d70a03bf68481b,0x702040603020603],#[0,0,0,0xe06018702ba0602,0x40a0e04030601020c123f0240081f024f0a3f02200604043f024f06040c7c0225040b02180e540210060e02070c0d0608163219,0x502020601020603],#[0,0,0,0,0x2060b2c40023f0c2002501040021f04030840025004030a7b0426040c04170e530407080d01aa2713,0x20c54021b040702100e3c020c060a02030c09060416160b],#[0,0,0,0,0,0x206072c40023f0e481040021f04030820023804010a53041c0408040f0e3b0405080904020a0a040106010208123f02400a470a3f02200604041f02375a3e1f]]
 | 17=>#[#[0x16c0045a80022d800c0c0202dd021a9a0216bf0259ff0231e6021a09,0x54d2020301],#[0,0x5d8002018780023080040186ff020195b10402b10225f0020e02110207b1025cff06220b],#[0,0x19aa8200401,0x2f3e80233b50402b70227c8024f0210f2021fad021d9f0401bbb1021c09],#[0,0,0x1da00202f5c0021da01a0a03,0x7204039e0221c70221025a0206820232a00419c1021508],#[0,0,0,0x1e98702329f0232f402329f0431c0161005,0x1f3df026f021adb0209d40202a4c00432d3021306],#[0,0,0,0,0xadcbf0202a4bf026ca40202a4bf0462b8020bbe041fb4101807,0x3a020aa00479020703],#[0,0,0,0,0,0x31e7020a9f0202ac020a9f0401f0022e0401c60209c702010201cd0a1c0a,0x3020201],#[0,0,0,0,0,0,0x2bf023f020c023f04080202040c023f040b0204024006170b]]
 | 18=>#[#[0x1220201,0x1bf022f020dbf021cb80605d402418b062ff50266c00265df221a09],#[0,0x3803c0301,0x21e00206980201d00247860227af0221f70229f3024bcb0228df221b09],#[0,0,0x17bf0202e00201c70278800239b3340f05,0xdcb0210bf021d0201d5d30267c0220f05],#[0,0,0,0x1abf0205e002370276c00263bb021ab80204f00209e30251e02c1a09,0x7ec0220301],#[0,0,0,0,0x1998002018a8f022198020698020f9f025cfe0205c40206c70206800202808724210a],#[0,0,0,0,0x27ff0209c0021f380803,0x9ab0231f40203a40201ef0204b60201909b0245c0221607],#[0,0,0,0,0,0x1dbf0207a00207025bc00253a30213d80203e0301407,0x200207b70203c0220803],#[0,0,0,0,0,0,0x1ff02400405800204bf02780218023f0202be0214020728180a]]
 | 19=>#[#[0,0x5281020ccf0603800202ff020eff022b880652a7441507,0x11c30228900209803e0903],#[0,0,0x6cb020fa30209800214df0205800244900259dd0219f00209a302408e441e0a],#[0,0,0x1fa70230ba580602,0x187c00201dea30228a8020ecf02019efc020cf7022ae0020f803e1b08],#[0,0,0,0x2bbf0201c99a020b980212a3020f800229bf020fa04e1607,0x62bc0248020ce0020ac03e0b04],#[0,0,0,0,0x7af20208900207ad020ac0021ebf020c900259900201958f0219840209a3461f0a],#[0,0,0,0,0x15f75a0301,0x12a0026e800201b49b021d88020b9f026ff40202e7020ba0020f803e1c09],#[0,0,0,0,0,0x12df02018db60209c8020783020f80022cbf501306,0x2f40207022002403e0904],#[0,0,0,0,0,0,0x370203da0220021502400201bf02500203900204f702540223461a0b]]
 | 20=>#[#[0,0x39d02339806018599022db40409df0607a80266042ea85e1808,0x4e83020fdf5c0602],#[0,0,0x1bf702018aa80201cf02269f024ca00208ff0204c0020e9302340202b2601e0a],#[0,0,0x1f6027ddb020b9f740903,0xeff0207c00226cf0201890203ec0201c0ef0217ff5c1607],#[0,0,0,0xa8e0202988f0210bf0226ff0203a7d6024cbb023dbf02018fe06a1b08,0x2c40277df020e9f5c0903],#[0,0,0,0,0x8ff021487020288960231c30228bf0262e0020abf0205a0021cbf020185621f0a],#[0,0,0,0,0x8820201b39f760702,0x182a0020eff0207c00226cf0201c50203a402018faf020eff5c1a08],#[0,0,0,0,0,0xb920201ddcf0207bf0212df0202b9ea023a830234bf6c1707,0xc0203ef021f5c0703],#[0,0,0,0,0,0,0x2a02068f04470208b60201c30201bf0203e0023f022002018f0205621c0b]]
 | 21=>#[#[0,0x3e00403df0205cf0201f018670601827a1106,0x72c00208ff020980022adb7a0c04],#[0,0,0x13d8022fb70208be0243f60263cd020182fc0230e5023e9f0220e7021efd16269f0182230b],#[0,0,0x6eb801ac0401,0x32fa021dd50208bd0205c902048f161edf0266d00207bf0207c0022fc77a1e0a],#[0,0,0,0x48aa0206e6021c95020490020cc8023ffd01a21306,0x28bf02018ba0020abf020ac00243df7a1005],#[0,0,0,0,0x2e10215fd0201d2020882023bff0228ae0218df0203cd0203c10201d101981f0a],#[0,0,0,0,0x44e201ac0401,0x13ba020bf90201950201d1023b161a9f025bb00207bf0207c0022da77a1d0a],#[0,0,0,0,0,0x21c20201d10209cd023c0203a4021fd101a21206,0x1bf0205a0023f02400202cf7a0d05],#[0,0,0,0,0,0,0x1ca02090235020202120201c7027602470205020902010198190b]]
 | 22=>#[#[0,0,0x1c002180203800211f7020def0205cf0203920241021702089c01ae1c0a],#[0,0,0x7f002038c0211c80205ec021f9b020daf0202ff01c21607,0x2c0023302130205fe01ae0b04],#[0,0,0,0x29402149b02078f0202bf0201a002140202c0020d9b020b8b0204b301b61e0a],#[0,0,0,0x6a40202b8020cf401ca0a03,0x3c0020f83020ebb0205c302039e0241021b0206d201ae1708],#[0,0,0,0,0x89402038c020ecc02170212ff02049f0203bf0201e0021c01be1a09,0x3025601ae0502],#[0,0,0,0,0,0x2f023f0220020402400201cb0201eb02530234020701b2170a],#[0,0,0,0,0,0x18402300201c4020c0201f301c60e05,0x1c3023b022a02050203023e01ae0e06],#[0,0,0,0,0,0,0x6c022402019402080201af021f023f02200204024002019b01ba1a0b]]
 | 23=>#[#[0,0,0x19e80205a0020ab8021eea02058c0202ff0203800204c00216870208cf01d01f0a],#[0,0,0x3800201bf0207a70265020c97020cdf01e41206,0x2c00203e00210d30206db01d00d04],#[0,0,0,0x5e702510209d7020a9f0213c00204800207a00214ba0203860202bf01d81e0a],#[0,0,0,0x2c002019f01ec0702,0x7a80214b00202ba0203bf0203c00205a00213eb0208ab01d01908],#[0,0,0,0,0x3c00201df0207bf026b020cbf020dbf0217980204e001e01808,0x2a3027b01d00602],#[0,0,0,0,0,0x1c70201df0202d00240025002029e021e023f0240026001d4190a],#[0,0,0,0,0,0x40021f0277020d01e80904,0x16023f024002600201f3025301d00e06],#[0,0,0,0,0,0,0x40021f025f020b02019f0201bf020288022002380201d801dc190a]]
 | 24=>#[#[0,0,0x11870203e00209a8020ea0021497022ff20214e70209e00203800202ff01f01f0a],#[0,0,0x9e00203800202ff0202ff0201c0020c9702039e02841607,0xdc10207e00202c00202bf01f00d04],#[0,0,0,0x2bf0201a00209d70202ca020dc70202e00206c0020bc0020eff02228201f81f0a],#[0,0,0,0x7e00202c00202bf028c0a03,0x6d8020fa00211a70225f0020cf9020a800203c00203bf01f01908],#[0,0,0,0,0xa800203c00203bf0203bf0201e0020cbf0203ac0211bf02038002801c09,0x3f01f00301],#[0,0,0,0,0,0x1c70236020297022002500202800201ef0204b60201b10201a0024001f21e0b],#[0,0,0,0,0,0x1a00240023f023f022002880c05,0x3b80201850201800240023f01f00e05],#[0,0,0,0,0,0,0x1800240023f023f022002019f022c0201df04480201e00201b701fa1c0b]]
 | 25=>#[#[0x27a02020214030402000a05,0x1802088f060b0210aa0210ef020bba0204e80404e8060aa9064e0804e7061e0b],#[0,0xb0201fe060aaa0e04f0060c970203861004f00607a7024d0a01bf02038006099f0e01bf0201c034280e,0x3e0802e7060502],#[0,0,0x5e7023d0a019f0202c00606eb0e019f0201a006140205f30609020afa020aaf02078a0202e80402e80601af142d10],#[0,0,0x90201b80601b00e03f00609d70202b61003f05e1407,0x6c3060d020b900208ef0206900202900402900645065008028f061b0a],#[0,0,0,0xd0201ca06460e0580060cbf0203901005800607bf024f0a01df0203c00607eb0e01df0201e0061c2e290f,0x17060201],#[0,0,0,0,0x90a1f0240066b0e1f022006040253060102019e026f024e021804180603060a0e2110],#[0,0,0,0,0x1021406040e500601c7023210500677581108,0x78024f02380210041006010608080f061008],#[0,0,0,0,0,0x1020e06020e4006019f02281040065f02070a1f024006530e1f02200604023b0601262311]]
 | 26=>#[#[0x16bf0416c0042d800e0c0202dd021a9a0216bf0431e6021708,0x18f0216bf0243a8060edc0261e306018ed10201f6c80202b19f020197f00266e00439e0065cf90402b1021ec8020e02110207b10266df041192023b13],#[0,0x240207890236e6065cfa041d9f0624c80209d9025f880601fdad0263d4041d9f0615f80202b20450b806019ea5021ec70609800208ff021aff025d98060187f70809800204bf3a4717,0x59e0210b90221df0425020b04],#[0,0,0x11b80201f6043ff80671d50214b70607c00207bf0216bf0248bc0664a70807c00203df02770212df0232f4060afc02478d061e910201a2c802019e9f025db00221e00421e0060caf0401f50214b8020f0c511b],#[0,0,0x1e02059f0215b0060cb004179f061d880207dd024bc80601bd9d0245a404179f6a210b,0x3cec060ce0024ed90615df0201a090020183ff024ff00219c00419c00604f50402c30214a002210208820212dd0219bf0461023311],#[0,0,0,0x2a0206850214ca0604f6041dff0625c0020a830261c00601e28f024aa0041dff0616c00202c40452c0060180cf02149f060ac0020abf021fbf025b840672af080ac002059f0201a7021a9f364c19,0xb9f042d020502],#[0,0,0,0,0x33c8064bd9020aa70607c00207bf0216bf0238dc063cf70807c00203df02770212df0223940607840227cd0609cd025798023fdf0227b0020ba0040ba00601b30401d1020aa8021b0204f60209f1084f1b],#[0,0,0,0,0x1e0203a30209ec0601b40412df0617b80206a9023cf8060188d10229dc0412df060e880201d262270d,0x370204b00202ff0201f0024004400605040b024002010222023d023f0401021f0e],#[0,0,0,0,0,0x20215023a0606047f0601a0022b0203a0060797020290047f0660020c0402e00603f7023f0640023f0201bf0203b406038f0840021f020702019f0201fc06300201f12c441c]]
 | _=>#[]
noncomputable def Zh3 (t:Fin 27) (b k:Fin 8):Zhr:=
 let word:=((Zh2 t.val).getD b.val #[]).getD k.val 0
 Zh0 ((Zh1 t.val).getD k.val 1) k.val (word%256) 0
   (FD.Zgz 0 1 (FD.wordBytes ((word/256)%256) (word/65536)))
noncomputable def Zh4 (t:Fin 27) (b:Fin 8):Zhr:=Zj (List.ofFn (Zh3 t b))
noncomputable def Zh5 (t:Fin 27):Zhr:=(List.ofFn (Zh4 t)).flatten
noncomputable def Zh6 (t:Fin 27) (k:Fin 8):Zhr:=(List.ofFn (fun b=>Zh3 t b k)).flatten
noncomputable def Zfs (t:Fin 12) (i:Fin 8):Zhr:=Zh4 ⟨t.val,by omega⟩ i
noncomputable def qFiveRaw:Zhr:=Zh5 25
noncomputable def Zdz:Zhr:=Zh5 5
noncomputable def Ze0:Zhr:=Zh5 6
noncomputable def Ze1:Zhr:=Zh5 7
noncomputable def Ze2:Zhr:=Zh5 8
noncomputable def Ze3:Zhr:=Zh5 9
noncomputable def Ze4:Zhr:=Zh5 10
noncomputable def Zdd:Zhr:=Zh5 12
noncomputable def Zde:Zhr:=Zh5 13
noncomputable def Zdf:Zhr:=Zh5 14
noncomputable def Zdg:Zhr:=Zh5 15
noncomputable def Zdh:Zhr:=Zh5 16
noncomputable def Zdi:Zhr:=Zh5 4
noncomputable def Zff:Zhr:=Zh5 0
noncomputable def Zfg:Zhr:=Zh5 1
noncomputable def Zfh:Zhr:=Zh5 2
noncomputable def Zfi:Zhr:=Zh5 3
noncomputable def Zdt (j:ℕ):Zhs 2:=
 Fh.tensorProduct ((Fh.weight.drop j).take 1) Fh.qFive
noncomputable def Zdw (j:ℕ) (side:Bool):Zhs 3:=
 Fh.tensorProduct
   (((Fh.liftTwo 0 1 Fh.weight).drop j).take 1)
   (if side then Fh.liftTwo 0 2 Fh.qFive
     else Fh.liftTwo 1 2 Fh.qFive)
noncomputable def Zfc (side:Bool) (j:ℕ):Zhs 3:=
 Fh.tensorProduct
   (((Fh.liftTwo 0 1 Fh.weight).drop 5).take 1)
   (Fh.liftTwo (if side then 0 else 1) 2
     ((Fh.qFive.drop (7*j)).take 7))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Ze5:integral (Zdt 0)=Zdz:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Ze6:integral (Zdt 1)=Ze0:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Ze7:integral (Zdt 2)=Ze1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Ze8:integral (Zdt 3)=Ze2:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Ze9:integral (Zdt 4)=Ze3:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zea:integral (Zdt 5)=Ze4:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zdj:integral (Zdw 0 true)=Zdd:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zdk:integral (Zdw 1 true)=Zde:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zdl:integral (Zdw 2 true)=Zdf:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zdm:integral (Zdw 3 true)=Zdg:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zdn:integral (Zdw 4 true)=Zdh:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zf7:integral (Zdw 0 false)=Zdd:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zf8:integral (Zdw 1 false)=Zde:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zf9:integral (Zdw 2 false)=Zdf:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zfa:integral (Zdw 3 false)=Zdg:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zfb:integral (Zdw 4 false)=Zdh:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zfj:integral (Zfc true 0)=Zff:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zfl:integral (Zfc true 1)=Zfg:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zfn:integral (Zfc true 2)=Zfh:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zfp:integral (Zfc true 3)=Zfi:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zfk:integral (Zfc false 0)=Zff:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zfm:integral (Zfc false 1)=Zfg:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zfo:integral (Zfc false 2)=Zfh:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zfq:integral (Zfc false 3)=Zfi:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zfd (side:Bool):Zdw 5 side=
 Zfc side 0 ++ Zfc side 1 ++ Zfc side 2 ++ Zfc side 3:=by cases side <;> decide +kernel
abbrev Zfu (v:ℕ → ℝ) (ps:List Zhr) :
   eval v ps.flatten=(ps.map (eval v)).sum:=by
 induction ps with
 | nil=>rfl
 | cons a ps ih=>
   change eval v (a++ps.flatten)=eval v a+(ps.map (eval v)).sum
   rw [eval_append,ih]
abbrev Zfv (v:ℕ → ℝ) (f:Fin 8 → Zhr) :
   eval v (List.ofFn f).flatten=∑ i,eval v (f i):=by
 rw [Zfu]
 simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply]
abbrev Zfw {n:ℕ} (v:ℕ → ℝ) (f:Fin n → Fin 8 → Zhr) (g:Fin 8 → Zhr)
   (hc : ∀ i:Fin 8,trim (Zj
     ((List.ofFn (fun j=>f j i))++[scale (-1) (g i)]))=[]) :
   eval v (Zj (List.ofFn (fun j=>(List.ofFn (f j)).flatten)))=
     eval v (List.ofFn g).flatten:=by
 have h (i:Fin 8):(∑ j,eval v (f j i))=eval v (g i):=by
   have he:=congrArg (eval v) (hc i)
   simp only [eval_trim,Z2x,List.map_append,List.sum_append,
     List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,eval_scale,eval_nil,
     Rat.cast_neg,Rat.cast_one,neg_one_mul,add_zero,List.map_ofFn,List.sum_ofFn,Function.comp_apply] at he
   linarith only [he]
 rw [Z2x]
 simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,Zfv]
 rw [Finset.sum_comm]
 exact Finset.sum_congr rfl (fun i hi=>h i)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zfx:trim (Zj
 ((List.ofFn (fun j:Fin 4=>Zfs ⟨j.val,by omega⟩ (0:Fin 8)))++
   [scale (-1) (Zfs 4 (0:Fin 8))]))=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zfy:trim (Zj
 ((List.ofFn (fun j:Fin 4=>Zfs ⟨j.val,by omega⟩ (1:Fin 8)))++
   [scale (-1) (Zfs 4 (1:Fin 8))]))=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zfz:trim (Zj
 ((List.ofFn (fun j:Fin 4=>Zfs ⟨j.val,by omega⟩ (2:Fin 8)))++
   [scale (-1) (Zfs 4 (2:Fin 8))]))=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zg0:trim (Zj
 ((List.ofFn (fun j:Fin 4=>Zfs ⟨j.val,by omega⟩ (3:Fin 8)))++
   [scale (-1) (Zfs 4 (3:Fin 8))]))=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zg1:trim (Zj
 ((List.ofFn (fun j:Fin 4=>Zfs ⟨j.val,by omega⟩ (4:Fin 8)))++
   [scale (-1) (Zfs 4 (4:Fin 8))]))=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zg2:trim (Zj
 ((List.ofFn (fun j:Fin 4=>Zfs ⟨j.val,by omega⟩ (5:Fin 8)))++
   [scale (-1) (Zfs 4 (5:Fin 8))]))=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zg3:trim (Zj
 ((List.ofFn (fun j:Fin 4=>Zfs ⟨j.val,by omega⟩ (6:Fin 8)))++
   [scale (-1) (Zfs 4 (6:Fin 8))]))=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zg4:trim (Zj
 ((List.ofFn (fun j:Fin 4=>Zfs ⟨j.val,by omega⟩ (7:Fin 8)))++
   [scale (-1) (Zfs 4 (7:Fin 8))]))=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zg5:trim (Zj
 ((List.ofFn (fun j:Fin 6=>Zfs ⟨5+j.val,by omega⟩ (0:Fin 8)))++
   [scale (-1) (Zfs 11 (0:Fin 8))]))=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zg6:trim (Zj
 ((List.ofFn (fun j:Fin 6=>Zfs ⟨5+j.val,by omega⟩ (1:Fin 8)))++
   [scale (-1) (Zfs 11 (1:Fin 8))]))=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zg7:trim (Zj
 ((List.ofFn (fun j:Fin 6=>Zfs ⟨5+j.val,by omega⟩ (2:Fin 8)))++
   [scale (-1) (Zfs 11 (2:Fin 8))]))=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zg8:trim (Zj
 ((List.ofFn (fun j:Fin 6=>Zfs ⟨5+j.val,by omega⟩ (3:Fin 8)))++
   [scale (-1) (Zfs 11 (3:Fin 8))]))=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zg9:trim (Zj
 ((List.ofFn (fun j:Fin 6=>Zfs ⟨5+j.val,by omega⟩ (4:Fin 8)))++
   [scale (-1) (Zfs 11 (4:Fin 8))]))=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zga:trim (Zj
 ((List.ofFn (fun j:Fin 6=>Zfs ⟨5+j.val,by omega⟩ (5:Fin 8)))++
   [scale (-1) (Zfs 11 (5:Fin 8))]))=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zgb:trim (Zj
 ((List.ofFn (fun j:Fin 6=>Zfs ⟨5+j.val,by omega⟩ (6:Fin 8)))++
   [scale (-1) (Zfs 11 (6:Fin 8))]))=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zgc:trim (Zj
 ((List.ofFn (fun j:Fin 6=>Zfs ⟨5+j.val,by omega⟩ (7:Fin 8)))++
   [scale (-1) (Zfs 11 (7:Fin 8))]))=[]:=by decide +kernel
abbrev Zfe (v:ℕ → ℝ) :
   eval v (Zj [Zff,Zfg,Zfh,Zfi])=eval v Zdi:=by
 have h:=Zfw v (fun j:Fin 4=>Zfs ⟨j.val,by omega⟩) (Zfs 4) (by
   intro i
   fin_cases i
   · exact Zfx
   · exact Zfy
   · exact Zfz
   · exact Zg0
   · exact Zg1
   · exact Zg2
   · exact Zg3
   · exact Zg4
)
 simp only [Z2x,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
   Fin.sum_univ_succ,Fin.sum_univ_zero,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
   add_zero] at h ⊢
 exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zdx:Fh.Zcn=
 Zdt 0 ++ Zdt 1 ++ Zdt 2 ++ Zdt 3 ++ Zdt 4 ++ Zdt 5:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zdb:Fh.Zcu=
 Zdw 0 true ++ Zdw 0 false ++ Zdw 1 true ++ Zdw 1 false ++ Zdw 2 true ++ Zdw 2 false ++ Zdw 3 true ++ Zdw 3 false ++ Zdw 4 true ++ Zdw 4 false ++ Zdw 5 true ++ Zdw 5 false:=by decide +kernel
abbrev Zdc {r:ℕ} (v:ℕ → ℝ) (a b:Zhs r) :
   eval v (integral (a++b))=eval v (integral a)+eval v (integral b):=by
 simp only [integral,List.map_append,Z2x,List.sum_append]
abbrev Zdo (v:ℕ → ℝ) :
   eval v (integral (Zdw 5 true))=eval v Zdi:=by
 rw [Zfd]
 simp only [Zdc,Zfj,Zfl,Zfn,Zfp]
 rw [←Zfe,Z2x]
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
 ring
abbrev Zdy (v:ℕ → ℝ) :
   eval v (integral (Zdw 5 false))=eval v Zdi:=by
 rw [Zfd]
 simp only [Zdc,Zfk,Zfm,Zfo,Zfq]
 rw [←Zfe,Z2x]
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
 ring
noncomputable def Zdu:Zhr:=Zh5 11
abbrev Zf3 (v:ℕ → ℝ) :
   eval v (Zj [Zdz,Ze0,Ze1,Ze2,Ze3,Ze4])=eval v Zdu:=by
 have h:=Zfw v (fun j:Fin 6=>Zfs ⟨5+j.val,by omega⟩) (Zfs 11) (by
   intro i
   fin_cases i
   · exact Zg5
   · exact Zg6
   · exact Zg7
   · exact Zg8
   · exact Zg9
   · exact Zga
   · exact Zgb
   · exact Zgc
)
 simp only [Z2x,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
   Fin.sum_univ_succ,Fin.sum_univ_zero,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
   add_zero] at h ⊢
 exact h
noncomputable def Zco:Zhr:=Zdu
abbrev Zcs (v:ℕ → ℝ) :
   eval v (integral Fh.Zcn)=eval v Zco:=by
 rw [Zdx]
 simp only [Zdc,Ze5,Ze6,Ze7,Ze8,Ze9,Zea]
 rw [Zco,←Zf3,Z2x]
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc]
noncomputable def Zgd:List Zhr:= [scale 2 Zdd,scale 2 Zde,scale 2 Zdf,scale 2 Zdg,scale 2 Zdh,scale 2 Zdi]
noncomputable def Zcv:Zhr:=Zj Zgd
abbrev Zcz (v:ℕ → ℝ) :
   eval v (integral Fh.Zcu)=eval v Zcv:=by
 rw [Zdb]
 simp only [Zdc,Zdj,Zdk,Zdl,Zdm,Zdn,Zdo,Zf7,Zf8,Zf9,Zfa,Zfb,Zdy]
 rw [Zcv,Zgd,Z2x]
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,eval_scale,Rat.cast_ofNat]
 ring
noncomputable def energy7:Zhr:= [([0],(566977914879664519/1024000000000000000)),([1],-1),([3],(-1668696727366317/32000000000000000)),([5],(201050152050390489/1024000000000000000)),([6],(-38656037418929623/1024000000000000000)),([7],(1142404568223919/1024000000000000000)),([11],(7499508649853/500000000000000)),([12],(-676574882233151/512000000000000000)),([0,0],(-80996844982809217/1024000000000000000)),([1,1],(1/2)),([2,2],(17668696727366317/32000000000000000)),([1,3],(1668696727366317/32000000000000000)),([3,3],(477729911550441/3200000000000000)),([2,4],(-6925964396461319/32000000000000000)),([4,4],(72319254764998923/256000000000000000)),([0,5],(-669886300905459/128000000000000000)),([5,5],(-126093583943949303/1024000000000000000)),([0,6],(669886300905459/64000000000000000)),([5,6],(2842745856225253/32000000000000000)),([6,6],(-300594650882867/3200000000000000)),([5,7],(-163200652603417/32000000000000000)),([6,7],(163200652603417/8000000000000000)),([7,7],(-163200652603417/16000000000000000)),([8,8],(-48457470633886281/256000000000000000)),([8,9],(23884371418025943/128000000000000000)),([9,9],(-273115851226977/2560000000000000)),([8,10],(-163200652603417/12800000000000000)),([9,10],(489601957810251/16000000000000000)),([10,10],(-163200652603417/16000000000000000)),([1,11],(-7499508649853/500000000000000)),([3,11],(-102302585522890929/512000000000000000)),([11,11],(11062371268615227/64000000000000000)),([1,12],(676574882233151/512000000000000000)),([3,12],(2029724646699453/64000000000000000)),([11,12],(-676574882233151/6400000000000000)),([12,12],(676574882233151/16000000000000000)),([2,13],(21228466790323133/256000000000000000)),([4,13],(-202979903552009463/512000000000000000)),([13,13],(15121820562014133/64000000000000000)),([2,14],(-4736024175632057/512000000000000000)),([4,14],(4736024175632057/64000000000000000)),([13,14],(-4736024175632057/32000000000000000)),([14,14],(676574882233151/16000000000000000))]
noncomputable def entropy:Zhr:= [([3],(-77/240)),([11],(13/320)),([0,0],(-661/960)),([2,2],(77/240)),([1,3],(77/240)),([3,3],(733/960)),([2,4],(-9/8)),([4,4],(209/192)),([0,5],(-1/160)),([5,5],(-13/24)),([0,6],(1/80)),([5,6],(1/10)),([6,6],(-1/10)),([8,8],(-37/60)),([8,9],(1/5)),([9,9],(-1/10)),([1,11],(-13/320)),([3,11],(-39/80)),([11,11],(13/40)),([2,13],(13/64)),([4,13],(-13/16)),([13,13],(13/40)),([0,29],(661/960)),([5,29],(127/960)),([6,29],(-1/160))]
noncomputable def j2:Zhr:= [([3],(-1/4)),([0,0],(-1/4)),([2,2],(1/4)),([1,3],(1/4)),([3,3],(1/2)),([2,4],(-3/4)),([4,4],(1/2)),([0,29],(1/4))]
noncomputable def Zek:Array ℕ:= #[1,2,20483,24579,28675,130,4227,12419,45187,49283,8451,16643,53507,57603,386,12675,45443,49539,16899,53763,57859,642,21123,25219,29315,770,25347,29443,898,33795,37891,41987,38019,42115,1410,46467,50563,1538,54915,59011,3714,5,134,20615,24711,33031,37127,390,20871,24967,33287,37383,646,45703,49799,774,45831,49927,54279,58375,54407,58503,1414,1542,266,20747,24843,33163,37259,522,21003,25099,53899,57995,54027,58123,1034,46091,50187,1162,46219,50315,1674,1802,13,398,654,782,1422,1550,530,1042,1170,1682,1810,21,662,790,918,1430,1558,3734,25,794,922,1434,1562,3738,29,926,3742,1058,1186,1314,1698,1826,1190,1318,1702,1830,1322,45,1454,1582,49,1586,1718,1846,1850]
noncomputable def Zel:Array ℕ:= #[24794911296000,17280,10368,31104,116640,116640]
noncomputable def coef0:Zhr:=
 Zd7 Zek Zel 10 0
   (FD.decodeWords #[0x2e8e88fc2c9ff028802e8e88fc2ca8001cb0ba1e7dfe7df80028805d1d09f859480069701c0b7c481b0482becd3d4fdb75403a499a18180a8018402e8e88fc2c9ff04840ba3a0be8aa7ff03ec069d8dda8fe6d800])
noncomputable def coef1:Zhr:=
 Zd7 Zek Zel 46 0
   (FD.decodeWords #[0x83e6f280bf01bf0fa39cc2e9d003c802f282bdd1d480038c0daec2f8fe8004d70ba6c7f7cebf80028805d1d09f85948003bc0daec2f8fdff300ee4ee8ab5830bc31ea597df832403dff2e489e0019c01c1e8f5cfac482beeb7ddf3fb5403a3bbced6c7a4018402f282bdd1d3ff04840ba3a0be8aa7ff03ec06a5be92e1ce9c00,0x5c30de0b4f2f4f0039818adc681c8eb02b803dff2e489df05937284bba280307284bba1ff2304ba96a8a9ff300ce4f08885b00c18b8eaba8cef547284bba2804839829dd0ff06c80ea0c7b49f07830481948ad8ff4808b8faa78fd006e001d780b589b806d313aaa8eba38707840e9dcba5afe306bb1eb898be9f8001fc0387,0xdaec2f8fe80300daec2f8fdff231485e4b5bcff3006d7a1bcbf800bab02f2cec0cebf038c03cfa290e29001847af8e7f2d304830f99dc939c90038c27c7a294e4fb01840dbdfbc6abf803eb02f2cec0cebf03980295faf0baf002b81ea597df84])
noncomputable def coef2:Zhr:=
 Zd7 Zek Zel 125 0
   (FD.decodeWords #[0xb6b7c9bdff01bf1ec6b985d3a003c802fba2aac69980038c1ba39481c68004d70babadce9ada80028805d1d09f85948003bc1a97a0a89f9f301dd3afd799af0bc33d84f7f8a72407c79c91b1a0019c01c38ba587e8482bed85fc9f875403a2d88aefaad8018402fba2aac698ff04840ba3a0be8aa7ff03ec06adcbb4f9b4a800,0x959f02ff30a9baddf6af01f013dfacef9f01b42d98c38d80038b0a91bba8803c01d6eb81fe804870be9ed2ff06c81db1df89df078307bedeb4d1ff4810d1cad8ee90781380df9b80038003be80b1e002e803aef5fb87b006d326acd0c39bd778169699dfbf0398138ea194df02f41cd2e39eead706bb3cc5e889eb9001fc03a5,0xa2ff01cc0a91bba7ff480588ddd4800184049bfcfaa5c002b83d84f7f8a802b802d8d1e0d007fb1ae8f8cde6c001cc11dec7e5ff4823a28bd8bf018430a4c2f2dac702b807c79c91b19f02d0119afe859f08870a91bba8802401ccd9c6d6803001deb88ebbff2308a7cfc6e6ff3018e4d7e4beb001f01d929ac380019c0aba81,0x97f98faf541bf0c6d7e0e02f36fad7caef601ba39481c5ff2328b0c395eebf300d8bd0948fd00bb72b8a9c89ff0c04e4a2b298ff600a91bba7ff300a91bba88001fc06eeb5e8b9c0018401f3dcc7e5b704831da5ecadf5c0600cd5ea91ff301fbbc5b9bf01fc4df2e0eaf9b701841afa8ceaeef004832b8a9c89ff18058facce,0xacefa001cb69bddd9c9f02882d98c38cff01d80a91bba7ff240588ddd48001f0518bdac002870a91bba880243ccddffcbf04bf2ef0e2a8ff02881380df9aff01cb0acea48bf0028801df8098ef03ec518bdabf01e31be2c194a004bf7cb0fabdc00288169699dfc001cb35b6dba5bf028809c790cab003ec4cbfe5cff001bf70,0xfc0a91bba880240588ddd3ff03bc18dac8c9bf6002d8d1e0cf02b72996f8fabf049b2b8a9c89ff24579bcbd5c001fc11dec7e6802423a28bd8c003bc6894e4eab060119afe85a002ab0a91bba7ff180a91bba8800b0f9a98fc80184ac5e1c3bf01fb1d929ac2ff01cb1acdebd98002880aba8195a001cc3babc8c7c001fb13df,0x20f8e0e28002870a91bba880180a91bba7ff01bf0a91bba7ff180588ddd48004fc2996f8fabf540af6e9f99002ab39d3a9abbf02870cd5ea9280181fbbc5b9c001bf3092f9de8018449aecbabf04fc01a1e88e95f05446a993bdbf029f20f8e0e280049b0a91bba880240a91bba7ff01])
noncomputable def coef3:Zhr:=
 Zd7 Zek Zel 125 0
   (FD.decodeWords #[0xf7f5b3b6ff01bf2de3cbe898d803c80384c6aec7fea0038c29df9d8a9b9c04d70bb097bbf495a0028805d1d09f85948003bc26b8f2f5f79f302ccbc1e9f68d0bc35c94bb84b1240bb58c87e0e8019c01c49de0efde482be8bc83d3ad5403a1eee9d4f2ea01840384c6aec7fe9f04840ba3a0be8aa7ff03ec06b5b4ebc49e9600,0x2ff47c5b9addba301f03c9fc9a79701b4018af5c78be0038b1fcac7cf803c02acaaadedc04801a5fabade9f06c82db7f7d1b707830aafbcd2c8bf4818c28dadb9e4783b8af3ebf803800aeae89b9002e80586fedbe8a406d33980c4d1d68f7843cad8f1ab03983acffbaadf02f42b9fca98dc8906bb5a9893e5fdfc01fc03c3,0x1cc1fcac7ceff480fe5a3e7c00184068f83c5d6a002b85c94bb84b202b808b0b2e8fc07fb278ac099f38001cc378bfa89ff486d99e1f8ff018447d598accec902b80bb58c87e0e702d03587fcc5e308871fcac7cf8024028cdfe69ec03002c482a3c8df230bbddf97cbbf3023ee85ec88fc01f05aca99eae8019c20c0b8d1af,0x2bce87b7ccf42f01a9c294c39b6029df9d8a9b9b233d818bf9a4b330139cb9bafbd00bb7018686ad8fbf0c05c4f4ec8c9f601fcac7ceff301fcac7cf8001fc09d682ddc880018402e9c6858a8d04832a8ebc9b9d806027a6d6a2bf3061b988dbbf01fc72e1aac2928d018428aeb6a7868c0483018686ad8fbf1806cafb999bdf,0xf5c78bdf01d81fcac7ceff240fe5a3e7c001f001fcd4bcf802871fcac7cf802401bc83a2c6a704bf0191ecd7958702883b8af3ebf701cb218181fad0028805b5b48dc703ec01fcd4bcf701e3568effafb404bf0380bb88c1f4028843cad8f1ac01cb01a4d89ba88b02881da7fdd5b003ec01e7baf597e001bf02dac8fca8ab54,0xb0b2e8fb02b701808adef0cf049b018686ad8fbf24028ee68c8dc001fc378bfa8a80246d99e1f98003bc02c28af7ee8c603587fcc5e402ab1fcac7ceff181fcac7cf800b2fafebb6c01801e7b9e582f701fb5aca99eae701cb52e2e9c798028820c0b8d1b001cc01b889f9ccb801fb3c9fc9a79801cb02c5f7d6ffc70288018a,0xcf80181fcac7ceff01bf1fcac7ceff180fe5a3e7c004fc01808adef0cf5421ffac998c02ab01b3a8d1d0ef028727a6d6a2c01861b988dbc001bf0195ebd0f7801801d3d5c7b9bf04fc03f5b3c9befc5401d9a7a7d2eb029f66bbe5c0c0049b1fcac7cf80241fcac7ceff01fc1fcac7cf80240fe5a3e7bf03bc4cecec90af6008,0x66bbe5c0c002871fcac7])
noncomputable def coef4:Zhr:=
 Zd7 Zek Zel 125 0
   (FD.decodeWords #[0xbfd5d595ff01bf3cf49debf7e003c8038ded98aceb80038c38e48bcca8e004d70bb5848fb0d880028805d1d09f85948003bc329292aaf59f303bcda195dadf0bc37bc7f6fcb7240fa8cac2d9e0019c01c59fb3f3c8482be0d8b8c1cf5403a0ffffb9c6b00184038ded98aceaff04840ba3a0be8aa7ff03ec06bcf9dfd9b6d000,0xff5dffcdbda0cf01f07ac1d0e8df01b4029ccfd7b780038b41cbebc0803c02f0a5b5aa804801d8f8d0b4ff06c83eb7d1c59f07830cc9c0e795ff4820829a98b4b0787ab7c8a0c0038016baa688e002e806deb19c95d006d34b9fa4e4a997780189a2eb859f039877edc5d2df02f43a83ffc3d7a706bb779dc289f6f001fc03e2,0xcbebbfff4820e5f5e080018407ebefe3dfc002b87bc7f6fcb802b811b0a18eb007fb32b58aaccac001cc7286c585ff4801e1b09a8cbf01845eaeeec7929702b80fa8cac2d9df02d06d85a1adbf088741cbebc0802402aed9c9ea803003a1bea5f9ff230df1a0c6faff302deeb5bbf29001f001bbd4a89bc0019c43aef29a9f02,0x802f02dcc18181cf6038e48bcca8df2351f8b1f4e7df3019898995bad00bb702968491e5ff0c0583b5adeaff6041cbebbfff3041cbebc08001fc0bfe8dc881c0018403dbc88ed5a7048335bca687f9c06051a0cfa5ff3001c992eda9bf01fc0195efe8bfe3a7018435d4c9b7c8d0048302968491e5ff180799b9bfd0ff01cc41,0xcbebbfff2420e5f5e08001f0048cdedc80028741cbebc080240384e795c4ff04bf02aeb984abbf02887ab7c8a0bf01cb44b7fba9f002880b9d9384af03ec048cdedbff01e301b280cff2c004bf06988ac2a9e002880189a2eb85a001cb02d2aea7f29f02883bf6e2e9b003ec03d2f4e9bcf001bf05c9cfc4a58f543ccfa9a7e5,0xefbf049b02968491e5ff2404b0b7ceb5c001fc7286c586802401e1b09a8cc003bc0597ebbacb90606d85a1adc002ab41cbebbfff1841cbebc0800b62b1e1a0801803deffb9acff01fb01bbd4a89bbf01cb01abd0b8f0c0028843aef29aa001cc02fccdd88d8001fb7ac1d0e8e001cb059fa4dadcdf0288029ccfd7b6ff01d841,0xbfff1820e5f5e08004fc0289c6afefbf5446beaad7f002ab02f3e2c382bf028751a0cfa6801801c992eda9c001bf02b6ea87c6801803b5e8c0b2bf04fc088bcdfdcdd05403bfccdfec9f029f01d4b8a6a680049b41cbebc0802441cbebbfff01fc41cbebc0802420e5f5dfff03bc019faa9cdcbf6011b0a18eaf02b70289c6af,0x1d4b8a6a680028741cbebc0801841cbebbfff01bf41cbeb])
noncomputable def coef5:Zhr:=
 Zd7 Zek Zel 125 0
   (FD.decodeWords #[0xccc997bf01bf4bf1c98ad0e003c8039795acc8c2c0038c48b390d4ffe804d70bb9f28da485c0028805d1d09f85948003bc3da1d2e7ff9f304ad8c9fbc5cf0bc3019b92b5fa8f2413a0d78ccaf0019c01c68fa59df0482bd5dad7bcaf5403a08be0fabaa00184039795acc8c2bf04840ba3a0be8aa7ff03ec06c499b8f692a000,0xa9f701f001cfc684f3ef01b403e5ecc1fdc0038b71c0e4e2803c03a0aaa1a980480288f5c385bf06c850b5bdadcf07830e82adf69bff48278981e292b87801d3b0f79dd0038026e3c1d88002e808b49c908dd006d35d81e0e2debf7801e8a190b787039801cc92dfa6df02f448ffffbffacf06bb0193c395bcf7d801fc048184,0xb180018409af8599c8d002b8019b92b5fa9002b81e83eaa59807fb3cd7da87a69001cc01c4dba8ddff480383c4fbebbf0184749fef81f1b702b813a0d78ccaef02d001bad8d6d8f7088771c0e4e2802402aee9bcc7803003f5baecf2bf230fb692edd7ff3036d287ead2c801f002c3f6d898f0019c74aac587ff02ff73c9f8e5,0x48b390d4ffe7236797abe9ebb7301ed0e9b3ffd00bb703e0bda4d2ff0c038dc386bbff6071c0e4e1ff3071c0e4e28001fc0dde94d8a4f0018404c8eda8e29704833f96caf3d8f060018bfaf6acff3002d9f7d9edbf01fc01b6f8f3aff88f018442e5e4cca4c0048303e0bda4d2ff1806ee80ab8eff01cc71c0e4e1ff4838e0b2,0x1f0078c86a690028771c0e4e28024059deeb286af04bf048ac888c4af028801d3b0f79dcf01cb769cf78eb0028813b1e0ebff03ec078c86a68f01e302b2c6ffead804bf0acfd1f9bfb8028801e8a190b78801cb04c399a1acc702886689afd3b003ec0690f992c39001bf09c8a5de90d7544efcf9e1f9982f04d4fb93dcb760,0xf4edc001fc01c4dba8de80240383c4fbebc003bc08f3fea0ed986001bad8d6d8f802ab71c0e4e1ff1871c0e4e2800b01aaa19793801806b9f7bccd8f01fb02c3f6d898ef01cb02a8c1c2e790028874aac5888001cc058fd6a5ba9001fb01cfc684f3f001cb08fff68ff78f028803e5ecc1fdbf01d871c0e4e1ff2438e0b2b180,0x9f5479e2faa1b802ab058299efe5df0287018bfaf6ad801802d9f7d9edc001bf04999dd784801805f2c1bbdcbf04fc0df69890d2f854068093d98f87029f02eefcbff180049b71c0e4e2802471c0e4e1ff01fc71c0e4e2802438e0b2b0ff03bc02939daff4df601e83eaa59702b703cadbcfed9f049b03e0bda4d2ff2407c6af,0x2eefcbff180028771c0e4e2801871c0e4e1ff01bf71c0e4e1ff1838e0b2b18004fc03cadbcfed])
noncomputable def coef6:Zhr:=
 Zd7 Zek Zel 125 0
   (FD.decodeWords #[0x8aceadff01bf5ad4b6c4ff8003c803a0bda5bb9680038c58cde190bbc004d70bbedfefeeaf80028805d1d09f85948003bc47e6859cf3ff3059edb888c5ff0bc301bae5eef1ff24179ca8d09f80019c01c6ecb88e80482bc7c39da2ff54039f92a3a1ee80018403a0bda5bb95ff04840ba3a0be8aa7ff03ec06cb939cf8e78000,0xbf01f002bcacfad0ff01b405ea9f8da880038b01b0e0b1f0803c03b9f0fcd8804802b5a8d7a3ff06c863b69c86ff07830ecef4c7ffff482dcd8a93c2c07802c8b38b9b8003803ca0ee8c8002e80a87c5edb58006d36ea0b6dcd8ff7802e1c58bffbf039802b8eed8c7ff02f45893c387edff06bb01aef5a79b82c001fc049fbd,0xd4e8a4838002b801bae5eef28002b82ed9bbdcc007fb45e0b19fa38001cc02b1a6beefff4804d7ced9ebff0184018995bf968fbf02b8179ca8d09eff02d0029fcfed99bf088701b0e0b1f08024028990cae8803004beb9a28bff230fffd4f9efff303e83fd9cfdc001f003f792b0f180019c01b4e2caa3ff02ff018895d3a4fc,0x7cdef495fbbf3023f382ceba800bb705eb97bbc7ff0c309aa4f0806001b0e0b1efff3001b0e0b1f08001fc0eed8cdea180018405b0b7b6cfbf0483478389fbdd806001d8f6a5f7ff300497abd3abff01fc01d5d58791d7ff01844fdaf0eed380048305eb97bbc7ff1805bafd96d7ff01cc01b0e0b1efff4858b098f88001840a,0xb0e0b1f08024088ebe849cff04bf06acbb8894ff028802c8b38b9aff01cb01b7e49ccb8002881e90b785ff03ec0b86838eff01e303db86f5d2c004bf10b48cfd84c0028802e1c58bffc001cb06fc90bd9abf0288019cb7aca48003ec09a3dbf59f8001bf0ee285dbd9bf5462dff18698c02f07988ee3b1bf6058cde190bbbf23,0xced9ec8003bc0de1ccd5ccc060029fcfed99c002ab01b0e0b1efff1801b0e0b1f0800b028990cae880180a81c2c8e6ff01fb03f792b0f0ff01cb03ccfbb0cf80028801b4e2caa48001cc07f8b1fdff8001fb02bcacfad18001cb0df2d9ecf6ff028805ea9f8da7ff01d801b0e0b1efff2458b098f88001f00b86838f80028701,0x1d8f6a5f880180497abd3ac8001bf06c3c7d4c08018099285e3c3ff04fc15c7ed86c6c05409a29ff4a6bf029f04bab789d880049b01b0e0b1f0802401b0e0b1efff01fc01b0e0b1f0802458b098f7ff03bc03abe9a7a1ff602ed9bbdcbf02b705c984ec8dff049b05eb97bbc7ff240bdbb9b4ec8001fc02b1a6bef0802404d7,0x4bab789d880028701b0e0b1f0801801b0e0b1efff01bf01b0e0b1efff1858b098f88004fc05c984ec8dff5401bda79e92c002ab07e6a0b0f9ff0287])
noncomputable def coefficients:Array Zhr:= #[coef0,coef1,coef2,coef3,coef4,coef5,coef6]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z2c:Zj [subCode (bindAt 29 (constCode 7) qSevenRaw) (constCode 25)]=energy7:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z2n:logFiveRaw=entropy:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z5e:jTwoRaw=j2:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z1j : ∀ i:Fin 7,Bounded 29 (coefficients.getD i.val []):=by decide +kernel
noncomputable def Zk:Zhr:=
 add (Zj ((List.range 7).map fun i=>
   mul (scale (Nat.choose 6 i:ℚ)
     (mul (powerCode (scale 9 (varCode 30)) i)
       (powerCode (subCode (constCode 1) (scale 9 (varCode 30))) (6-i))))
     (coefficients.getD i [])))
   (scale (1/1000) (add (varCode 0) (powerCode (varCode 2) 2)))
noncomputable def Zed (m:List ℕ):Fin 8:=
 if FV.encode m<261 then 0 else if FV.encode m<520 then 1 else if FV.encode m<775 then 2 else if FV.encode m<964 then 3 else if FV.encode m<24900 then 4 else if FV.encode m<41220 then 5 else if FV.encode m<53699 then 6 else 7
noncomputable def Zee (side:Fin 8) (p:Zhr):Zhr:=
 p.filter (fun a=>decide (Zed a.1=side))
abbrev Zef (v:ℕ → ℝ) (p:Zhr) :
   eval v p=∑ i:Fin 8,eval v (Zee i p):=by
 induction p with
 | nil=>simp [Zee,eval]
 | cons a p ih=>
   have h (i:Fin 8):eval v (Zee i (a::p))=
       (if Zed a.1=i then (a.2:ℝ)*(a.1.map v).prod else 0)+
         eval v (Zee i p):=by
     by_cases hi:Zed a.1=i <;> simp [Zee,hi,eval]
   calc
     _ = (a.2:ℝ)*(a.1.map v).prod+∑ i:Fin 8,eval v (Zee i p):=by rw [eval_cons,ih]
     _ = ∑ i:Fin 8,((if Zed a.1=i then (a.2:ℝ)*(a.1.map v).prod else 0)+
         eval v (Zee i p)):=by
       rw [Finset.sum_add_distrib]
       simp
     _ = _:=Finset.sum_congr rfl (fun i hi=>(h i).symm)
noncomputable def Zeh (side:Fin 8):Zhr:=
 add (Zj ((List.range 7).map fun i=>
   mul (scale (Nat.choose 6 i:ℚ)
     (mul (powerCode (scale 9 (varCode 30)) i)
       (powerCode (subCode (constCode 1) (scale 9 (varCode 30))) (6-i))))
     (Zee side (coefficients.getD i []))))
   (Zee side (scale (1/1000) (add (varCode 0) (powerCode (varCode 2) 2))))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zem (f:Fin 8 → ℝ) :
   (∑ i:Fin 8,f i)=f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+f 7)))))):=by
 have h1:(((0:Fin 7)).succ:Fin 8)=(1:Fin 8):=by decide +kernel
 have h2:((((0:Fin 6)).succ).succ:Fin 8)=(2:Fin 8):=by decide +kernel
 have h3:(((((0:Fin 5)).succ).succ).succ:Fin 8)=(3:Fin 8):=by decide +kernel
 have h4:((((((0:Fin 4)).succ).succ).succ).succ:Fin 8)=(4:Fin 8):=by decide +kernel
 have h5:(((((((0:Fin 3)).succ).succ).succ).succ).succ:Fin 8)=(5:Fin 8):=by decide +kernel
 have h6:((((((((0:Fin 2)).succ).succ).succ).succ).succ).succ:Fin 8)=(6:Fin 8):=by decide +kernel
 have h7:(((((((((0:Fin 1)).succ).succ).succ).succ).succ).succ).succ:Fin 8)=(7:Fin 8):=by decide +kernel
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,h1,h2,h3,h4,h5,h6,h7]
set_option maxHeartbeats 1000000 in
abbrev Zeg (v:ℕ → ℝ) :
   eval v Zk=∑ i:Fin 8,eval v (Zeh i):=by
 have hc (i:ℕ):=Zef v (coefficients.getD i [])
 have hs:=Zef v (scale (1/1000) (add (varCode 0) (powerCode (varCode 2) 2)))
 simp only [Zem] at hc hs ⊢
 simp only [Zk,Zeh,eval_add,Z2x,
   List.map_map,Function.comp_def,eval_mul]
 simp_rw [hc,hs,mul_add]
 simp only [List.sum_map_add,mul_zero,add_zero]
 ring
noncomputable def Zen:Zhr:=Zh5 17
noncomputable def Zeo:Zhr:=Zh5 18
noncomputable def Zep:Zhr:=Zh5 19
noncomputable def Zeq:Zhr:=Zh5 20
noncomputable def Zer:Zhr:=Zh5 21
noncomputable def Zes:Zhr:=Zh5 22
noncomputable def Zet:Zhr:=Zh5 23
noncomputable def Zeu:Zhr:=Zh5 24
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zev:Zj [Zeh (0:Fin 8)]=Zen:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zew:Zj [Zeh (1:Fin 8)]=Zeo:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zex:Zj [Zeh (2:Fin 8)]=Zep:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zey:Zj [Zeh (3:Fin 8)]=Zeq:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zez:Zj [Zeh (4:Fin 8)]=Zer:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zf0:Zj [Zeh (5:Fin 8)]=Zes:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zf1:Zj [Zeh (6:Fin 8)]=Zet:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zf2:Zj [Zeh (7:Fin 8)]=Zeu:=by decide +kernel
noncomputable def Zge:List Zhr:= [Zen,Zeo,Zep,Zeq,Zer,Zes,Zet,Zeu]
noncomputable def bernstein:Zhr:=Zj Zge
abbrev Zl (v:ℕ → ℝ):eval v bernstein=eval v Zk:=by
 have h0:=congrArg (eval v) Zev
 have h1:=congrArg (eval v) Zew
 have h2:=congrArg (eval v) Zex
 have h3:=congrArg (eval v) Zey
 have h4:=congrArg (eval v) Zez
 have h5:=congrArg (eval v) Zf0
 have h6:=congrArg (eval v) Zf1
 have h7:=congrArg (eval v) Zf2
 simp only [Z2x,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h0 h1 h2 h3 h4 h5 h6 h7
 simp only [bernstein,Zge,Z2x,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
 rw [←h0,←h1,←h2,←h3,←h4,←h5,←h6,←h7]
 simpa only [Zem,add_zero] using (Zeg v).symm
noncomputable def dualCode:Zhr:=
 Zj [mul (varCode 30)
   (Zj [Zcv,scale (-1) Zco,
     scale (-1) (mul (varCode 29) weightRaw)]),
   qFiveRaw,scale (-1) (varCode 29),
   scale (-1/2) (powerCode (subCode (varCode 29) (constCode 1)) 2)]
noncomputable def dual:Zhr:=dualCode
abbrev Z23:dualCode=dual:=by delta dual <;> rfl
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
noncomputable def quotient:Zhr:=Zh5 26
noncomputable def Zax:Zhr:=subCode (mul (varCode 29) (varCode 30)) (constCode 1)
noncomputable def Zgf (m:List ℕ):Fin 8:= ⟨m.count 30%8,Nat.mod_lt _ (by decide)⟩
noncomputable def Zgg (i:Fin 8) (p:Zhr):Zhr:=p.filter (fun a=>decide (Zgf a.1=i))
abbrev Zgh (v:ℕ → ℝ) (p:Zhr) :
   eval v p=∑ i:Fin 8,eval v (Zgg i p):=by
 induction p with
 | nil=>simp [Zgg,eval]
 | cons a p ih=>
   have h (i:Fin 8):eval v (Zgg i (a::p))=
       (if Zgf a.1=i then (a.2:ℝ)*(a.1.map v).prod else 0)+eval v (Zgg i p):=by
     by_cases hi:Zgf a.1=i <;> simp [Zgg,hi,eval]
   calc
     _ = (a.2:ℝ)*(a.1.map v).prod+∑ i:Fin 8,eval v (Zgg i p):=by rw [eval_cons,ih]
     _ = ∑ i:Fin 8,((if Zgf a.1=i then (a.2:ℝ)*(a.1.map v).prod else 0)+eval v (Zgg i p)):=by
       rw [Finset.sum_add_distrib]
       simp
     _ = _:=Finset.sum_congr rfl (fun i hi=>(h i).symm)
noncomputable def Zgk (i:Fin 8):Fin 8:= ⟨(i.val+7)%8,Nat.mod_lt _ (by decide)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zgl (f:Fin 8 → ℝ):(∑ i,f (Zgk i))=∑ i,f i:=by
 have h0:Zgk (0:Fin 8)=(7:Fin 8):=by decide +kernel
 have h1:Zgk (1:Fin 8)=(0:Fin 8):=by decide +kernel
 have h2:Zgk (2:Fin 8)=(1:Fin 8):=by decide +kernel
 have h3:Zgk (3:Fin 8)=(2:Fin 8):=by decide +kernel
 have h4:Zgk (4:Fin 8)=(3:Fin 8):=by decide +kernel
 have h5:Zgk (5:Fin 8)=(4:Fin 8):=by decide +kernel
 have h6:Zgk (6:Fin 8)=(5:Fin 8):=by decide +kernel
 have h7:Zgk (7:Fin 8)=(6:Fin 8):=by decide +kernel
 simp only [Zem,h0,h1,h2,h3,h4,h5,h6,h7]
 ring
noncomputable def Zgm (p n:ℝ) (A B W Q U V R T:Fin 8 → ℝ) (i:Fin 8):ℝ:=
 p*(A (Zgk i)-B (Zgk i)-n*W (Zgk i))+Q i-U i-(1/2)*V i-R i-
   ((n*p)*T (Zgk i)-T i)
abbrev Zgn (p n:ℝ) (A B W Q U V R T:Fin 8 → ℝ) :
   (∑ i,Zgm p n A B W Q U V R T i)=
     p*((∑ i,A i)-(∑ i,B i)-n*(∑ i,W i))+(∑ i,Q i)-(∑ i,U i)-(1/2)*(∑ i,V i)-
       (∑ i,R i)-((n*p)*(∑ i,T i)-(∑ i,T i)):=by
 simp only [Zgm,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   ←Finset.mul_sum,Zgl]
abbrev Zh7 (v:ℕ → ℝ) (t:Fin 27) :
   eval v (Zh5 t)=∑ k,eval v (Zh6 t k):=by
 simp only [Zh5,Zh6,Zfu,List.map_ofFn,List.sum_ofFn,
   Function.comp_apply,Zh4,Z2x]
 exact Finset.sum_comm
noncomputable def Zhf (i:Fin 8):Zhr:=
 trim (Zj [Zh6 25 i,scale (-4) (Zh6 5 i)])
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zhj:Zhf (0:Fin 8)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zhk:Zhf (1:Fin 8)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zhl:Zhf (2:Fin 8)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zhm:Zhf (3:Fin 8)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zhn:Zhf (4:Fin 8)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zho:Zhf (5:Fin 8)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zhp:Zhf (6:Fin 8)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zhq:Zhf (7:Fin 8)=[]:=by decide +kernel
abbrev Zhg (i:Fin 8):Zhf i=[]:=by
 fin_cases i
 · exact Zhj
 · exact Zhk
 · exact Zhl
 · exact Zhm
 · exact Zhn
 · exact Zho
 · exact Zhp
 · exact Zhq
abbrev Zhh (v:ℕ → ℝ):eval v qFiveRaw=4*eval v Zdz:=by
 have h (i:Fin 8):eval v (Zh6 25 i)=4*eval v (Zh6 5 i):=by
   have he:=congrArg (eval v) (Zhg i)
   simp only [Zhf,eval_trim,Z2x,List.map_cons,List.map_nil,
     List.sum_cons,List.sum_nil,eval_scale,eval_nil,add_zero] at he
   norm_num only [Rat.cast_neg,Rat.cast_ofNat] at he
   linarith only [he]
 rw [qFiveRaw,Zdz,Zh7,Zh7]
 simp_rw [h]
 exact (Finset.mul_sum _ _ _).symm
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z8e (v:ℕ → ℝ) :
   eval v (Fg.integral Fh.qFive)=eval v qFiveRaw:=by
 have hw:(Fh.weight.drop 0).take 1=
     [(constCode (1/4),fun _=>(⟨0,0,0⟩:FU.Zht))]:=by decide +kernel
 have h:=Fh.Zhi v (1/4) Z6c Fh.qFive
 change eval v (integral (Fh.tensorProduct
   [(constCode (1/4),fun _=>(⟨0,0,0⟩:FU.Zht))] Fh.qFive))=
     ((1/4:ℚ):ℝ)*eval v (integral Fh.qFive) at h
 rw [←hw] at h
 change eval v (integral (Zdt 0))=_ at h
 rw [Ze5] at h
 rw [Zhh]
 norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at h
 linarith only [h]
noncomputable def Zh8 (k:Fin 8) (ts:List (Fin 27)):Zhr:=Zj (ts.map (fun t=>Zh6 t k))
noncomputable def Zh9 (ts:List (Fin 27)):Zhr:=Zj (ts.map Zh5)
abbrev Zha (v:ℕ → ℝ) (ts:List (Fin 27)) :
   (∑ k,eval v (Zh8 k ts))=eval v (Zh9 ts):=by
 simp only [Zh8,Zh9,Z2x,List.map_map,Function.comp_def]
 induction ts with
 | nil=>simp
 | cons t ts ih=>
   simp only [List.map_cons,List.sum_cons]
   rw [Finset.sum_add_distrib,←Zh7,ih]
noncomputable def Zhb (k:Fin 8):Zhr:=scale 2 (Zh8 k [12,13,14,15,16,4])
noncomputable def Zhc (k:Fin 8):Zhr:=Zh8 k [17,18,19,20,21,22,23,24]
abbrev Zhd (v:ℕ → ℝ) :
   (∑ k,eval v (Zhb k))=eval v Zcv:=by
 simp only [Zhb,eval_scale,Rat.cast_ofNat,←Finset.mul_sum]
 rw [Zha]
 simp only [Zh9,Zcv,Zgd,Z2x,
   List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,eval_scale,Rat.cast_ofNat,add_zero,
   Zdd,Zde,Zdf,Zdg,Zdh,Zdi]
 ring
abbrev Zhe (v:ℕ → ℝ) :
   (∑ k,eval v (Zhc k))=eval v bernstein:=by
 simpa only [Zhc,Zh9,bernstein,Zge,List.map_cons,List.map_nil,
   Zen,Zeo,Zep,Zeq,Zer,
   Zes,Zet,Zeu] using
     (Zha v [17,18,19,20,21,22,23,24])
noncomputable def Zgo (i:Fin 8):Zhr:=Zj [
 mul (varCode 30) (Zj [Zhb (Zgk i),
   scale (-1) (Zh6 11 (Zgk i)),
   scale (-1) (mul (varCode 29) (Zgg (Zgk i) weightRaw))]),
 Zh6 25 i,scale (-1) (Zgg i (varCode 29)),
 scale (-1/2) (Zgg i (powerCode (subCode (varCode 29) (constCode 1)) 2)),
 scale (-1) (Zhc i),
 scale (-1) (subCode (mul (mul (varCode 29) (varCode 30)) (Zh6 26 (Zgk i))) (Zh6 26 i))]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zgr:Zgo (0:Fin 8)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zgs:Zgo (1:Fin 8)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zgt:Zgo (2:Fin 8)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zgu:Zgo (3:Fin 8)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zgv:Zgo (4:Fin 8)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zgw:Zgo (5:Fin 8)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zgx:Zgo (6:Fin 8)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zgy:Zgo (7:Fin 8)=[]:=by decide +kernel
abbrev Zgp (i:Fin 8):Zgo i=[]:=by
 fin_cases i
 · exact Zgr
 · exact Zgs
 · exact Zgt
 · exact Zgu
 · exact Zgv
 · exact Zgw
 · exact Zgx
 · exact Zgy
abbrev Zgq (v:ℕ → ℝ) :
   (∑ i,eval v (Zgo i))=eval v dual-eval v bernstein-eval v (mul Zax quotient):=by
 let A:=fun i=>eval v (Zhb i)
 let B:=fun i=>eval v (Zh6 11 i)
 let W:=fun i=>eval v (Zgg i weightRaw)
 let Q:=fun i=>eval v (Zh6 25 i)
 let U:=fun i=>eval v (Zgg i (varCode 29))
 let V:=fun i=>eval v (Zgg i (powerCode (subCode (varCode 29) (constCode 1)) 2))
 let R:=fun i=>eval v (Zhc i)
 let T:=fun i=>eval v (Zh6 26 i)
 have h (i:Fin 8):eval v (Zgo i)=Zgm (v 30) (v 29) A B W Q U V R T i:=by
   simp only [Zgo,Zgm,A,B,W,Q,U,V,R,T,Z2x,
     List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,eval_mul,eval_scale,eval_var,
     Z3n,Rat.cast_neg,Rat.cast_one,neg_one_mul,add_zero]
   norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
   ring
 simp_rw [h]
 rw [Zgn]
 dsimp only [A,B,W,Q,U,V,R,T]
 rw [Zhd,Zhe,←Zh7,←Zh7,←Zh7,
   ←Zgh,←Zgh,←Zgh]
 simp only [dual,dualCode,Zcv,bernstein,Zco,Zdu,qFiveRaw,quotient,Zax,Z2x,
   List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,eval_mul,eval_scale,eval_var,
   Z3n,eval_const,Rat.cast_neg,Rat.cast_one,neg_one_mul,add_zero]
 norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
 ring
abbrev Z8m (v:ℕ → ℝ):eval v dual=eval v bernstein+eval v (mul Zax quotient):=by
 have h:=Zgq v
 simp only [Zgp,eval_nil,Finset.sum_const_zero] at h
 linarith only [h]
abbrev eval_dual (v:ℕ → ℝ) (hv:v 29*v 30=1):eval v dual=eval v bernstein:=by
 have h:=Z8m v
 have hc:eval v Zax=0:=by
   rw [Zax,Z3n,eval_mul,eval_var,eval_var,eval_const,hv]
   norm_num
 simpa only [eval_mul,hc,zero_mul,add_zero] using h
end FX
namespace Fd
noncomputable def sign (x:ℝ):ℝ:=if 0 ≤ x then 1 else -1
abbrev sign_cases (x:ℝ):sign x = -1 ∨ sign x = 1:=by
 unfold sign
 split <;> simp
abbrev sign_sq (x:ℝ):(sign x)^2 = 1:=by
 rcases sign_cases x with h | h <;> norm_num [h]
abbrev Z9z {x y:ℝ} (hc:x^2+y^2=1) :
   |sign x-x| ≤ y^2:=by
 have hx : -1 ≤ x ∧ x ≤ 1:=by
   constructor <;> nlinarith [sq_nonneg y,sq_nonneg (x-1),sq_nonneg (x+1)]
 by_cases h:0 ≤ x
 · have hp:0 ≤ x*(1-x):=mul_nonneg h (by linarith [hx.2])
   rw [sign,if_pos h,abs_of_nonneg (by linarith [hx.2]:0 ≤ 1-x)]
   nlinarith
 · have hn:x ≤ 0:=le_of_not_ge h
   have hp:0 ≤ (-x)*(1+x):=mul_nonneg (by linarith) (by linarith [hx.1])
   rw [sign,if_neg h,abs_of_nonpos (by linarith [hx.1] : -1-x ≤ 0)]
   nlinarith
abbrev Za1 {x y:ℝ} (hc:x^2+y^2=1) :
   2*x*(sign x-x)+(sign x-x)^2=y^2:=by
 nlinarith [sign_sq x]
abbrev Zas {n:ℕ} (hn:Odd n) (x y:Fin n → ℝ)
   (hc : ∀ i,(x i)^2+(y i)^2=1)
   (hX : |∑ i,x i| ≤ 1) (hK : ∑ i,(y i)^2 ≤ 3/2) :
   (∑ i,sign (x i)) = -1 ∨ (∑ i,sign (x i)) = 1:=by
 classical
 let P:=Finset.univ.filter (fun i:Fin n=>sign (x i) = 1)
 have hpoint (i:Fin n):sign (x i) =
     2*(if sign (x i)=1 then (1:ℝ) else 0)-1:=by
   rcases sign_cases (x i) with h | h <;> norm_num [h]
 have hsum : ∑ i,sign (x i)=2*(P.card:ℝ)-(n:ℝ):=by
   calc
     ∑ i,sign (x i) = ∑ i,(2*(if sign (x i)=1 then (1:ℝ) else 0)-1):=
       Finset.sum_congr rfl (fun i _=>hpoint i)
     _ = 2*(∑ i,if sign (x i)=1 then (1:ℝ) else 0)-(n:ℝ):=by
       rw [Finset.sum_sub_distrib,← Finset.mul_sum]
       simp
     _ = 2*(P.card:ℝ)-(n:ℝ):=by simp [P]
 have herr : |∑ i,(sign (x i)-x i)| ≤ 3/2:=by
   exact (Finset.abs_sum_le_sum_abs _ _).trans
     ((Finset.sum_le_sum (fun i _=>Z9z (hc i))).trans hK)
 have hbound : |∑ i,sign (x i)| ≤ 5/2:=by
   calc
     |∑ i,sign (x i)| = |(∑ i,x i)+∑ i,(sign (x i)-x i)| :=by
       rw [Finset.sum_sub_distrib]; congr 1; ring
     _ ≤ |∑ i,x i|+|∑ i,(sign (x i)-x i)| :=abs_add_le _ _
     _ ≤ 5/2:=by linarith
 have hreal:(-3:ℝ) < 2*(P.card:ℝ)-(n:ℝ) ∧
     2*(P.card:ℝ)-(n:ℝ) < 3:=by
   rw [hsum] at hbound
   constructor <;> linarith [(abs_le.mp hbound).1,(abs_le.mp hbound).2]
 have hint:(-3:ℤ) < 2*(P.card:ℤ)-(n:ℤ) ∧
     2*(P.card:ℤ)-(n:ℤ) < 3:=by exact_mod_cast hreal
 have hcases:2*(P.card:ℤ)-(n:ℤ) = -1 ∨
     2*(P.card:ℤ)-(n:ℤ) = 1:=by
   rcases hn with ⟨k,hk⟩
   omega
 rcases hcases with h | h
 · left; rw [hsum]; exact_mod_cast h
 · right; rw [hsum]; exact_mod_cast h
abbrev Zd1 {n:ℕ} (w f:Fin n → ℝ) (hw : ∀ i,0 ≤ w i) :
   (∑ i,w i*f i)^2 ≤ (∑ i,w i)*(∑ i,w i*(f i)^2):=by
 apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
 · exact fun i _=>hw i
 · intro i hi
   exact mul_nonneg (hw i) (sq_nonneg (f i))
 · intro i hi
   nlinarith [sq_nonneg (w i*f i)]
end Fd
namespace F1
abbrev Z6j {n:ℕ} (a:Fin n → ℝ) (ha : ∀ i,0 ≤ a i) :
   ∑ i,(a i)^2 ≤ (∑ i,a i)^2:=by
 exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _=>ha i)
end F1
namespace F1
abbrev Zbc (n:ℕ) : ∀ a:Fin n → ℝ,
   (∀ i,0 ≤ a i) →
   0 ≤ (∑ i,a i)^3-3*(∑ i,a i)*(∑ i,(a i)^2)+2*(∑ i,(a i)^3):=by
 induction n with
 | zero=>intro a ha; simp
 | succ n ih=>
   intro a ha
   let b:Fin n → ℝ:=fun i=>a i.succ
   have h1:=ih b (fun i=>ha i.succ)
   have h2:=Z6j b (fun i=>ha i.succ)
   have h3:0 ≤ 3*a 0*((∑ i,b i)^2-∑ i,(b i)^2):=
     mul_nonneg (mul_nonneg (by norm_num) (ha 0)) (sub_nonneg.mpr h2)
   rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
   change 0 ≤ (a 0+∑ i,b i)^3-3*(a 0+∑ i,b i)*((a 0)^2+∑ i,(b i)^2)+
     2*((a 0)^3+∑ i,(b i)^3)
   nlinarith
end F1
namespace Fe
abbrev Zw {f t q:ℝ} {m:ℕ} (ht:0 ≤ t) (hq0:0 ≤ q)
   (hq1:q ≤ 1) (hid:1-f^2=t^m*q) :
   -1 ≤ f ∧ f ≤ 1 ∧ 1-f^2 ≤ t^m:=by
 have hd0:0 ≤ t^m*q:=mul_nonneg (pow_nonneg ht m) hq0
 have hs:f^2 ≤ 1:=by nlinarith
 have hlo : -1 ≤ f:=by nlinarith [sq_nonneg (f+1)]
 have hhi:f ≤ 1:=by nlinarith [sq_nonneg (f-1)]
 refine ⟨hlo,hhi,?_⟩
 calc
   1-f^2 = t^m*q:=hid
   _ ≤ t^m*1:=mul_le_mul_of_nonneg_left hq1 (pow_nonneg ht m)
   _ = t^m:=mul_one _
noncomputable def S1 (t:ℝ):ℝ:=1+t/2
noncomputable def Q1 (t:ℝ):ℝ:=3/4+t/4
noncomputable def R1 (_t:ℝ):ℝ:=1/4
noncomputable def S2 (t:ℝ):ℝ:=1+t/2+3*t^2/8
noncomputable def Q2 (t:ℝ):ℝ:=5/8+15*t/64+9*t^2/64
noncomputable def R2 (t:ℝ):ℝ:=3/8+9*t/64
noncomputable def S3 (t:ℝ):ℝ:=1+t/2+3*t^2/8+5*t^3/16
noncomputable def Q3 (t:ℝ):ℝ:=35/64+7*t/32+35*t^2/256+25*t^3/256
noncomputable def R3 (t:ℝ):ℝ:=29/64+15*t/64+25*t^2/256
abbrev Zam {x y:ℝ} (hc:x^2+y^2=1) :
   -1 ≤ x*S1 (y^2) ∧ x*S1 (y^2) ≤ 1 ∧
     1-(x*S1 (y^2))^2 ≤ y^4:=by
 have ht0:0 ≤ y^2:=sq_nonneg y
 have ht1:y^2 ≤ 1:=by nlinarith [sq_nonneg x]
 have hx:x^2=1-y^2:=by linarith
 have hq0:0 ≤ Q1 (y^2):=by unfold Q1; positivity
 have hr0:0 ≤ R1 (y^2):=by unfold R1; positivity
 have hrem:1-Q1 (y^2)=(1-y^2)*R1 (y^2):=by unfold Q1 R1; ring
 have hrem0:0 ≤ (1-y^2)*R1 (y^2):=mul_nonneg (sub_nonneg.mpr ht1) hr0
 have hq1:Q1 (y^2) ≤ 1:=by linarith
 have hid:1-(x*S1 (y^2))^2=(y^2)^2*Q1 (y^2):=by
   rw [mul_pow,hx]
   unfold S1 Q1
   ring
 have h:=Zw ht0 hq0 hq1 hid
 convert h using 1 <;> ring
abbrev odd_sign1 {n:ℕ} (hn:Odd n) (x y:Fin n → ℝ)
   (hc : ∀ i,(x i)^2+(y i)^2=1) :
   1 ≤ (∑ i,x i*S1 ((y i)^2))^2+∑ i,(y i)^4:=by
 have hb (i:Fin n):=Zam (hc i)
 have hodd:=FR.Z6q hn
   (fun i=>x i*S1 ((y i)^2)) (fun i=> ⟨(hb i).1,(hb i).2.1⟩)
 exact hodd.trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _=>(hb i).2.2)))
abbrev Zan {x y:ℝ} (hc:x^2+y^2=1) :
   -1 ≤ x*S2 (y^2) ∧ x*S2 (y^2) ≤ 1 ∧
     1-(x*S2 (y^2))^2 ≤ y^6:=by
 have ht0:0 ≤ y^2:=sq_nonneg y
 have ht1:y^2 ≤ 1:=by nlinarith [sq_nonneg x]
 have hx:x^2=1-y^2:=by linarith
 have hq0:0 ≤ Q2 (y^2):=by unfold Q2; positivity
 have hr0:0 ≤ R2 (y^2):=by unfold R2; positivity
 have hrem:1-Q2 (y^2)=(1-y^2)*R2 (y^2):=by unfold Q2 R2; ring
 have hrem0:0 ≤ (1-y^2)*R2 (y^2):=mul_nonneg (sub_nonneg.mpr ht1) hr0
 have hq1:Q2 (y^2) ≤ 1:=by linarith
 have hid:1-(x*S2 (y^2))^2=(y^2)^3*Q2 (y^2):=by
   rw [mul_pow,hx]
   unfold S2 Q2
   ring
 have h:=Zw ht0 hq0 hq1 hid
 convert h using 1 <;> ring
abbrev odd_sign2 {n:ℕ} (hn:Odd n) (x y:Fin n → ℝ)
   (hc : ∀ i,(x i)^2+(y i)^2=1) :
   1 ≤ (∑ i,x i*S2 ((y i)^2))^2+∑ i,(y i)^6:=by
 have hb (i:Fin n):=Zan (hc i)
 have hodd:=FR.Z6q hn
   (fun i=>x i*S2 ((y i)^2)) (fun i=> ⟨(hb i).1,(hb i).2.1⟩)
 exact hodd.trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _=>(hb i).2.2)))
abbrev Zao {x y:ℝ} (hc:x^2+y^2=1) :
   -1 ≤ x*S3 (y^2) ∧ x*S3 (y^2) ≤ 1 ∧
     1-(x*S3 (y^2))^2 ≤ y^8:=by
 have ht0:0 ≤ y^2:=sq_nonneg y
 have ht1:y^2 ≤ 1:=by nlinarith [sq_nonneg x]
 have hx:x^2=1-y^2:=by linarith
 have hq0:0 ≤ Q3 (y^2):=by unfold Q3; positivity
 have hr0:0 ≤ R3 (y^2):=by unfold R3; positivity
 have hrem:1-Q3 (y^2)=(1-y^2)*R3 (y^2):=by unfold Q3 R3; ring
 have hrem0:0 ≤ (1-y^2)*R3 (y^2):=mul_nonneg (sub_nonneg.mpr ht1) hr0
 have hq1:Q3 (y^2) ≤ 1:=by linarith
 have hid:1-(x*S3 (y^2))^2=(y^2)^4*Q3 (y^2):=by
   rw [mul_pow,hx]
   unfold S3 Q3
   ring
 have h:=Zw ht0 hq0 hq1 hid
 convert h using 1 <;> ring
abbrev odd_sign3 {n:ℕ} (hn:Odd n) (x y:Fin n → ℝ)
   (hc : ∀ i,(x i)^2+(y i)^2=1) :
   1 ≤ (∑ i,x i*S3 ((y i)^2))^2+∑ i,(y i)^8:=by
 have hb (i:Fin n):=Zao (hc i)
 have hodd:=FR.Z6q hn
   (fun i=>x i*S3 ((y i)^2)) (fun i=> ⟨(hb i).1,(hb i).2.1⟩)
 exact hodd.trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _=>(hb i).2.2)))
end Fe
namespace FH
abbrev Z7 {X U K:ℝ} (hX : |X| ≤ 1) (hU : |U| ≤ K) :
   |X*U| ≤ K:=by
 calc
   |X * U| = |X| * |U| :=abs_mul _ _
   _ ≤ 1*K:=mul_le_mul hX hU (abs_nonneg U) (by norm_num)
   _=K:=one_mul _
abbrev Zbe {X Y U Z K:ℝ} (hX : |X| ≤ 1) (hU : |U| ≤ K)
   (hY:Y^2 ≤ K) :
   X^2+Y^2-9*K ≤ (X-4*U)^2+(3*Y-4*Z)^2:=by
 have hprod:X*U ≤ K:=(le_abs_self _).trans (Z7 hX hU)
 nlinarith [sq_nonneg (4*U),sq_nonneg (3*Y-4*Z)]
abbrev Z47 {X Y U U₂ Z Z₅ K:ℝ} (hX : |X| ≤ 1)
   (hU : |U| ≤ K) (hU₂ : |U₂| ≤ K) (hY:Y^2 ≤ K) :
   X^2+Y^2-57*K ≤ (X-12*U+16*U₂)^2+(5*Y-20*Z+16*Z₅)^2:=by
 have hprod:X*U ≤ K:=(le_abs_self _).trans (Z7 hX hU)
 have hprod₂ : -K ≤ X*U₂:=(abs_le.mp (Z7 hX hU₂)).1
 nlinarith [sq_nonneg (12*U-16*U₂),sq_nonneg (5*Y-20*Z+16*Z₅)]
abbrev Z45 {N K S B C D F H:ℝ}
   (hC:C ≤ N^2) (hF:F ≤ N^2)
   (hB:S-9*K ≤ B) (hD:S-57*K ≤ D)
   (hH:H=(173/960:ℝ)*N^2-(577/15360:ℝ)*S-
     (1057/6144:ℝ)*(N-2*K)^2+(223/6144:ℝ)*B-
     (31/3840:ℝ)*C+(13/10240:ℝ)*D-(1/10240:ℝ)*F) :
   (1057/1536:ℝ)*K*(N-K)-(2043/5120:ℝ)*K ≤ H:=by
 rw [hH]
 nlinarith
abbrev Zac {N K S B J:ℝ} (hB:S-9*K ≤ B)
   (hJ:J=K*(N-K)/4+(B-S)/32) :
   K*(N-K)/4-9*K/32 ≤ J:=by
 rw [hJ]
 linarith
abbrev Z63 {d K E:ℝ} (hd:0 ≤ d) (hdmax:d ≤ 2/15)
   (hKd:d*K ≤ 1/3) (hE:E ≤ 0)
   (hLower : -1/2+
     (3*d^4+62*d^3+553*d^2+2806*d+8456)*K*(2/3-d*K)/12288 ≤ E) :
   K ≤ 3/2:=by
 by_contra h
 have hK:(3/2:ℝ) < K:=lt_of_not_ge h
 let P:ℝ:=3*d^4+62*d^3+553*d^2+2806*d+8456
 let B:ℝ:=K*(2/3-d*K)
 have hcorner:0 ≤ (K-3/2)*(2/3-d*K-3*d/2):=
   mul_nonneg (by linarith) (by linarith)
 have hB:1-9*d/4 ≤ B:=by dsimp [B]; nlinarith [hcorner]
 have hP0:0 ≤ P:=by dsimp [P]; positivity
 have hP:8456+2806*d ≤ P:=by
   have hr:0 ≤ 3*d^4+62*d^3+553*d^2:=by positivity
   dsimp [P]
   linarith
 have hb0:0 ≤ 1-9*d/4:=by linarith
 have hPB:=mul_le_mul hP hB hb0 hP0
 have hfactor:0 ≤ (2/15-d)*(16220+(12627/2:ℝ)*(2/15+d)):=by
   apply mul_nonneg (by linarith)
   positivity
 have hM:(463582/75:ℝ) ≤ (8456+2806*d)*(1-9*d/4):=by
   nlinarith [hfactor]
 have hLB : -1/2+P*B/12288 ≤ E:=by
   simpa only [P,B,mul_assoc] using hLower
 nlinarith
abbrev Z3v {N K S H d E:ℝ} (hd:0 ≤ d) (hK:0 ≤ K)
   (hKmax:K ≤ 3/2) (hOdd:1 ≤ S+K)
   (hH:(1057/1536:ℝ)*K*(N-K)-(2043/5120:ℝ)*K ≤ H)
   (hE:(S-1)/2+d*H ≤ E) :
   K*(-1/2+d*((1057/1536:ℝ)*(N-3/2)-(2043/5120:ℝ))) ≤ E:=by
 have hmul:=mul_le_mul_of_nonneg_left hH hd
 have hrem:0 ≤ d*(1057/1536:ℝ)*K*(3/2-K):=by
   apply mul_nonneg
   · positivity
   · linarith
 nlinarith
abbrev Z5p {K V W T X Y U Z:ℝ}
   (hP:0 ≤ K+X^2-1-X*U/2+V/2+(U^2-W)/16)
   (hU:U^2 ≤ (3/2:ℝ)*V) (hZ:Z^2 ≤ (3/2:ℝ)*(K-V)) :
   (127/5760:ℝ)*K+Y^2/4+(49/1920:ℝ)*V+W/1152+T/960 ≤
     (X^2-1)/2+Y^2-K/4-(X*U+Y*Z)/4+
     (4627/5760:ℝ)*K+(559/1920:ℝ)*V-(35/1152:ℝ)*W+T/960:=by
 have hs:0 ≤ (3/4:ℝ)*(Y-Z/6)^2:=by positivity
 nlinarith
end FH
namespace FQ
namespace Data
variable {n:ℕ} (c:Data n)
noncomputable def rootFour (t:ℝ):ℝ:=
 t*(1+(1-t)/2+3*(1-t)^2/8+5*(1-t)^3/16)
abbrev rootFour_le {x:ℝ} (hx0:0 ≤ x) (hx1:x ≤ 1):rootFour (x^2) ≤ x:=by
 have hpoly:0 ≤ x*(1-x)^4*(5*x^3+20*x^2+29*x+16)/16:=by positivity
 have hid:x-rootFour (x^2)=x*(1-x)^4*(5*x^3+20*x^2+29*x+16)/16:=by
   unfold rootFour
   ring
 linarith
abbrev Z6w (i:Fin n) :
   c.u i ≤ (c.y i)^2-(c.x i)^2*(c.y i)^2/2-
     3*(c.x i)^2*(c.y i)^4/8-5*(c.x i)^2*(c.y i)^6/16:=by
 have hroot:=rootFour_le (abs_nonneg (c.x i)) (c.abs_x i)
 rw [sq_abs] at hroot
 have hu:c.u i ≤ 1-|c.x i| :=by
   have hx:=c.Z7l i
   have ha:=c.alignment i
   rcases c.signs i with hs | hs
   · have hn:c.x i ≤ 0:=by rw [hs] at ha;linarith
     simp only [u,hs,abs_of_nonpos hn]
     linarith [hx.1]
   · have hn:0 ≤ c.x i:=by rw [hs] at ha;simpa using ha
     simp only [u,hs,abs_of_nonneg hn]
     linarith
 have hid:1-rootFour ((c.x i)^2)=
     (c.y i)^2-(c.x i)^2*(c.y i)^2/2-
     3*(c.x i)^2*(c.y i)^4/8-5*(c.x i)^2*(c.y i)^6/16:=by
   rw [show (c.x i)^2=1-(c.y i)^2 by linarith [c.circle i]]
   unfold rootFour
   ring
 linarith
abbrev oriented_L1 :
   0 ≤ c.X+c.K-c.raw 5/2-3*c.raw 6/8-5*c.raw 7/16-1:=by
 have h:=Finset.sum_le_sum (fun i (_:i ∈ Finset.univ)=>c.Z6w i)
 rw [c.sum_u] at h
 simp_rw [mul_assoc] at h
 simp only [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum] at h
 have h':1-c.X ≤ c.K-c.raw 5/2-3*c.raw 6/8-5*c.raw 7/16:=by
   simpa only [raw,moment,pow_zero,mul_one,K] using h
 linarith
abbrev Z1r (i:Fin n) {lam:ℝ} (hlam0 : -1/2 ≤ lam) (hlam1:lam ≤ 1) :
   -1 ≤ c.x i*(1-lam*(c.y i)^2) ∧ c.x i*(1-lam*(c.y i)^2) ≤ 1:=by
 have hy:(c.y i)^2 ≤ 1:=by nlinarith [c.circle i,sq_nonneg (c.x i)]
 have hlo:0 ≤ 1-lam*(c.y i)^2:=by
   have h:=mul_nonneg (sub_nonneg.mpr hlam1) (sq_nonneg (c.y i))
   nlinarith
 have hhi:1-lam*(c.y i)^2 ≤ 1+(c.y i)^2/2:=by
   have h:=mul_nonneg (show 0 ≤ lam+1/2 by linarith) (sq_nonneg (c.y i))
   nlinarith
 have habscircle : |c.x i|^2+(c.y i)^2=1:=by rw [sq_abs];exact c.circle i
 have hsign:=(Fe.Zam habscircle).2.1
 have hb : |c.x i*(1-lam*(c.y i)^2)| ≤ 1:=by
   rw [abs_mul,abs_of_nonneg hlo]
   exact (mul_le_mul_of_nonneg_left hhi (abs_nonneg _)).trans (by
     simpa only [Fe.S1] using hsign)
 exact abs_le.mp hb
abbrev Z6p {lam:ℝ} (hlam0 : -1/2 ≤ lam) (hlam1:lam ≤ 1) :
   0 ≤ c.K+c.X^2-1-2*lam*c.X*c.raw 3+2*lam*c.raw 5+
     lam^2*((c.raw 3)^2-c.raw 6):=by
 have h:=FR.Z6q c.odd
   (fun i=>c.x i*(1-lam*(c.y i)^2))
   (fun i=>c.Z1r i hlam0 hlam1)
 have hs:(∑ i,c.x i*(1-lam*(c.y i)^2))=c.X-lam*c.raw 3:=by
   simp only [raw,moment,pow_one,pow_zero,mul_one,X]
   calc
     _ = ∑ i,(c.x i-lam*(c.x i*(c.y i)^2)):=
       Finset.sum_congr rfl (fun i _=>by ring)
     _ = _:=by rw [Finset.sum_sub_distrib,Finset.mul_sum]
 have hd:(∑ i,(1-(c.x i*(1-lam*(c.y i)^2))^2))=
     c.K+2*lam*c.raw 5-lam^2*c.raw 6:=by
   simp only [raw,moment,pow_zero,mul_one,K]
   rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
   apply Finset.sum_congr rfl
   intro i hi
   linear_combination -(c.circle i)
 rw [hs,hd] at h
 nlinarith
abbrev Z3s (a b:ℕ):0 ≤ c.moment (2*a) (2*b) 0:=by
 unfold moment
 apply Finset.sum_nonneg
 intro i hi
 rw [show 2*a=a*2 by omega,show 2*b=b*2 by omega,pow_mul,pow_mul]
 positivity
abbrev Zav (i:Fin n):(c.x i)^2*(c.y i)^2/2 ≤ c.x i*c.u i:=by
 let a:=c.sigma i*c.x i
 have ha:0 ≤ a:=c.alignment i
 have hpos:0 ≤ a*(1-a)^2*(a+2)/2:=by positivity
 have hid:c.x i*c.u i-(c.x i)^2*(c.y i)^2/2=a*(1-a)^2*(a+2)/2:=by
   have hy:(c.y i)^2=1-(c.x i)^2:=by linarith [c.circle i]
   rcases c.signs i with hs | hs <;> dsimp [a,u] <;> rw [hs,hy] <;> ring
 linarith
abbrev Z8q:c.raw 5/2 ≤ c.raw 22 ∧ c.raw 22 ≤ c.K/2:=by
 have hlow:=Finset.sum_le_sum (fun i (_:i ∈ Finset.univ)=>c.Zav i)
 have hsum:(∑ i,(c.u i)^2)=c.K-2*c.raw 22:=by
   simp only [K,raw,moment,pow_one,pow_zero,mul_one]
   simp_rw [c.Za1]
   simp_rw [mul_assoc]
   rw [Finset.sum_sub_distrib,Finset.mul_sum]
 have hnon:0 ≤ ∑ i,(c.u i)^2:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
 constructor
 · simpa only [raw,moment,pow_one,pow_zero,mul_one,←Finset.sum_div] using hlow
 · linarith
end Data
export Data (rootFour rootFour_le Z6w oriented_L1 Z1r Z6p Z3s Zav Z8q)
end FQ
namespace F3
abbrev Z61 {K E:ℝ} (hKmax:K ≤ 7/2) (hE:E ≤ 0)
   (hLower : -1/2+(11627/153600:ℝ)*K*(7-K) ≤ E):K ≤ 9/8:=by
 by_contra h
 have hK:(9/8:ℝ) < K:=lt_of_not_ge h
 have hp:0 ≤ (K-9/8)*(47/8-K):=mul_nonneg (by linarith) (by linarith)
 nlinarith
end F3
namespace FQ.Data
open FQ
variable {n:ℕ} (c:Data n)
abbrev sum_y_four:(∑ i,(c.y i)^4)=c.K-c.raw 5:=by
 have h:=c.Z6b 2
 simpa only [moment,raw,pow_zero,one_mul,mul_one,K] using h
abbrev sum_y_six:(∑ i,(c.y i)^6)=c.K-c.raw 5-c.raw 6:=by
 have h:=c.Z6b 4
 simp only [moment,raw,pow_zero,one_mul,mul_one] at h
 rw [c.sum_y_four] at h
 simpa only [raw,moment,pow_zero,mul_one,K] using h
abbrev sum_y_eight:(∑ i,(c.y i)^8)=c.K-c.raw 5-c.raw 6-c.raw 7:=by
 have h:=c.Z6b 6
 simp only [moment,raw,pow_zero,one_mul,mul_one] at h
 rw [c.sum_y_six] at h
 simpa only [raw,moment,pow_zero,mul_one,K] using h
abbrev cauchy_U:(c.raw 3)^2 ≤ (3/2:ℝ)*c.raw 5:=by
 have h:=Fd.Zd1 (fun i=>(c.y i)^2) c.x (fun i=>sq_nonneg _)
 have hu:(∑ i,(c.y i)^2*c.x i)=c.raw 3:=by
   simp only [raw,moment,pow_one,pow_zero,mul_one]
   exact Finset.sum_congr rfl (fun i _=>by ring)
 have hv:(∑ i,(c.y i)^2*(c.x i)^2)=c.raw 5:=by
   simp only [raw,moment,pow_zero,mul_one]
   exact Finset.sum_congr rfl (fun i _=>by ring)
 rw [hu,hv] at h
 change (c.raw 3)^2 ≤ c.K*c.raw 5 at h
 have hv0:0 ≤ c.raw 5:=by simpa only [raw] using c.Z3s 1 1
 exact h.trans (mul_le_mul_of_nonneg_right c.minor hv0)
abbrev cauchy_Z:(c.raw 4)^2 ≤ (3/2:ℝ)*(c.K-c.raw 5):=by
 have h:=Fd.Zd1 (fun i=>(c.y i)^2) c.y (fun i=>sq_nonneg _)
 have hz:(∑ i,(c.y i)^2*c.y i)=c.raw 4:=by
   simp only [raw,moment,pow_zero,one_mul,mul_one]
   exact Finset.sum_congr rfl (fun i _=>by ring)
 have h4:(∑ i,(c.y i)^2*(c.y i)^2)=c.K-c.raw 5:=by
   rw [←c.sum_y_four]
   exact Finset.sum_congr rfl (fun i _=>by ring)
 rw [hz,h4] at h
 change (c.raw 4)^2 ≤ c.K*(c.K-c.raw 5) at h
 have hv0:0 ≤ c.K-c.raw 5:=by
   rw [←c.sum_y_four]
   exact Finset.sum_nonneg (fun i _=>by positivity)
 exact h.trans (mul_le_mul_of_nonneg_right c.minor hv0)
noncomputable def Z5m:ℝ:=
 (c.X^2-1)/2+c.Y^2-c.K/4-(c.X*c.raw 3+c.Y*c.raw 4)/4+
 (4627/5760:ℝ)*c.K+(559/1920:ℝ)*c.raw 5-(35/1152:ℝ)*c.raw 6+c.raw 7/960
abbrev Z5o :
   (127/5760:ℝ)*c.K+c.Y^2/4+(49/1920:ℝ)*c.raw 5+c.raw 6/1152+c.raw 7/960 ≤
     c.Z5m:=by
 have h:=c.Z6p (lam:=1/4) (by norm_num) (by norm_num)
 have hp:0 ≤ c.K+c.X^2-1-c.X*c.raw 3/2+c.raw 5/2+((c.raw 3)^2-c.raw 6)/16:=by
   convert h using 1 <;> ring
 exact FH.Z5p hp c.cauchy_U c.cauchy_Z
abbrev Z5n:c.K/64 ≤ c.Z5m:=by
 have h:=c.Z5o
 have hv:0 ≤ c.raw 5:=by simpa only [raw] using c.Z3s 1 1
 have hw:0 ≤ c.raw 6:=by simpa only [raw] using c.Z3s 1 2
 have ht:0 ≤ c.raw 7:=by simpa only [raw] using c.Z3s 1 3
 nlinarith [c.Z2,sq_nonneg c.Y]
abbrev Z6s:1 ≤ (c.X+c.raw 3/2)^2+c.K-c.raw 5:=by
 have h:=Fe.odd_sign1 c.odd c.x c.y c.circle
 have hp (i:Fin n):c.x i*Fe.S1 ((c.y i)^2)=
     c.x i+c.x i*(c.y i)^2/2:=by unfold Fe.S1;ring
 have hs:(∑ i,c.x i*Fe.S1 ((c.y i)^2))=c.X+c.raw 3/2:=by
   simp_rw [hp,Finset.sum_add_distrib,←Finset.sum_div]
   simp only [X,raw,moment,pow_one,pow_zero,mul_one]
 rw [hs,c.sum_y_four] at h
 linarith
abbrev Z6u:1 ≤ (c.X+c.raw 3/2+3*c.raw 11/8)^2+c.K-c.raw 5-c.raw 6:=by
 have h:=Fe.odd_sign2 c.odd c.x c.y c.circle
 have hp (i:Fin n):c.x i*Fe.S2 ((c.y i)^2)=
     c.x i+c.x i*(c.y i)^2/2+(3/8:ℝ)*(c.x i*(c.y i)^4):=by
   unfold Fe.S2
   ring
 have hs:(∑ i,c.x i*Fe.S2 ((c.y i)^2))=
     c.X+c.raw 3/2+3*c.raw 11/8:=by
   simp_rw [hp,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum]
   simp only [X,raw,moment,pow_one,pow_zero,mul_one]
   ring
 rw [hs,c.sum_y_six] at h
 linarith
abbrev Z6t :
   1 ≤ (c.X+c.raw 3/2+3*c.raw 11/8+5*c.raw 12/16)^2+c.K-c.raw 5-c.raw 6-c.raw 7:=by
 have h:=Fe.odd_sign3 c.odd c.x c.y c.circle
 have hp (i:Fin n):c.x i*Fe.S3 ((c.y i)^2)=
     c.x i+c.x i*(c.y i)^2/2+(3/8:ℝ)*(c.x i*(c.y i)^4)+
       (5/16:ℝ)*(c.x i*(c.y i)^6):=by
   unfold Fe.S3
   ring
 have hs:(∑ i,c.x i*Fe.S3 ((c.y i)^2))=
     c.X+c.raw 3/2+3*c.raw 11/8+5*c.raw 12/16:=by
   simp_rw [hp,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum]
   simp only [X,raw,moment,pow_one,pow_zero,mul_one]
   ring
 rw [hs,c.sum_y_eight] at h
 linarith
end FQ.Data
namespace Fa
open FV FP FQ
noncomputable def difference (p q:Zhr):Zhr:=subCode p q
noncomputable def square (p:Zhr):Zhr:=mul p p
noncomputable def xCode:Zhr:=difference (constCode 1) (varCode 1)
noncomputable def firstCode:Zhr:=difference (difference (constCode 1) (square xCode)) (square (varCode 2))
noncomputable def l1Code:Zhr:=Zj [varCode 0,scale (-1) (varCode 1),
 scale (-1/2) (varCode 5),scale (-3/8) (varCode 6),scale (-5/16) (varCode 7)]
@[simp] lemma Z34 (v:ℕ → ℝ) (p q:Zhr) :
   eval v (difference p q)=eval v p-eval v q:=by
 exact Z3n v p q
@[simp] lemma eval_square (v:ℕ → ℝ) (p:Zhr) :
   eval v (square p)=(eval v p)^2:=by rw [square,eval_mul,pow_two]
@[simp] lemma eval_x {n:ℕ} (c:Data n):eval c.raw xCode=c.X:=by
 simp only [xCode,Z34,eval_const,eval_var,raw,moment,pow_one,pow_zero,mul_one,X]
 norm_num
noncomputable def linearCode (κ:ℚ) (j:Fin 20):Zhr:=
 match j.val with
 | 0=>varCode 1
 | 1=>varCode 0
 | 2=>difference (constCode κ) (varCode 0)
 | 3=>varCode 5
 | 4=>varCode 6
 | 5=>varCode 7
 | 6=>difference (varCode 0) (varCode 5)
 | 7=>difference (difference (varCode 0) (varCode 5)) (varCode 6)
 | 8=>difference (difference (difference (varCode 0) (varCode 5))
     (varCode 6)) (varCode 7)
 | 9=>difference (varCode 5) (varCode 6)
 | 10=>difference (varCode 6) (varCode 7)
 | 11=>difference (varCode 0) (varCode 1)
 | 12=>add (constCode 1) (varCode 2)
 | 13=>difference (constCode 1) (varCode 2)
 | 14=>varCode 22
 | 15=>difference (scale (1/2) (varCode 0)) (varCode 22)
 | 16=>difference (varCode 22) (scale (1/2) (varCode 5))
 | 17=>add (constCode 1) xCode
 | 18=>difference (constCode (3/2)) (varCode 0)
 | _=>constCode 1
abbrev Z5r {n:ℕ} (c:Data n) (κ:ℚ) (hκ:c.K ≤ (κ:ℝ))
   (j:Fin 20):0 ≤ eval c.raw (linearCode κ j):=by
 have hK:=c.Z2
 have hKmax:=c.K_le
 have hX:=abs_le.mp c.abs_X
 have hY:=abs_le.mp c.abs_Y
 have ht:=abs_le.mp (c.raw_bound 1 (by norm_num) (by norm_num))
 have hV:0 ≤ c.raw 5:=by simpa only [raw] using c.Z3s 1 1
 have hW:0 ≤ c.raw 6:=by simpa only [raw] using c.Z3s 1 2
 have hT:0 ≤ c.raw 7:=by simpa only [raw] using c.Z3s 1 3
 have h4:=c.Z6b 2
 have h6:=c.Z6b 4
 have h8:=c.Z6b 6
 have hVdiff:=c.Z6a 2 2 0
 have hWdiff:=c.Z6a 2 4 0
 have h40:=c.Z3s 0 2
 have h60:=c.Z3s 0 3
 have h80:=c.Z3s 0 4
 have h42:=c.Z3s 2 1
 have h44:=c.Z3s 2 2
 change 0 ≤ c.moment 0 4 0 at h40
 change 0 ≤ c.moment 0 6 0 at h60
 change 0 ≤ c.moment 0 8 0 at h80
 change 0 ≤ c.moment 4 2 0 at h42
 change 0 ≤ c.moment 4 4 0 at h44
 have hH:=c.Z8q
 have htX:c.raw 1=1-c.X:=by simp only [raw,moment,pow_one,pow_zero,mul_one,X]
 have hKraw:=c.raw_K
 have hYraw:=c.raw_Y
 change c.moment 0 4 0=c.raw 0-c.raw 5 at h4
 change c.moment 0 6 0=c.moment 0 4 0-c.raw 6 at h6
 change c.moment 0 8 0=c.moment 0 6 0-c.raw 7 at h8
 change c.moment 4 2 0=c.raw 5-c.raw 6 at hVdiff
 change c.moment 4 4 0=c.raw 6-c.raw 7 at hWdiff
 fin_cases j <;>
   norm_num [linearCode,Z34,eval_add,eval_scale,eval_const,eval_var,eval_x] <;>
   linarith
noncomputable def signedIndex (i:Fin 28):ℕ:=if i.val<2 then i.val else i.val+1
abbrev Zat (i:Fin 28):signedIndex i<29:=by
 unfold signedIndex
 split_ifs <;> omega
abbrev Zau (i:Fin 28):signedIndex i ≠ 2:=by
 unfold signedIndex
 split_ifs <;> omega
noncomputable def Z8p (i:Fin 28) (negative:Bool):Zhr:=
 add (varCode 0) (scale (if negative then -1 else 1) (varCode (signedIndex i)))
abbrev Z8r {n:ℕ} (c:Data n) (i:Fin 28) (negative:Bool) :
   0 ≤ eval c.raw (Z8p i negative):=by
 have h:=abs_le.mp (c.raw_bound (signedIndex i) (Zat i) (Zau i))
 rw [Z8p,eval_add,eval_scale,eval_var,eval_var,c.raw_K]
 cases negative <;> norm_num <;> linarith
noncomputable def Zo (i:Fin 28) (imaginary negative:Bool):Zhr:=
 add (varCode 0) (scale (if negative then -1 else 1)
   (mul (if imaginary then varCode 2 else xCode) (varCode (signedIndex i))))
abbrev Zt {n:ℕ} (c:Data n) (i:Fin 28)
   (imaginary negative:Bool):0 ≤ eval c.raw (Zo i imaginary negative):=by
 have hi:=c.raw_bound (signedIndex i) (Zat i) (Zau i)
 have hX:=abs_le.mp (FH.Z7 c.abs_X hi)
 have hY:=abs_le.mp (FH.Z7 c.abs_Y hi)
 cases imaginary <;> cases negative <;>
   norm_num [Zo,eval_add,eval_scale,eval_mul,eval_var,eval_x,c.raw_K,c.raw_Y] <;>
   linarith
abbrev Z49 {n:ℕ} (c:Data n):0 ≤ eval c.raw firstCode:=by
 have h:=c.first
 change c.X^2+c.Y^2 ≤ 1 at h
 rw [firstCode,Z34,Z34,eval_const,eval_square,eval_square,
   eval_x,eval_var,c.raw_Y]
 norm_num
 linarith
abbrev Z5k {n:ℕ} (c:Data n):0 ≤ eval c.raw l1Code:=by
 have h:=c.oriented_L1
 rw [l1Code,Z2x]
 norm_num [eval_scale,eval_var]
 rw [c.raw_K]
 have htX:c.raw 1=1-c.X:=by simp only [raw,moment,pow_one,pow_zero,mul_one,X]
 rw [htX]
 linarith
end Fa
namespace F7
open FV
inductive Nonnegative (α:Type*) where
 | leaf (a:α)
 | mul (a b:Nonnegative α)
 | scale (numerator denominator:ℕ) (a:Nonnegative α)
 | square (p:Zhr)
deriving Repr
noncomputable def Nonnegative.polynomial {α:Type*} (atom:α → Zhr):Nonnegative α → Zhr
 | .leaf a=>atom a
 | .mul a b=>FV.mul (a.polynomial atom) (b.polynomial atom)
 | .scale n d a=>FV.scale ((n:ℚ)/(d:ℚ)) (a.polynomial atom)
 | .square p=>FV.mul p p
abbrev Nonnegative.sound {α:Type*} (v:ℕ → ℝ) (atom:α → Zhr)
   (hatom : ∀ a,0 ≤ eval v (atom a)) (e:Nonnegative α) :
   0 ≤ eval v (e.polynomial atom):=by
 induction e with
 | leaf a=>exact hatom a
 | mul a b ha hb=>
   rw [Nonnegative.polynomial,eval_mul]
   exact mul_nonneg ha hb
 | scale n d a ha=>
   rw [Nonnegative.polynomial,eval_scale]
   exact mul_nonneg (by positivity) ha
 | square p=>
   rw [Nonnegative.polynomial,eval_mul]
   exact mul_self_nonneg _
end F7
namespace Fc
open FV FQ FP Fa FU
noncomputable def sumCode (ps:List Zhr):Zhr:=Zj ps
@[simp] lemma Z3o (v:ℕ → ℝ) (ps:List Zhr) :
   eval v (sumCode ps)=(ps.map (eval v)).sum:=Z2x v ps
noncomputable def leadingCode:Zhr:=sumCode [
 scale (1/2) (subCode (square xCode) (constCode 1)),square (varCode 2),
 scale (-1/4) (varCode 0),scale (-1/4) (mul xCode (varCode 3)),
 scale (-1/4) (mul (varCode 2) (varCode 4)),scale (4627/5760) (varCode 0),
 scale (559/1920) (varCode 5),scale (-35/1152) (varCode 6),scale (1/960) (varCode 7)]
abbrev Z39 {n:ℕ} (c:Data n):eval c.raw leadingCode=c.Z5m:=by
 simp only [leadingCode,Z3o,List.map_cons,List.map_nil,List.sum_cons,
   List.sum_nil,eval_scale,Z3n,eval_square,eval_mul,eval_x,eval_const,
   eval_var,c.raw_K,c.raw_Y]
 unfold Data.Z5m
 norm_num
 ring
noncomputable def refinedCode:Zhr:=subCode leadingCode (sumCode [scale (127/5760) (varCode 0),
 scale (1/4) (square (varCode 2)),scale (49/1920) (varCode 5),
 scale (1/1152) (varCode 6),scale (1/960) (varCode 7)])
noncomputable def lambda:Fin 7 → ℚ:= ![-1/2,-1/4,0,1/8,1/4,1/2,1]
noncomputable def oddCubeCode (j:Fin 7):Zhr:=sumCode [varCode 0,square xCode,constCode (-1),
 scale (-2*lambda j) (mul xCode (varCode 3)),scale (2*lambda j) (varCode 5),
 scale ((lambda j)^2) (subCode (square (varCode 3)) (varCode 6))]
abbrev Z6n {n:ℕ} (c:Data n) (j:Fin 7) :
   0 ≤ eval c.raw (oddCubeCode j):=by
 have hlo:(-1/2:ℝ) ≤ (lambda j:ℝ):=by fin_cases j <;> norm_num [lambda]
 have hhi:(lambda j:ℝ) ≤ 1:=by fin_cases j <;> norm_num [lambda]
 have h:=c.Z6p hlo hhi
 convert h using 1
 simp only [oddCubeCode,Z3o,List.map_cons,List.map_nil,List.sum_cons,
   List.sum_nil,eval_scale,Z3n,eval_square,eval_mul,eval_x,eval_const,
   eval_var,c.raw_K,c.raw_Y,Rat.cast_neg,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,
   Rat.cast_one,add_zero]
 ring
noncomputable def signPart:Fin 3 → Zhr
 | ⟨0,_⟩ =>sumCode [xCode,scale (1/2) (varCode 3)]
 | ⟨1,_⟩ =>sumCode [xCode,scale (1/2) (varCode 3),scale (3/8) (varCode 11)]
 | ⟨2,_⟩ =>sumCode [xCode,scale (1/2) (varCode 3),scale (3/8) (varCode 11),
     scale (5/16) (varCode 12)]
noncomputable def Zaq:Fin 3 → Zhr
 | ⟨0,_⟩ =>subCode (varCode 0) (varCode 5)
 | ⟨1,_⟩ =>subCode (subCode (varCode 0) (varCode 5)) (varCode 6)
 | ⟨2,_⟩ =>subCode (subCode (subCode (varCode 0) (varCode 5)) (varCode 6)) (varCode 7)
noncomputable def oddSignCode (j:Fin 3):Zhr:=sumCode [square (signPart j),Zaq j,constCode (-1)]
abbrev Z6o {n:ℕ} (c:Data n) (j:Fin 3) :
   0 ≤ eval c.raw (oddSignCode j):=by
 have h1:=c.Z6s
 have h2:=c.Z6u
 have h3:=c.Z6t
 fin_cases j <;>
   norm_num [oddSignCode,signPart,Zaq,Z3o,Z3n,
     eval_square,eval_x,eval_var,eval_const,eval_scale,c.raw_K] <;> nlinarith
noncomputable def thirdCode:Zhr:=sumCode [
 square (subCode xCode (scale 4 (varCode 3))),
 square (subCode (scale 3 (varCode 2)) (scale 4 (varCode 4))),
 scale (-1) (square xCode),scale (-1) (square (varCode 2)),scale 9 (varCode 0)]
noncomputable def fifthCode:Zhr:=sumCode [
 square (sumCode [xCode,scale (-12) (varCode 3),scale 16 (varCode 11)]),
 square (sumCode [scale 5 (varCode 2),scale (-20) (varCode 4),scale 16 (varCode 13)]),
 scale (-1) (square xCode),scale (-1) (square (varCode 2)),scale 57 (varCode 0)]
abbrev Zbd {n:ℕ} (c:Data n):0 ≤ eval c.raw thirdCode:=by
 have hU:=c.raw_bound 3 (by norm_num) (by norm_num)
 have h:=FH.Zbe (Z:=c.raw 4) c.abs_X hU c.Y_square_le
 norm_num [thirdCode,Z3o,Z3n,eval_square,eval_x,eval_var,
   eval_const,eval_scale,c.raw_K,c.raw_Y]
 linarith
abbrev Z46 {n:ℕ} (c:Data n):0 ≤ eval c.raw fifthCode:=by
 have hU:=c.raw_bound 3 (by norm_num) (by norm_num)
 have hU2:=c.raw_bound 11 (by norm_num) (by norm_num)
 have h:=FH.Z47 (Z:=c.raw 4) (Z₅:=c.raw 13) c.abs_X hU hU2 c.Y_square_le
 norm_num [fifthCode,Z3o,Z3n,eval_square,eval_x,eval_var,
   eval_const,eval_scale,c.raw_K,c.raw_Y]
 nlinarith
noncomputable def Zf:Fin 4 → Fin 13:= ![6,10,11,12]
noncomputable def massCode (j:Fin 4):Zhr:=integral (Zb0 (Zf j))
noncomputable def secondCode (j:Fin 4):Zhr:=integral
 (pointMul (Zb0 (Zf j)) (Zb0 (Zf j)))
noncomputable def Zbb (j:Fin 4):Zhr:=integral
 (pointMul (pointMul (Zb0 (Zf j)) (Zb0 (Zf j)))
   (Zb0 (Zf j)))
noncomputable def Zd (j:Fin 4):Zhr:=subCode (square (massCode j)) (secondCode j)
noncomputable def newtonCode (j:Fin 4):Zhr:=sumCode [mul (square (massCode j)) (massCode j),
 scale (-3) (mul (massCode j) (secondCode j)),scale 2 (Zbb j)]
abbrev Zg (j:Fin 4) :
   (∀ a ∈ Zb0 (Zf j),a.2.degree ≤ 8) ∧
   (∀ a ∈ pointMul (Zb0 (Zf j)) (Zb0 (Zf j)),
     a.2.degree ≤ 8) ∧
   (∀ a ∈ pointMul (pointMul (Zb0 (Zf j))
     (Zb0 (Zf j))) (Zb0 (Zf j)),a.2.degree ≤ 8):=by
 fin_cases j <;> decide
abbrev eval_mass {n:ℕ} (c:Data n) (j:Fin 4) :
   eval c.raw (massCode j)=∑ i,pointValue c i (Zb0 (Zf j)):=
 eval_integral c _ (Zg j).1
abbrev eval_second {n:ℕ} (c:Data n) (j:Fin 4) :
   eval c.raw (secondCode j)=∑ i,(pointValue c i (Zb0 (Zf j)))^2:=by
 rw [secondCode,eval_integral c _ (Zg j).2.1]
 simp only [Z7f,pow_two]
abbrev Z3p {n:ℕ} (c:Data n) (j:Fin 4) :
   eval c.raw (Zbb j)=∑ i,(pointValue c i (Zb0 (Zf j)))^3:=by
 rw [Zbb,eval_integral c _ (Zg j).2.2]
 simp only [Z7f,pow_succ,pow_zero,one_mul]
abbrev Z60 {n:ℕ} (c:Data n) (j:Fin 4):0 ≤ eval c.raw (massCode j):=by
 rw [eval_mass]
 exact Finset.sum_nonneg (fun i _=>Zb1 c _ i)
abbrev Ze {n:ℕ} (c:Data n) (j:Fin 4) :
   0 ≤ eval c.raw (Zd j):=by
 rw [Zd,Z3n,eval_square,eval_mass,eval_second]
 exact sub_nonneg.mpr (F1.Z6j _
   (fun i=>Zb1 c _ i))
abbrev Z6h {n:ℕ} (c:Data n) (j:Fin 4) :
   0 ≤ eval c.raw (newtonCode j):=by
 have h:=F1.Zbc n
   (fun i=>pointValue c i (Zb0 (Zf j)))
   (fun i=>Zb1 c _ i)
 norm_num [newtonCode,Z3o,eval_mul,eval_square,eval_scale,eval_mass,
   eval_second,Z3p]
 nlinarith
inductive Atom where
 | linear (j:Fin 20)
 | rawBound (j:Fin 28) (negative:Bool)
 | boundedProduct (j:Fin 28) (imaginary negative:Bool)
 | oddCube (j:Fin 7)
 | oddSign (j:Fin 3)
 | first | l1 | knownLeading | refinedLeading | minorImag | third | fifth
 | mass (j:Fin 4)
 | atomicSquare (j:Fin 4)
 | newton (j:Fin 4)
 | nonpositiveEnergy | zero
deriving DecidableEq,Repr
noncomputable def Atom.polynomial (κ:ℚ) (energy:Zhr):Atom → Zhr
 | .linear j=>linearCode κ j
 | .rawBound j s=>Z8p j s
 | .boundedProduct j b s=>Zo j b s
 | .oddCube j=>oddCubeCode j
 | .oddSign j=>oddSignCode j
 | .first=>firstCode
 | .l1=>l1Code
 | .knownLeading=>subCode leadingCode (scale (1/64) (varCode 0))
 | .refinedLeading=>refinedCode
 | .minorImag=>subCode (varCode 0) (square (varCode 2))
 | .third=>thirdCode
 | .fifth=>fifthCode
 | .mass j=>massCode j
 | .atomicSquare j=>Zd j
 | .newton j=>newtonCode j
 | .nonpositiveEnergy=>scale (-1) energy
 | .zero=> []
abbrev Atom.sound {n:ℕ} (c:Data n) (κ:ℚ) (energy:Zhr)
   (hκ:c.K ≤ (κ:ℝ)) (hE:eval c.raw energy ≤ 0) (a:Atom) :
   0 ≤ eval c.raw (a.polynomial κ energy):=by
 cases a with
 | linear j=>exact Z5r c κ hκ j
 | rawBound j s=>exact Z8r c j s
 | boundedProduct j b s=>exact Zt c j b s
 | oddCube j=>exact Z6n c j
 | oddSign j=>exact Z6o c j
 | first=>exact Z49 c
 | l1=>exact Z5k c
 | knownLeading=>
   have h:=c.Z5n
   rw [Atom.polynomial,Z3n,Z39,eval_scale,eval_var,c.raw_K]
   norm_num
   linarith
 | refinedLeading=>
   have h:=c.Z5o
   norm_num [Atom.polynomial,refinedCode,Z3n,Z39,Z3o,
     eval_scale,eval_square,eval_var,c.raw_K,c.raw_Y]
   linarith
 | minorImag=>
   simpa only [Atom.polynomial,Z3n,eval_var,eval_square,c.raw_K,c.raw_Y]
     using sub_nonneg.mpr c.Y_square_le
 | third=>exact Zbd c
 | fifth=>exact Z46 c
 | mass j=>exact Z60 c j
 | atomicSquare j=>exact Ze c j
 | newton j=>exact Z6h c j
 | nonpositiveEnergy=>simpa only [Atom.polynomial,eval_scale,Rat.cast_neg,
     Rat.cast_one,neg_one_mul] using neg_nonneg.mpr hE
 | zero=>simp only [Atom.polynomial,eval_nil,le_refl]
abbrev Z43 {n:ℕ} (c:Data n) (κ:ℚ) (energy:Zhr)
   (hκ:c.K ≤ (κ:ℝ)) (hE:eval c.raw energy ≤ 0)
   (e:F7.Nonnegative Atom) :
   0 ≤ eval c.raw (e.polynomial (Atom.polynomial κ energy)):=
 e.sound c.raw _ (Atom.sound c κ energy hκ hE)
end Fc
namespace FY
open FV
noncomputable def oddVariable:ℕ → Bool
 | 2 | 4 | 8 | 9 | 10 | 13 | 14 | 15 | 17 | 19 | 21 | 23 | 25 | 27=>true
 | _=>false
noncomputable def reflected (v:ℕ → ℝ) (i:ℕ):ℝ:=
 if oddVariable i then -v i else v i
noncomputable def Zap:List ℕ → ℚ
 | []=>1
 | i::m=>(if oddVariable i then -1 else 1)*Zap m
noncomputable def reflectCode (p:Zhr):Zhr:=p.map fun a=>(a.1,a.2*Zap a.1)
noncomputable def evenCode (p:Zhr):Zhr:=
 Zj [scale (1/2) p,scale (1/2) (reflectCode p)]
abbrev Z91 (v:ℕ → ℝ) (m:List ℕ) :
   ((m.map (reflected v)).prod)=(Zap m:ℝ)*(m.map v).prod:=by
 induction m with
 | nil=>simp [Zap]
 | cons i m ih=>
   simp only [List.map_cons,List.prod_cons,Zap,Rat.cast_mul]
   rw [ih]
   cases hi:oddVariable i <;> simp only [reflected,hi,Bool.false_eq_true,
     if_false,if_true,Rat.cast_one,Rat.cast_neg,one_mul,neg_mul] <;> ring
abbrev Z3j (v:ℕ → ℝ) (p:Zhr) :
   eval v (reflectCode p)=eval (reflected v) p:=by
 induction p with
 | nil=>rfl
 | cons a p ih=>
   simp only [reflectCode,List.map_cons,eval_cons] at ih ⊢
   rw [ih,Z91]
   push_cast
   ring
abbrev eval_even (v:ℕ → ℝ) (p:Zhr) :
   eval v (evenCode p)=(eval v p+eval (reflected v) p)/2:=by
 rw [evenCode,Z2x]
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
   eval_scale,Z3j]
 norm_num
 ring
end FY
namespace FQ
variable {n:ℕ}
noncomputable def Data.reflection (c:Data n):Data n:= {
 x:=c.x
 y:=fun i=> -c.y i
 sigma:=c.sigma
 circle:=fun i=>by simpa only [neg_sq] using c.circle i
 signs:=c.signs
 alignment:=c.alignment
 population:=c.population
 centered:=by simp only [mul_neg,Finset.sum_neg_distrib,c.centered,neg_zero]
 odd:=c.odd
 first:=by simpa only [Finset.sum_neg_distrib,neg_sq] using c.first
 minor:=by simpa only [neg_sq] using c.minor }
abbrev Z92 (c:Data n):c.reflection.K=c.K:=by simp only [K,Data.reflection,neg_sq]
abbrev moment_reflection (c:Data n) (a b d:ℕ) :
   c.reflection.moment a b d=(-1:ℝ)^b*c.moment a b d:=by
 change (∑ i,(c.x i)^a*(-c.y i)^b*(c.u i)^d)=
   (-1:ℝ)^b*(∑ i,(c.x i)^a*(c.y i)^b*(c.u i)^d)
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i hi
 rw [show (-c.y i)^b=(-1:ℝ)^b*(c.y i)^b from neg_pow _ _]
 ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z8s (c:Data n) (i:ℕ) :
   c.reflection.raw i=FY.reflected c.raw i:=by
 by_cases hi:i<30
 · interval_cases i <;>
     norm_num [raw,moment_reflection,FY.reflected,
       FY.oddVariable]
 · obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le (by omega:30 ≤ i)
   have hieq:i=j+30:=by omega
   rw [hieq]
   rfl
abbrev Z35 (c:Data n) (p:FV.Zhr) :
   FV.eval c.raw (FY.evenCode p)=
     (FV.eval c.raw p+FV.eval c.reflection.raw p)/2:=by
 rw [FY.eval_even]
 have he:FY.reflected c.raw=c.reflection.raw:=
   funext (fun i=>(Z8s c i).symm)
 rw [he]
end FQ
namespace FL
noncomputable def Positive {κ:Type*} [Fintype κ] (M:κ → κ → ℝ):Prop:=
 ∀ a:κ → ℝ,0 ≤ ∑ i,∑ j,a i*a j*M i j
abbrev Z7r {κ:Type*} [Fintype κ] {M N:κ → κ → ℝ}
   (hM:Positive M) (h : ∀ i j,M i j=N i j):Positive N:=by
 intro a
 simpa only [h] using hM a
abbrev Z7x {κ:Type*} [Fintype κ] {M:κ → κ → ℝ} (hM:Positive M)
   {c:ℝ} (hc:0 ≤ c):Positive (fun i j=>c*M i j):=by
 intro a
 have he:(∑ i,∑ j,a i*a j*(c*M i j))=c*(∑ i,∑ j,a i*a j*M i j):=by
   simp_rw [Finset.mul_sum]
   exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
 rw [he]
 exact mul_nonneg hc (hM a)
abbrev Z7v {ι κ:Type*} [Fintype ι] [Fintype κ]
   (w:ι → ℝ) (f:κ → ι → ℝ) (hw : ∀ i,0 ≤ w i) :
   Positive (fun a b=> ∑ i,w i*f a i*f b i):=by
 intro a
 rw [FU.Z8x]
 exact Finset.sum_nonneg (fun i _=>mul_nonneg (hw i) (sq_nonneg _))
abbrev Z5q {ι κ:Type*} [Fintype ι] [Fintype κ]
   (w:ι → ℝ) (f:κ → ι → ℝ) (a:κ → ℝ) :
   (∑ j,a j*(∑ i,w i*f j i))=∑ i,w i*(∑ j,a j*f j i):=by
 simp_rw [Finset.mul_sum]
 rw [Finset.sum_comm]
 exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
abbrev Z7s {n:ℕ} {κ:Type*} [Fintype κ]
   (w:Fin n → ℝ) (f:κ → Fin n → ℝ) (hw : ∀ i,0 ≤ w i) :
   Positive (fun a b=>(∑ i,w i)*(∑ i,w i*f a i*f b i)-
     (∑ i,w i*f a i)*(∑ i,w i*f b i)):=by
 intro a
 simp_rw [mul_sub,Finset.sum_sub_distrib]
 have hfirst:(∑ i,∑ j,a i*a j*((∑ k,w k)*(∑ k,w k*f i k*f j k)))=
     (∑ k,w k)*(∑ i,∑ j,a i*a j*(∑ k,w k*f i k*f j k)):=by
   calc
     _ = ∑ i,∑ j,(∑ k,w k)*(a i*a j*(∑ k,w k*f i k*f j k)):=
       Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
     _ = _:=by simp_rw [←Finset.mul_sum]
 have hsecond:(∑ i,∑ j,a i*a j*((∑ k,w k*f i k)*(∑ k,w k*f j k)))=
     (∑ i,a i*(∑ k,w k*f i k))^2:=by
   rw [pow_two,Finset.sum_mul_sum]
   exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
 rw [hfirst,hsecond,FU.Z8x,Z5q]
 have h:=Fd.Zd1 w (fun k=> ∑ i,a i*f i k) hw
 linarith
abbrev Z3z {n:ℕ} (A:Fin n → Fin n → ℝ) :
   (∑ i,∑ j,if j=i then 0 else A i j)=(∑ i,∑ j,A i j)-∑ i,A i i:=by
 have he (i:Fin n):(∑ j,if j=i then 0 else A i j)=(∑ j,A i j)-A i i:=by
   have hpoint (j:Fin n):A i j=(if j=i then 0 else A i j)+(if j=i then A i j else 0):=by
     by_cases h:j=i <;> simp [h]
   have hs:=Finset.sum_congr rfl (fun j (_:j ∈ Finset.univ)=>hpoint j)
   rw [Finset.sum_add_distrib] at hs
   have hd:(∑ j,if j=i then A i j else 0)=A i i:=by simp
   rw [hd] at hs
   linarith
 simp_rw [he]
 rw [Finset.sum_sub_distrib]
abbrev Z7o {n:ℕ} {κ:Type*} [Fintype κ]
   (w:Fin n → ℝ) (f g:κ → Fin n → ℝ) (hw : ∀ i,0 ≤ w i) :
   Positive (fun a b=>
     (∑ i,w i*f a i*f b i)*(∑ i,w i*g a i*g b i)-
     ∑ i,(w i)^2*f a i*g a i*f b i*g b i):=by
 have h:=Z7v
   (fun ij:Fin n × Fin n=>if ij.2=ij.1 then 0 else w ij.1*w ij.2)
   (fun a ij=>f a ij.1*g a ij.2)
   (fun ij=>by split_ifs <;> first | exact le_rfl | exact mul_nonneg (hw _) (hw _))
 apply Z7r h
 intro a b
 simp only [Fintype.sum_prod_type]
 have he:(∑ i,∑ j,
     (if j=i then 0 else w i*w j)*(f a i*g a j)*(f b i*g b j))=
     ∑ i,∑ j,if j=i then 0 else (w i*f a i*f b i)*(w j*g a j*g b j):=by
   apply Finset.sum_congr rfl
   intro i hi
   apply Finset.sum_congr rfl
   intro j hj
   by_cases hji:j=i <;> simp only [hji,if_true,if_false,zero_mul] <;> ring
 rw [he,Z3z,←Finset.sum_mul_sum]
 congr 1
 exact Finset.sum_congr rfl (fun i _=>by ring)
end FL
namespace FL
abbrev Z1m {n:ℕ} (A:Fin n → Fin n → Fin n → ℝ) :
   (∑ i,∑ j,∑ k,if j=i then A i j k else 0)=∑ i,∑ k,A i i k:=by
 apply Finset.sum_congr rfl
 intro i hi
 have he (j:Fin n):(∑ k,if j=i then A i j k else 0)=
     if j=i then (∑ k,A i j k) else 0:=by
   by_cases h:j=i <;> simp [h]
 simp_rw [he]
 simp
abbrev Z1l {n:ℕ} (A:Fin n → Fin n → Fin n → ℝ) :
   (∑ i,∑ j,∑ k,if k=i then A i j k else 0)=∑ i,∑ j,A i j i:=by simp
abbrev Z1n {n:ℕ} (A:Fin n → Fin n → Fin n → ℝ) :
   (∑ i,∑ j,∑ k,if k=j then A i j k else 0)=∑ i,∑ j,A i j j:=by simp
abbrev Z1k {n:ℕ} (A:Fin n → Fin n → Fin n → ℝ) :
   (∑ i,∑ j,∑ k,if j=i ∧ k=i then A i j k else 0)=∑ i,A i i i:=by
 apply Finset.sum_congr rfl
 intro i hi
 have he (j:Fin n):(∑ k,if j=i ∧ k=i then A i j k else 0)=
     if j=i then A i j i else 0:=by
   by_cases h:j=i <;> simp [h]
 simp_rw [he]
 simp
abbrev Zbs {n:ℕ} (A:Fin n → Fin n → Fin n → ℝ) :
   (∑ i,∑ j,∑ k,A i j k)-
     (∑ i,∑ k,A i i k)-(∑ i,∑ j,A i j i)-
     (∑ i,∑ j,A i j j)+2*(∑ i,A i i i)=
     ∑ i,∑ j,∑ k,if i ≠ j ∧ i ≠ k ∧ j ≠ k then A i j k else 0:=by
 classical
 have hp (i j k:Fin n) :
     A i j k-(if j=i then A i j k else 0)-(if k=i then A i j k else 0)-
       (if k=j then A i j k else 0)+2*(if j=i ∧ k=i then A i j k else 0)=
       if i ≠ j ∧ i ≠ k ∧ j ≠ k then A i j k else 0:=by
   by_cases h1:j=i
   · subst j
     by_cases h2:k=i
     · subst k; simp <;> ring
     · simp [h2,Ne.symm h2] <;> ring
   · by_cases h2:k=i
     · subst k; simp [h1,Ne.symm h1] <;> ring
     · by_cases h3:k=j
       · subst k; simp [h1,Ne.symm h1] <;> ring
       · simp [h1,h2,h3,Ne.symm h1,Ne.symm h2,Ne.symm h3]
 have hs:(∑ i,∑ j,∑ k,
     (A i j k-(if j=i then A i j k else 0)-(if k=i then A i j k else 0)-
       (if k=j then A i j k else 0)+2*(if j=i ∧ k=i then A i j k else 0)))=
       ∑ i,∑ j,∑ k,if i ≠ j ∧ i ≠ k ∧ j ≠ k then A i j k else 0:=by
   exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl
     (fun j _=>Finset.sum_congr rfl (fun k _=>hp i j k)))
 simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at hs
 rw [Z1m,Z1l,Z1n,Z1k] at hs
 exact hs
abbrev Z8a {n:ℕ} (f g h:Fin n → ℝ) :
   (∑ i,∑ j,∑ k,f i*g j*h k)=(∑ i,f i)*(∑ j,g j)*(∑ k,h k):=by
 calc
   _ = ∑ i,∑ j,(f i*g j)*(∑ k,h k):=by simp_rw [Finset.mul_sum]
   _ = (∑ i,∑ j,f i*g j)*(∑ k,h k):=by simp_rw [Finset.sum_mul]
   _ = _:=by rw [←Finset.sum_mul_sum]
abbrev Z7p {n:ℕ} {κ:Type*} [Fintype κ]
   (w:Fin n → ℝ) (f g h:κ → Fin n → ℝ) (hw : ∀ i,0 ≤ w i) :
   Positive (fun a b=>
     (∑ i,w i*f a i*f b i)*(∑ i,w i*g a i*g b i)*(∑ i,w i*h a i*h b i)-
     (∑ i,(w i)^2*f a i*f b i*g a i*g b i)*(∑ i,w i*h a i*h b i)-
     (∑ i,(w i)^2*f a i*f b i*h a i*h b i)*(∑ i,w i*g a i*g b i)-
     (∑ i,(w i)^2*g a i*g b i*h a i*h b i)*(∑ i,w i*f a i*f b i)+
     2*(∑ i,(w i)^3*f a i*f b i*g a i*g b i*h a i*h b i)):=by
 classical
 have hpsd:=Z7v
   (fun ijk:Fin n × Fin n × Fin n=>
     if ijk.1 ≠ ijk.2.1 ∧ ijk.1 ≠ ijk.2.2 ∧ ijk.2.1 ≠ ijk.2.2
     then w ijk.1*w ijk.2.1*w ijk.2.2 else 0)
   (fun a ijk=>f a ijk.1*g a ijk.2.1*h a ijk.2.2)
   (fun ijk=>by
     split_ifs
     · exact mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _)
     · exact le_rfl)
 apply Z7r hpsd
 intro a b
 simp only [Fintype.sum_prod_type]
 let A:Fin n → Fin n → Fin n → ℝ:=fun i j k=>
   w i*w j*w k*(f a i*g a j*h a k)*(f b i*g b j*h b k)
 have he:(∑ i,∑ j,∑ k,
     (if i ≠ j ∧ i ≠ k ∧ j ≠ k then w i*w j*w k else 0)*
       (f a i*g a j*h a k)*(f b i*g b j*h b k))=
     ∑ i,∑ j,∑ k,if i ≠ j ∧ i ≠ k ∧ j ≠ k then A i j k else 0:=by
   apply Finset.sum_congr rfl
   intro i hi
   apply Finset.sum_congr rfl
   intro j hj
   apply Finset.sum_congr rfl
   intro k hk
   split_ifs <;> simp only [A,zero_mul]
 rw [he,←Zbs]
 have hall:(∑ i,∑ j,∑ k,A i j k)=
     (∑ i,w i*f a i*f b i)*(∑ i,w i*g a i*g b i)*(∑ i,w i*h a i*h b i):=by
   rw [←Z8a]
   exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl
     (fun j _=>Finset.sum_congr rfl (fun k _=>by dsimp [A];ring)))
 have h12:(∑ i,∑ k,A i i k)=
     (∑ i,(w i)^2*f a i*f b i*g a i*g b i)*(∑ i,w i*h a i*h b i):=by
   rw [Finset.sum_mul_sum]
   exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun k _=>by dsimp [A];ring))
 have h13:(∑ i,∑ j,A i j i)=
     (∑ i,(w i)^2*f a i*f b i*h a i*h b i)*(∑ i,w i*g a i*g b i):=by
   rw [Finset.sum_mul_sum]
   exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by dsimp [A];ring))
 have h23:(∑ i,∑ j,A i j j)=
     (∑ i,w i*f a i*f b i)*(∑ i,(w i)^2*g a i*g b i*h a i*h b i):=by
   rw [Finset.sum_mul_sum]
   exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by dsimp [A];ring))
 have h123:(∑ i,A i i i)=∑ i,(w i)^3*f a i*f b i*g a i*g b i*h a i*h b i:=
   Finset.sum_congr rfl (fun i _=>by dsimp [A];ring)
 rw [hall,h12,h13,h23,h123]
 ring
end FL
namespace FM
open FV FU FQ
inductive Weight where
 | standard (j:Fin 13)
 | mul (a b:Weight)
 | scale (numerator denominator:ℕ) (a:Weight)
deriving DecidableEq,Repr
noncomputable def Weight.polynomial:Weight → Zhu
 | .standard j=>Zb0 j
 | .mul a b=>pointMul a.polynomial b.polynomial
 | .scale a b w=>pointScale ((a:ℚ)/(b:ℚ)) w.polynomial
abbrev Weight.sound {n:ℕ} (c:Data n) (w:Weight) (i:Fin n) :
   0 ≤ pointValue c i w.polynomial:=by
 induction w with
 | standard j=>exact Zb1 c j i
 | mul a b ha hb=>
   rw [Weight.polynomial,Z7f]
   exact mul_nonneg ha hb
 | scale a b w hw=>
   rw [Weight.polynomial,Z7g]
   exact mul_nonneg (by positivity) hw
abbrev Degrees (w:Zhu):Prop:= ∀ a ∈ w,a.2.degree ≤ 8
noncomputable def Zal (w:Zhu) (e:Zht):Zhr:=integral (shift w e)
abbrev Z3m {n:ℕ} (c:Data n) (w:Zhu) (e:Zht)
   (h:Degrees (shift w e)) :
   eval c.raw (Zal w e)=∑ i,pointValue c i w*e.value c i:=
 Z38 c w e h
noncomputable def pointMatrix {r:ℕ} (w:Weight) (f:Fin r → Zht):Fin r → Fin r → Zhr:=
 fun i j=>Zal w.polynomial ((f i).add (f j))
abbrev Z7j {n r:ℕ} (c:Data n) (w:Weight) (f:Fin r → Zht)
   (h : ∀ i j,Degrees (shift w.polynomial ((f i).add (f j)))) :
   FL.Positive (fun i j=>eval c.raw (pointMatrix w f i j)):=
 Z4p c w.polynomial f (fun i=>w.sound c i) h
noncomputable def Z1s {r:ℕ} (w:Weight) (f:Fin r → Zht):Fin r → Fin r → Zhr:=
 fun i j=>subCode (mul (integral w.polynomial) (pointMatrix w f i j))
   (mul (Zal w.polynomial (f i)) (Zal w.polynomial (f j)))
abbrev Z1t {n r:ℕ} (c:Data n) (w:Weight) (f:Fin r → Zht)
   (hm:Degrees w.polynomial)
   (hf : ∀ i,Degrees (shift w.polynomial (f i)))
   (hff : ∀ i j,Degrees (shift w.polynomial ((f i).add (f j)))) :
   FL.Positive (fun i j=>eval c.raw (Z1s w f i j)):=by
 have hp:=FL.Z7s (fun i=>pointValue c i w.polynomial)
   (fun a i=>(f a).value c i) (fun i=>w.sound c i)
 apply FL.Z7r hp
 intro i j
 rw [Z1s,Z3n,eval_mul,eval_mul,
   eval_integral c _ hm,Z3m c _ _ (hf i),Z3m c _ _ (hf j),
   pointMatrix,Z3m c _ _ (hff i j)]
 have he:(∑ k,pointValue c k w.polynomial*((f i).add (f j)).value c k)=
     ∑ k,pointValue c k w.polynomial*(f i).value c k*(f j).value c k:=by
   exact Finset.sum_congr rfl (fun k _=>by rw [Zht.value_add];ring)
 rw [he]
noncomputable def pairMatrix {r:ℕ} (w:Weight) (f g:Fin r → Zht):Fin r → Fin r → Zhr:=
 fun i j=>subCode (mul (pointMatrix w f i j) (pointMatrix w g i j))
   (Zal (pointMul w.polynomial w.polynomial)
     (((f i).add (g i)).add ((f j).add (g j))))
abbrev Z6y {n r:ℕ} (c:Data n) (w:Weight) (f g:Fin r → Zht)
   (hf : ∀ i j,Degrees (shift w.polynomial ((f i).add (f j))))
   (hg : ∀ i j,Degrees (shift w.polynomial ((g i).add (g j))))
   (hdiag : ∀ i j,Degrees (shift (pointMul w.polynomial w.polynomial)
     (((f i).add (g i)).add ((f j).add (g j))))) :
   FL.Positive (fun i j=>eval c.raw (pairMatrix w f g i j)):=by
 have hp:=FL.Z7o (fun i=>pointValue c i w.polynomial)
   (fun a i=>(f a).value c i) (fun a i=>(g a).value c i) (fun i=>w.sound c i)
 apply FL.Z7r hp
 intro i j
 rw [pairMatrix,Z3n,eval_mul,pointMatrix,pointMatrix,
   Z3m c _ _ (hf i j),Z3m c _ _ (hg i j),
   Z3m c _ _ (hdiag i j)]
 simp only [Zht.value_add,Z7f]
 congr 1
 · congr 1 <;> apply Finset.sum_congr rfl <;> intro k hk <;> ring
 · exact Finset.sum_congr rfl (fun k _=>by ring)
noncomputable def Z57 (w:Weight) (f g h:Zht):Zhr:=
 Zal (w.polynomial)
   ((f.add g).add h)
noncomputable def Z56 (w:Weight) (f g:Zht):Zhr:=
 Zal (w.polynomial) (f.add g)
noncomputable def Z58 {r:ℕ} (w:Weight) (f g h:Fin r → Zht):Fin r → Fin r → Zhr:=
 fun i j=>Fc.sumCode [
   mul (mul (pointMatrix w f i j) (pointMatrix w g i j)) (pointMatrix w h i j),
   scale (-1) (mul (Z56 w ((f i).add (f j)) ((g i).add (g j)))
     (pointMatrix w h i j)),
   scale (-1) (mul (Z56 w ((f i).add (f j)) ((h i).add (h j)))
     (pointMatrix w g i j)),
   scale (-1) (mul (Z56 w ((g i).add (g j)) ((h i).add (h j)))
     (pointMatrix w f i j)),
   scale 2 (Z57 w ((f i).add (f j)) ((g i).add (g j)) ((h i).add (h j)))]
abbrev Z59 {n r:ℕ} (c:Data n) (w:Weight) (f g h:Fin r → Zht)
   (hidem : ∀ i,pointValue c i w.polynomial=0 ∨ pointValue c i w.polynomial=1)
   (hpoint : ∀ v ∈ [f,g,h],∀ i j,Degrees (shift w.polynomial ((v i).add (v j))))
   (hpair : ∀ v ∈ [f,g,h],∀ z ∈ [f,g,h],∀ i j,
     Degrees (shift (w.polynomial) (((v i).add (v j)).add ((z i).add (z j)))))
   (htriple : ∀ i j,Degrees (shift
     (w.polynomial)
     ((((f i).add (f j)).add ((g i).add (g j))).add ((h i).add (h j))))) :
   FL.Positive (fun i j=>eval c.raw (Z58 w f g h i j)):=by
 have hp:=FL.Z7p (fun i=>pointValue c i w.polynomial)
   (fun a i=>(f a).value c i) (fun a i=>(g a).value c i)
   (fun a i=>(h a).value c i) (fun i=>w.sound c i)
 have h2 (i:Fin n):(pointValue c i w.polynomial)^2=pointValue c i w.polynomial:=by
   rcases hidem i with hi | hi <;> norm_num [hi]
 have h3 (i:Fin n):(pointValue c i w.polynomial)^3=pointValue c i w.polynomial:=by
   rcases hidem i with hi | hi <;> norm_num [hi]
 simp_rw [h2,h3] at hp
 apply FL.Z7r hp
 intro i j
 have hf:=hpoint f (by simp) i j
 have hg:=hpoint g (by simp) i j
 have hh:=hpoint h (by simp) i j
 have hfg:=hpair f (by simp) g (by simp) i j
 have hfh:=hpair f (by simp) h (by simp) i j
 have hgh:=hpair g (by simp) h (by simp) i j
 have hone (v:Fin r → Zht)
     (hv:Degrees (shift w.polynomial ((v i).add (v j)))) :
     eval c.raw (pointMatrix w v i j)=
       ∑ k,pointValue c k w.polynomial*(v i).value c k*(v j).value c k:=by
   rw [pointMatrix,Z3m c _ _ hv]
   exact Finset.sum_congr rfl (fun k _=>by rw [Zht.value_add];ring)
 have htwo (v z:Fin r → Zht)
     (hvz:Degrees (shift (w.polynomial)
       (((v i).add (v j)).add ((z i).add (z j))))) :
     eval c.raw (Z56 w ((v i).add (v j)) ((z i).add (z j)))=
       ∑ k,pointValue c k w.polynomial*(v i).value c k*(v j).value c k*
         (z i).value c k*(z j).value c k:=by
   rw [Z56,Z3m c _ _ hvz]
   exact Finset.sum_congr rfl (fun k _=>by
     simp only [Zht.value_add,Z7f]
     ring)
 have hthree:eval c.raw (Z57 w ((f i).add (f j))
     ((g i).add (g j)) ((h i).add (h j)))=
       ∑ k,pointValue c k w.polynomial*(f i).value c k*(f j).value c k*
         (g i).value c k*(g j).value c k*(h i).value c k*(h j).value c k:=by
   rw [Z57,Z3m c _ _ (htriple i j)]
   exact Finset.sum_congr rfl (fun k _=>by
     simp only [Zht.value_add,Z7f]
     ring)
 simp only [Z58,Fc.Z3o,List.map_cons,List.map_nil,
   List.sum_cons,List.sum_nil,eval_mul,eval_scale,Rat.cast_neg,Rat.cast_one,
   Rat.cast_ofNat]
 rw [hone f hf,hone g hg,hone h hh,htwo f g hfg,htwo f h hfh,htwo g h hgh,hthree]
 ring
noncomputable def outerMatrix {r:ℕ} (p:Zhr) (f:Fin r → Zhr):Fin r → Fin r → Zhr:=
 fun i j=>mul p (mul (f i) (f j))
abbrev Z6x {n r:ℕ} (c:Data n) (p:Zhr) (f:Fin r → Zhr)
   (hp:0 ≤ eval c.raw p) :
   FL.Positive (fun i j=>eval c.raw (outerMatrix p f i j)):=by
 have h:=FL.Z7v (fun _:Fin 1=>eval c.raw p)
   (fun (i:Fin r) (_:Fin 1)=>eval c.raw (f i)) (fun _=>hp)
 apply FL.Z7r h
 intro i j
 simp only [Fin.sum_univ_one,outerMatrix,eval_mul]
 ring
noncomputable def localize {r:ℕ} (p:Zhr) (M:Fin r → Fin r → Zhr):Fin r → Fin r → Zhr:=
 fun i j=>mul p (M i j)
abbrev Z5s {n r:ℕ} (c:Data n) (p:Zhr) (M:Fin r → Fin r → Zhr)
   (hp:0 ≤ eval c.raw p) (hM:FL.Positive (fun i j=>eval c.raw (M i j))) :
   FL.Positive (fun i j=>eval c.raw (localize p M i j)):=by
 simp only [localize,eval_mul]
 exact FL.Z7x hM hp
noncomputable def Z1w {r:ℕ} (f:Fin r → Zhr) (M:Fin r → Fin r → Zhr) :
   Fin r → Fin r → Zhr:=fun i j=>mul (mul (f i) (f j)) (M i j)
abbrev Z1x {n r:ℕ} (c:Data n) (f:Fin r → Zhr)
   (M:Fin r → Fin r → Zhr)
   (hM:FL.Positive (fun i j=>eval c.raw (M i j))) :
   FL.Positive (fun i j=>eval c.raw (Z1w f M i j)):=by
 intro a
 have hp:=hM (fun i=>a i*eval c.raw (f i))
 convert hp using 1
 apply Finset.sum_congr rfl
 intro i hi
 apply Finset.sum_congr rfl
 intro j hj
 simp only [Z1w,eval_mul]
 ring
end FM
namespace FM
open FU FQ
noncomputable def Z5a:Fin 3 → Weight
 | ⟨0,_⟩ => .standard 0
 | ⟨1,_⟩ => .scale 1 2 (.standard 7)
 | ⟨2,_⟩ => .scale 1 2 (.standard 8)
abbrev Z5b {n:ℕ} (c:Data n) (j:Fin 3) (i:Fin n) :
   pointValue c i (Z5a j).polynomial=0 ∨
     pointValue c i (Z5a j).polynomial=1:=by
 rcases c.signs i with hs | hs <;> fin_cases j <;>
   norm_num [Z5a,Weight.polynomial,pointScale,Zb0,
     pointValue,Zht.value,u,hs] <;>
   first | (left;ring1) | (right;ring1)
end FM
namespace FL
abbrev Zbp {ι κ:Type*} [Fintype ι] [Fintype κ]
   (M:ι → ι → ℝ) (C:κ → ι → ℝ) (a:κ → ℝ) :
   (∑ i,∑ j,a i*a j*(∑ k,∑ l,C i k*C j l*M k l))=
     ∑ k,∑ l,(∑ i,a i*C i k)*(∑ j,a j*C j l)*M k l:=by
 simp_rw [Finset.mul_sum,Finset.sum_mul]
 calc
   _ = ∑ i,∑ k,∑ j,∑ l,a i*a j*(C i k*C j l*M k l):=
     Finset.sum_congr rfl (fun i _=>Finset.sum_comm)
   _ = ∑ k,∑ i,∑ j,∑ l,a i*a j*(C i k*C j l*M k l):=Finset.sum_comm
   _ = ∑ k,∑ l,∑ i,∑ j,a i*a j*(C i k*C j l*M k l):=by
     apply Finset.sum_congr rfl
     intro k hk
     calc
       _ = ∑ i,∑ l,∑ j,a i*a j*(C i k*C j l*M k l):=
         Finset.sum_congr rfl (fun i _=>Finset.sum_comm)
       _ = _:=Finset.sum_comm
   _ = _:=by
     apply Finset.sum_congr rfl
     intro k hk
     apply Finset.sum_congr rfl
     intro l hl
     rw [Finset.sum_comm]
     exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
abbrev Z7y {ι κ:Type*} [Fintype ι] [Fintype κ]
   (M:ι → ι → ℝ) (hM:Positive M) (C:κ → ι → ℝ) :
   Positive (fun i j=> ∑ k,∑ l,C i k*C j l*M k l):=by
 intro a
 rw [Zbp]
 exact hM (fun k=> ∑ i,a i*C i k)
abbrev Z7w {ι κ:Type*} [Fintype ι] [Fintype κ]
   (M:ι → ι → ℝ) (hM:Positive M) (f:κ → ι) :
   Positive (fun i j=>M (f i) (f j)):=by
 classical
 have h:=Z7y M hM (fun i k=>if k=f i then (1:ℝ) else 0)
 apply Z7r h
 intro i j
 simp
end FL
namespace FN
open FV FQ
abbrev Z42 {n:ℕ} (c:Data n) (κ:ℚ) (energy:Zhr)
   (hκ:c.K ≤ (κ:ℝ)) (hE:eval c.raw energy ≤ 0)
   (hER:eval c.reflection.raw energy ≤ 0)
   (e:F7.Nonnegative Fc.Atom) :
   0 ≤ eval c.raw (FY.evenCode
     (e.polynomial (Fc.Atom.polynomial κ energy))):=by
 rw [Z35]
 have h1:=Fc.Z43 c κ energy hκ hE e
 have hrκ:c.reflection.K ≤ (κ:ℝ):=by rw [Z92];exact hκ
 have h2:=Fc.Z43 c.reflection κ energy hrκ hER e
 positivity
end FN
namespace Fb
open FV FQ
structure Descriptor where
 numerator:ℕ
 denominator:ℕ
 expression:F7.Nonnegative Fc.Atom
deriving Repr
noncomputable def Descriptor.polynomial (κ:ℚ) (energy:Zhr) (d:Descriptor):Zhr:=
 scale ((d.numerator:ℚ)/(d.denominator:ℚ))
   (FY.evenCode (d.expression.polynomial (Fc.Atom.polynomial κ energy)))
abbrev Descriptor.sound {n:ℕ} (c:Data n) (κ:ℚ) (energy:Zhr)
   (hκ:c.K ≤ (κ:ℝ)) (hE:eval c.raw energy ≤ 0)
   (hER:eval c.reflection.raw energy ≤ 0) (d:Descriptor) :
   0 ≤ eval c.raw (d.polynomial κ energy):=by
 rw [Descriptor.polynomial,eval_scale]
 exact mul_nonneg (by positivity)
   (FN.Z42 c κ energy hκ hE hER d.expression)
end Fb
namespace FD
open FV FU FM FQ
abbrev NN:=F7.Nonnegative Fc.Atom
noncomputable def nnCode (κ:ℚ) (e:NN):Zhr:=
 e.polynomial (Fc.Atom.polynomial κ [])
abbrev Z6i {n:ℕ} (c:Data n) (κ:ℚ)
   (hκ:c.K ≤ (κ:ℝ)) (e:NN):0 ≤ eval c.raw (nnCode κ e):=
 Fc.Z43 c κ [] hκ (by simp) e
structure Matrix (κ:ℚ) where
 size:ℕ
 code:Fin size → Fin size → Zhr
 positive : ∀ {n:ℕ} (c:Data n),c.K ≤ (κ:ℝ) →
   FL.Positive (fun i j=>eval c.raw (code i j))
noncomputable def Matrix.zero (κ:ℚ):Matrix κ:=
 ⟨0,fun _ _=> [],by intro n c hκ a; simp⟩
noncomputable def exponentAt (f:Array Zht) (i:Fin f.size):Zht:=
 f.getD i.val ⟨0,0,0⟩
noncomputable def codeAt (f:Array Zhr) (i:Fin f.size):Zhr:=f.getD i.val []
noncomputable def Matrix.outer (κ:ℚ) (e:NN) (f:Array Zhr):Matrix κ:=
 ⟨f.size,outerMatrix (nnCode κ e) (codeAt f),by
   intro n c hκ
   exact Z6x c _ _ (Z6i c κ hκ e)⟩
noncomputable def Matrix.point (κ:ℚ) (w:Weight) (f:Array Zht):Matrix κ:=
 if h : ∀ i j:Fin f.size,
     Degrees (shift w.polynomial ((exponentAt f i).add (exponentAt f j))) then
   ⟨f.size,pointMatrix w (exponentAt f),by
     intro n c hκ
     exact Z7j c w _ h⟩
 else Matrix.zero κ
noncomputable def Matrix.covariance (κ:ℚ) (w:Weight) (f:Array Zht):Matrix κ:=
 if h:Degrees w.polynomial ∧
     (∀ i:Fin f.size,Degrees (shift w.polynomial (exponentAt f i))) ∧
     (∀ i j:Fin f.size,
       Degrees (shift w.polynomial ((exponentAt f i).add (exponentAt f j)))) then
   ⟨f.size,Z1s w (exponentAt f),by
     intro n c hκ
     exact Z1t c w _ h.1 h.2.1 h.2.2⟩
 else Matrix.zero κ
noncomputable def Matrix.pair (κ:ℚ) (w:Weight) (f g:Array Zht):Matrix κ:=
 let r:=f.size
 let F:Fin r → Zht:=fun i=>f.getD i.val ⟨0,0,0⟩
 let G:Fin r → Zht:=fun i=>g.getD i.val ⟨0,0,0⟩
 if h:(∀ i j,Degrees (shift w.polynomial ((F i).add (F j)))) ∧
     (∀ i j,Degrees (shift w.polynomial ((G i).add (G j)))) ∧
     (∀ i j,Degrees (shift (pointMul w.polynomial w.polynomial)
       (((F i).add (G i)).add ((F j).add (G j))))) then
   ⟨r,pairMatrix w F G,by
     intro n c hκ
     exact Z6y c w F G h.1 h.2.1 h.2.2⟩
 else Matrix.zero κ
noncomputable def Matrix.triple (κ:ℚ) (j:Fin 3) (f g h:Array Zht):Matrix κ:=
 let r:=f.size
 let F:Fin r → Zht:=fun i=>f.getD i.val ⟨0,0,0⟩
 let G:Fin r → Zht:=fun i=>g.getD i.val ⟨0,0,0⟩
 let H:Fin r → Zht:=fun i=>h.getD i.val ⟨0,0,0⟩
 let w:=Z5a j
 if hc:(∀ v ∈ [F,G,H],∀ i k,
     Degrees (shift w.polynomial ((v i).add (v k)))) ∧
     (∀ v ∈ [F,G,H],∀ z ∈ [F,G,H],∀ i k,
       Degrees (shift w.polynomial (((v i).add (v k)).add ((z i).add (z k))))) ∧
     (∀ i k,Degrees (shift w.polynomial
       ((((F i).add (F k)).add ((G i).add (G k))).add ((H i).add (H k))))) then
   ⟨r,Z58 w F G H,by
     intro n c hκ
     exact Z59 c w F G H (Z5b c j)
       hc.1 hc.2.1 hc.2.2⟩
 else Matrix.zero κ
noncomputable def Matrix.localize (κ:ℚ) (e:NN) (M:Matrix κ):Matrix κ:=
 ⟨M.size,FM.localize (nnCode κ e) M.code,by
   intro n c hκ
   exact Z5s c _ _ (Z6i c κ hκ e) (M.positive c hκ)⟩
noncomputable def Matrix.pullback (κ:ℚ) (M:Matrix κ) (indices:Array ℕ):Matrix κ:=
 if h:0 < M.size then
   let f:Fin indices.size → Fin M.size:=fun i=>
     ⟨indices.getD i.val 0 % M.size,Nat.mod_lt _ h⟩
   ⟨indices.size,fun i j=>M.code (f i) (f j),by
     intro n c hκ
     exact FL.Z7w _ (M.positive c hκ) f⟩
 else Matrix.zero κ
noncomputable def Matrix.diagonal (κ:ℚ) (M:Matrix κ) (f:Array Zhr):Matrix κ:=
 let F:Fin M.size → Zhr:=fun i=>f.getD i.val []
 ⟨M.size,Z1w F M.code,by
   intro n c hκ
   exact Z1x c F M.code (M.positive c hκ)⟩
noncomputable def Matrix.gram (M:Matrix κ) (r:Array ℤ):Zhr:=
 FY.evenCode
   (gramCode (fun (i:Fin M.size) (_:Fin 1)=>r.getD i.val 0) M.code)
abbrev Matrix.Z4r {n:ℕ} (c:Data n) (κ:ℚ)
   (hκ:c.K ≤ (κ:ℝ)) (M:Matrix κ) (r:Array ℤ) :
   0 ≤ eval c.raw (M.gram r):=by
 rw [Matrix.gram,Z35]
 have h1:=Z4o c.raw
   (fun (i:Fin M.size) (_:Fin 1)=>r.getD i.val 0) M.code (M.positive c hκ)
 have hrκ:c.reflection.K ≤ (κ:ℝ):=by rw [Z92]; exact hκ
 have h2:=Z4o c.reflection.raw
   (fun (i:Fin M.size) (_:Fin 1)=>r.getD i.val 0) M.code (M.positive c.reflection hrκ)
 positivity
structure Direction where
 family:ℕ
 vector:Array ℤ
inductive Term where
 | scalar (numerator exponent template:ℕ)
 | gram (numerator denominator exponent direction:ℕ)
noncomputable def Zd5:Fb.Descriptor:= ⟨0,1,.square []⟩
noncomputable def Term.polynomial (κ:ℚ) (energy:Zhr) (templates:Array Fb.Descriptor)
   (families:Array (Matrix κ)) (directions:Array Direction):Term → Zhr
 | .scalar a e t=>scale ((a:ℚ)/2^e)
     ((templates.getD t Zd5).polynomial κ energy)
 | .gram a b e g=>
     let d:=directions.getD g ⟨0,#[]⟩
     scale ((a:ℚ)/((b:ℚ)*2^e))
       ((families.getD d.family (Matrix.zero κ)).gram d.vector)
abbrev Term.sound {n:ℕ} (c:Data n) (κ:ℚ) (energy:Zhr)
   (templates:Array Fb.Descriptor) (families:Array (Matrix κ))
   (directions:Array Direction) (hκ:c.K ≤ (κ:ℝ))
   (hE:eval c.raw energy ≤ 0) (hER:eval c.reflection.raw energy ≤ 0) (t:Term) :
   0 ≤ eval c.raw (t.polynomial κ energy templates families directions):=by
 cases t with
 | scalar a e t=>
   rw [Term.polynomial,eval_scale]
   exact mul_nonneg (by positivity) ((templates.getD t Zd5).sound c κ energy hκ hE hER)
 | gram a b e g=>
   rw [Term.polynomial,eval_scale]
   exact mul_nonneg (by positivity) (Matrix.Z4r c κ hκ _ _)
noncomputable def sumTerms (κ:ℚ) (energy:Zhr) (templates:Array Fb.Descriptor)
   (families:Array (Matrix κ)) (directions:Array Direction) (ts:List Term):Zhr:=
 Zj (ts.map (Term.polynomial κ energy templates families directions))
abbrev Zb6 {n:ℕ} (c:Data n) (κ:ℚ) (energy:Zhr)
   (templates:Array Fb.Descriptor) (families:Array (Matrix κ))
   (directions:Array Direction) (hκ:c.K ≤ (κ:ℝ))
   (hE:eval c.raw energy ≤ 0) (hER:eval c.reflection.raw energy ≤ 0) (ts:List Term) :
   0 ≤ eval c.raw (sumTerms κ energy templates families directions ts):=by
 rw [sumTerms,Z2x]
 have hall : ∀ t ∈ ts,0 ≤ eval c.raw (t.polynomial κ energy templates families directions):=
   fun t _=>t.sound c κ energy templates families directions hκ hE hER
 revert hall
 induction ts with
 | nil=>intro hall; simp
 | cons t ts ih=>
   intro hall
   have ht:=hall t (by simp)
   have hs:=ih (fun q hq=>hall q (by simp [hq]))
   simpa only [List.map_cons,List.sum_cons] using add_nonneg ht hs
end FD
namespace FF
open FD FV FU
noncomputable def a0:Array Zhr:= #[[([0],1)],[([1],1)],[([2],1)],[([3],1)],[([4],1)],[([5],1)],[([6],1)],[([7],1)],[([8],1)],[([9],1)],[([10],1)],[([11],1)],[([12],1)],[([13],1)],[([14],1)]]
noncomputable def a1:Array Zhr:= #[[([],1)],[([0],1)],[([1],1)],[([2],1)],[([3],1)],[([4],1)],[([5],1)],[([6],1)],[([7],1)],[([8],1)],[([9],1)],[([10],1)],[([11],1)],[([12],1)],[([13],1)],[([14],1)]]
noncomputable def a2:Array Zht:= #[⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨1,2,0⟩,⟨0,3,0⟩,⟨1,3,0⟩,⟨0,4,0⟩]
noncomputable def a3:Array Zht:= #[⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨1,2,0⟩,⟨0,3,0⟩]
noncomputable def a4:Array Zht:= #[⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨1,2,0⟩,⟨0,3,0⟩]
noncomputable def a5:Array Zht:= #[⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩]
noncomputable def a6:Array Zht:= #[⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨1,2,0⟩,⟨0,3,0⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,1⟩,⟨1,1,1⟩,⟨0,2,1⟩]
noncomputable def a7:Array Zhr:= #[[([0],1)],[([1],1)],[([2],1)],[([3],1)],[([4],1)],[([5],1)],[([6],1)],[([7],1)],[([8],1)],[([9],1)],[([10],1)],[([11],1)],[([12],1)],[([13],1)],[([14],1)],[([15],1)],[([16],1)],[([17],1)],[([18],1)],[([19],1)],[([20],1)],[([21],1)],[([22],1)],[([23],1)],[([24],1)],[([25],1)],[([26],1)],[([27],1)],[([28],1)]]
noncomputable def a8:Array Zht:= #[⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨0,2,0⟩,⟨0,2,0⟩,⟨0,2,0⟩,⟨0,2,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨1,0,1⟩,⟨1,0,1⟩,⟨1,0,1⟩,⟨1,0,1⟩]
noncomputable def a9:Array Zht:= #[⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨0,0,1⟩,⟨1,0,1⟩]
noncomputable def a10:Array Zht:= #[⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩]
noncomputable def a11:Array Zht:= #[⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩]
noncomputable def a12:Array Zht:= #[⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,1⟩]
noncomputable def a13:Array ℕ:=Array.ofFn (fun i:Fin 42=>i.val%6)
noncomputable def a14:Array Zhr:= #[[([],1)],[([],1)],[([],1)],[([],1)],[([],1)],[([],1)],[([1],1)],[([1],1)],[([1],1)],[([1],1)],[([1],1)],[([1],1)],[([2],1)],[([2],1)],[([2],1)],[([2],1)],[([2],1)],[([2],1)],[([3],1)],[([3],1)],[([3],1)],[([3],1)],[([3],1)],[([3],1)],[([4],1)],[([4],1)],[([4],1)],[([4],1)],[([4],1)],[([4],1)],[([11],1)],[([11],1)],[([11],1)],[([11],1)],[([11],1)],[([11],1)],[([13],1)],[([13],1)],[([13],1)],[([13],1)],[([13],1)],[([13],1)]]
noncomputable def a15:Array Zhr:= #[[([],1)],[([1],1)],[([2],1)],[([3],1)],[([4],1)],[([11],1)],[([13],1)]]
noncomputable def a16:Array Zht:= #[⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩]
noncomputable def a17:Array Zht:= #[⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]
noncomputable def a18:Array Zht:= #[⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩]
noncomputable def m0 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 19)) a0
noncomputable def m1 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 0)) a1
noncomputable def m2 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 1)) a1
noncomputable def m3 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 18)) a0
noncomputable def m4 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 3)) a1
noncomputable def m5 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 4)) a1
noncomputable def m6 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 5)) a1
noncomputable def m7 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 6)) a1
noncomputable def m8 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 7)) a1
noncomputable def m9 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 8)) a1
noncomputable def m10 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 9)) a1
noncomputable def m11 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 10)) a1
noncomputable def m12 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 11)) a1
noncomputable def m13 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 12)) a0
noncomputable def m14 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 13)) a0
noncomputable def m15 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 2 true)) a1
noncomputable def m16 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 2 false)) a1
noncomputable def m17 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 3 true)) a1
noncomputable def m18 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 3 false)) a1
noncomputable def m19 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 7 true)) a1
noncomputable def m20 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 7 false)) a1
noncomputable def m21 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 8 true)) a1
noncomputable def m22 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 8 false)) a1
noncomputable def m23 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 9 true)) a1
noncomputable def m24 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 9 false)) a1
noncomputable def m25 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 10 true)) a1
noncomputable def m26 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 10 false)) a1
noncomputable def m27 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 11 true)) a1
noncomputable def m28 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 11 false)) a1
noncomputable def m29 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 12 true)) a1
noncomputable def m30 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 12 false)) a1
noncomputable def m31 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 13 true)) a1
noncomputable def m32 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 13 false)) a1
noncomputable def m33 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 19)) (Matrix.point κ (.standard 0) a2)
noncomputable def m34 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 1)) (Matrix.point κ (.standard 0) a2)
noncomputable def m35 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 0)) (Matrix.point κ (.standard 0) a2)
noncomputable def m36 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 18)) (Matrix.point κ (.standard 0) a2)
noncomputable def m37 (κ:ℚ):Matrix κ:=Matrix.localize κ (.square [([0],1)]) (Matrix.point κ (.standard 0) a2)
noncomputable def m38 (κ:ℚ):Matrix κ:=Matrix.localize κ (.square [([1],1)]) (Matrix.point κ (.standard 0) a2)
noncomputable def m39 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.boundedProduct 0 false true)) (Matrix.point κ (.standard 0) a2)
noncomputable def m40 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 19)) (Matrix.point κ (.standard 1) a3)
noncomputable def m41 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 1)) (Matrix.point κ (.standard 1) a3)
noncomputable def m42 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 0)) (Matrix.point κ (.standard 1) a3)
noncomputable def m43 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 18)) (Matrix.point κ (.standard 1) a3)
noncomputable def m44 (κ:ℚ):Matrix κ:=Matrix.localize κ (.square [([0],1)]) (Matrix.point κ (.standard 1) a3)
noncomputable def m45 (κ:ℚ):Matrix κ:=Matrix.localize κ (.square [([1],1)]) (Matrix.point κ (.standard 1) a3)
noncomputable def m46 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.boundedProduct 0 false true)) (Matrix.point κ (.standard 1) a3)
noncomputable def m47 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 19)) (Matrix.point κ (.standard 2) a3)
noncomputable def m48 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 1)) (Matrix.point κ (.standard 2) a3)
noncomputable def m49 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 0)) (Matrix.point κ (.standard 2) a3)
noncomputable def m50 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 18)) (Matrix.point κ (.standard 2) a3)
noncomputable def m51 (κ:ℚ):Matrix κ:=Matrix.localize κ (.square [([0],1)]) (Matrix.point κ (.standard 2) a3)
noncomputable def m52 (κ:ℚ):Matrix κ:=Matrix.localize κ (.square [([1],1)]) (Matrix.point κ (.standard 2) a3)
noncomputable def m53 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.boundedProduct 0 false true)) (Matrix.point κ (.standard 2) a3)
noncomputable def m54 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 19)) (Matrix.point κ (.standard 3) a3)
noncomputable def m55 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 1)) (Matrix.point κ (.standard 3) a3)
noncomputable def m56 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 0)) (Matrix.point κ (.standard 3) a3)
noncomputable def m57 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 18)) (Matrix.point κ (.standard 3) a3)
noncomputable def m58 (κ:ℚ):Matrix κ:=Matrix.localize κ (.square [([0],1)]) (Matrix.point κ (.standard 3) a3)
noncomputable def m59 (κ:ℚ):Matrix κ:=Matrix.localize κ (.square [([1],1)]) (Matrix.point κ (.standard 3) a3)
noncomputable def m60 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.boundedProduct 0 false true)) (Matrix.point κ (.standard 3) a3)
noncomputable def m61 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 19)) (Matrix.point κ (.standard 4) a3)
noncomputable def m62 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 1)) (Matrix.point κ (.standard 4) a3)
noncomputable def m63 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 0)) (Matrix.point κ (.standard 4) a3)
noncomputable def m64 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 18)) (Matrix.point κ (.standard 4) a3)
noncomputable def m65 (κ:ℚ):Matrix κ:=Matrix.localize κ (.square [([0],1)]) (Matrix.point κ (.standard 4) a3)
noncomputable def m66 (κ:ℚ):Matrix κ:=Matrix.localize κ (.square [([1],1)]) (Matrix.point κ (.standard 4) a3)
noncomputable def m67 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.boundedProduct 0 false true)) (Matrix.point κ (.standard 4) a3)
noncomputable def m68 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 19)) (Matrix.point κ (.standard 5) a3)
noncomputable def m69 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 1)) (Matrix.point κ (.standard 5) a3)
noncomputable def m70 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 0)) (Matrix.point κ (.standard 5) a3)
noncomputable def m71 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 18)) (Matrix.point κ (.standard 5) a3)
noncomputable def m72 (κ:ℚ):Matrix κ:=Matrix.localize κ (.square [([0],1)]) (Matrix.point κ (.standard 5) a3)
noncomputable def m73 (κ:ℚ):Matrix κ:=Matrix.localize κ (.square [([1],1)]) (Matrix.point κ (.standard 5) a3)
noncomputable def m74 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.boundedProduct 0 false true)) (Matrix.point κ (.standard 5) a3)
noncomputable def m75 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 19)) (Matrix.point κ (.standard 6) a4)
noncomputable def m76 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 1)) (Matrix.point κ (.standard 6) a4)
noncomputable def m77 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 0)) (Matrix.point κ (.standard 6) a4)
noncomputable def m78 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 18)) (Matrix.point κ (.standard 6) a4)
noncomputable def m79 (κ:ℚ):Matrix κ:=Matrix.localize κ (.square [([0],1)]) (Matrix.point κ (.standard 6) a4)
noncomputable def m80 (κ:ℚ):Matrix κ:=Matrix.localize κ (.square [([1],1)]) (Matrix.point κ (.standard 6) a4)
noncomputable def m81 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.boundedProduct 0 false true)) (Matrix.point κ (.standard 6) a4)
noncomputable def m82 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 19)) (Matrix.covariance κ (.standard 6) a4)
noncomputable def m83 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 1)) (Matrix.covariance κ (.standard 6) a4)
noncomputable def m84 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 0)) (Matrix.covariance κ (.standard 6) a4)
noncomputable def m85 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 19)) (Matrix.covariance κ (.mul (.standard 6) (.standard 6)) a5)
noncomputable def m86 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 1)) (Matrix.covariance κ (.mul (.standard 6) (.standard 6)) a5)
noncomputable def m87 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 0)) (Matrix.covariance κ (.mul (.standard 6) (.standard 6)) a5)
noncomputable def m88 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 19)) (Matrix.covariance κ (.mul (.standard 1) (.standard 6)) a5)
noncomputable def m89 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 1)) (Matrix.covariance κ (.mul (.standard 1) (.standard 6)) a5)
noncomputable def m90 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 0)) (Matrix.covariance κ (.mul (.standard 1) (.standard 6)) a5)
noncomputable def m91 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 19)) (Matrix.covariance κ (.mul (.standard 6) (.standard 2)) a5)
noncomputable def m92 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 1)) (Matrix.covariance κ (.mul (.standard 6) (.standard 2)) a5)
noncomputable def m93 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 0)) (Matrix.covariance κ (.mul (.standard 6) (.standard 2)) a5)
noncomputable def m94 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 19)) (Matrix.covariance κ (.mul (.standard 6) (.standard 3)) a5)
noncomputable def m95 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 1)) (Matrix.covariance κ (.mul (.standard 6) (.standard 3)) a5)
noncomputable def m96 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 0)) (Matrix.covariance κ (.mul (.standard 6) (.standard 3)) a5)
noncomputable def m97 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 19)) (Matrix.covariance κ (.mul (.standard 6) (.standard 4)) a5)
noncomputable def m98 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 1)) (Matrix.covariance κ (.mul (.standard 6) (.standard 4)) a5)
noncomputable def m99 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 0)) (Matrix.covariance κ (.mul (.standard 6) (.standard 4)) a5)
noncomputable def m100 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 19)) (Matrix.covariance κ (.mul (.standard 6) (.standard 5)) a5)
noncomputable def m101 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 1)) (Matrix.covariance κ (.mul (.standard 6) (.standard 5)) a5)
noncomputable def m102 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 0)) (Matrix.covariance κ (.mul (.standard 6) (.standard 5)) a5)
noncomputable def m103 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.l1)) a1
noncomputable def m104 (κ:ℚ):Matrix κ:=Matrix.point κ (.standard 0) a6
noncomputable def m105 (κ:ℚ):Matrix κ:=Matrix.point κ (.standard 7) a6
noncomputable def m106 (κ:ℚ):Matrix κ:=Matrix.covariance κ (.standard 7) a6
noncomputable def m107 (κ:ℚ):Matrix κ:=Matrix.point κ (.standard 8) a6
noncomputable def m108 (κ:ℚ):Matrix κ:=Matrix.covariance κ (.standard 8) a6
noncomputable def m109 (κ:ℚ):Matrix κ:=Matrix.point κ (.standard 9) a6
noncomputable def m110 (κ:ℚ):Matrix κ:=Matrix.point κ (.standard 10) a6
noncomputable def m111 (κ:ℚ):Matrix κ:=Matrix.point κ (.standard 2) a6
noncomputable def m112 (κ:ℚ):Matrix κ:=Matrix.point κ (.standard 3) a6
noncomputable def m113 (κ:ℚ):Matrix κ:=Matrix.point κ (.standard 6) a6
noncomputable def m114 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 19)) a7
noncomputable def m115 (κ:ℚ):Matrix κ:=Matrix.pair κ (.standard 0) a8 a9
noncomputable def m116 (κ:ℚ):Matrix κ:=Matrix.pair κ (.standard 10) a10 a11
noncomputable def m117 (κ:ℚ):Matrix κ:=Matrix.pair κ (.standard 11) a10 a11
noncomputable def m118 (κ:ℚ):Matrix κ:=Matrix.pair κ (.standard 12) a10 a11
noncomputable def m119 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 1)) (m106 κ)
noncomputable def m120 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 0)) (m106 κ)
noncomputable def m121 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 2)) (m106 κ)
noncomputable def m122 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 1)) (m108 κ)
noncomputable def m123 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 0)) (m108 κ)
noncomputable def m124 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 2)) (m108 κ)
noncomputable def m125 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 1)) (m115 κ)
noncomputable def m126 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 0)) (m115 κ)
noncomputable def m127 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 2)) (m115 κ)
noncomputable def m128 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 1)) (m116 κ)
noncomputable def m129 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 0)) (m116 κ)
noncomputable def m130 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 2)) (m116 κ)
noncomputable def m131 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 1)) (m117 κ)
noncomputable def m132 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 0)) (m117 κ)
noncomputable def m133 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 2)) (m117 κ)
noncomputable def m134 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 1)) (m118 κ)
noncomputable def m135 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 0)) (m118 κ)
noncomputable def m136 (κ:ℚ):Matrix κ:=Matrix.localize κ (.leaf (.linear 2)) (m118 κ)
noncomputable def m137 (κ:ℚ):Matrix κ:=FD.Matrix.diagonal κ (Matrix.pullback κ (Matrix.point κ (.standard 0) a12) a13) a14
noncomputable def m138 (κ:ℚ):Matrix κ:=FD.Matrix.diagonal κ (Matrix.pullback κ (Matrix.point κ (.standard 7) a12) a13) a14
noncomputable def m139 (κ:ℚ):Matrix κ:=FD.Matrix.diagonal κ (Matrix.pullback κ (Matrix.point κ (.standard 8) a12) a13) a14
noncomputable def m140 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 19)) a15
noncomputable def m141 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 0)) a15
noncomputable def m142 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 1)) a15
noncomputable def m143 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 2)) a15
noncomputable def m144 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 3)) a15
noncomputable def m145 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 4)) a15
noncomputable def m146 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 5)) a15
noncomputable def m147 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 6)) a15
noncomputable def m148 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 11)) a15
noncomputable def m149 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 17)) a15
noncomputable def m150 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 14)) a15
noncomputable def m151 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 15)) a15
noncomputable def m152 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 16)) a15
noncomputable def m153 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 14 false)) a15
noncomputable def m154 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 14 true)) a15
noncomputable def m155 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 15 false)) a15
noncomputable def m156 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 15 true)) a15
noncomputable def m157 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 16 false)) a15
noncomputable def m158 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 16 true)) a15
noncomputable def m159 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 17 false)) a15
noncomputable def m160 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 17 true)) a15
noncomputable def m161 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 18 false)) a15
noncomputable def m162 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 18 true)) a15
noncomputable def m163 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 19 false)) a15
noncomputable def m164 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 19 true)) a15
noncomputable def m165 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 20 false)) a15
noncomputable def m166 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 20 true)) a15
noncomputable def m167 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 21 false)) a15
noncomputable def m168 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 21 true)) a15
noncomputable def m169 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 22 false)) a15
noncomputable def m170 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 22 true)) a15
noncomputable def m171 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 23 false)) a15
noncomputable def m172 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 23 true)) a15
noncomputable def m173 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 24 false)) a15
noncomputable def m174 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 24 true)) a15
noncomputable def m175 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 25 false)) a15
noncomputable def m176 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 25 true)) a15
noncomputable def m177 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 26 false)) a15
noncomputable def m178 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 26 true)) a15
noncomputable def m179 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 27 false)) a15
noncomputable def m180 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.rawBound 27 true)) a15
noncomputable def m181 (κ:ℚ):Matrix κ:=Matrix.triple κ 0 a16 a17 a18
noncomputable def m182 (κ:ℚ):Matrix κ:=Matrix.triple κ 1 a16 a17 a18
noncomputable def m183 (κ:ℚ):Matrix κ:=Matrix.triple κ 2 a16 a17 a18
noncomputable def families (κ:ℚ):Array (Matrix κ):= #[m0 κ,m1 κ,m2 κ,m3 κ,m4 κ,m5 κ,m6 κ,m7 κ,m8 κ,m9 κ,m10 κ,m11 κ,m12 κ,m13 κ,m14 κ,m15 κ,m16 κ,m17 κ,m18 κ,m19 κ,m20 κ,m21 κ,m22 κ,m23 κ,m24 κ,m25 κ,m26 κ,m27 κ,m28 κ,m29 κ,m30 κ,m31 κ,m32 κ,m33 κ,m34 κ,m35 κ,m36 κ,m37 κ,m38 κ,m39 κ,m40 κ,m41 κ,m42 κ,m43 κ,m44 κ,m45 κ,m46 κ,m47 κ,m48 κ,m49 κ,m50 κ,m51 κ,m52 κ,m53 κ,m54 κ,m55 κ,m56 κ,m57 κ,m58 κ,m59 κ,m60 κ,m61 κ,m62 κ,m63 κ,m64 κ,m65 κ,m66 κ,m67 κ,m68 κ,m69 κ,m70 κ,m71 κ,m72 κ,m73 κ,m74 κ,m75 κ,m76 κ,m77 κ,m78 κ,m79 κ,m80 κ,m81 κ,m82 κ,m83 κ,m84 κ,m85 κ,m86 κ,m87 κ,m88 κ,m89 κ,m90 κ,m91 κ,m92 κ,m93 κ,m94 κ,m95 κ,m96 κ,m97 κ,m98 κ,m99 κ,m100 κ,m101 κ,m102 κ,m103 κ,m104 κ,m105 κ,m106 κ,m107 κ,m108 κ,m109 κ,m110 κ,m111 κ,m112 κ,m113 κ,m114 κ,m115 κ,m116 κ,m117 κ,m118 κ,m119 κ,m120 κ,m121 κ,m122 κ,m123 κ,m124 κ,m125 κ,m126 κ,m127 κ,m128 κ,m129 κ,m130 κ,m131 κ,m132 κ,m133 κ,m134 κ,m135 κ,m136 κ,m137 κ,m138 κ,m139 κ,m140 κ,m141 κ,m142 κ,m143 κ,m144 κ,m145 κ,m146 κ,m147 κ,m148 κ,m149 κ,m141 κ,m150 κ,m151 κ,m152 κ,m153 κ,m154 κ,m155 κ,m156 κ,m157 κ,m158 κ,m159 κ,m160 κ,m161 κ,m162 κ,m163 κ,m164 κ,m165 κ,m166 κ,m167 κ,m168 κ,m169 κ,m170 κ,m171 κ,m172 κ,m173 κ,m174 κ,m175 κ,m176 κ,m177 κ,m178 κ,m179 κ,m180 κ,m181 κ,m182 κ,m183 κ]
end FF
namespace FD
noncomputable def readTerm:List ℕ → Term × List ℕ
 | tag::a::e::xs=>
     if tag%2=0 then (.scalar a (tag/2) e,xs)
     else match xs with
       | f::ys=>(.gram a (tag/2) e f,ys)
       | []=>(.scalar 0 0 0,[])
 | _=>(.scalar 0 0 0,[])
noncomputable def readTerms:ℕ → List ℕ → List Term
 | 0,_=> []
 | n+1,xs=>let t:=readTerm xs; t.1::readTerms n t.2
noncomputable def decodeTerms (ws:Array ℕ):List Term:=
 match decodeWords ws with
 | n::xs=>readTerms n xs
 | []=> []
noncomputable def Z8t:List ℕ → Direction × List ℕ
 | f::k::xs=>(⟨f,((xs.take k).map signed).toArray⟩,xs.drop k)
 | _=>(⟨0,#[]⟩,[])
noncomputable def Z8u:ℕ → List ℕ → List Direction
 | 0,_=> []
 | n+1,xs=>let d:=Z8t xs; d.1::Z8u n d.2
noncomputable def Z1v (ws:Array ℕ):Array Direction:=
 match decodeWords ws with
 | n::xs=>(Z8u n xs).toArray
 | []=> #[]
end FD
namespace FE
open FD Fb
noncomputable def t0:NN:=(.leaf (.atomicSquare 2))
noncomputable def t1:NN:=(.leaf (.atomicSquare 3))
noncomputable def t2:NN:=(.leaf (.boundedProduct 10 false false))
noncomputable def t3:NN:=(.leaf (.boundedProduct 10 false true))
noncomputable def t4:NN:=(.leaf (.boundedProduct 11 false false))
noncomputable def t5:NN:=(.leaf (.boundedProduct 11 false true))
noncomputable def t6:NN:=(.leaf (.boundedProduct 12 false true))
noncomputable def t7:NN:=(.leaf (.boundedProduct 12 true false))
noncomputable def t8:NN:=(.leaf (.boundedProduct 12 true true))
noncomputable def t9:NN:=(.leaf (.boundedProduct 13 true false))
noncomputable def t10:NN:=(.leaf (.boundedProduct 13 true true))
noncomputable def t11:NN:=(.leaf (.boundedProduct 2 false false))
noncomputable def t12:NN:=(.leaf (.boundedProduct 2 false true))
noncomputable def t13:NN:=(.leaf (.boundedProduct 3 false true))
noncomputable def t14:NN:=(.leaf (.boundedProduct 3 true false))
noncomputable def t15:NN:=(.leaf (.boundedProduct 3 true true))
noncomputable def t16:NN:=(.leaf (.boundedProduct 7 false true))
noncomputable def t17:NN:=(.leaf (.boundedProduct 7 true false))
noncomputable def t18:NN:=(.leaf (.boundedProduct 7 true true))
noncomputable def t19:NN:=(.leaf (.boundedProduct 8 false true))
noncomputable def t20:NN:=(.leaf (.boundedProduct 8 true false))
noncomputable def t21:NN:=(.leaf (.boundedProduct 8 true true))
noncomputable def t22:NN:=(.leaf (.boundedProduct 9 false true))
noncomputable def t23:NN:=(.leaf (.boundedProduct 9 true false))
noncomputable def t24:NN:=(.leaf (.boundedProduct 9 true true))
noncomputable def t25:NN:=(.leaf (.fifth))
noncomputable def t26:NN:=(.leaf (.linear 0))
noncomputable def t27:NN:=(.leaf (.linear 1))
noncomputable def t28:NN:=(.leaf (.linear 10))
noncomputable def t29:NN:=(.leaf (.linear 11))
noncomputable def t30:NN:=(.leaf (.linear 14))
noncomputable def t31:NN:=(.leaf (.linear 15))
noncomputable def t32:NN:=(.leaf (.linear 16))
noncomputable def t33:NN:=(.leaf (.linear 18))
noncomputable def t34:NN:=(.leaf (.linear 2))
noncomputable def t35:NN:=(.leaf (.linear 3))
noncomputable def t36:NN:=(.leaf (.linear 4))
noncomputable def t37:NN:=(.leaf (.linear 5))
noncomputable def t38:NN:=(.leaf (.linear 6))
noncomputable def t39:NN:=(.leaf (.linear 7))
noncomputable def t40:NN:=(.leaf (.linear 8))
noncomputable def t41:NN:=(.leaf (.linear 9))
noncomputable def t42:NN:=(.leaf (.nonpositiveEnergy))
noncomputable def t43:NN:=(.leaf (.oddCube 0))
noncomputable def t44:NN:=(.leaf (.oddCube 1))
noncomputable def t45:NN:=(.leaf (.oddCube 4))
noncomputable def t46:NN:=(.leaf (.oddCube 5))
noncomputable def t47:NN:=(.leaf (.oddSign 0))
noncomputable def t48:NN:=(.leaf (.oddSign 1))
noncomputable def t49:NN:=(.leaf (.oddSign 2))
noncomputable def t50:NN:=(.leaf (.rawBound 10 false))
noncomputable def t51:NN:=(.leaf (.rawBound 10 true))
noncomputable def t52:NN:=(.leaf (.rawBound 11 false))
noncomputable def t53:NN:=(.leaf (.rawBound 11 true))
noncomputable def t54:NN:=(.leaf (.rawBound 13 false))
noncomputable def t55:NN:=(.leaf (.rawBound 13 true))
noncomputable def t56:NN:=(.leaf (.rawBound 14 true))
noncomputable def t57:NN:=(.leaf (.rawBound 15 false))
noncomputable def t58:NN:=(.leaf (.rawBound 15 true))
noncomputable def t59:NN:=(.leaf (.rawBound 16 false))
noncomputable def t60:NN:=(.leaf (.rawBound 17 false))
noncomputable def t61:NN:=(.leaf (.rawBound 17 true))
noncomputable def t62:NN:=(.leaf (.rawBound 19 true))
noncomputable def t63:NN:=(.leaf (.rawBound 2 false))
noncomputable def t64:NN:=(.leaf (.rawBound 2 true))
noncomputable def t65:NN:=(.leaf (.rawBound 21 true))
noncomputable def t66:NN:=(.leaf (.rawBound 23 false))
noncomputable def t67:NN:=(.leaf (.rawBound 23 true))
noncomputable def t68:NN:=(.leaf (.rawBound 24 false))
noncomputable def t69:NN:=(.leaf (.rawBound 25 false))
noncomputable def t70:NN:=(.leaf (.rawBound 25 true))
noncomputable def t71:NN:=(.leaf (.rawBound 27 false))
noncomputable def t72:NN:=(.leaf (.rawBound 27 true))
noncomputable def t73:NN:=(.leaf (.rawBound 9 false))
noncomputable def t74:NN:=(.leaf (.refinedLeading))
noncomputable def t75:NN:=(.leaf (.third))
noncomputable def templates:Array Descriptor:= #[⟨1,1,(.mul t35 t37)⟩,⟨1,1,(.mul t36 t37)⟩,⟨1,1,(.mul (.mul t26 t35) t37)⟩,⟨1,1,(.mul (.mul t26 t36) t36)⟩,⟨1,1,(.mul (.mul t27 t35) t29)⟩,⟨1,1,(.mul (.mul t27 t36) t37)⟩,⟨4,1,(.mul (.mul t33 t33) t37)⟩,⟨2,1,(.mul (.mul t33 t35) t37)⟩,⟨2,1,(.mul (.mul t33 t29) t29)⟩,⟨1,1,(.mul (.mul t35 t35) t37)⟩,⟨1,1,(.mul (.mul t35 t35) t38)⟩,⟨1,1,(.mul (.mul t35 t36) t36)⟩,⟨1,1,(.mul (.mul t35 t36) t38)⟩,⟨1,1,(.mul (.mul t36 t37) t38)⟩,⟨4,1,t43⟩,⟨64,1,(.leaf (.oddCube 3))⟩,⟨32,1,(.mul t45 t33)⟩,⟨8,1,(.mul t46 t33)⟩,⟨1,1,(.leaf (.oddCube 6))⟩,⟨64,1,t48⟩,⟨128,1,(.mul t48 t33)⟩,⟨256,1,t49⟩,⟨256,1,(.mul t49 t38)⟩,⟨32,1,(.mul (.leaf (.l1)) t33)⟩,⟨16,1,(.mul (.leaf (.l1)) t35)⟩,⟨5760,1,(.leaf (.knownLeading))⟩,⟨128,1,(.mul t74 t33)⟩,⟨64,1,(.mul t74 t35)⟩,⟨64,1,(.mul t74 t51)⟩,⟨64,1,(.mul t74 t52)⟩,⟨1,1,(.mul t75 t41)⟩,⟨1,1,(.mul t75 t28)⟩,⟨1,1,(.mul t75 t51)⟩,⟨2,1,(.mul t25 t33)⟩,⟨1,1,(.mul t25 t37)⟩,⟨1,1,(.mul t25 t39)⟩,⟨1,1,(.mul t25 t41)⟩,⟨1,1,(.mul t25 t52)⟩,⟨1,1,(.mul t11 t41)⟩,⟨1,1,(.mul t11 t28)⟩,⟨1,1,(.mul t15 t41)⟩,⟨1,1,(.mul t13 (.leaf (.rawBound 8 true)))⟩,⟨1,1,(.mul t13 t73)⟩,⟨1,1,(.mul t14 t28)⟩,⟨1,1,(.mul t18 t26)⟩,⟨2,1,(.mul t18 t33)⟩,⟨1,1,(.mul t18 t40)⟩,⟨1,1,(.mul t18 t41)⟩,⟨1,1,(.mul t18 t63)⟩,⟨1,1,(.mul t18 t50)⟩,⟨1,1,(.mul t18 t52)⟩,⟨1,1,(.mul t17 t28)⟩,⟨1,1,(.mul t21 t40)⟩,⟨1,1,(.mul t21 t41)⟩,⟨1,1,(.mul t21 t64)⟩,⟨1,1,(.mul t19 (.leaf (.rawBound 9 true)))⟩,⟨1,1,(.mul t21 t52)⟩,⟨1,1,(.mul t20 t29)⟩,⟨1,1,(.mul t20 t51)⟩,⟨1,1,(.mul t20 t53)⟩,⟨1,1,(.mul t24 t28)⟩,⟨1,1,(.mul t24 t29)⟩,⟨1,1,(.mul t22 t73)⟩,⟨1,1,(.mul t22 (.leaf (.rawBound 12 false)))⟩,⟨1,1,(.mul t23 t41)⟩,⟨1,1,(.mul t23 t51)⟩,⟨1,1,(.mul t23 t53)⟩,⟨1,1,(.mul t3 t41)⟩,⟨1,1,(.mul t3 t28)⟩,⟨1,1,(.mul t4 t41)⟩,⟨1,1,(.mul t4 t28)⟩,⟨1,1,(.mul t8 t28)⟩,⟨1,1,(.mul t6 t54)⟩,⟨2,1,(.mul t7 t33)⟩,⟨1,1,(.mul t7 t40)⟩,⟨2,1,(.mul t9 t33)⟩,⟨1,1,(.mul t9 t41)⟩,⟨1,1,(.mul t9 t28)⟩,⟨1,1,(.mul t9 t64)⟩,⟨1,1,(.mul t9 t53)⟩,⟨8,1,(.mul t29 t34)⟩,⟨1,1,(.mul t30 t37)⟩,⟨2,1,(.mul t32 t38)⟩,⟨1,1,(.mul t57 t36)⟩,⟨2,1,(.mul t57 t32)⟩,⟨8,1,(.mul t58 t34)⟩,⟨1,1,(.mul t58 t37)⟩,⟨8,1,(.mul t65 t34)⟩,⟨2,1,(.mul t65 t32)⟩,⟨1,1,(.mul t66 t36)⟩,⟨1,1,(.mul t66 t37)⟩,⟨1,1,(.mul t67 t30)⟩,⟨2,1,(.mul t67 t32)⟩,⟨1,1,(.mul t68 t59)⟩,⟨1,1,(.mul t68 (.leaf (.rawBound 22 true)))⟩,⟨1,1,(.mul t71 t29)⟩,⟨8,1,(.mul t72 t34)⟩,⟨8,1,(.mul (.mul t29 t34) t27)⟩,⟨1,1,(.mul (.mul t30 t29) t27)⟩,⟨2,1,(.mul (.mul t31 t30) t27)⟩,⟨2,1,(.mul (.mul t31 t30) t26)⟩,⟨2,1,(.mul (.mul t32 t38) t27)⟩,⟨2,1,(.mul (.mul t32 t38) t26)⟩,⟨2,1,(.mul (.mul t32 t29) t26)⟩,⟨4,1,(.mul (.mul t32 t31) t27)⟩,⟨8,1,(.mul (.mul t57 t34) t27)⟩,⟨8,1,(.mul (.mul t58 t34) t26)⟩,⟨1,1,(.mul (.mul t58 t35) t27)⟩,⟨1,1,(.mul (.mul t58 t35) t26)⟩,⟨1,1,(.mul (.mul t59 t56) t26)⟩,⟨8,1,(.mul (.mul t66 t34) t27)⟩,⟨8,1,(.mul (.mul t66 t34) t26)⟩,⟨1,1,(.mul (.mul t67 t35) t26)⟩,⟨1,1,(.mul (.mul t67 t30) t26)⟩,⟨2,1,(.mul (.mul t67 t32) t27)⟩,⟨4,1,(.mul t1 t27)⟩,⟨4,1,(.mul t1 t26)⟩,⟨1024000000000000000,1,(.mul t42 t37)⟩,⟨1024000000000000000,1,(.mul t42 t38)⟩,⟨1024000000000000000,1,(.mul t42 t57)⟩,⟨1024000000000000000,1,(.mul t42 t58)⟩,⟨1,1,(.mul (.mul t26 t26) t37)⟩,⟨2,1,(.mul (.mul t26 t34) t36)⟩,⟨1,1,(.mul (.mul t35 t36) t37)⟩,⟨1,1,(.mul (.mul t36 t36) t36)⟩,⟨1,1,(.mul (.mul t36 t37) t37)⟩,⟨1,1,(.mul (.mul t36 t37) t29)⟩,⟨1,1,(.mul (.mul t36 t38) t38)⟩,⟨1,1,(.mul (.mul t37 t37) t37)⟩,⟨1,1,(.mul (.mul t37 t29) t29)⟩,⟨1,1,(.mul (.mul t38 t29) t29)⟩,⟨4,1,(.mul t43 t35)⟩,⟨16,1,t44⟩,⟨32,1,(.mul t44 t34)⟩,⟨128,1,(.mul (.leaf (.oddCube 3)) t34)⟩,⟨2,1,(.mul (.leaf (.oddCube 6)) t34)⟩,⟨4,1,(.mul t47 t26)⟩,⟨1,1,(.mul (.leaf (.first)) t28)⟩,⟨64,1,(.mul t74 t37)⟩,⟨1,1,(.mul t75 t52)⟩,⟨1,1,(.mul t25 t28)⟩,⟨1,1,(.mul t12 t36)⟩,⟨1,1,(.mul t12 t37)⟩,⟨1,1,(.mul t14 t53)⟩,⟨1,1,(.mul t18 t28)⟩,⟨1,1,(.mul t16 t54)⟩,⟨1,1,(.mul t21 t28)⟩,⟨1,1,(.mul t24 t50)⟩,⟨1,1,(.mul t24 t53)⟩,⟨1,1,(.mul t23 t40)⟩,⟨1,1,(.mul t3 t37)⟩,⟨1,1,(.mul t5 t36)⟩,⟨1,1,(.mul t5 t37)⟩,⟨1,1,(.mul t7 t28)⟩,⟨1,1,(.mul t10 t37)⟩,⟨1,1,(.mul t10 t29)⟩,⟨1,1,(.mul t10 t64)⟩,⟨1,1,(.mul t9 t40)⟩,⟨1,1,(.mul t9 t51)⟩,⟨2,1,(.mul t31 t37)⟩,⟨2,1,(.mul t32 t36)⟩,⟨4,1,(.mul t32 t31)⟩,⟨1,1,(.mul t61 t37)⟩,⟨2,1,(.mul t61 t31)⟩,⟨1,1,(.mul t61 t60)⟩,⟨1,1,(.mul t67 t36)⟩,⟨1,1,(.mul t67 t61)⟩,⟨1,1,(.mul t68 (.leaf (.rawBound 14 false)))⟩,⟨1,1,(.mul (.leaf (.rawBound 24 true)) t68)⟩,⟨4,1,t1⟩,⟨2,1,(.mul (.mul t31 t38) t26)⟩,⟨2,1,(.mul (.mul t32 t26) t26)⟩,⟨2,1,(.mul (.mul t32 t35) t27)⟩,⟨2,1,(.mul (.mul t32 t35) t26)⟩,⟨2,1,(.mul (.mul t32 t29) t27)⟩,⟨4,1,(.mul (.mul t32 t31) t26)⟩,⟨2,1,(.mul (.mul t57 t32) t26)⟩,⟨2,1,(.mul (.mul t58 t32) t27)⟩,⟨2,1,(.mul (.mul t65 t32) t27)⟩,⟨2,1,(.mul (.mul t67 t32) t26)⟩,⟨1,1,(.mul (.mul t67 t58) t27)⟩,⟨1,1,(.mul (.mul t67 t67) t26)⟩,⟨1,1,(.mul t26 t36)⟩,⟨1,1,(.mul t35 t36)⟩,⟨2,1,(.mul (.mul t26 t26) t34)⟩,⟨2,1,(.mul (.mul t26 t34) t38)⟩,⟨1,1,(.mul (.mul t26 t37) t38)⟩,⟨2,1,(.mul (.mul t27 t34) t37)⟩,⟨1,1,(.mul (.mul t27 t35) t36)⟩,⟨1,1,(.mul (.mul t27 t36) t36)⟩,⟨2,1,(.mul (.mul t34 t35) t37)⟩,⟨2,1,(.mul (.mul t34 t35) t29)⟩,⟨2,1,(.mul (.mul t34 t36) t37)⟩,⟨2,1,(.mul (.mul t34 t37) t29)⟩,⟨1,1,(.mul (.mul t35 t37) t29)⟩,⟨1,1,(.mul (.mul t36 t36) t38)⟩,⟨4,1,(.mul t43 t27)⟩,⟨4,1,(.mul t43 t38)⟩,⟨16,1,(.mul t44 t35)⟩,⟨1,1,(.mul (.leaf (.oddCube 2)) t35)⟩,⟨128,1,(.mul t48 t34)⟩,⟨64,1,(.mul t74 t36)⟩,⟨1,1,(.mul t12 t28)⟩,⟨1,1,(.mul (.leaf (.boundedProduct 2 true true)) t28)⟩,⟨1,1,(.mul t15 t28)⟩,⟨1,1,(.mul t17 t36)⟩,⟨1,1,(.mul t20 t36)⟩,⟨1,1,(.mul t20 t28)⟩,⟨1,1,(.mul t23 t36)⟩,⟨1,1,(.mul t2 t36)⟩,⟨1,1,(.mul t4 t36)⟩,⟨1,1,(.mul t8 t36)⟩,⟨1,1,(.mul t8 t53)⟩,⟨1,1,(.mul t10 t28)⟩,⟨1,1,(.mul t9 t36)⟩,⟨1,1,(.mul t30 t36)⟩,⟨1,1,(.mul t57 t37)⟩,⟨1,1,(.mul t58 t36)⟩,⟨1,1,(.mul t61 t36)⟩,⟨2,1,(.mul t61 t32)⟩,⟨1,1,(.mul t62 t29)⟩,⟨1,1,(.mul t66 t61)⟩,⟨1,1,(.mul t67 t37)⟩,⟨4,1,t0⟩,⟨1,1,(.mul (.mul (.leaf (.linear 17)) t36) t26)⟩,⟨4,1,(.mul (.mul t31 t34) t26)⟩,⟨2,1,(.mul (.mul t57 t32) t27)⟩,⟨1,1,(.mul (.mul t66 t58) t26)⟩,⟨4,1,(.mul t0 t27)⟩,⟨4,1,(.mul t0 t26)⟩,⟨2,1,(.mul t34 t37)⟩,⟨1,1,(.mul (.mul t26 t26) t36)⟩,⟨1,1,(.mul (.mul t26 t26) t38)⟩,⟨1,1,(.mul (.mul t26 t35) t36)⟩,⟨1,1,(.mul (.mul t26 t37) t29)⟩,⟨2,1,(.mul (.mul t27 t34) t36)⟩,⟨2,1,(.mul (.mul t34 t35) t35)⟩,⟨1,1,(.mul (.mul t35 t35) t29)⟩,⟨32,1,(.mul t45 t34)⟩,⟨4,1,t47⟩,⟨4,1,(.mul t47 t27)⟩,⟨64,1,(.mul t74 t53)⟩,⟨1,1,(.mul t75 t53)⟩,⟨1,1,(.mul t25 t53)⟩,⟨1,1,(.mul t15 t36)⟩,⟨1,1,(.mul t18 t53)⟩,⟨1,1,(.mul t21 t36)⟩,⟨1,1,(.mul t24 t35)⟩,⟨1,1,(.mul t24 t36)⟩,⟨1,1,(.mul t24 t63)⟩,⟨1,1,(.mul t2 t28)⟩,⟨2,1,(.mul t32 t35)⟩,⟨1,1,(.mul t61 t29)⟩,⟨1,1,(.mul t61 t30)⟩,⟨1,1,(.mul t61 t58)⟩,⟨1,1,(.mul (.leaf (.rawBound 21 false)) t36)⟩,⟨2,1,(.mul (.mul t65 t32) t26)⟩,⟨1,1,(.mul (.mul t26 t26) t26)⟩,⟨1,1,(.mul (.mul t26 t36) t37)⟩,⟨2,1,(.mul (.mul t34 t29) t29)⟩,⟨16,1,(.mul t45 t35)⟩,⟨8,1,(.mul t46 t34)⟩,⟨4,1,(.mul t46 t35)⟩,⟨4,1,(.mul t47 t35)⟩,⟨64,1,(.mul t48 t38)⟩,⟨64,1,(.mul t74 t28)⟩,⟨64,1,(.mul t74 t29)⟩,⟨64,1,(.mul t74 t63)⟩,⟨1,1,(.mul t75 t26)⟩,⟨1,1,(.mul t75 t37)⟩,⟨2,1,(.mul t25 t34)⟩,⟨1,1,(.mul t15 t52)⟩,⟨1,1,(.mul t16 t73)⟩,⟨1,1,(.mul t16 t55)⟩,⟨1,1,(.mul t19 t54)⟩,⟨1,1,(.mul t24 t52)⟩,⟨1,1,(.mul t3 t36)⟩,⟨1,1,(.mul (.leaf (.boundedProduct 11 true true)) t73)⟩,⟨1,1,(.mul t4 t51)⟩,⟨1,1,(.mul t8 t52)⟩,⟨1,1,(.mul t10 t27)⟩,⟨1,1,(.mul t10 t35)⟩,⟨1,1,(.mul t10 t40)⟩,⟨1,1,(.mul t10 t63)⟩,⟨1,1,(.mul t10 t50)⟩,⟨1,1,(.mul t10 t52)⟩,⟨1,1,(.mul t58 t58)⟩,⟨2,1,(.mul (.mul t32 t26) t27)⟩,⟨2,1,(.mul (.mul t58 t31) t27)⟩,⟨1,1,(.mul (.mul t61 t26) t26)⟩,⟨1,1,(.mul (.mul t66 t30) t27)⟩,⟨2,1,(.mul (.mul t66 t32) t26)⟩,⟨1,1,(.mul (.mul t67 t66) t26)⟩,⟨1,1,(.mul (.mul t69 t26) t26)⟩,⟨1,1,t36⟩,⟨1,1,t37⟩,⟨2,1,(.mul (.mul t26 t34) t37)⟩,⟨1,1,(.mul (.mul t35 t36) t29)⟩,⟨1,1,(.mul (.mul t35 t37) t38)⟩,⟨11520,1,(.mul (.leaf (.knownLeading)) t34)⟩,⟨128,1,(.mul t74 t34)⟩,⟨1,1,(.mul t25 t35)⟩,⟨1,1,(.mul t25 t63)⟩,⟨1,1,(.mul t25 t51)⟩,⟨1,1,(.mul t12 t53)⟩,⟨1,1,(.mul t15 t38)⟩,⟨1,1,(.mul t24 t26)⟩,⟨1,1,(.mul t22 t55)⟩,⟨1,1,t10⟩,⟨1,1,(.mul t10 t41)⟩,⟨1,1,(.mul t10 t51)⟩,⟨1,1,(.mul t10 t53)⟩,⟨1,1,(.mul t61 t35)⟩,⟨4,1,(.mul (.mul t32 t34) t27)⟩,⟨1,1,(.mul (.mul t59 t59) t26)⟩,⟨1,1,(.mul (.mul (.leaf (.rawBound 22 false)) (.leaf (.rawBound 16 true))) t26)⟩,⟨2,1,(.mul (.mul t67 t31) t27)⟩,⟨2,1,(.mul (.mul t34 t35) t36)⟩,⟨2,1,(.mul (.mul t34 t35) t38)⟩,⟨1,1,(.mul (.mul t35 t35) t35)⟩,⟨1,1,(.leaf (.oddCube 2))⟩,⟨64,1,(.mul t74 t50)⟩,⟨1,1,(.mul t75 t39)⟩,⟨1,1,(.mul t75 t50)⟩,⟨1,1,(.mul t25 t40)⟩,⟨1,1,(.mul t15 t37)⟩,⟨1,1,(.mul t18 t36)⟩,⟨1,1,(.mul t18 t37)⟩,⟨1,1,(.mul t20 t37)⟩,⟨1,1,(.mul t24 t40)⟩,⟨1,1,(.mul t22 t54)⟩,⟨1,1,(.mul t23 t37)⟩,⟨1,1,(.mul t7 t37)⟩,⟨1,1,(.mul t10 t26)⟩,⟨2,1,(.mul t10 t34)⟩,⟨2,1,(.mul t32 t29)⟩,⟨2,1,(.mul t58 t32)⟩,⟨2,1,(.mul t60 t32)⟩,⟨1,1,(.mul t68 t56)⟩,⟨2,1,(.mul (.mul t58 t34) t27)⟩,⟨1,1,(.mul (.mul t66 t30) t26)⟩,⟨2,1,(.mul (.mul t67 t31) t26)⟩,⟨2,1,(.mul (.mul t34 t36) t38)⟩,⟨4,1,(.mul t43 t26)⟩,⟨64,1,(.mul t48 t35)⟩,⟨256,1,(.mul t49 t27)⟩,⟨256,1,(.mul t49 t35)⟩,⟨64,1,(.mul t74 t39)⟩,⟨1,1,(.mul t14 t41)⟩,⟨1,1,(.mul t17 t41)⟩,⟨1,1,(.mul t17 t53)⟩,⟨2,1,(.mul t23 t34)⟩,⟨1,1,(.mul t23 t29)⟩,⟨1,1,(.mul t6 t55)⟩,⟨1,1,(.mul t7 t36)⟩,⟨1,1,(.mul (.leaf (.boundedProduct 13 false true)) t54)⟩,⟨1,1,(.mul t9 t37)⟩,⟨2,1,(.mul (.leaf (.rawBound 19 false)) t32)⟩,⟨1,1,(.mul t62 t61)⟩,⟨1,1,(.mul t66 t62)⟩,⟨1,1,(.mul t69 t61)⟩,⟨2,1,(.mul t70 t32)⟩,⟨1,1,(.mul t70 t58)⟩,⟨2,1,(.mul t71 t32)⟩,⟨1,1,(.mul t71 t67)⟩,⟨1,1,(.mul t71 t70)⟩,⟨1,1,(.mul t72 t58)⟩,⟨1,1,(.mul t72 t66)⟩,⟨1,1,(.mul t72 t71)⟩]
noncomputable def selections:Array (ℕ × Array ℕ):= #[(0,#[0,1,3,5,6,7,11,12]),(0,#[2,4,8,9,10,13,14]),(1,#[0,1,2,4,6,7,8,12,13]),(1,#[3,5,9,10,11,14,15]),(2,#[0,1,2,4,6,7,8,12,13]),(2,#[3,5,9,10,11,14,15]),(3,#[0,1,3,5,6,7,11,12]),(3,#[2,4,8,9,10,13,14]),(4,#[0,1,2,4,6,7,8,12,13]),(4,#[3,5,9,10,11,14,15]),(5,#[0,1,2,4,6,7,8,12,13]),(5,#[3,5,9,10,11,14,15]),(6,#[0,1,2,4,6,7,8,12,13]),(6,#[3,5,9,10,11,14,15]),(7,#[0,1,2,4,6,7,8,12,13]),(7,#[3,5,9,10,11,14,15]),(8,#[0,1,2,4,6,7,8,12,13]),(8,#[3,5,9,10,11,14,15]),(9,#[0,1,2,4,6,7,8,12,13]),(9,#[3,5,9,10,11,14,15]),(10,#[0,1,2,4,6,7,8,12,13]),(10,#[3,5,9,10,11,14,15]),(11,#[0,1,2,4,6,7,8,12,13]),(11,#[3,5,9,10,11,14,15]),(12,#[0,1,2,4,6,7,8,12,13]),(12,#[3,5,9,10,11,14,15]),(13,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]),(14,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]),(15,#[0,1,2,4,6,7,8,12,13]),(15,#[3,5,9,10,11,14,15]),(16,#[0,1,2,4,6,7,8,12,13]),(16,#[3,5,9,10,11,14,15]),(17,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(18,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(19,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(20,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(21,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(22,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(23,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(24,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(25,#[0,1,2,4,6,7,8,12,13]),(25,#[3,5,9,10,11,14,15]),(26,#[0,1,2,4,6,7,8,12,13]),(26,#[3,5,9,10,11,14,15]),(27,#[0,1,2,4,6,7,8,12,13]),(27,#[3,5,9,10,11,14,15]),(28,#[0,1,2,4,6,7,8,12,13]),(28,#[3,5,9,10,11,14,15]),(29,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(30,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(31,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(32,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(33,#[0,1,4,5]),(33,#[2,3,6]),(34,#[0,1,4,5]),(34,#[2,3,6]),(35,#[0,1,4,5]),(35,#[2,3,6]),(36,#[0,1,4,5]),(36,#[2,3,6]),(37,#[0,1,4,5]),(37,#[2,3,6]),(38,#[0,1,4,5]),(38,#[2,3,6]),(39,#[0,1,4,5]),(39,#[2,3,6]),(40,#[0,1,4]),(40,#[2,3]),(41,#[0,1,4]),(41,#[2,3]),(42,#[0,1,4]),(42,#[2,3]),(43,#[0,1,4]),(43,#[2,3]),(44,#[0,1,4]),(44,#[2,3]),(45,#[0,1,4]),(45,#[2,3]),(46,#[0,1,4]),(46,#[2,3]),(47,#[0,1,4]),(47,#[2,3]),(48,#[0,1,4]),(48,#[2,3]),(49,#[0,1,4]),(49,#[2,3]),(50,#[0,1,4]),(50,#[2,3]),(51,#[0,1,4]),(51,#[2,3]),(52,#[0,1,4]),(52,#[2,3]),(53,#[0,1,4]),(53,#[2,3]),(54,#[0,1,4]),(54,#[2,3]),(55,#[0,1,4]),(55,#[2,3]),(56,#[0,1,4]),(56,#[2,3]),(57,#[0,1,4]),(57,#[2,3]),(58,#[0,1,4]),(58,#[2,3]),(59,#[0,1,4]),(59,#[2,3]),(60,#[0,1,4]),(60,#[2,3]),(61,#[0,1,2,3,4]),(62,#[0,1,2,3,4]),(63,#[0,1,2,3,4]),(64,#[0,1,2,3,4]),(65,#[0,1,2,3,4]),(66,#[0,1,2,3,4]),(67,#[0,1,2,3,4]),(68,#[0,1,2,3,4]),(69,#[0,1,2,3,4]),(70,#[0,1,2,3,4]),(71,#[0,1,2,3,4]),(72,#[0,1,2,3,4]),(73,#[0,1,2,3,4]),(74,#[0,1,2,3,4]),(75,#[0,1,4,5]),(75,#[2,3,6]),(76,#[0,1,4,5]),(76,#[2,3,6]),(77,#[0,1,4,5]),(77,#[2,3,6]),(78,#[0,1,4,5]),(78,#[2,3,6]),(79,#[0,1,4,5]),(79,#[2,3,6]),(80,#[0,1,4,5]),(80,#[2,3,6]),(81,#[0,1,4,5]),(81,#[2,3,6]),(82,#[1,4,5]),(82,#[2,3,6]),(83,#[1,4,5]),(83,#[2,3,6]),(84,#[1,4,5]),(84,#[2,3,6]),(85,#[1,4]),(85,#[2,3]),(86,#[1,4]),(86,#[2,3]),(87,#[1,4]),(87,#[2,3]),(88,#[1,4]),(88,#[2,3]),(89,#[1,4]),(89,#[2,3]),(90,#[1,4]),(90,#[2,3]),(91,#[1,4]),(91,#[2,3]),(92,#[1,4]),(92,#[2,3]),(93,#[1,4]),(93,#[2,3]),(94,#[1,4]),(94,#[2,3]),(95,#[1,4]),(95,#[2,3]),(96,#[1,4]),(96,#[2,3]),(97,#[1,2,3,4]),(98,#[1,2,3,4]),(99,#[1,2,3,4]),(100,#[1,2,3,4]),(101,#[1,2,3,4]),(102,#[1,2,3,4]),(103,#[0,1,2,4,6,7,8,12,13]),(103,#[3,5,9,10,11,14,15]),(104,#[0,1,4,7,8]),(104,#[2,3,5,6,9]),(105,#[0,1,4,7,8]),(105,#[2,3,5,6,9]),(106,#[0,1,4,7,8]),(106,#[2,3,5,6,9]),(107,#[0,1,4,7,8]),(107,#[2,3,5,6,9]),(108,#[0,1,4,7,8]),(108,#[2,3,5,6,9]),(109,#[0,1,4,7,8]),(109,#[2,3,5,6,9]),(110,#[0,1,4,7,8]),(110,#[2,3,5,6,9]),(111,#[0,1,4,7,8]),(111,#[2,3,5,6,9]),(112,#[0,1,4,7,8]),(112,#[2,3,5,6,9]),(113,#[0,1,4,7,8]),(113,#[2,3,5,6,9]),(114,#[0,1,3,5,6,7,11,12,16,18,20,22,24,26,28]),(114,#[2,4,8,9,10,13,14,15,17,19,21,23,25,27]),(115,#[0,1,5,6,12,13,14,17,18,19,22,23,24]),(115,#[2,3,4,7,8,9,10,11,15,16,20,21]),(116,#[0,1,3,4,5,7,10,12,13,15]),(116,#[2,6,8,9,11,14]),(117,#[0,1,3,4,5,7,10,12,13,15]),(117,#[2,6,8,9,11,14]),(118,#[0,1,3,4,5,7,10,12,13,15]),(118,#[2,6,8,9,11,14]),(119,#[0,1,4,7,8]),(119,#[2,3,5,6,9]),(120,#[0,1,4,7,8]),(120,#[2,3,5,6,9]),(121,#[0,1,4,7,8]),(121,#[2,3,5,6,9]),(122,#[0,1,4,7,8]),(122,#[2,3,5,6,9]),(123,#[0,1,4,7,8]),(123,#[2,3,5,6,9]),(124,#[0,1,4,7,8]),(124,#[2,3,5,6,9]),(125,#[0,1,5,6,12,13,14,17,18,19,22,23,24]),(125,#[2,3,4,7,8,9,10,11,15,16,20,21]),(126,#[0,1,5,6,12,13,14,17,18,19,22,23,24]),(126,#[2,3,4,7,8,9,10,11,15,16,20,21]),(127,#[0,1,5,6,12,13,14,17,18,19,22,23,24]),(127,#[2,3,4,7,8,9,10,11,15,16,20,21]),(128,#[0,1,3,4,5,7,10,12,13,15]),(128,#[2,6,8,9,11,14]),(129,#[0,1,3,4,5,7,10,12,13,15]),(129,#[2,6,8,9,11,14]),(130,#[0,1,3,4,5,7,10,12,13,15]),(130,#[2,6,8,9,11,14]),(131,#[0,1,3,4,5,7,10,12,13,15]),(131,#[2,6,8,9,11,14]),(132,#[0,1,3,4,5,7,10,12,13,15]),(132,#[2,6,8,9,11,14]),(133,#[0,1,3,4,5,7,10,12,13,15]),(133,#[2,6,8,9,11,14]),(134,#[0,1,3,4,5,7,10,12,13,15]),(134,#[2,6,8,9,11,14]),(135,#[0,1,3,4,5,7,10,12,13,15]),(135,#[2,6,8,9,11,14]),(136,#[0,1,3,4,5,7,10,12,13,15]),(136,#[2,6,8,9,11,14]),(137,#[0,1,5,6,7,11,14,15,16,18,19,23,26,27,28,30,31,35,38,39,40]),(137,#[2,3,4,8,9,10,12,13,17,20,21,22,24,25,29,32,33,34,36,37,41]),(138,#[0,1,5,6,7,11,14,15,16,18,19,23,26,27,28,30,31,35,38,39,40]),(138,#[2,3,4,8,9,10,12,13,17,20,21,22,24,25,29,32,33,34,36,37,41]),(139,#[0,1,5,6,7,11,14,15,16,18,19,23,26,27,28,30,31,35,38,39,40]),(139,#[2,3,4,8,9,10,12,13,17,20,21,22,24,25,29,32,33,34,36,37,41]),(140,#[1,3,5]),(140,#[2,4,6]),(141,#[0,1,3,5]),(141,#[2,4,6]),(142,#[0,1,3,5]),(142,#[2,4,6]),(143,#[1,3,5]),(143,#[2,4,6]),(144,#[0,1,3,5]),(144,#[2,4,6]),(145,#[0,1,3,5]),(145,#[2,4,6]),(146,#[0,1,3,5]),(146,#[2,4,6]),(147,#[0,1,3,5]),(147,#[2,4,6]),(148,#[0,1,3,5]),(148,#[2,4,6]),(149,#[1,3,5]),(149,#[2,4,6]),(150,#[0,1,3,5]),(150,#[2,4,6]),(151,#[0,1,3,5]),(151,#[2,4,6]),(152,#[0,1,3,5]),(152,#[2,4,6]),(153,#[0,1,3,5]),(153,#[2,4,6]),(154,#[0,1,2,3,4,5,6]),(155,#[0,1,2,3,4,5,6]),(156,#[0,1,3,5]),(156,#[2,4,6]),(157,#[0,1,3,5]),(157,#[2,4,6]),(158,#[0,1,2,3,4,5,6]),(159,#[0,1,2,3,4,5,6]),(160,#[0,1,3,5]),(160,#[2,4,6]),(161,#[0,1,3,5]),(161,#[2,4,6]),(162,#[0,1,2,3,4,5,6]),(163,#[0,1,2,3,4,5,6]),(164,#[0,1,3,5]),(164,#[2,4,6]),(165,#[0,1,3,5]),(165,#[2,4,6]),(166,#[0,1,2,3,4,5,6]),(167,#[0,1,2,3,4,5,6]),(168,#[0,1,3,5]),(168,#[2,4,6]),(169,#[0,1,3,5]),(169,#[2,4,6]),(170,#[0,1,2,3,4,5,6]),(171,#[0,1,2,3,4,5,6]),(172,#[0,1,3,5]),(172,#[2,4,6]),(173,#[0,1,3,5]),(173,#[2,4,6]),(174,#[0,1,2,3,4,5,6]),(175,#[0,1,2,3,4,5,6]),(176,#[0,1,3,5]),(176,#[2,4,6]),(177,#[0,1,3,5]),(177,#[2,4,6]),(178,#[0,1,2,3,4,5,6]),(179,#[0,1,2,3,4,5,6]),(180,#[0,1,3,5]),(180,#[2,4,6]),(181,#[0,1,3,5]),(181,#[2,4,6]),(182,#[0,3,5,6]),(182,#[1,2,4,7]),(183,#[0,3,5,6]),(183,#[1,2,4,7]),(184,#[0,3,5,6]),(184,#[1,2,4,7])]
noncomputable def Zag (κ:ℚ):Array (Matrix κ):=FF.families κ
noncomputable def Zc7 (κ:ℚ):Array (Matrix κ):=selections.map fun s=>
 FD.Matrix.pullback κ ((FF.families κ).getD s.1 (FD.Matrix.zero κ)) s.2
noncomputable def sevenTerms:List Term:=decodeTerms #[0xdf40190385c74a1805cfd4381714bb883c163ff642150ca6b9421401dbd9421303cebd3e121abcda321117f4f63a104b97803e0f029fcced3e0e0292a3f3360d1c9e300c1489300b1af6300a05af3009529230081bc2dc3607019cae34060bbbc738050abb3004508d3003238e30020187d030010ebda6300002b4a79a3004e9,0x3a4f303909a030380182303703e4303604303502df303403ba30330294303208bb303136303008d6302f01a0302e0381302d0185f9342c36f1302b04de302a09f030290281302801823027598a302652f6302509df44240eca442307cb442203c14421029fb4462003ed3a1f4a3a1e1b3a1d06a83c1c08fc3c1b0e933c1a06ed,0x19930596830580b8ef7325715ed9638566930550cd9b638543ca3325305f93052098ffe325125305002e9f7c0384f06f9304e03d7304d04eb304c03fa304b5e344a029f30491a81344805f130470992304647c2304537bd30440cd0304308ab304201ee304101e430400296303f06f1303e078e303d089b303c06303b018e30,0x770486aa01a8762e8f01a87515e201a87405abfb347311bafa34721c8732710387307002b3306f2ac0386e03c4386d0c306c02a5306b11d3306a289a386901928f386804b0a13467758f3266039f32650297be326401bad8326302bceb326203cfa830610398de386017a0385f02b3305e02305d08305c5f97325b02ccde305a,0x8c03132120da03122120f803112136cc03102908c6030f2905c4030e2106db030d2902b1b4eb030c2801cb8590030b3101bcfdeb030a291db9d9030921019fddc8030829018bffc60307212f91d003062901b4a7ba0305212e858903043106b3bc0303291cb0ed030229258bb00301210ec7ca030030068da103780486aa01a8,0x2d31019c032c303d032b211f032a2901e00329201cba0328291ad603272008aa0326210c9903252972032420630323210380032221068e0321293303202901fb87031f297af6031e2202b2e9031d313a9a031c2a10f8031b2910f3031a2123a7031929038ebd0318290cc703172915fb0316200bf7e303152001db840314280f,0x472909f60346317d0345282c900344201b8603432011870342292903412119b50340210189033f2101a2033e2909ec82033d291283033c2132bf033b2925cf033a2908a703392107f10338210ab0033720028603362102940335200a0334290c9c03333109f0033221458803312020a303302901e3032f2103ff032e290dc103,0x2906b803602101d7035f210193035e2803e7035d28018dfb035c290e9d035b29068b035a28098403592112035821029d035730260356291f860355221ea2035429039d035329019ee603522201cbe1035121018603502803ec034f2901f0034e2176034d29039f034c2928034b200c83034a2104e703492103d003482101bd03,0x7a29680379295b0378281bb803772801f203762016db03752903a68203742105f6d403732101acd7037221348003712037eb037030249f036f201ae6036e2167f2036d3037a7036c2122dc036b290db3036a2107b8d703692978e90368293d9b03672817e6036629068c0365210af10364281be903632105bb03622101a20361,0x912909c6030190217a03018f206603018e286bd003018d3149a803018c2931cc03018b2105b603018a290583030189217a0301882852c20301872032dc0301862106a80301852914940301842114ca030183217b0301822102ee0301812132e00301803111037f2129d7037e2901e9ab037d2106f7037c291485037b291cb603,0x148bdf0301a6282ec80301a529068f0301a4211cfd0301a3291dbb0301a22114a20301a1290efd0301a031118e03019f2103c903019e313003019d28299a03019c280cad03019b294103019a2105880301992973030198280bbd0301972911bc0301962803d1030195200bf10301942101a60301932901da0301922901880301,0x301bd2a06a70301bc21430301bb21050301ba2901e10301b9285d0301b8290c0301b7200cda0301b62819c10301b5200b860301b42115d10301b32102930301b22901d30301b129130301b02919fe0301af210e0301ae2909c70301ad210bf80301ac316b0301ab2901950301aa201c0301a9300cc50301a830098f0301a731,0x1d32105be0301d22101850301d13004cb0301d02018a10301cf292aaf0301ce2119e20301cd2907870301cc280dee0301cb2905a60301ca21350301c9294e0301c82901eb0301c720740301c62001988d0301c52903af0301c42908b10301c32102880301c229020301c1214e0301c02911b20301bf2102b7c30301be290dae,0x1e7211292ff0301e62648fec20301e520158d0301e42116b8b50301e32121c60301e222198b9e0301e12108e8840301e02842ab0301df280a840301de2802c9be0301dd2225d6830301dc2855c20301db2844d8c90301da2829ab0301d92008bc0301d8295dd80301d72003e60301d62102d90301d52101980301d42104d603,0x301f92036d40301f82704e28eed0301f7191af4800301f6260186d4ea0301f52003efd40301f41c01940301f32714ad0301f22002fa0301f12802c6d0b40301f02702fed5860301ef1e029ca70301ee25019ef4b10301ed2926bab60301ec212cd1ac0301eb2956c9b10301ea2805c8a00301e9200ba3970301e82711d1e503,0xd003028d212fb103028c2005ec03028b296f03028a1f04ea0302892a19ef0302882126b8030287212ffac9030286220ba2c4030285220184850302842811c1030283223b9e030282210a860302812604ad0302801e418efc0301ff2a0284ef0301fe1c02989a0301fd2204cbc00301fc1f09a80301fb290189e00301fa2834ed,0x8dae0302a029018cc903029f3101e69803029e2908e1e703029d2104a103029c310198c903029b2921f003029a2103a38b030299210a800302982a2eb9a6030297224396c00302962103f190030295245cdeb60302942e41f8b20302932d118be9030292260bbfe40302912e4e8bc60302902b05bcf803028f304f03028e2919,0x19fba0302b22902f0df0302b12203c7930302b03106c6d40302af290290e0f70302ae2109bda70302ad3001b5f3f80302ac2827fffa0302ab200ae4980302aa311f84af0302a92975c4ac0302a82119f5950302a72902949d0302a6294bbd0302a52902a7cc0302a4311ee5ab0302a329059d9e0302a2280fecca0302a12001,0x958d0302c62630bd0302c52b36af0302c42a3ad20302c32616d20302c22e090302c12c60bf0302c0242cca0302bf2a02920302be220bbbf00302bd2c13d7bb0302bc221898ef0302bb2c10b7d20302ba2231d4dd0302b92333f5f40302b82316f8a80302b723189df80302b62505d00302b5250eb9d70302b42b34cf0302b323,0x295dd0302db2d26b20302da2a26f80302d92318b10302d82b0c930302d724740302d62204a90302d52302920302d42c01e10302d32c0bcb0302d22301a10302d1272b0302d02b02db0302cf23019ff00302ce2456b10302cd2320860302cc2429850302cb2205f90302ca2b01e9fe0302c92a22eb0302c8253ca40302c72202,0xf01815a50302ef2b238a0302ee2410bb0302ed2708d2810302ec200192cc0302eb2417800302ea263bc50302e92904d5810302e8224f8e0302e72c27d00302e62b0acd0302e52b08fe0302e42702d7e30302e3267ff20302e222018e8c0302e124018ba30302e02403c10302df232b8e0302de2b13a20302dd230efd0302dc2d,0x220fee0303852b08cd0303842205d60303832a01ab0303822203e20303812902a40303802b08bb0302ff29028e0302fe2306fd0302fd29250302fc221e0302fb2a04990302fa2205b80302f92a0eaa0302f8210afc0302f723038f0302f62a03a60302f5210bb70302f42207be0302f31f3ca70302f225030302f12c17b60302,0x3039b230bb403039a2c04e40303992304ea0303982401da0303972301f10303962b3b0303952b05d20303942303ab0303932c03d30303922404860303912b01f00303902303d603038f231003038e2c059b03038d2130f403038c2a01999803038b220bdd03038a22168e0303892a27f20303882a0bc90303872208c9030386,0xb12931d60303b02928b00303af21018bdb0303ae2204ca0303ad230ab80303ac2b099d0303ab2b1ea80303aa2a0aa60303a92b08850303a82405830303a72c09930303a62403f40303a52209c70303a42a03d20303a32c04cc0303a22207cd0303a123420303a024038c03039f2c4703039e2305ad03039d226c03039c220ae2,0x3c62902c6e80303c51e04cc0303c4290db20303c3215d0303c2227fb90303c12902a9820303c0241e8e0303bf2106810303be2110ef0303bd1f019dc50303bc280cd50303bb1f110303ba2114ee0303b92109cb0303b82902d80303b7210a0303b62117ad0303b51f02880303b42961870303b32101a1bf0303b2281bc40303,0x303dc2907eb0303db21580303da1f06af0303d9246e0303d81d028a0303d72104ca0303d6201ff90303d5292a0303d4291cf30303d3260dea0303d2212c9d0303d11f5b0303d0200b850303cf1d28d60303ce2910f00303cd1f03890303cc2912b90303cb290bb10303ca21550303c92718a90303c829398d0303c72948d903,0x3ef2402ef0303ee210ac7d10303ed210ac7d10303ec281b820303eb2019c90303ea294eb90303e92137ee0303e82878f70303e71d02b40303e62903ff0303e52e78cd0303e42107b40303e3295f0303e22828c00303e121018bfb0303e0293ff90303df2101abcb0303de280f9d0303dd1f6eb0]
noncomputable def Zbu:List Term:=decodeTerms #[0x30252c44018c19ee44018b03ad3a1f01ac3a018a0384dc3c018908afcd32018827d0c73601871d9c9136018603a6c58b42018554cdba3e018401ffe09b3a01830fe68a360e579691360182058dd732018101edb232018001ad97307f01a5e8327e02a7b7307d01cddd307c08ae90307b03eeac307a0586f834790787d03004f7,0x305665a23001a140f7da34521295b33201a006a3f432019f56a4324f6830019e3d30019d1430019c1030019b03c130019a01a5300199508030019808df300197358c30019604ca30019501ce300194213001930b303d02a0303c4230019203a13001915130019004c930018f4f302b6799302a018130018e26dd30018d1c85b2,0x6958403734785a03401b505bd903201b402cac03001b30afaa13201b201e2983201b107908a3201b004d5a13201af12fe9834681f9e933401ae06badc3201ad04a2c83201ac1d8dd13201ab02dcec3201aa09878a3201a97ee9ae3401a802305e013001a7033001a614bf3001a502bbce3001a4068e3001a3279f3201a21289,0xd9030482322cf1d20304812a26ffff0304802a50f5910303ff21019dfd0303fe2a58f7850303fd224a9bda0303fc2202b2800303fb29049e0303fa2102ade50303f92820cfca0303f820798fd40303f72102b5ef0303f62103970303f52803990303f42124ebb90303f32902d8fb0303f22117f30303f1200481ccc30303f028,0x304962838030495280c810304942116b99c030493210ba2f0030492210499fa0304912907b60304902103c1d403048f31039d03048e2905df03048d2008ac03048c2904d5a003048b2105eb9d03048a291cb70304892803bfbb0304882161af030487210296030486290fd580030485290299e60304842152bf0304832901eb,0x4aa294caafc0304a9210e94ef0304a8280b80cd0304a722039e0304a61e01a4ad0304a5293adb0304a42003a80304a32914eccc0304a22105e9b90304a1215db30304a0291003049f290be2c103049e290196ed03049d212303049c210395fd03049b2901acaf03049a3003e2a20304992815890304982901f5030497270187,0x4be2901950304bd2805fef80304bc2a03ca810304bb2903c7c90304ba2101c8a60304b93004bacc0304b82901ed0304b729018c0304b62919ebd70304b521079cbe0304b42203d8ca0304b3284ce50304b22102e80304b12901b4a50304b02147c80304af2901cef80304ae2129830304ad2814ac0304ac286e0304ab303a03,0xe80304d2294cd70304d12118b10304d031060304cf302be30304ce2101ab0304cd21350304cc2911ee0304cb293287f60304ca2101dda50304c92869950304c83104e30304c7210c870304c6293282930304c520049a880304c4210ab40304c3290d940304c22862eff60304c12914f2eb0304c02103a7c10304bf290587a603,0xca48d0304e62002e60304e531640304e43101880304e3294a0304e221300304e13101b90304e02801e0ee0304df2873cf0304de2106910304dd2907930304dc2901dd900304db2901940304da282685e20304d92001a2b10304d8291ce6900304d72101fb840304d62013fdff0304d53073a90304d42801a0f50304d32003a4,0x44ae0304fc2013e60304fb2106e80304fa21028e0304f928610304f820580304f72065d40304f631039b0304f52902dc0304f42906c40304f33107f60304f22101960304f120030304f02101970304ef21620304ee204eb90304ed29070304ec2902f50304eb290aeaba0304ea20018fb10304e921140304e82103b90304e720,0x5902612c9d203058f2616888403058e2720e9e103058d2a43e0b103058c2b568de003058b213af503058a21109d8d03058929029ca7030588293eaa870305872a1bbf8d030586305f8d0305852805ef0305842904c90305832902e803058220720305813104a0e3030580213bbe0304ff280191b80304fe2801d4fd0304fd20,0xa1ab0305a22153cd0305a11d04f2c00305a02102d1ad03059f212bf003059e1802e8e103059d292bdbe803059c1f01d6b9ad03059b1e4bf69a03059a1c2eba0305991809b596030598290cc9ba0305972668a1df030596190f88ca0305952101acc29f0305942703f9cd030593210dbafc030592280ccfc0030591213f8ff703,0x221aa5e40305b42314bab50305b32c01c6acfb0305b224019c860305b12448e0e50305b02502ee86e30305af22019488d50305ae2004a1980305ad2917c7ee0305ac211ecbb00305ab3101ee850305aa2903f8f80305a920048a0305a82108afd10305a722038a8f0305a6294cf70305a5211ebe870305a4210d8d0305a32904,0xc82302cbc90305c72902b09bce0305c62103bb980305c52914d4d20305c42102b2b90305c3314b0305c2271085b40305c12101b3aa0305c0310c0305bf20020305be284fa2860305bd203ce6850305bc2943b6cb0305bb2109a1b70305ba290d98ad0305b9290395dc0305b82001f0ba0305b721158b0305b62a36e4c40305b5,0xe10305da2517b09c0305d92c15a30305d8230ab0b30305d72518cecb0305d6260bfabf0305d52405cecf0305d42901ed8b0305d32b04abfb0305d2244f95970305d1240daad50305d02308c1d40305cf2c6dabfe0305ce2425d5ff0305cd2c02e09b0305cc2b06d9b20305cb2e57a4d50305ca2b2bb2fb0305c9241ab5d10305,0xed2407a8f80305ec2621ade10305eb2b05e7a70305ea24639c0305e92626bd9f0305e82507eba40305e7230692e90305e62443ce9b0305e5220eb19c0305e4230cd0970305e32275a10305e22605badf0305e12b14e1dc0305e0250b9fc30305df2b03b99a0305de2b09aac40305dd2447e9c90305dc2b228ad40305db2b08c1,0xb60305ff1c048eca0305fe241bffeb0305fd2223eb8d0305fc2314a0c40305fb2a0195b80305fa2b05f1890305f92b09d79c0305f8271e85b20305f72109bc9a0305f62a70be0305f5200beca90305f42b09a3a10305f32807b1f30305f22604e4df0305f12b09ef920305f02206b9880305ef2423fca90305ee2209bf860305,0xdd0306922a01999b0306912205edb1030690214f9703068f2002e19203068e2a02a7b703068d2b23dd03068c2912deef03068b210cb8eb03068a2312edd40306892b06bac90306882101ef860306872a24bc030686220183a90306852b01c2940306842a5b940306832933f40306822205b4d80306812706b88f03068029068c,0x6a62a23a80306a52c73e30306a42c1df1930306a32b06f3ef0306a22a01c1db0306a12227b80306a02b42a603069f23019cdf03069e231abd03069d2c7add03069c2b0989ec03069b2319868c03069a2b09a6c80306992a0793b20306982319f8030697247df50306962b17fb0306952a44a30306942b12bbba030693230791,0x91ac0306b82003fbed0306b7300c960306b62903c6c9a60306b52902a2a00306b42605cbb20306b32a1480910306b22c27a4bf0306b12c09ddda0306b02b01d0850306af2b01f1a40306ae2301b6e30306ad2b39e20306ac2a30e1810306ab2315eaee0306aa2a04beef0306a92c018dca0306a82b04a2b90306a72a01a8b303,0xaaca80306cb2606a99c0306ca2002c0e70306c9205eef0306c82856800306c72903e2f30306c61f7b9e0306c5213ff4e80306c42908e6bb0306c328019a930306c22102a7f10306c12e0af3de0306c02002e9900306bf2909d50306be2006858b0306bd1e3baf0306bc2002fb0306bb21238bb90306ba2801f28b0306b92903,0xe0315a0306df2151880306de2a07dc0306dd2241c70306dc2a318e0306db31150306da2101ff0306d9210690b90306d82901820306d72106ba0306d62007a10306d52803d80306d42178d9ae0306d32102faf30306d22021fa9b0306d12607fdb10306d01e0397d80306cf27448c0306ce1e09e3e00306cd200ba9a10306cc26,0xea0306f521460306f42004980306f32101d70306f22901a80306f1290295fd0306f0293c860306ef2009f00306ee2918ae0306ed3001c90306ec21570306eb2104f50306ea292b0306e92938f30306e828018daa0306e72101e5c50306e62808b10306e53043f70306e429330306e3282cb50306e2292d930306e120018c0306,0x210aec03078a207f03078929039f0307882102940307872004d3fd030786210ea403078530010307842001ded20307832706f3030782210f9403078121148c0307802903840306ff29048c0306fe217fa40306fd2901de0306fc21050306fb21680306fa2903908a0306f92901d6dc0306f83002b20306f721118b0306f63109,0x2904f20307a031029d03079f200703079e2904da03079d2811c203079c2008f303079b205d03079a29048f0307992904800307982912c40307972912c00307962169030795311a0307942902cbb50307932001ca030792290c0307912101a703079021019e03078f214a03078e2008d603078d2951ab03078c2101fc8803078b,0x2830307b5292eaf0307b41f139c0307b32846840307b21f11d00307b11e03ee990307b01f09a6cc0307af281af0c40307ae2910980307ad231fc50307ac1f0886e60307ab1e178ad30307aa2125fc0307a92807beec0307a8200d0307a72001900307a62101880307a529230307a4211f8e0307a32177d30307a2212b0307a1,0x8c38e0307c92b2cb40307c82b04acc00307c7232cfd0307c62b4c940307c52345ab0307c43207dba80307c3273a92e20307c2220587f10307c12b38c60307c0310dc49c0307bf2912be0307be31018a0307bd203ef20307bc21040307bb2104e6d40307ba2802949c0307b92a04c6f80307b82915a80307b72902ad0307b629,0xf60307dc2201b1870307db221e960307da220bf6af0307d9213de60307d82b01d38e0307d7230188900307d62a28dc0307d52201daa00307d4210bfbaf0307d32402c2cd0307d22d16e5a90307d12706c1bb0307d0240aa9e20307cf241786eb0307ce240ac08c0307cd240a8bc90307cc2506b7a90307cb2a04d3850307ca2c,0x307f02401b4fc0307ef2b0cced30307ee2401dfb50307ed2246d60307ec2301b8f50307eb233dd00307ea2a1fde0307e92b028fa50307e824028fa20307e72c608c0307e62322cc0307e523288a0307e42403d6dd0307e32c03abad0307e22b20c50307e12303f20307e02a078ed80307df2a50e00307de2b77aa0307dd2b11,0x842903d6db030883290d990308821f2bb00308812044dd030880210296900307ff211b9c0307fe2101c0ae0307fd200194960307fc1e02a5880307fb2101898c0307fa2002f5980307f927029c8c0307f8210c98e10307f71f5cb90307f6290ca30307f52812ce980307f42b798e0307f3227eb30307f22421dc0307f12b14af,0x211e0308992003a4030898201c0308972103d0030896283703089520210308942101a80308932901bc030892290e0308912008030890280303088f2101a903088e183a03088d183a03088c2047dc03088b270199b203088a2805b0b003088921019a8403088821028cca0308872804a68d0308862901f7c70308851f258d0308,0x89c2312ad03089b210803089a]
noncomputable def Zbw:List Term:=decodeTerms #[0xc44195fd360e37ccd4367e03c8833001c368d03001c204a4a3300c04aea0307b2aad300902effb3001c120a7d43401c004cdf33401bf03b9af3401be07dbb83401bd039b943001bc06b3893001bb1bb5c73401ba01a2973003079bf53001b902db92347a2c98a33401b841a6340112b88d3001b726f1c23001b662dae13004f5,0x803001941b303e05aa303c04a03001cf653001ce15863001cd06b283300190018eb13001cc289d3001cb03e3813001ca03bbfa30018d109cc8302502cd44243db544222f92441e26d23a018a0387ea3c01c930a73c1801e6ae3801c876f5af42018829e49d36018606a883924201c702d6b13201c65a9ccd3a01c502b2fa3601,0xa932ace63401df13c0863401a803305d063001a7013001de2ddd3001dd1f305926af3001dc01eecb3001a4033001db563201da03c73001d901f7f53001d811833001a118f8bc34019f60f43201d70ad3983001d612963001d506bc3001d46b304717943001d3699130462cb73001d270f43001d1059d81304402a6c63001d009,0x7d7cc0308a2305db4a70308a12024a40308a02812cc03089f2033ef0303f12002a2b3e903089e2901ca95c703089d20129f9d037408a4bc3401e510f3b93401e41f898b3401e302e1883001b00ba3e13201e206e4cd3201af1bd9a4346811c5833401ad3cd93201ac0ab8d83201ab0693e93201e14591b63601e00bea833201,0x8b03018bf0308af3107880308ae2903fd0308ad2016a50304942106b690030492210189db0308ac290183f00308ab29018ea00308aa2008cc03048c2903e1f00308a92165bc0308a8204ecf0308a73105c80304882101fae00308a62001b28c0308a5222dc8ba0308a42207eaa50308a32203c6850303fd22799bbe0303fb29,0xbb0308c02105950308bf290bee0304b62908bdb70308be2901c0fd0308bd2a01b2c10308bc290193b10308bb21489c0308ba2943b00308b9310edc0308b82102a30304ac2802dd0308b72834930304a52914f70304a42003bd0308b6290dce0308b52143e10308b42804a90308b33102b00308b23101aef10308b128019f9503,0x1bf0308cb2901ed0308ca30580308c929059b0304df2802acbe0308c83003d90308c73164d90308c62004c6f70304da2801b9c20308c53101fd8e0304d320779d0308c42101b30304cf30068bb50308c33103970304cc29639a0304c72150c80308c231299bcf0304c22812c4ab0308c12011d4d80304ba214dd70304b82903,0xdf2801c8a90308de200dabbf0308dd3009e30308dc2004840308db293eab0308da3003fbce0308d929290308d821130304f82003cb0308d72020fd0308d62129ac0308d5210adc0308d42917970308d33104dc0308d2210ef80308d1217be70308d0300f0304ec2920fd0308cf3003b8e90308ce3124d30308cd21020308cc31,0xa10308e92103cfec0305a82102d8ee0305a42108aed80308e81e01ecd10308e72174fd0308e6233691fc0305a11d02c7eb03059f210296c70308e51912ddc803059d2901a48df503059c1f11cff903059b1e0db1c30308e42158a50308e32722fe9f0308e2210baf9a0305922812f2970308e1292be1e40308e02021bdd90308,0x2c2aafbf0305ce240a9cb20305cd2c1a818b0305ca2b51e3990308f031018889b10305c42107cba60305c33101c6f30305c22709f8b90308ef2101b50305bd205b8ab90305ba2916bd0308ee2102f5cd0308ed2101f4d20305b22421ac0305b1245de6e50305b02501a194a70308ec2353e9900308eb2801fd870308ea200193,0x8fb2508bfb90308fa2302c0d70305ed2407aaf00308f92501aa880308f82303e0b00305ea2405a8a10308f72e0ef0880308f62c1ce9e50305e5220781f20305e4230a828e0308f52c14b8b70308f4230ba7810308f32312869c0308f22b099ae90305dd2411a3d70305dc2b0cde910305d32b2185da0308f1241fd7950305cf,0x169fa8030986280f8403098532019e900306892b0bc5fc03098429229e0306872a019fdb0309832a01dd800306812712f6ab0305ff1c01cae40305fc2306a8d6030982250d999a0309811f14c2ff030980221a87f10305f82718b58a0308ff2003a2900308fe2b0d9abe0305f52007f0a50308fd2b0d838a0308fc220680c303,0x922404d0870306ae2301b695030991230195a90309903359d50306aa2a0ce603098f23018cd203098e2306a903098d24728d03098c2c3de30306a32b05e18b03098b2b01f9f303098a2242f80309892a0194ae03069d2c01c9fb03069c2b0883ce030988232add0306992a0a97a50306972403fccd0309872302928a0306942b,0x98c503099d2005f7f003099c2102ab9003099b2c24a0dd03099a28578d0309993001f3990309981905cec70306c5212ed1d50306c32804f4cc030997280ce8f80306bd1e79de0306bb2111ceb60309961e10ed960309951f4bd9030994280386ee0306b62904cfb89d0309932502d1f00306b32a10dd8e0306b22c0582ce0309,0x309ab2914b8ea0309aa311bb2e80309a92201ddf00309a8210aa8f00306d82938f40309a72026830309a62828940309a52801c39d0309a42008d99f0306d421018aac830309a320119be30309a220119be30309a12101d4ea0306cf276dd70309a02705a19303099f2003eb850306ce1e26ed9a03099e261e96f80306cc2621,0xb60309b5317b0306f52106830309b4210188ac0309b33009fd0306ef2017de0306ee2903a80306ed3006a70306ea291ceb0306e92906eaef0309b22106a2fb0309b1205a8e0306e72116d80309b020018b0309af2908b60306e031069c0309ae2166be0309ad210c93dd0309ac29019399d00306df210292ff0306de2a0199ea,0x309c63102e29f0309c5311a970309c4313fa0030782213ae20309c32905f7960309c22946840309c1214aac0309c02910ef03078029069a0309bf2805f90309be2901ce0309bd2905ee810309bc2903c7a90309bb2102e0e10309ba2a05f6850309b92107aa0309b8290ad20309b7210781bc0306fa2903e4820309b62101d1,0x309d72002fdf80309d62806fd0309d5300ed10309d42002d10309d32916dc03078e2004b303078d290ba8b40309d22903e4f40309d12106aa980309d03102bfb50309cf2103bbbf0309ce2941830309cd2802a50309cc290a8f0309cb31058bf0030785302aba0309ca29200309c9212cb39d0309c82150d20309c72805c8cf,0x1e0307a62101830307a52902b60309e52930f80307a42102b2dc0309e42001cfa10307a3216f820307a129080309e328400309e22105c80309e13001fac40309e021410309df2103a803079b2002ff0309de3105f3030799293a980309dd204aeb0309dc29278b0309db210cc40309da200380e70309d93013d80309d82911ac,0xf80309f62932b10309f52902a0bd0309f4210787ad0309f32605948b0307af2821bca90309f22106c5bb0309f12905d7900307ad2301968b0309f03044ffeb0309ef1f01abf48c0309ee2513e5900309ed2020cae60309ec1f19a9e20309eb2212eeac0309ea212388ac0309e9295cdd0309e83005a10309e7300b9e0309e628,0x84e0030a862b11d7bd030a853043d2840307c031178db3030a84210482a6030a83310291cd030a822966f70307bc2101030a81290692c60307bb210389eb030a802004b8d10309ff2c02a192de0309fe2935c1990309fd2121890309fc2010f30309fb310ac00309fa213086e00309f9220bd9dd0309f82102fe0309f72102dd,0x962c0ab2e7030a952c07ffd2030a942209fabc0307ca2c0280fd030a9323029ba70307c92b01faeb030a922d09c0c8030a912a01d7bc030a902b0d80d9030a8f2360ae030a8e2309bc8e030a8d2610c5ce030a8c2b04d08a0307c32735c589030a8b2a0485fe030a8a2d21d88d030a89230782d5030a882313ddb8030a872409,0x3223b90307d52201c88f030aa62905e0b9030aa51c04b2d8030aa42404edbf030aa32708b8a7030aa22039ae030aa1241095ec030aa0234ee6030a9f2403d7b9030a9e2205d4ff0307d32406faff030a9d220497e9030a9c2b04c1cb030a9b2f29a9c9030a9a240cfbaa030a992a03af9a030a982c3ae695030a972b40b2030a,0x307ec2302f8b1030ab52356d3030ab42c029cae0307e62331ca030ab3332bb60307e5236fe9030ab22301978b030ab12b0d8599030ab0230398c4030aaf2c0b80c1030aae2b308c030aad2b01928a030aac231ac8030aab2904c8d70307df2a02adc80307dd2b79e9030aaa2a3dee98030aa92a3690030aa82201a8f5030aa7,0xc42104c484030ac32175c00307f82105bcde030ac227028be0030ac12905f7de030ac02902b3fb030abf201fd7b7030abe28438a89030abd293aa4e1030abc230982f1030abb2c09dafd030aba2407bdf2030ab92c0190e60307f02457a8030ab8231aefc7030ab7330dce880307ee2402f5c60307ed2224fa030ab62b01a0ab,0x2113b3030acf2134d103088e18018e03088d18018e030ace1a038ab3030acd2102cc9c030acc210183e1030acb293cc7030aca2105ed8503088b2757830308872819f5f2030ac9211def030ac8210181c60308812047cc030ac72758c4030ac62903bef40307fc1e05b8820307fb2103fe82030ac5217c9a0307fa200ce1030a,0xae530048c030ae42972d5030ae32137030ae22950030ae1290682030ae02914bd030adf311afc030ade2003c5030add2912fb030adc2002a2030adb31188c030ada3105e9030ad92109d2030ad8291d030ad72973e8030ad62056b7030ad5210599030ad42102f1f9030ad3210491e6030ad22018eec7030ad12906fc030ad0,0x30afa2001a8030af920269a030af8300bf6030af72119030af63101a2030af52101c0030af4313784030af32102a794030af22943f5030af12909f3030af02130dd030aef20718f030aee3133b5030aed291b8f030aec2913ce030aeb280cd1030aea2128d9030ae9202a92dc030ae8301fee030ae7312cda030ae63101ee03,0xb902202c3030b8f2172030b8e3105ed030b8d310281030b8c2101ea92030b8b3101e3030b8a215d8f030b89200393030b882002b9030b87300790030b86207b030b85302ab0030b8421288c030b832008c4030b822079030b812873bb030b802001a687030aff290eed030afe280487030afd3011030afc3101da030afb210f,0xba42301a384030ba32303c6f2030ba22932a8030ba12103a1ba030ba02901d6030b9f2808030b9e2106a6030b9d2601ffd2030b9c3114cab4030b9b21028995030b9a2878030b99280181eb030b982001aff1030b973101e1c4030b962001a3a6030b95200ddc030b94201c97030b932008e6030b92300182030b91280af703,0x9a1030bb72b06d49d030bb62309e49a030bb52201ce84030bb42b02fe84030bb33201a9e8030bb22b09cd030bb12b0197c4030bb02207f188030baf220c89030bae3101f6db030bad2377e7030bac21488f030bab220699ee030baa221e88030ba92164cc030ba82b0bd29a030ba72371eb030ba62364f4030ba52b039cd403,0xbbc3101b2b3030bbb3056ea030bba2029bd030bb92b4cbf030bb82a]
noncomputable def Zbv:List Term:=decodeTerms #[0x15b0bd53c015b0bd43d011f0bd33d011f0bd23d011f0bd13d011f0bd03d011f0bcf3d011f0bce3d011f0bcd3d011f0bcc3d011f0bcb3d011f0bca3d011f0bc93d011f0bc83f01070bc73f01070bc63f01070bc53f01070bc43f01070bc33f01070bc23d011f0bc13d011f0bc03d011f0bbf3d011f0bbe3d011f0bbd3d011f30,0xbec3e01130beb3e01130bea3e01130be93e01130be83e01130be73e01130be63f01070be53f01070be43f01070be33f01070be23f01070be13f01070be03f01070bdf3f01070bde3f01070bdd3f01070bdc3f01070bdb3f01070bda3c015b0bd93c015b0bd83c015b0bd73c015b0bd63c]
noncomputable def Zby:List Term:=decodeTerms #[0xcf2873a7c04beca3001c2078dfd300c049d8c307b01e7a43001ed05c1300901eac53001c11dd0843401bf1292d43401ec0782bc3401eb0ad5b53401ea36d73001ba0695e430031390b13001e91587963001b92addb1347a43c5eb3401e80393eb3001e70194ec300110bccb300003f3c73001e611ed843401b62f9bf93004f3,0x1f701cf3001cf16d93001f61dd43001cd04d8f13001f50883300190019efa302b31cd3001f432e83001ca01859b3001f30de7442402a8b8442201ae984401f25e3a01f108c73c01c93df13c181183e03801c84ee4b542018816a3843601f0129ef23601ef01aeb9813601ee04bcc7a83e0186019ebc834201c70dc7ee3201c6,0x813001dc0291dc3001a4033001fe02a43001db3f3201fd103001fc01e8c83001da03853001d901c58d3001a10ad6cd3401fb09e8e532019f7c8e3201d706c6813001d61ba03001d50af330019936f93001d36ea8304622b33001d201eba93001fa0ad8cb30440dfe9d30019438303e08f23001f90ce6303c0ba83001f807a430,0x9f2005baaf0303f12002c7c4b3030bed2922c303089e2901b691db0301e51db8c43401e418b4e03401e30493973002801090ba3201b00ba29f3201e20582d93201af40a2346811a9ae3401ad0195ab3201ac038aa83201ab0ae0c93201e125f4a83601df14aac93401a807305d063001a7023001a53b963001dd123001ff08f4,0xe50308ab2903f791030bf42818030bf32102b199030bf22819a60308a9211cf70308a8206bec0304882102fcfa030487212dfc0308a62003b6800304812a2bd1e10303ff21018393030bf1293eb0030bf02a0cf48d0303fd2243e192030bef2a01f4ab0303fb290df790030bee3101cd9e0303f52802c6cd0308a0281e880308,0x4ba2139b10304b62908fb94030bff3267960308bc2906e1030bfe314dae0308ba290186dc0304b12902abdf0304ac280386030bfd280f9e0308b62932820308b5217ed6030bfc2902a6c7030bfb2150e1030bfa2074ea030bf93102e6030bf82010030bf7210e8e0308ad202a88030bf62904fbfa0304922159c3030bf53004,0x2004a3030c872010d50304de212bbc0304dd2901a8bf0304dc2904aac30308c62008b4ec030c862173a6030c853004d9e00304d62004ce9c0304d32003d99b0304d22903900308c421049a030c842805b7ba030c83280280030c823113e4030c81216cd20304cb291280ab030c802929e90308c23116b9ef0304bd2805ddf003,0x6af0308db290190be0304ff2801dfc0030c90304aec0304fa2104d30304f82003e20308d7206ad30308d4290eb0030c8f290ef80304ee201bd00308d22101eaec0308d12134c40304ed2904e7030c8e212dfc030c8d200af4030c8c29149a0304e72065ce030c8b2810860304e620168a030c8a2902be030c892123dc030c88,0xb4ec030c93210294a50305a821029def0305a42104d7ba0308e81e53fb0308e62327fcdd03059f2103adef0308e51909d6ac03059c1f01a883e703059b1e11f2ba0308e3271da3b60308e22103a6d20305932104f0dd030592280ae6de0308e12930b2ca0308e0201fdc98030c9220039e0305852834ca030c91313303058220,0x30c96294f940305d32b06ddba0305d22409d8970305ce240183850305cd2c17e7dd030c952364dab10308f0312ce7870305c42102efce0305c33101dfc90305c22704c3ec0305c12101fca9030c9429090305bd207c8ea60305b52231c1df0305b1247483f50305b02537b4990308ec2318e6860308eb2804c3930305ad2905,0x2c6c50305f5200193920305f32803cdce0308fd2b0acc9f0308fc2209edfb0305ee2203fff0030c992c18c2ee0308f92508bfab0305ea240582fd030c982e21a90308f62c09f2b4030c972a01f0ff0305e4230487d50308f52c01b0e90308f42302cfec0308f22b02fab40305dd2406c2a90305dc2b0a80ff0305d92c04e09e,0x306a02b059403069e2301dc9e0309892a01af87030c9e2c209e03069c2b05d7c30306982301af0306952a34840306942b05d2880306922a01f4fd0306892b01d1b2030686224fce0306852b2b8c030c9d221595030c9c21088d030c9b270aa8a30305ff1c01e8db030982250790820305fa2b0aa2be0308ff2041ce030c9a22,0xc4290382a80306c32805dab70306be204c9e0306bc2079be0306ba2801cdc70306b62901da9aa6030ca2291d9efd0306b32a06ddb30306b22c02b8800306b12c70f4030ca1236aae0306ae2331af030ca02b43c8030c9f2b55880306a82b079e0306a72a1da903098e2301efbc03098d24678e03098c2c348b0306a32b0198f4,0xaee20309a4200dd6e60306d421029785a3030ca8201987d30309a3200ca9a6030ca7201987d30309a2200ca9a60306d01e04ecb60309a02704a7a103099f2004c9030ca62e349e03099e2601b7b203099d2001d0d1030ca52101fae90306cb2601e8aa030ca42831bf030ca3210c9ecd0309981901fff70306c52116feba0306,0xaf291edc0309b020538a030cae213cf90309af290edc030cad2002b10309ae2101c8830309ad212983ec030cac311587b60309ac2948e8ec030cab310fd5920306de2a0afdd2030caa2104df0306da2105c1030ca92a12d4df0309ab2929e5a00309aa310ceae80309a92201e1e00306d82901de8f0309a5286be50306d62001,0xbc210499a90309b6210189d5030cbb215cee030cba2925030cb92102c4b10309b42104aeaf0306f4200d92030cb8310bff030cb72103f3030cb62059990306ef200299fb030cb52177c8030cb42002b9030cb32904f10306eb210ed1030cb22f089e030cb1310a9fbc0309b22106c8f4030cb02901ade30309b12003e3a7030c,0xdf030783270187ef0309c3290beafc0309c2292683030cc42101ded3030cc32901fae4030cc23174b803078029088f0309bf2803a60309bd29028e82030cc1210587cd0309bc290582f00309bb2104c3fb0309ba2a04dce7030cc02013cc0306fe2156b8030cbf210de8030cbe212883030cbd2901e7d10309b72107d288030c,0x912106c1030ccb297a9c030cca2119e0030cc93117f503078f212dc303078d290bbece03078c21028abe0309d12108efe70309cf210792c303078b211893030cc8200992030cc7210ca90307892901c5ca0309cb3104f0c6030cc629018b90030cc5297c9b0309c92140cee10309c82101e2d80309c7280f90aa0309c63101b6,0x990309e420029aca0307a321039da4030cd32149030cd22130cc030cd120019803079f2001de0309e2212ee9030cd02801d0d5030ccf300c8d03079b20028b03079a2938c2030cce2103e20307992919d7030ccd300187d90309dc2904850309db2113c60309da2008c38f030ccc2008e80309d8290cbd0309d72002fdbe0307,0xcfef0307af2858c0b3030cd92104de0309f22112dcb80309f129118aac030cd81f51b00307ad2301c3c30309f03059ffbe0309ef1f0191e1e7030cd72229ef030cd62114c10309ed200ee5af0307ab1e08998c0309eb2219f9b20309ea210ebeb30309e9290395f80307a72031aa030cd5282cd3030cd42105e70309e52906b0,0x2829dc40309fe2950f8f8030ce021028ed00307b72911c50309fc2003ac0309fa2124e5cf0309f92207af800307b629028e83030cdf2836fb030cde2776cb0309f6290bebf5030cdd220699da0307b41f0182bb030cdc1e7bf3030cdb2312af0309f529169b820307b21f3f8c0309f4210dca950309f32605d8d4030cda2145,0x307c3273480cc030a8b2a06d7ca030ce52523ccda030a892317b08f030a882329c9e2030a872410dfb8030a862b0f9e9e030ce42c04f2f0030a853053ebb5030ce32825cf980307c03136eeef030a842115b8a2030a83310188fe0307bc2124030a8129059bc60307bb210ae4f9030a80200894c2030ce22216bd92030ce124,0xe92c11e4f7030a9c2b6f98030a9b2f10e2d3030a9a242a8b0307d02405d184030a982c32968d030a962c0eb0c1030a952c43c1030a94220bcecc0307ca2c0ecd8c030ce82d06bee6030ce72b01c0f5030a922d06f497030a8f23028fd7030a8e2313c1a5030ce62b02d6f1030a8d2616a7d0030a8c2b02f7960307c52301ef94,0x2bf1030aaa2a31f8aa030cef290cf4a90307d92101e3930307d82b04a4a4030cee2907d5ed030ced210fe5030cec3206c5db030ceb2a75a70307d52202a1ae0307d4210dbda8030aa51c07f2da030aa42412e7c6030aa3272ed184030cea2306f992030aa0230fba98030a9f2409ffc7030a9e2202d4b70307d32408cea0030c,0xa4b9030cf92202d2ac030ab42c02fa900307e72c02e3cf030cf82c2eff030ab22301e4e0030cf7232e9e9f030cf62b0299cc030aaf2c0288dd0307e4240285e4030cf5241eae030aae2b76e10307e22b14ad0307e02a13a5cb030aab2908bf8f030cf42903cb8a030cf32201b0a4030cf22302d2bc030cf12302a5fd030cf02a,0xb6d9030d8121378dc3030d802b0b9de4030abb2c13e4a5030aba2405d0b7030cff2301cac60307f32201e4e6030cfe2b0181db030ab92c53b50307f12b13de0307f024019e8c030ab8234599ed030cfd2b0ac1c60307ed220198c1030cfc2301e1bf030ab62b01c097030cfb2b34b0030ab52328b5030cfa2b2d900307e92b0b,0x3088728088c9f030ac92102c4ca030d892714e6030d882905f0ae030ac8214cba030d87312ec20307fc1e0297a80307fb210281eb030d862901c9a0030ac42102c3a3030ac3216ae70307f821098194030ac22705e1c9030d852a0298b3030d842105f0c4030d832105a283030d82200191e6030abf200186a7030abe2802c1,0x20199e030d982911e7030d9729018999030d96300ba9030d95280a9c030d942901cb8b030d93200ac1030d923029f8030d912104fe030d902120d9030d8f2126ad030d8e3060e9030d8d3009ad030d8c2820b4030d8b3101f9d803088e1802c203088d1802c2030ace1a03bc93030acd2160c7030acb293986030d8a2101fccf,0x30dad21519e030dac3108a5030dab212898030daa2005ecd9030da929279c030da82813a4030da72803e8030da62001ae030da521019dd7030da420168b9f030da32110b4030da2280399da030da12163cd030da02105c2030d9f280195030d9e21039bad030d9d2002ad030d9c2806f4030d9b280a84030d9a3112c6030d99,0xe1030dc23104cae8030dc121189c030dc02802ab030dbf2108b0f8030dbe2103a7030dbd2031ff030dbc2020030dbb282498030dba2114ea030db920019b030db82839cf030db7283bef030db62005ca030db5300292030db4202be1030db33002b9030db2290a90030db1290af0030db03005cc030daf211dec030dae2907b8,0xd72a29cf030dd62a03b1ec030dd52b12db030dd429019fb5030dd3220780030dd22a4c85030dd12b02eea4030dd02304c798030dcf2301ad87030dce210d030dcd2801ae030dcc280891030dcb287ef5030dca2002be93030dc9293fb8030dc832059b030dc7310fad030dc6280fd5030dc5213a9d030dc4201d98030dc3210c,0xddd282596030ddc2005d4a9030ddb3014a9030dda3002cddc030dd9234b9f030dd82a30f1030d]
noncomputable def Zbx:List Term:=decodeTerms #[0x15b0df63c015b0df53d011f0df43d011f0df33d011f0df23d011f0df13d011f0df03d011f0def3d011f0dee3d011f0ded3d011f0dec3d011f0deb3d011f0dea3d011f0de93f01070de83f01070de73f01070de63f01070de53f01070de43f01070de33d011f0de23d011f0de13d011f0de03d011f0ddf3d011f0dde3d011f30,0xe8d3e01130e8c3e01130e8b3e01130e8a3e01130e893e01130e883e01130e873f01070e863f01070e853f01070e843f01070e833f01070e823f01070e813f01070e803f01070dff3f01070dfe3f01070dfd3f01070dfc3f01070dfb3c015b0dfa3c015b0df93c015b0df83c015b0df73c]
noncomputable def Zc0:List Term:=decodeTerms #[0xd8b9f536028603f5f53602851586883a028405928b3a01ee05e882ff3e0184199e983a01c204bd85300c01d6e1307b02e5cb30028309c4b03601c00380f53401be0692dd3401bb1483ce3401eb0a879d3402820180a0300302c2e3307a1083843401e807b2a030028106a2c1300110c9983001e60fbbb33401b61d89b43004fd,0x29018c03001905db0302b01d3bc30028f17302a1587302704ba9a30018d05edfe30250c98442401b984442240d444028e07a5dc461e4d923a028d34b23a028c01f8af3a01f133b83c028b09ae9a3c028a04d7c03e028903e0b83c181297f43802880480983e01c81982d542130384a83e028701de9b36018810f38c3601ef01,0x7830019b10833001d50aa430029a04dd30029908a0300298078230019902ae9b3048278e30029701c53047039b8b3001d302f9b23002960180af304602cb3001d26dab30029502ed304401d08930029401facc3001d006b830029304c4303e0ddf303c02f33001cf0fec30029205f63001cd03fbe13002912c9e3001f5028730,0xa7ed3201ab44f932029f0488c53201df1b92e83401a803305e01305d013001a56be03001dd04fb3001ff05f4b43001a40f3001fe51d83001db019e3201fd01fb3001fc0a94ec3001da10f030029e04c98c3201d9058699305402a7c23201a10a98813401fb0e84bd32019f0187af3201d70999c230029d048430029c4930029b,0xfd227f8b910303fb2901a781030e8e2108960303f52802ced20303f12001b189a0030bed2948c303089e292986af0301e505ed893401e40ecdc53402a501ed3002a403fc3001e30481853002a30ff13202a202b0d630028008a7a23202a104aea93002a057b03201b005ade73201e202c3f932681691d73401ad2ee23201ac04,0x1859c030e912102bde4030bfa2001afcb0304982907ea030bf7210fda030bf62901d2fd030493211ea9030e902111ef030e8f2117a70308ab2903fcf5030bf32101d9ab030bf22841960308a92114c40308a82002858d0308a73101dbd7030488214a830304872112ca0308a6205e910304812a329a8b030bf02a05f4a70303,0x4bd2803fedd030e982108820304bb297587030e972109fb0304b62903e2930308bd2a31e80308bc290285c30304b3282885030e962020bd0308ba2901b7fe0304b129479b0304ae2107ec0304ac280f86030e952007e90308b7280187f50304a5294883030e94303eb70308b62957f6030e932903d40308b5213697030e9222,0xc8c2926f80304e72003fdf3030c8b2836cc0304e62007970304e32903a90308ca300485030c872032a50304de2152a90304dd2958940308c6200398eb030c862108c90304da2803aced0304d6200796a6030e99210be7030c842802c6a40304cd2110fc0304cc295e850304cb2917f2ad0304c9280796ba0304c6292ec5d503,0x1e0cb7a20308e02011bfa0030c922001e09e0308dd3003ee0308dc201494030ea03010ce030e9f2909e00308db297e8a0304ff280892d5030e9e290b990304fa2102d1030e9d2004890304f82007b20308d7203b870304f5290583030e9c3102a4030c8f290fa60308d2213e9a030e9b2003df030e9a2932d6030c8d2074ec03,0x30ea52903dafa030ea421158f030ea32506c9ea0308e81e048bf60305a11d01bae90305a02104a88903059f21028caf03059e1801b1d603059c1f0191f1cd0305982901a8a3030ea2210389970305972645d09c0305961908dbe10305952101c2a80308e221049ba6030593210b83030592280c98bf0308e1291c8d80030ea1,0xc962901dfc00305d1240fe9b30305d0231cf1030eaa241ae687030c95234ba1da0305c7294abdba0305c62109bfb00305c42105ff8e0305c22705d28a0305c12104e1cf030ea931040305bd200187af910305b2245dc39f0305b12452f9a8030ea8300380b2030ea72903b20305ad290b8b9d030c932101e68b030ea6302aed,0xc9a220182f0030ead2a0194ad0305f32869f10308fd2b03ac94030eac2a04ecf40305f0225e840305ee22038edf030c992c0fdbfa0308f92503d4890305eb2b02fbae0308f823039ddf0305ea2401f9b20308f62c24dd0308f52c52cf030eab2d168edd0308f32301dfc60305dd2404b2c90305dc2b05ba980305db2b319603,0x306a1220194ed03069e2301e6e50309892a01a9f7030c9e2c6dfa03069c2b01a7be0306982301a2e60306952a10b503068f2028ce030eb02b63a703068e2a01cbc903068b2103d5ee030eaf2b01e0b0030c9d2201ffbe0306842a63bd030c9c2152bd030c9b2706d0c40305ff1c01baea0309822506f68f030eae250bba9e03,0x93f50306c52111d1b90306c328018fb00306c22105daf0030eb522048ad00306bc2004bd0306b62901d3e38d030ca2291af79e030993251b85030eb42208b5a80306b22c0187da030eb32329dd0306ae234fbb0309912301aec2030eb22369f50306ac2a0581030eb122188803098e2301b78003098d24028cf603098c2c67d2,0x306d42101a9b085030ebc3116acf5030ca8201fb8d2030ebb2601ffde0309a3200683d3030ca7201fb8d2030eba2108b9030eb93005fbeb0309a220028eba0309a02703848e030eb82104fdaa030ca62e1ae2a303099e2607a5ff03099d203d9e030eb72966cd03099a28038893030eb62940ab030ca32105ead10309981902,0x95030cae2102aa860309af292680030ec1281bb40306e4293ee30306e1204ad8030ec02902cd0309ae2101d6d80309ad2125fdcd030cac3121dfa60309ac2901bbd6e5030ebf290ad2830306de2a09ccd30306da210199e20309ab290a9985030ebe3102e9e60306d82934f80309a528028ec6030ebd2937d70309a42006b4c2,0xc829019b030ec72909a1030cba2920bb0306f52106c2030cb92101caff030ec62977a4030ec521019399030ec43009b40309b33032f00306ef2062e0030ec3292ff1030cb420059c0306eb2137f50306ea2932a70306e929039efd0309b22101daa1030cb02976dc0306e82802f297030caf2970960309b0202fb6030ec22905,0x30ece2903ede8030ecd216ac1030ecc2121d5ee0309c2293799030cc3292ca50307812111a80309bf280bf1030ecb2103ad0309bd2901a1b90309bc2978be0309bb2102bca20309ba2a7d910309b92139f3030eca290199df030cbf2167cc0306fc210b870306fb212d030ec9214fcd0309b72101e4c3030cbc21028da6030e,0xccb296bc503078f210fc3030ed3214303078d2901ccaa03078c210f9cf00309d1210a8984030ed22901a3fb0309cf21058ece0309ce294bd80309cd280d87030cc820078e030789296da7030ed13128e80307872021d7f10309cb3103a5e6030785300ce8030ed02101b2a7030ecf2906a4030cc52949deab0309c82104e88c,0x2101a0030eda3105960307a12954df030cd12001fc03079f2005cb0309e22102a984030cd0280191e7030ed92936d00309df216f8103079d2801c803079a293fbb030ed8210488030ed73102ee9d030ed628018db4030798297fd9030ed52103c90309db212ff90309da2002b3dd030ccc2048ec030ed421740309d7201cc303,0xef1f76edf7030cd72208a6c8030cd62109caa40309ed2012af8d030ee2261bf1f70309eb2227e5c8030ee1200294fe0309ea2116e3aa030ee03103f3a60307a72059a6030edf29018281030cd5281dd9030ede290abb030edd2902e3030edc210ec70309e52908b0d6030edb2821c50309e42002a8980307a32101ffbc030cd3,0x2223978b030ce12459f5f70309fe293dd7e10309fa2104efa00309f92202a890030ee51f0df0d6030ee41d05e987030cdc1e01b2b80309f5291695b80307b21f15e30307b11e078fbc0307b01f05f799030cda2137d9e5030ee32e66d286030cd92137910309f22101b9ad0309f1295ae4030cd81f3bb20307ad230195e10309,0x18b9e030ee92302b092030a892321cf88030a88232e80f0030ee82b09fd8e030a87241e94cb030ee72309c297030ce42c03ce80030a85300182d6030ce3280191b6910307c0312e9b92030a8421149b86030a833108af030ee621010307bc210d030a81291ceabf0307bb2105aae40307ba280495d2030a802003add6030ce2,0xf0240194d4030a962c0be9970307cc2509e8e1030a952c05d5860307cb2a09eeb90307ca2c07e3e9030eef2508aca2030ce72b01f69e030eee2508addc030a8f2301cd87030eed2b14afde030ce62b03abfb030a8d260c829c030eec2303eff7030eeb2a018fda0307c62b02cbfe030eea2b02c1920307c32721f1a0030a8b2a,0xe20307d62a47f00307d52202afa60307d42108cab1030ef32204daa5030aa42417e8b7030ef22a0289aa030cea2304bdce030aa02313c7fe030a9f240bb982030a9e2201ff930307d3240ec7c9030ef12412abd6030a9c2b03b39e0307d12717bedf030a9a240298b60307d024109789030a982c1debad0307cf2407dbee030e,0xef83203b595030cf62b02adf30307e42404e78e030aae2b01a5880307e02a15e1f8030ef72103bdf4030ef6230dfbeb030cf42906959a030cf2230582a0030cf12301d5dd030cf02a04dc030aaa2a3696940307d921148fdc030ef52303c982030cee290894fc030cec32068c9c030aa92a06ce030ceb2a018bfa030ef42211,0xc9c1030cff2320d7030efc2a02dafc030efb2301a1a0030efa2308e9030ab92c02838b030ab823399aa2030cfd2b0ac6d9030ef92c54f20307ed220788030ab62b33ba030cfb2b5ad3030cfa2b7fca0307e92b1192d4030cf92202f0910307e82403abe10307e72c0287f2030cf82c0aee030ab22302c5c9030cf7232e97b603,0xcdeb030ac82101f486030f852817ff0307ff2120f5030f842002d2ea030f832829f8030f82293c99030f812802c2d0030d862902e080030ac42104add3030ac321028b8a030f80290cf5e8030d842111bd030eff29019f97030d82204881030efe293ff9d7030abe2802c7f8ef030d812131beb7030abb2c05b9f1030efd2c02,0x3c7030f902006dc030f8f2101a693030f8e3163fa030f8d2826f703088e183af803088d183af8030ace1a029999030f8c210bb1030f8b20069c030f8a204b030acd21288d030f893101a8aa030acc2133fc030f882803fc8f030aca2101a2c9030d8a2101b3a3030f87214a8a030f862003afe9030887281c8188030ac92105,0xa6312ae0030fa52037030fa421039c030fa32903a8030fa2210485030fa1290ed1030fa0210ad9030f9f310bb5030f9e2010e4030f9d2001cb82030f9c285ee8030f9b200bba030f9a212c8e030f992032e0030f982008d2030f9721348d030f962014f9030f9529069f030f942803fc030f93220583030f922112b9030f9120,0x2cef030fbb213de9030fba2259e7030fb9220789030fb82904030fb71e55c8030fb6294e030fb5311cf7030fb4291099030fb3211dbd030fb2217b030fb12814c2030fb03101f282030faf2154c2030fae2010ff030fad3134e3030fac21368b030fab2003b9030faa293aaa030fa92159ec030fa83141f9030fa72002fb030f,0xfc62f01a2030fc5312fd5030fc42b0ef9030fc32b11a4030fc22b7495030fc12b5793030fc02a45aa030fbf2a04b4030fbe2a11b7030fbd2b11c3030fbc23]
noncomputable def Zbz:List Term:=decodeTerms #[0x15b0fdf3c015b0fde3d011f0fdd3d011f0fdc3d011f0fdb3d011f0fda3d011f0fd93d011f0fd83d011f0fd73d011f0fd63d011f0fd53d011f0fd43d011f0fd33d011f0fd23f01070fd13f01070fd03f01070fcf3f01070fce3f01070fcd3f01070fcc3d011f0fcb3d011f0fca3d011f0fc93d011f0fc83d011f0fc73d011f30,0xff63e01130ff53e01130ff43e01130ff33e01130ff23e01130ff13e01130ff03f01070fef3f01070fee3f01070fed3f01070fec3f01070feb3f01070fea3f01070fe93f01070fe83f01070fe73f01070fe63f01070fe53f01070fe43c015b0fe33c015b0fe23c015b0fe13c015b0fe03c]
noncomputable def Zc2:List Term:=decodeTerms #[0x3a01c20381a13002aa068a3002a935d5300c0198b8307b01c4d4300a09d130028307d2ce3601c001ade13401be099dd13401bb09cecc3401eb07c3c23401ba0181873002820af0300302faba3002a802fb81347a19ebd1347967b2300281228a300112d4ea3001e60a81e43401b6069ce93002a703b9aa3002a6058da33004f0,0x18d25853001f3104402af15e24402ae01d6a04424168f4402ad02f1f944028e1d90e0461e7ea13a028d59f43a028c05c8ee3a01f149b83c028b07a89e3c028a10a6b93e01c928893c02ac01979aed4002ab13ebd74e181e9ebd38028805b0e63e018817a4fd3601ef24b79936028566b9c03a01ee03b49ab83e018402a7b6e8,0xd8930029657e9304627a53001d24ff5304401d1ed3002940184b0304110b53001d01ecd3002b302b630019401f4303e08bd303c0fb33002b208ac303a1ffa3001cf08a23001ce01d9983002920482303309a530029146d430029032ec302b62d230028f17da302a0ec43002b102cab93001f454ef302703dbda3002b07cb430,0x3001dd07d630580297a63201ff0ebbcf3001a40d3001fe5ac63001fd02b63001fc088cba3001da0dd73002b8133001d90489f1305423913201a105feb13401fb0d91e332019f7f8b3202b7019c30029c14e83002b616b030029b0dd630019b20c83001d505d83002b51aed30029a06993002b45eae304832c83001d40cad3047,0xbe3002bc1fbf3201e302b7f93002a301e9d23202a23b923002bb2490300280029bac3202a104b9e63002ba19f63002a00189a53201b00391ba3201e20296863201af0586e134680f90fb3401ad02afbd3201ac03e29f3202b904cdef3601ab0191dc3201e025af3201df18e8ae3401a811305e07305d083001a7033001a57293,0x6e5030bf32130c40308a92112d40308a8200295b8030ffa29448e030487210ffb030ff93071f30304812a2c85cf0303ff2173da030ff82a06a1030bf02a06d69a0303fd2256bbd7030bee31019f9e030ff72956980308a12002f8b30303f12001b0e5d3030bed292e8703089e291cc0fd0301e5758e3401e408f2cd3402a420,0x308bc290287dc030ffd29348d0308ba2901fbaa0304b129538f0304af29339b0304ac2809ca030e952002c20304a5291dfc030ffc3115e10304a12159cb030e9222019e030e912153f503049a3001d3ce030ffb2115bb030497270a9f030bf72113820304942149f20304922110df030e8f21019a0308ab2902c8db030bf428,0x31082290bd6031081211db90308c6200194d80304da2805d9af0304d6200be5e2030c842803ed0310802003a00304cd2104a20304cc2907ec0304cb291794ae030fff2002c50304c92803fbac0304c62926b9e50304ba210182b9030ffe2008d2030e97210dfd0308c02106870308bf29058d0304b6290294a20308bd2a23e9,0x10862803a20308d72020a60304f5290ab2031085214891030e9c314d030c8f29039b0310842101ce0308d22143a50308d12128800308d0305e030c8e2161030e9a296aa2030c8d200182990304ea2042b50308ce310cc80304e7200388f50304e62021e2031083214e030c892107ee0304e22173030c882007c9030c872011ed,0x305ac2107eca4030c932101a7ad030ea52902f3030ea32502bccb0308e81e04dce40305a02101e1b103059e18098bb903059c1f6bbaad030597263edfb6030596190181890308e22104c0c10305922808c7c0030ea11e0d87960308e0200b8ede0308dc200ee7031087210e9f030582207f0308db295a820304ff2807a0f703,0x5ea240299880308f62c37ed0305e02515b5a10305dd2475bc0305db2b38bf030c962903cfe20305d12411d2f10310882304feaa0305cd2c0fe1ac0305ca2b078488030c952337869e0305c72947d1bf0305c42105e1b20305c22707bac10305bd207f8b970305b2241df1c20305b1243acb85030ea83002f5dd030ea7290a8b,0x69c2b03dbf00306982304dcf30306952a23f20306922a0395fd03068b2103ebd3030c9b271889b50305ff1c06e3d00305fc2302aea00309822507b5af030eae2508ead00308ff202cf30305f62a03cae7030ead2a09d1f80305f3281ece0308fd2b038ddc030eac2a540305ee2204c9bd0305eb2b0486cf0308f8230395d303,0x6c5210fa9b80306c3280197be0306c22102c1a60306bc2038eb030994281682030eb4220c868c030eb3232dae0306ae233cf803099123409c030c9f2b01a5dc030eb122199e03098e2375bd03098d2401be9503108a247bf10306a22a1a840306a12201efa203069e2301f6b50310892a6bf30309892a62f0030c9e2c7f9f03,0x188fa03108d2902bfab0309a42007ba830306d4217dbe8d03108c291bfaa1030ca82004face030ca72004face0309a1217c9d03108b2103abbb0309a027048df4030eb82105cc9d030ca62e23b7fe03099e260fbb9c0306cc2601aae503099c2160e4030eb72901b7a503099a2805a3cc030ca3210380c90309981901f58803,0xba0310922001c6af0309af2917fb030ec12807940306e1205fa9030ec0297f0310912904cc0309ae2130b50309ad211eb4f7030cac310ddaaf0309ac2901b6b9fa030ebf2909c9c60306de2a03c7c00306da2123bd0310902215fba303108f21078a8e0309aa310494030ebe3102c2be0306d8292ee103108e2061f70309a528,0x880306f52106cf030cb921019b8a030ec629019db00310972a27bb0306f22905ef030ec52101c99e030cb6204af80310962013870306ef2014b80310952115d5030ec32945ea0306eb2102f00306ea290ccc0306e92903dbf50309b22101a1b903109421018da10306e82802b1c7030caf295d9a031093303be8030ec22901f4,0x96b8030ecc211487a4030cc4214f8a030cc3295dc7030781211ea90309bf2805860309be2902880309bd2901bea90309bc2901fb9903109a2901f2b60309ba2a569b0309b921458b0306fe2101d6f50306fc2105c20310992914a80309b72101a4c2030cbc2102d18f030ec82946c50310982034f8030ec72901d0030cba2908,0x109f2905ff03078d2905e6ea03078c2104fabe0309d12104f0b4030ed229039dcc0309cf2146cb0309ce2934d80309cd281b8303109e2907c8030cc721019003109d2101d1ef030ed13104bf0307872022b8f203109c2903d195030785306ed3030ed0214a85030cc52955d5b10309c821038691030ece2906e1c003109b2901,0xa221370307a1291b85030cd2215bdc030cd120330309e32802a70309e2210380940310a42001f8b20309e02138b2030ed92906d70309df2169e60309de3141da030ed73103f9e5030ed62801eac00310a3212fa80310a2212a840309db211cf60310a12804c8c0030ccc2072e9030ed42101930309d72018a60310a02116f403,0x10a72332960307ad2301ba940309ef1f5885a4030cd72201f0d80310a62907bfd60309ed200acffe0309ec1f14bcc7030ee22625b8f10307aa2126d80309eb2231dc81030ee12002aaa80309ea2113b0d5030ee03144980309e92903d3ec0310a5286bd5030edf290186d6030cd5285c910307a42106a7d30307a3212eab0307,0x1aec0309fd212ec20310ae29150310ad2102e40310ac290da2ce0309f92202c7e80310ab2067e70310aa212af3030ee51f0e81fe030ee41d0ac7e20310a91f03fca80307b3283980030cdc1e0196a60309f52917e9c70307b21f42f60310a82704a4ee030cda2154f6b30307af286d8dfb0309f2210285c90309f12901ba8103,0xb7030a88232ad1fd030ee82b0ad69e030a87241abccb030ee7230581c80310b024028cfd030a85301f85bc030ce3285bb4c10307c0314ac790030a842119b4eb030a83310289fe0310af300f0307bc212c030a8129179caa0307bb2105bbfa0307ba28078584030ce22219a2d50309ff2c0182eacf0309fe292dc7dc0307b829,0x310b32b68a00307cc2505ef86030a942208c6c90307ca2c069c9a030eef2506bf8a030ce72b01d3ac030eee2503bdd20310b22b55d6030eed2b19d48c030ce62b04f588030a8d2610eda7030eec2302fdf7030eeb2a16a80307c62b3bc0030eea2b04a0950307c32726e684030a8b2a02fbd1030a89231df5fe0310b12b0490,0xa51c69f0030aa4241fe9be030ef22a03cada030cea2305c6f3030aa12405db9e030aa0230cd5f3030a9f240984dc030a9e220489bc0307d32404cbb4030ef12413c39c0310b52572e20310b42308b8800307d1270be4d9030a9a243a9f0307d02406fea5030a982c0f83ea0307cf240bf491030ef02414cd95030a962c05c9e0,0xe2030aab2905b994030ef6230580e2030cf4290586e2030cf22306a3fc030cf12353cd0310b6221fe1030cf02a51ec030aaa2a2287f80307d92114cf86030ef523028e93030cee290adfca030cec3205faf1030aa92a39d2030ceb2a63ba030ef42256bd0307d723668f0307d5226cfd0307d421059394030ef32201aaa5030a,0x10b82305f0fa030ef92c0de00307ed2274e6030cfc231895030ab62b3dae0307ec234c91030cfa2b61f70307e92b0f9890030cf92202849f0307e82401e9bb0307e72c01ddf7030cf82c4fe4030ab22303878e030cf72321f6d9030ef83202fcf8030cf62b02c6e2030aae2b79b30310b72349fd030aac2327b40307e02a15eb,0x290ac3c70310be1f33960310bd2202d9e10310bc22139c970310bb290286ff0310ba2821c1030d8421028be4030d83210ab0b3030d822035f5030efe29018affa00310b921049df2030abe280380a2dd030d81212dd39b030abb2c09c1aa030cfe2b01a7d4030efa230ab70307f2246988030ab823298192030cfd2b01e5f303,0xaca2101cab9030d8a2102b7e20310c21e73ec030f8721019df7030887281dcd8e030ac92106b3a80308821f59b4030ac82101b2a7030880216ed90307ff2161cd0310c121028296030f842006c4f3030f832803e8fe030f812806c7b80307fb213bdd030d8629298f0310c021269e030ac42101aed90310bf29019f88030f80,0x2904f60310d028640310cf2953e10310ce200385d80310cd2904dcb90310cc3115ee0310cb2813f60310ca2801d40310c9292ea30310c82919c90310c721048a0310c62120e30310c5211d0310c421519f0310c32016af03088e183f8c03088d183f8c030ace1a01c59c030acd2102cea5030f893102aae3030f8828068bda03,0x10e72909f20310e63107b30310e52902b40310e4214af40310e321700310e220059a0310e12103e10310e0283b0310df2127df0310de2021ff0310dd21130310dc2003f50310db3011990310da2134a30310d9210cea0310d82815980310d729059c0310d621010310d521550310d42109f50310d32904b30310d2297d0310d1,0x10ef2a01d2a00310ee237ecb0310ed2375f20310ec2302d40310eb2b09da0310ea230daf0310e92126dd0310e82912a103]
noncomputable def Zc1:List Term:=decodeTerms #[0x15b11883c015b11873d011f11863d011f11853d011f11843d011f11833d011f11823d011f11813d011f11803d011f10ff3d011f10fe3d011f10fd3d011f10fc3d011f10fb3f010710fa3f010710f93f010710f83f010710f73f010710f63f010710f53d011f10f43d011f10f33d011f10f23d011f10f13d011f10f03d011f30,0x119f3e0113119e3e0113119d3e0113119c3e0113119b3e0113119a3e011311993f010711983f010711973f010711963f010711953f010711943f010711933f010711923f010711913f010711903f0107118f3f0107118e3f0107118d3c015b118c3c015b118b3c015b118a3c015b11893c]
noncomputable def Zc4:List Term:=decodeTerms #[0x36028501dbf1a83a01ee01b0c4ed3e02c031f3ea32018402ea86a83a01c2048eef3002aa29b13001ed0184b73002bf50983002be0391b33401be06d7b73402bd0292d43401eb06a1d634028263b9300302a19c3002a839a5347a0eada434796cef300110c3a8300015fddd3001e604d4ae3402a704fea93002a601c6a33004fa,0xc43002c72c943002c628f330028f14853002b12ad13002c571b43001f455a63002b0478330018e01bb903001f302f44402ae01c6884402c41abb44028e29b0964601f25a3a02c371ba3a02c25fc53a028d7f863a028c6cff3a01f17bd63c02c118803c028a088ebf3e02ac01e68de240181dfd96380287018e9736018813f2ff,0xbf3002b51aec30029a08a03002ce58983402cd06d43002b45fd83002cc4ae0304721c330029654d1304612b93001d234de3044018ca630029401c69b304120f13002cb08853001d005b53002ca03b830019404b630019301f2303e05eb3002c91ac73002b211b13002c803ae3001ce01a1c630029270f230029178823002901a,0xb90a969f3601e00484893201df0cf1973401a811305e1b305d073002d20b3001a575863001dd048f305a02da3001a41e3001a31c3201fc02dbec3001a2453002d1333202d012d53201d90291dc3001d8093001a107a5d73402cf0896e53201fb04f0fc32019f70e53201d70dccb7304d02e63002b702f530029c2bc330019c01,0x30ff72976f80308a120019f810308a02808bf0303f120499dcb030bed292f9203089e2911a2d10301b41d943002d54cf33202bc1b8a3201e302d8c83002a30be03202d401cbd83002bb67e03002a179ff3002ba02f83002d3019ded3401b003c79c3201e21daa3201af07b1c634680abbd43401ad01eb953201ac03bfbe3202,0x932112f60311a4210fc90311a32801b0fe030e902109f9030e8f21109c0311a22103cd0308ab2901cfb10308aa2011bb030bf32101808503048d2020df03048b21019aff0304892802a6910304872120ec0304812a24b8d90303ff2104d3b80311a121259a030ff82a01cfed030bf02a09989c0303fd2239d1870311a02160f7,0xe8030e972102d40304b62901c4b40308bc292fe2030e96206c82030ffd2927e50308ba29019db00304b1291b800311a63018eb0304ac2806b00304a529388f030e943006c80304a42012940304a32901aeb70304a12101f9030e93292fd60311a53001bd030bfa2001a7e50304982909d4030bf72107b50304942101df940304,0x18a0311ab2809a40304de2176fe0311aa201997031081210da80311a92907e3030c86210d960304da2801ed900304d6200a879b030e992115f6030c842802e3eb0304cc294dcf0304cb2909e9d7030c802918bd030fff200ad00304c9280185a80311a82119820304c6291bcc920311a72110e80304ba216ff6030ffe20018c,0x20028df80308dd3013a40308dc202ebb031087210b850305822009e2030580214cb70304ff28088fb10304f92806810304f82009910304f5290ea5031085212bd50304f221380304ef2105e60304ee2010df0308d221128b0308d03002a5030c8e2119d20311ac284de30304e72003c486030c8b2807c40304e53107030c8921,0x20040305bd2073a4fe0305bc2902f1c40305b22413d6c00305b1243699dc030ea83002bcd20305ac2101d1b3030c932101e6820308e92120820311ae28430308e81e02d0f60305a02101bcac03059e1803fce803059c1f60e782030597264283aa0308e22103ca9c0305922802b793030ea11e0e86da0308e02007999b0311ad,0x2202c4b20308f92501f8e90305eb2b04fbce0308f8230298840305ea247ad70305e02517cc920305dc2b5dca0305da2503dab90305d92c65c30305d82301ffc90305d22402a6bf0305d12413afd90310882312a9b00305cd2c08e7ba030c95233ee8ce0308f03135bab80305c42104cabd0305c22703a0fa0311b0213a0311af,0x960306a02b32a003069e230281d20310892a35b80309892a4d96030c9e2c0f9203069823049fec0306912206bb0311b22201a0bb0306862219940311b12120c30305ff1c028cd40305fc230389960309822506b3ec030eae250dac930308ff2003d3030c9a2203a9c3030ead2a09eee80305f32861c50308fd2b03d2b10305ee,0xca32103e7880309981901a89d0306c52106be820306c32801e0850306bd1e17b60306b92903ed8f0309942807e7030eb4220186bb0311b4240293c70306b12c15d2030eb3233fba0309912336bf0306ac2a059d820306a82b03cf0306a72a1cca0311b32b438103098d2401aae703098c2c3bbf0306a42c11af0306a22a02f7,0xbe03108d29039d900309a42006edbc0306d421018eb9ee03108c291eb7c2030ca82010cffc030ca72010cffc0306d01e01acad03108b2103a3b30309a02704bee8030eb82105d9b4030ca62e1de6e703099e260187ff0306cd200bfede0306cc2608fa0311b52901a6fe030eb72903d3a103099a2802e1b9030eb62902a3b103,0xaf2912940306e4290e870306e22902b4960311b8211f940310912902ce0309ad2113af810311b72101c6030cac312fc3c60309ac290189c0e40306df210a8ccc0306de2a02f69d0311b62207c5030ca92a29a4b703108f2109fccf0309aa3103a6a5030ebe3101f1ef0306d8292fa503108e2034ed0309a52817fb030ebd2907,0x30cb92131fa0309b42126a00306f4200df20310972a78da0311ba2949b9030ec52101d8ae030ec43002ca920309b3301fdc0311b9287bb803109521238d030ec32935f5030cb42003a40306ec2103880306eb210eb10306e92903d3990309b22101aede030cb02901a6b00309b12060e20309b02023a0031092200190bd0309,0x5ed60307802901e90309be2911fa0309bd2902e2db0309bc2902d7a30309bb210280a80309ba2a01a1c70309b9211bab0306fe2102a6eb0311bd316c900309b829440306fb211cf7030cbd2954c10309b7210285db030cbc210297cb0309b62172c1030ec8290ee80311bc2807a2031098200af1030cba2902820311bb2909b9,0x2101efe703078b21018df90309cd2822ac030cc82001fb0307892902d5ba0311c0210691030787202bb69103109c2903fe890311bf2001bfe0030cc62901bbf1030cc52960ddc10311be282bc103078420229c0309c82101d4c5030ece2907d78503109b2902e0eb030ecc210bfbee0309c2290190ab030cc4212efe030cc329,0xc52901cb030ed73104e29e0309dd2001e29e0310a32140ca0310a22158840309da2005adeb030ccc2001b1e0030ed42105b80311c4280aa00309d42001aa030ccb290ca50311c32906e4030cca2108ce0311c22809890311c120398f03078f2108fe030ed32111a503078c210d94900309d1210b98d6030ed22902d4bf0309cf,0x90030cd5285b850309e62804f6030edd2908b0030edc2104960311ca2901e40309e52905ac950307a421029fa50309e42063e50307a32160c6030eda3107ad0311c9290a920307a12901dda90311c82914c70309e22103e48c030cd02801f6d90309e02103a80309df2133ce0311c728118a03079a290183d00311c6217a0311,0xf10307af2862acca0309f22102e5e30309f12902b8cb0307ad2328db0309ef1f5bc79e030cd7220291860310a62909fed70309ed200adac50311cb2103f4bc0309ec1f14c083030ee2262d8bf50307aa2152970309eb223384f0030ee1200387b90309ea211995e20309e92904fbfb0307a82032aa0310a52834ad030edf2906,0xb40307bb210696fb0307ba2805cfb6030ce22217baaa0309ff2c79b8da0309fe2920e1f70309fd216ecc0311cf210dd20310ac291de1c90307b62915b2030cdf2817c00311ce210184e1030ee51f0eecb60311cd1a05b298030ee41d03ddb40311cc2911ccfa0309f5291e84f70307b21f36c80307b11e019986030cda216efa,0xbd030eec2302dbcf030eea2b07edf60307c32724d4bd030a8b2a04e8c9030a89231bc3bc030a882329d2fd030ee82b0595f2030a87240efccc030ee7230392eb0310b02401dfe2030a853022cf030ce32801bfee890307c03158d7c5030a84211ed5a1030a833103eb840311d1290c8a0311d0280f0307bc2108030a81290b8b,0x307d1271a9dc1030a9a240383b60307d02403e7a10307cf241cef84030ef02414fefe030a962c06a1d80311d22b51b30307cc2503d6aa030a952c02f0d3030a942208aec70307ca2c049180030eef250781b6030a932351bc030eee25029ee7030a912a20e3030a8f237cb4030eed2b19c390030ce62b0389ae030a8d260e9f,0x320995ca030aa92a5990030ceb2a01daf50311d42a05d90307d7230386bc0307d52201c0ab0307d421059095030ef32205d0c2030aa51c0482ab0311d32c1bbdef030aa42401b59a030ef22a0390e5030cea2306deae030aa12406e7dd030aa02305b897030a9f2406f389030a9e2208dc97030ef1240e99e6030a9c2b089bbd,0x11d62203a1fe030cf62b03c499030aae2b2982030aad2b438a0307e22b12b70307e02a1eca85030ef72106d7d3030ef6230985ea030cf42904d69c030cf32201e0df030cf2230582a3030cf1236fd40310b62262920311d52268f5030aaa2a2ebfe90307d9210dd1b2030ef52302fca8030cee290ab087030ced2166c5030cec,0x1a5fd030efc2a5cb3030cfe2b1ac3030efa2307a50307f22475e20311d92316d6030ab8231ed1d2030cfd2b7d9f0310b82305a9a6030ef92c029fd50307ed2263e0030cfc2301b3c10311d823018087030cfa2b01e60307e92b09d6ac030cf9220282e80307e8240181a50311d72436f3030ab22302a6bd030cf72324b3f903,0xbf2966800311dc210ec8f7030f802908d1e80311db2968fc0311da2905fda80310bd2203baea0310bc220eaec10310bb2902a3c50310ba2801948a030d84210596a1030eff2913daca030d822001c991030efe2901c08dfd0310b9210f8690030abe2802e0be8f030d812138b8ff030d802b08cc8c030abb2c06bef1030efd2c,0x88b270691840310c21e1aed030f872105b3870311de280381da030887281dfbfc030ac92105fce50308821f01a99a030ac82101d0d3030f852838ee0307ff215b9e0310c12101fef3030f842005feb1030f832808b793030f81280bb1b70307fb2164d2030d86290bef0311dd3052eb0310c021019a82030ac42102d4f60310,0x2902810311e9211dde0311e8270ff90311e72137dc0311e62001a78c0311e5213cc00311e4200a990311e3291dd90311e22903ee0311e129019b0311e02837830311df3005bf03088e185e03088d185e030ace1a02cda8030acd2101a59903088c2072ef030acc2125c7030f882805c092030aca2103d7fd030d8a2101cbee03,0x3cbc0311ff2326c60311fe31130311fd1f15fd0311fc292fb00311fb2901e30311fa2905a30311f9210af00311f82901d90311f72010ba0311f62102da0311f520150311f42002fe0311f33107910311f2200d930311f131049f0311f02109b10311ef2107ea0311ee2104a50311ed200f0311ec2904b80311eb2003990311ea,0x1282230e890312812423850312802a]
noncomputable def Zc3:List Term:=decodeTerms #[0x15b129b3c015b129a3d011f12993d011f12983d011f12973d011f12963d011f12953d011f12943d011f12933d011f12923d011f12913d011f12903d011f128f3d011f128e3f0107128d3f0107128c3f0107128b3f0107128a3f010712893f010712883d011f12873d011f12863d011f12853d011f12843d011f12833d011f30,0x12b23e011312b13e011312b03e011312af3e011312ae3e011312ad3e011312ac3f010712ab3f010712aa3f010712a93f010712a83f010712a73f010712a63f010712a53f010712a43f010712a33f010712a23f010712a13f010712a03c015b129f3c015b129e3c015b129d3c015b129c3c]
noncomputable def Zc6:List Term:=decodeTerms #[0xa03c181ff9843802da464202d90cd34202d803d4ca3e028501d5d3c33a01ee03b7b4873e02c010f0bb3201840381aead3a02d71dd8f03601c405d3ea36018104c3f53202aa419a307b2fa93002bf019acd30028306d2b43602d6058ba33402be03e98e3405019b96300282638a3002a80296db34010c8ce53000268f9e30059c,0x29402c7b5304117e73002e006803002cb10fb3001d026ba3002df33fa34019403a5303e04e53002c810903001ce0182dd30029264b23002de07a03002dd16a13002914cf63002c703f43002c67edf3002dc74e530028f15c23002c57ec23001f45fd130250acd44018c188044028e249ee746028d32d63a01f12e933c02db0f,0x3201fd01bc3001a2013001da0dce3002d002a39f3201d941dd3001d82a3001a10b869d3402cf06b1b83201a00bfbcb32019f6c853202e4109d3002e315953002b705f530029c02bf30029b0fc730019b01d13002b505be30029a15ea3002ce01c6863402b404a13002e274de3002e15aac3046048a30019814c630019650e230,0xb8f3202d303bbda3401af06ed8e346808fadb3401ac02e1ca3202b906a5c5366424c13201a90ae9e23401df0acdb83402f0013002ef013002ee013002ed013002ec013002eb013202ea013002e9023202e8013001a803305e1b3001a7313001a5618d3002e7033001dd05ac305a3b3002e6013002e5033201a40e3001db01cc,0xb5201afb0304862905fc8d0304852901c4cb0308a5220abdb50303ff2103a696030ff82a01c4a10308a322079cd80303fd2214e5c70303fb2903859f0303f72101a1ba0312b4310ad00308a12021ec0312b32034a703089e2904bdfa037305c9f03402a5013001b409bc3001e369803002a3023202d40293a6306d10f83002a0,0x9db0312bc200cd20312bb2142940312ba20169a0304a52925ce0304a4200ec90304a32902cb8f0304a121039103049d2107f5030bfa20049a030ffb2108a60312b9210cf1030bf8201392030bf7213db80304942102ada90308ac292dd10311a32852f00312b8201d9f03048b2101a8d50312b7280184a70312b62106dd0312,0xbf3006e4b30304d32050f1030e992101f6030c823154d00304cb290efee60304c9284bfc0312be2930f90311a8211ce00304c6290e8ce30312bd2902cb8b0311a7211dd40304ba213d9e030ffe20019ebb0304b829088d0308c02123e30304b62902a3cc030e962040a5030ffd2925cb0308ba2912d40308b93123ac0304ac28,0x4f52913e20310852102930312c32103d20312c228300304f02108ca0308d331058c0304ee2007fb030c8e214be60304e9210f930304e72001d99d030c8b2814ed0310832103b60304e32904d20304e2210de40308c92902ce0304e028588c0304de2169f80308c6204d8c0312c12869990312c02115b80304da2801b49e0312,0x312cd2101c6fd030ea42101c3f30312cc23148ac00312cb2506db0312ca202ef00305a0215a8803059c1f61dbdc0312c92a4cff0305972657ab88030ea11e03b8f50312c81f1797840305852863f70305842938c0030583293fb10312c72102a20312c6281d800312c5205e850312c4305d830304f82005a00304f631049903,0x890305da25078ade0312d42404bcf60305d1241084c10312d32b18b6c8030c952336d3c40308f0310ca9cc0312d2315af90305c4217dbb0305bd206be5be0312d1310fa30305ba290ec90312d028090312cf30020305b2240ca70305b12413fab60312ce303cf6030c93210182bc0305aa29129f0308e9210ed70305a7224c9d,0x30c9b270798e80305fe2401a4fc0305fc2302b0940305fa2b06dda20308fe2b4aba030c9a2202abf10305f52004eede0308fd2b04d5c50305ee2204baff0312d62409b40308f92501d8f80305eb2b02f0c90312d52b0391ce0305e9260283910308f62c0292ef0308f52c0493810308f42320e20305e02511a6be0305dc2b78,0xb9f30306ae234fd30306ac2a42d40306a82b07ae0306a72a069c03098e234b9503098d24369303098c2c2ef40312d9241fb303069f2331f603069e2301bfac0310892a12ba0309892a438a0309882301c0b00306982303b280030986281fe60312d82903c3d503068b2103afa30312d722309e0311b12149fe0306802901b8f8,0x312e330010312e221020312e121020312e0310203099d200193f60312df21779c030ca4280cf903099a282cbd0312de285ec40312dd2902cde1030ca3211284030998190299b10312dc254eb70312db2904f6e90306c3280287dd0312da280fde0306bd1e0df70306b92949ef0306b82001b8960306b32a04c5bc0311b42401,0xe003108d2906eaf00309a4200190d10312ec317a96930312eb290bbfd203108c2920ad860312ea29079feb0312e930020312e828010312e71e02030ca8200188e0030ebb2601950309a320028e030ca7200188e0030eba2106030eb93003a80312e6200498a70312e52101f3e0030ca62e2fb2ee03099e26188ab80312e42001,0x312f228158d0306e22901a4fb0312f13105c50309ae2101cb0309ad210de3e0030cac316dc0b2030cab311ca2930306de2a07eea00312f029539c0311b6227ad8030ca92a40f1a10309ab291387990309aa310699e4030ebe3154de0306d72130e20312ef3007e30312ee305dd603108e2046880309a5280387d30312ed215b,0x2a2ec70312f42153ed0306f32103e00306f22902dd030ec52101f7f7030ec4300c870311b92802baed0306ef206e96031095214ed3030cb32922ff0306eb210d900306ea2909ae0306e92903d78d0309b22102ade7030cb02945ac0310942140f00309b1200183bb0309b0201d88030ec229128f030cad2009fe0312f32115dc,0x2df0312f92006cc0309be2927cd0309bd2903dff80309bc2902becc0309bb2101afb60309ba2a02aa9b030cc0200fca0306fe2102e6f50311bd3119fa030cbd290295ce0312f82901d297030cbc21208f0309b62153fe0312f73114ba0312f62067920306f5210af8030cb92101adce030ec6290193a70312f53002fa031097,0x12fc203ac60307892902c0860309cc2926fa0311c0212fa4030787202583b703109c2901d3d70307853001a2de030ed021019f9c0312fb2102e5030cc52967a5f00311be2801b9c80312fa302ba4cf0309c6310ba3dc0309c53101c2c80307832719ba030ecc2105a1f20309c2290498b30309c1210bf0030781213103078029,0x910307942903f5a10313823003ca03079121048a0311c32913bd030cca211b9a0307902101c30313812120b80313802150bb0312ff3059dd0312fe2901e90312fd2803bb03109f29028203078c2112b2890309d12110d0f7030ed22903ee8d0309cf2101b2c70309ce2901fb9503078b2101c50309cd2847f103109e290ad103,0x4ed0307a12901e5890311c82916b20313872805a50313863104b099030cd02801ba9e0310a42045b203079e2961d7030ccf304d8303079a297aeb0311c62108b9030cce2101b90307992905aeea030ed62801f9e00309dc292bd30313852108dd031384317cca0309da2009e382030ccc2001cec1030796210fc70313832902,0x2a7e90309ec1f27eef80307ab1e36faae0309eb2243d6ac030ee12002d28003138d211eb30309ea210f8bb1030ee03104dfa20307a8200293f40309e83001ae9303138c21019acf030cd52802a7d703138b203bb6030edc210e8d03138a3115c60309e52906a6f303138930028fdd0307a32101c3e30311c929029c03138820,0x9a030cde27019dbe030ee51f11c08b0311cd1a06a5f80311cc2927979a0309f52903a8f503138e21229aa80309f32605afe60307b11e7aaf030cda2101a09e82030ee32e018080a40309f2216db50309f12968ef030cd81f7e8a0309ef1f5fa5c10309ee254bb1030cd72207a19e030cd62106ac810309ed200585840311cb21,0xaf3002031395201de2a0030a81291798f5031394215ac10313932903f2fa03139229029ae90307bb2103f989031391301cd30307ba2805b0c80313902901030ce22215cff8030ce1240180ad8103138f21148786030ce02104b9d50307b72901e7e80309fc2010dd0311cf2101f10310ad21118f0310ac2914cdc20310aa214d,0x90030eea2b0badda0307c32715a1ee0307c22204e5d5030a892315cba5030a88232ed19f030ee82b07a9d1030a872412a1db030ee72302d69a030ce42c04f8fc030a85305683b3030ce32801ac91860307c03101e7ec950307bf2938e090030a83310d80970307be310586bb031397313fd30311d12949e60313962123de0310,0x307d1270fcfa9030a9a2406dfc00307cf24188b99030ef0241accd6030a972b02a6980307ce2409ce860307cc250a91e4030a952c0184e60307cb2a06cfe80307ca2c14dd030a932301b7df0313982303b9a9030a922d069cd4030a912a60a0030a902b2ec20310b22b37bc030eed2b198aa0030ce62b05b091030a8c2b04c1,0x992a03ecff030ceb2a3f97030ef422188d0307d72301ea850307d52202f3fc0307d42105e5fe030ef3220287a1030aa51c05bf80030aa4241dcf90030ef22a0697eb030cea230792ef030aa12408c2bd030aa0230da497030a9f2401d1e9030a9e220282a1030a9d224acb030ef12417a6e00310b52502fdea0310b42309bdff,0x3139c235689030aad2b56b80307e22b11ad0307e02a1c9acc030aab2906c29f03139b2b0cc2f9030cf4290498ea0307df2a12b1030cf32202e3c2030cf2230493aa0307de2b25db030cf12301b5ca03139a2a70f60311d5220382f0030cf02a5cd2030aaa2a1cd1ab0307d9210bedc7030ef5230382bd030ced210acfed0313,0xe9a8030ef92c03a0a10307ed225ec60313a12b02a4e30311d82301f5bb030cfb2b33d60307e92b09b6c4030cf922038dbb0307e8240382ae0313a02402dade03139f2b52fb03139e2b2bf4030ab2231086030ab12b0fedb8030cf7231e96b303139d2a7cea0311d62201eb8c030cf62b059ef20307e32c01bd95030aae2b12d3,0x313a62102da93030efe2903b8dbea0313a5211fb1a50310b92116e0c10313a4210bd6dd030abe28029b8ecf0313a32008adf2030d81214aa1bf030d802b0bda92030abb2c05d3b7030aba2403f6e8030cff2301a3d10313a2237ad7030efc2a14b9030cfe2b17900307f224469e0307f12b11dc0307ef2b31b5980310b8230b,0x2002d8aa030f832808c7b7030f82295ed3030f81280789c50311dd3001d5f50310c02102df88030ac42101c38f0313ab2917c3a3030f80290afed80313aa290191e00313a92111c5d10310bd2207f9cb0310bc2208bbb50313a821269df90313a7260189f40310ba2801e9f3030ac12904af8a030eff2914a6e6030d82205fba,0xa58f03088c2001849d0313b0215cfa030f8828058c8603088b2705fbd70310c21e02c8d80313af292ca7030f872105c08f030f862011bcae0308882153f7030887281fe6f60308842904abc70313ae2002030d892719dd0308812050be030880210186cb0313ad312ccd0307ff2172870310c12103c2a50313ac2968da030f84,0x2001f00313c12805c80313c02104bf0313bf290dac0313be212e0313bd2917f40313bc3002cc0313bb2027e50313ba210ac90313b93111c40313b82106dd0313b721018c0313b62102990313b5200a8703088e1801f403088d1801f4030ace1a639b0313b421020313b329020313b229010313b12f07030f8b2004030acd2102,0x13cd20010313cc282ce30313cb2907d50313ca21039d0313c9290feb0313c82801a10313c731059c0313c62002d30313c529038f0313c42104bb0313c331029e0313c2]
noncomputable def Zc5:List Term:=decodeTerms #[0x15b13e63c015b13e53d011f13e43d011f13e33d011f13e23d011f13e13d011f13e03d011f13df3d011f13de3d011f13dd3d011f13dc3d011f13db3d011f13da3d011f13d93f010713d83f010713d73f010713d63f010713d53f010713d43f010713d33d011f13d23d011f13d13d011f13d03d011f13cf3d011f13ce3d011f30,0x13fd3e011313fc3e011313fb3e011313fa3e011313f93e011313f83e011313f73f010713f63f010713f53f010713f43f010713f33f010713f23f010713f13f010713f03f010713ef3f010713ee3f010713ed3f010713ec3f010713eb3c015b13ea3c015b13e93c015b13e83c015b13e73c]
noncomputable def directions:Array Direction:=Z1v #[0x504802500018f0002f301d80d000405000000002001000900170e0d003fff1c9600002d02f10591000000308200088a00000f0003ff01e200000117290000000380004000000f0003ff3400000003166f0002b4007f4e0d001f0400000000020500140007040d000bb606d40000271beb3fff00000002e4000800000f0013fe,0x2d900048000000f000d4a000010048001dd0000005d0001e600000f000cd03ffb0000370ab102860000002b9600408000000f005b04800000000202f1440003990002d902b00d00052000000000170400190015140d0001a603ff0000000203a7010001be0002b302ac0d000a1f000000001900000c0013120d003a6d000000,0xd20000000070400000011001a000000100108130000000603000000040020000000100115200000000003000009000302000e0103ff03bf0000002502976d0003ed00028602bb029a0e01018e019c0000001b39520001ea0001af03db04800e01021000000c161f0000000c000200000010013302c0000007029b0186000000,0x376e0d030c06000000121f0f000900070c0d0302ba03ff0000001217060001c0000b120d0302c80197000002940c190000000480001800000f0302890480000001bc7e0000000001da001600000f03010000000002000005001f08100d02101f000000000001000e000000000e023e4a00000001d63b03ff001c001227620e02,0x2f102a903f100000001900030000000100411000000247b048000000014000200000f03394100000003ff01f90294007b0001fd02d40d03010300000020141c000d00190e0d0308c707d60000673fff109500000008f4006a00000f03601c000000019b038c03ff002f00029b028a0d0303ff01eb000000706101930001b400,0x2b24040000000200048000000010040e000010030100000020000c0000000f041f06000000011a08000c000f04020e0403ff7d00006703fc038a00000001a4002600000010040e0c00001f02080000000c0002000000100407050000001f1e00000000000000000010040a0c00000001181f0013000506020e0403ff01a10000,0x2b21b09000000048000019a00000010053fff178f000011d93dc6349000000013f6004000000010051d861a9800003fff03960bc80000001ad80003e8000000100501020000031a1f000000020000000000100516019000000004800399150002aa0001b602816a0e050201000000100f000005001f08100e0401ba039b0000,0xe0002000000100603b903dd0000002c03ff02830003b30002d665540e0607c60f0000029630b1408000000002ce003e000000100601000000141a0b0009001711200d05040000000005051f000e00070a000e05028d0480000033012400000003a30003e400000010051a1f000000010008000e000005040e053902920000,0x4040e0602fe03ff0000000124029d000282002b2c020e0601da02db000001ca3a0d000000048000039e00000010060e1500000c040000000020001a0000001006041f000015070500000011000400000010061f0100000b090300000010000200000010060e0a0000041f190000000400000000001006100e00001f06040000,0xd0701bf03c200000f0f1200000002e700048000000010070c1700000200000000000a002000000010071b08000004010200000020000600000010071e1c000000010408002000050b0e0e070d0f00000003ff1e010019002b1f02a80e06029202ca0000001502fd530002fa0003ee03ff520e06020b000000021b20000c000f,0x1008081f0000000100030014000302020e081d080000020302000000200006000000100803e603b40000000f340188000480004f01c501f20e0823b61ac00000318611a1408000000012e80001b200000010080f0f000000048001e170000200750b1c0e08200d0600000007000209080100000000000c000b001f0610,0x1804d0000000400048000000010097e7700004403ff02b20000000192006800000010091f0a00000200000000001e000a000000100903ff01840000003101d6090002c00001eb5c180e0901b601aa000002e8039004800000000188000a000000100903010000000508080009001f06100e080c1b00000200000000000c0020,0x2ec000000100a01bc01ea0000003300029c0002be00029c048003cc0e0a060e000000030a1f0010000619180e0a03ff01e30000002303c4038c0001cc004101d901de0e0a031100000004800c4300210001994901b40e090103000000131b070005001705200e090920000000090600000019001200000010096001c1000005,0x9e5d00110035662c0e0a0a1000000d02a603ff000000020000000000100a018002fe000002a201e2018a00000004800001be000000100a028003ff00000000043f0001ca002e0e0a0e0a031f00000503010000001c0008000000100a070900000520120000000d0014000000100a408016950000138e04ae02c00000000e8300,0xa00360066290a0e0b0a14000018140c000000160020000000100b0b1100000b0d07000000040020000000100b01cb03ca00005f040800000003ff0001c6000000100b1a0a00000e1f11000000030002000000100b2015000001100a0000001b000a000000100b03ff71000000025604001c005a3f0e0e0b0406000000048001,0x280000005b000190000000100c200201000000000420090b4b7900000003dd01e701cb0002850003ed01e904800e0b018e6c0000007904800191007c007e03936c0e0b140c0000000c2004800001c3000201b7340e0b080100000902ae03ff00000001000c000000100b11200000000000000000000b0b018c03ff0000000201,0x40f0d2001000001030509010f0001060d0d3fff15a401d002a90ca709b710922f110518b601b914833d500f0d030600000b00040000001f0002000000100c0a12000000020006001f000c09020e0c04d50cae000009846301fd00000003e6004080000000100c201d0000000000000003000805020e0c02be03ff00006328,0x2ac003e000000100f3c2a000000070d03ff0014005651018a0e0f670f000000048001de1d000c005731100e0f04000000000e1f000000000102000e0f011379020307110a5c3a0e4d1003ff02e00f0d0107000000010006040003001f160e0d021f00020006030003011e010502000f0d01020716000000021f04010704,0x720000001010050000000c201a000500000d040d10433f0000006b1f2c001b0003ff4303e60e0f0d200000010000000000170018000000100f018e028700000c000000000044000480000000100f02ce03ff0000001c340e0042001c27100e0f03935c00006204806d00000003d00060000000100f02a92400002a03ff6a00,0x1f0c0a0d1007160000000100000000110020000000101001d003db0000121a0f00000001de00048000000010100b200000000000040013000100020e10170a00000600040000002000060000001010161a0000000304060020000b09060e10090300000001050f000100001d200e1032b419f4000034e8369140800000000cfa,0xa9019f379a393fff018d02c704b81011018e02c1131e160c0d050502019c130480090b161011190c0e03060100000101200906080502101102c202980a1603ff424828184a01f6322201e802c602c810110f0b020217100f05051f09070002010a10110c51000000061402006d0003ff01ca01a40e1005000000000200000500,0x875e101302ba0e03ff01c76e03ca01a66601f402cc028f01ac396f01a93e101302a802820f0703ff2e5212102201e80020019601c001cc101303011a1a050c0602060c01200007070610130a0a00000a0f0f200b0e060000020f0a10131f3c0d2d2805160f0e033e710603ff7e01fc101118b23fab0702038801ce02e501a902,0x3ff1d380316144c1015114a02230c351113001707570603ff018a01f0101301be03c70200121e1701020a02f41d03ff3b03321013040401fc03ff12040004061d1e01d80a0200021013101f020000000001020e000000000e131b0a020308140c060c10201106020704101301c05f03b21f4b78301e5a018a02dd03ff393c01,0x3110610170fdc0cc059059001d423af3fff12b21cac2afd3955018102a80b9709ee1017152a092b0a10000f1009005d0003ff018601f21015030001fc03ff050501060a190501d807020004101503897c6c064c1d22051d07048065602c1f10101502000d05000704010308000000061f1c101506215c663d03bd7c01b346,0x2000020102020004061d071a05050a10171f7c0f02ca1010200a018a01a84302ff03ff4473461017051604190302000107070b161f070204101710048002e33e03052401a60194019001c1247a0191220f1722a82ad50c860d9d0ac502dc05b4019903a50ed33fff0fc90799078009ee06a6101720060500060a0000060e020e,0x600000000001019098001bc0000003fff11bd03a800090009cc0394018a0e1909ca029800000013963fff02840001a1004104ba02b00e192814010b408002a01601060001eb11255f20f623881017036d0237018705250f322a5e01850703ff3a01bc1017019f04800c2c292a2c0d405003d3018f039869670192101709,0x1a751d0000001d3502a10014001303d704800e1a0406000000191f000000060002000000101a0b5b00000001a8048002ea0071000b01d1460e1a0d20000001000000000017001c0000001019139025ad000001e401804f0000000c8e004080000000101903917e00004e34010000000480005e0000001019100e000010021f00,0x1b04000000001f09040000000402000e1b3e0c00000001b403ff1a00100009260c0e1b070000000002000003001f0c0a0d1a091a0000000102000000130020000000101a0d200000000000020011000302020e1a028601e4000003ff286000000001d4001e000000101a02940192000002ac03ff03ea00000062000800000010,0x3810003d0000000101b03ce1800000024303c0003ff006657200e1b19080000040102000000200006000000101b101000001520010000000e0002000000101b028b6d0000002a3101c800310002e003ff02a00e1b1a18000000292703ff000300564f018c0e1b029601ee000002a401a103ff0000000190000e00000010,0x101c01ca03bb000014180900000001c8000480000000101c121f000000000001000e000000000e1c028401e2000003ff266400000001d2001e000000101c10080000121b20000000040000000000101c0b6f000000028603d20480007b002f01f1640e1c01050000000300020005001f011c0e1b01dd048000000f0f1000,0x105203070408165103ff15563b16101d04021f1b00070a010503001b000a0000101d541e271a2e01a913531748376e094803ff03d6101d0d346d730d02d003ff0e0102b80a4f02003908101d02020202040202061f02000200000200101d03030000000000010003001f0e0a0e1c019702f800000b110e00000002bd00048000,0xf409fa0da63fff0cf201b302842101b902ee64101f050c00030400020100000207021f0810101d019c039f030d280e0d000a0a03ac3503ff01830e58101d0a1900000200000000001a031f070006101d019202d10306220e0b00060801c629048033032c101d1c2501fc03ff0f060a040c192301de0415080a101d01be3c03da,0x5070101900a0480181b0e101f01101f000000000001010e000000000f1f1a0d05020502000002021f0403030200101f02001f1b010f0a0303020119000c0b0a101f0100010005101107091f03030004030a101f0102050503121f02021c000300010502101f0503020000201c110408010100020706101f353d03c27a03d803,0x1216052d1f00001610052b1f0000180a052803ff00006703ae0000072703ff0000018d03ae0000072603ff00004103ae000007251f0500001b1c062403ff00004d03a00000072303ff000031038e000007220a050d2f1e0512110e07406d0203ff018201f8101f030200020100000405001f08100d1f7202ad00050c060f,0x45755028000000456200a0000045603ff0e00000455028000000e00055501100000000006537f00000600055203ff00004902ee000007521f000003160000075277692003ff02c8054003ff7d2a260380053f1f07020218053f01ff32195b01ee053e1f0c051120053d1700007f4a05391f0a000004331f0000031a05311f,0x1a00056102180020000561018d000004800005602000000600055f20060000045f350000028000055f0800000200055e4104800000045e0100000800055e1f00000600055b0f020000045a03ff0a00000459048000002e0005592000000200055901ff0600000458020000000458028000000e00055820000002000558080200,0x3fff03c301f5001500068c028d03a80e675a32000002ea1843000000048000260000001067181f0000000403010004000201020e670e1f0000050202000000040008000000106703934f0000410292048000000001b20032000000106710000200000563019404804902a6000562050f0a2000056220050402000561071f0e,0x6197203ff07000003eb000001a6038c09711f090012080000076f140a00001f00000b14096e2000001f1e001b0800000a6d02a103ff000001de00001603ea096c02b701c8000003ff000003dd0296096c200a00001600001d14096c03d529000003ff000002fe02d2096a03ff38000003c7000001fe02b6096904d802d10000,0x40c00060006101972060007e300000000003fff0002b62bb618ee00005007b210f800000011800001a600001a723d000000000003ff001402dc01c60000043c01880000000188000a000018720300000000001f0002160c0000000408000000080000000018722000040000000000150000000f0b000000030014000d0008,0xd1f0000000800020000187213000700000000000600000003ff3c000000031a650002c20001814a1972050007950000000000198500308a3fff04d900001a10dc28ca00000011fc0003d200001a7239000000000001c700038003ff25000002018602c40000000190001e0000187219000b00000000001f0000000404000000,0x410000000504803300018700029b018a197204c100000000000ff0003c91239b3ce200000c01de01ee00000040800009a4000018722300000000007e0003e1029903e60000000e0e0000000480004a000018727a000000000001b50001e4795200000701e903ff000000018c0012000018720800000000000b000e0706000000,0x1a720300000000000600397403c50000034b1800000002ee0004800000187203081b00000003020000001600200000107203003000000000001c00000059048000000002039b3c0003cb0003d70380197205000a00000000001200000001a003ff000000020291070001ba0002b5028c197203002600000000000e00000024,0x140000001108000000170020000010723e00000000006f0001ec028908be000001f440801cb50000000c93001bd80000187204000000000007000e0f44000010048001e3000000610001de000018720104000000200d00000005000e00000f7201004900000000005800079d0eba38e900002f09b702fe0000002de400408000,0x90419730501ff00000600018c00000280018b00000000000000550000005600187302010000001c08000000200f011b1f00000207100000167302001d00000000007300048007f726fc00007d22fb0fe60000002e9700408000001a720100000000000700203f02b800000702977e00000002f1000480000018720203,0x80000001f0b000000110c081f110000080b0c00001673200100001f001500000216000000000000001d0000001e001873020718000007051f0000181f18000000000017080000000808197303ff028000000001e53c00000001bc37048001e601bb000001ff3b38000016730b070d000007040200000d020400000000001f09,0xff00038a750003890000007600000f750100000c00200000000002040c00041810740e00000e0003ff560003ff0000005600000f74030000000000010e0000000e1a000000000004060000000620197302000000040a0000000a2000040a0000020a2000001573040b0000000b200000000109030c0200000c1f0a0000167308,0x1e7000001ff0196097a104d00005e0000310180097a0e0a00001800001620097903ff58000003a7000001ae0286097801f905000001ff000001b401ae09771f00002000011d00020000001e00000f765c00018e01e90003ff0000018e002201ad01e90001ad039810760a00000a00061000060000001000000f750480000003,0x7d1f04000000000a000000060320000500000309040000167d01dc0480000001db0012000003ff110000000000000001a900000001aa00187d7401d100007300028d000001d2028e0000000000000003ff000000048000187d0e00000a07001f1200000a7c070000040100020600000a7c160900002000001520097c7d6a0000,0x1f115000000038d019f03ff01f2038e000003cb1601a00000167e020600000000080000000a2002000a00000608200000167d020a1800000a1f11000018110e00000000000e13000000131c197d10080000001f0b0000001108101f110000080b080000167d1f0a00002000030000090400000000000000090000000a0018,0x7e2601bc0480000001bc018e03a70000048003a702d8000000000037029c000000029c018c197e0480754700007501ed37000047372b000000000001fc01c000000001c026197e071d00000009170000001f0f080a2000001e18100000167e0d200900002013060000090617000000000001180000001808197e048003cc0000,0x101000000010a16000000161c000000000008080000000820197e01a35b00000002ed04800000005f4101a402ee6000005c03ff420000167e20130000001c05000000150a201c15000013050a0000167e090a00000007020000001f0409071f00000a02040000167e2019000000080c00000008031f070700001a0b04000016,0x14000100000c02000000000000001f0000002000187f048003f0000003ff0002e9000003ef02ea0000000000000003cd00000003ce00187f02a002b203c9000002b201f80283000003c9028301e50000000000048001c000000001c00180197f22018600000001cb0500000003ff01bb2101cc0480000001850601bc0000167f,0xa0a000000000900000f090010000e01800206080000061014000008140e0000000000080a0000000a20197f130600000002200000001f0c13021f000006200c0000167f011400000200200000131f00000000000000050000000600187f5103ff00000001f36f0000000c018b5201f40b0000048070018c0000167f130b0000,0xce000280000e018206000005001007000f0000000800000f018248004701ec0004800000470001d83201ec003202ce10018151000051000280520002800000005200000f01817a000079000480510003ff0000005200000f018120000910001a0000090002021000021c1001801d00010f002000000100100a0f000a14100180,0x1ca000001ca003602800036000000028000000f01842000001f00160900150000000a00000f018420000020001e0000000005052000051a1001830800000700060100050000000200000f01831900001a00051f00060000002000000f01821f00001f000e20000e0000002000000f018201e401cd0000000001e3000001ff01,0x601000000060c290189010102000000000000000200010100000002000000000000201805000000000000000200000000000029018901000002000e0f000d0000001000000f018812000d01002000000d0012030100030810018703ff000004800001f502890001f6000000028a00000f0186020100010000000200000a0186,0x151d0b000013000000200e00190f0200000300000008020003171400000004000a00002a0189700000004101b30003ff02b502e200007600000001f115002e0601d400001a0000004b0a0002df01d501c1000000533a01d600002a01890a010a0000150000001f06000203020000170000001d040000000000001700000000,0xc00020101000007000000060a070000000a10290189048000000002d201ab002b2501930000038c00000001ce77001d71028f000036000000100d002a028301e6000000330383019e00002a0189010c0100000800000003170009020400000400000004110002020000000b00000001190500000020122901891d000000101e,0x6010600002a01890d0000001b0e0002100600002000000018050005050000001e00000005050001090f00000004000800002a01897c4f01f20000038a00000001c26100048001ea540000290000006501a000300b2c000001c300000002d745240000002f6e29018920000b00000c000000040e0000170700001000000004,0x1cc5d03c900003c00000048040020430480000001d30000003764001d01a101ff000000543c5000002a018904010100001f0000001615000300060000180000000f160000000200000100000007010000000002022901897c0000004f5700646b46000001cb000000019a3e00532c4700005a00000003ff40000d10160000,0x6000000060a00030b05000000010c0a00002a01892c5d01a80000020000001106007b3c01eb00002e000000051d00782b0480000020000000050617000000020c2901890b000000103900048003b901ba000052000000572e0002a701c0019b00004a00000002880700254f01b50000005c227200002a018901e60000006710,0x744e2901890a09010000050000000804000b0c01000009000000080300141f0d00000300000007010800000002002901891700000026018d0001b4582c000001d1000000232200028203ff01b500006e0000005601a6003f01bf610000002101b401a600002a0189010000000207000c060200000d000000010200101f0b0000,0xc00000e00000008110005000200001d0000001518140000000502290189030000000402000404050000010000000603000806030000000000000200001f08020000000a050200002a01894e01d82b0000039d000000039e028200019402b903ff000003e900000002c8350001e702e832000061000000039902b903cc000000,0x2901894d00000001e43d00234f16000059000000029e01db003b6f5000000b0000002c210044048003810000000385019f02a000002a018902cd02b501d600007200000014018d0001fb03ff01ce000001e0000000018e028f004f0d12000003ef00000002d1038802b00000006d1029018913130e0000080000000207000f1f,0x3a29001901874e000039000000520e00081704000035000000028e02dd2900000003ff03ae2901890107060000010000000401000107040000030000000600000001000000030000001015010000001f1a29018903050800000500000006060001070e00000b00000008000001000200001000000011061f0000000608,0x201000000030000000c0607000000100829018a03d701ea01ed000036000000029301df0002f501fe77000001b10000007837002b200b000002d70000003f0397730000000480038c29018a010000000b0a000401020000030000000d1000060504000000000000010200020404000000001f0e00002a0189137556000023,0x2a018a6c610c0000029c00000002a5070004802103de0000018700000002ac01a40062026400002e00000002ef02c301be0000000101bc29018a03000000201c0002080a0000050000001e1a0004060a000000000000040400040f0b00000012050c00002a018a12070a0000130000000b1f00120b060000130000000b1f,0x200000003000009000900001a0000001f050005040000000000000000002a018a03865702ae00007e0000000195170001f319028d000001cb000000029c4e0003ff5003af000066000000019d39080000000a1229018a06000000150f00040e120000170000002008001f041b0000070000000c0400151005000000040004,0x10004000000010429018a02891201f7000002d00000002f02a000029009028600000f00000002fb038b0003ff6e039100004900000001944c2c0000001d0e29018a018c0000007d0e00048003f10e00003b0000003e02004301a45e0000090000000e060042611f00000010010e00002a018a0b0000000c00000a000a00,0x9018429018a1f0000000c1300001111000004000000080a000a03060000000000000a0a00150e0700000003080400002a018a100000001b0b00110113000011000000200e0016031400001a00000019010004030000000001020000002a018a0c0506000020000000051a000d010f000013000000071b0016031200000200,0x6000800000a000000060e00080d05000015000000091f0006070100000003060200002a018a0c020e000009000000020700141f0b00000a000000081200060701000000050a04000023018a02e203ff019d0000650000002e3700028703b401ae000002a800000002dd35007702aa01b200003b000000019301cd018e0000,0x2f7020000018c00000015750003ff03e11d000001c6000000695b05000000020429018b010100000300000001050000070700000300000006020000000000001b000000120720000000170828018a0505000011000000200e000204040000130000000c0700000305000001000000070702000000020428018a07000000030b,0x3080b00000300000000040001000100000002000000002a018b08010a00001f000000160a0005000500001a000000130500000403000000000000010201000000000229018b01001e20010000000000000100001616010000000000000000001a1c01000000161006000025018b03ca03de1300000192000000751b0002f5,0x2100000001ef0292002527020000400000003c7d00029d01e203ff000001be000000018c02c9005c600300000023553200002a018b01b8029d03d800007000000002d701e80001af028003af00000f00000002ae029b0001f1028e03ff000020000000042335000000142229018b04000000080b00100f200000010000000306,0x1800048002a401dc0000250000007851003c1e1e00004e00000001bd70470000000e3a29018b1d0000001a020001020300001f000000160a0001060900000300000004000008091400000002000200002a018b05000000050c00010001000008000000060b0003060900000f0000000f200004020200000000010200002a018b,0x2e1d00004800000003b803ff51000000401229018b6f0000006e000024542f00006900000001d0650014341f000003000000120d0003df2003ff00000001da7702d200002a018b08030c00001a0000000f09000a000a00001e00000017070000000200001f0000001a0602000000070629018b03ac0296019400001f00000008,0x52001f01c301a40000750000002b01a20008111c0000230000002a0503ff00000001d802a829018b35000000019c650043019b5800002f00000001c60195006f01f5018400000300000018130002c0048001bf00000001c901e31a00002a018b0184029c019900002b0000004370003202c0028d00005300000001e502ba0010,0x3a2000007018d03ff0002e6004f2e06018d20001e0004000007018c0504000003000000080300020306000001000000080500000000000008000000080f060000001f1a28018b01000000050800090b02000001000000090c000d11040000000000000002000a0406000000200a1600002a018b227d01a200001f00000031,0x93010003000f0c0601927a0001c5000480000007019210000f00020006019220001e0005080601921f001e0018000007019103cf0003ff0026540601911f001c000b060601901d001f00040606019010000e00020000070190048000420000000007018f0300200006000007018f01ae0001ff000480000007018d03ff0003ea,0x1ff0001f06606019903d8000480003e000007019902a500018d0003ff02dc0601991d00330003ff039e0601980400050010000007019801990003ff000384460601970e0019002000000701971e001f000400000701953c00610003ff038406019428003d00018000000701931f0020001a00000701930d0003001f180601,0x793e07019e4a006f0003ff02e406019d480075000280000007019d1d00200018000007019d10000e0002000007019d0a000d0020000007019c0700080006000007019c01aa0003870003ff038806019c0f000a00070606019c03ae0004800001c54206019c51300198019f01e203ff02d407019a1a081f0d190b0c07019a01ab,0xf031f180701aa03ff1603fe4503905f4a0701aa02000b001f180601a901a40001fd00048000000701a8040009000f0c0601a803fd0004800003a200000701a81f001600150e0601a105000f0c0401a026003b00018000000701a0070008000600000701a01f00180005040601a00a000f0020020007019e03d51204801d039e,0xfa1303ff2f240701ae090010011f03020701ae675a50029501a003ff03820701ae20021f051709080701ae019a0001ef00048000000701ad070008000600000701ad03ff000394004d2c0601ad09ca000f9100208000000701ac16001f001d180601ac03ff0001f600039f02a00601ac019e0601f70504800d0a0701aa040603,0x80d230480060501000000012006051e001a021f08060320160904081a0407031e018f19280480510607030f011f040b1b100a0802050f03ff018703d702d801081c0902050b1f1a081b000a02090202000102052006015c1603ff2211656607000e003f32000501b604000d001f180601b104000d001f180601b001a10201,0xec7504090808022019161508000808036c018703ff02a103840f5518090801bf0401963f951584408006070b000a03f901a80480060711001303b801ef0480060711001f08120006070101952e195201c903ff03d60806090201060b1f1e07061517021f1e0506070601048002ad1401a5496d4608062011020903050407061f,0x58408f60cc220ac04a4070b2c03ff025e02a001ca2c070b07080220040004070b0601cb3d02d14602cd03ff03fc2c090a0b031504131f2002080a03ff04750f02f201e4039d02e7029a090a150025550204800609100002201b0606091410060414200407092f0191028b5d02f503ed04805e08080401832d03ff03ac02d902,0x2123fff15d81590070d12430003ff3c783a070d20018a048052018002ce36070d02801301c3546a01ce6a070d01b103ff4268601e01d8070d0701da1c115001f10480070d0b1f02180b130a0a080c05061d1f15151c04080c081f091303120f08080c02d101a41204805f03b302a402d258090c0900041f1210060b40801ba0,0x713060d00082002000713356f0185018d01f902bf01c90480081208002010110d08000812110014110c20061103ff028401c6205a02e8280711019303c501b7018203af039b6b048008100301d003ff02a802db019e6c5702091020140c02041802070f13161f0e0b1b1206080e01039e028503ff01bf4e231128090e0201f9,0x190620061501480036048003bb03e40715040004201b1e0615500003ff00123e061501b801a403ff1e446a0007153fff168a06eb058613a01e9003900715036920019d204f03ff01b503a80914110818101f020614166002806d01c45749020814150004051c2003200a091406000104071006130203ff0202bc02c903920480,0xa03e304805a06170200001d200606171604aa0202da1b0bdf4080071706039703ff01c21f1110071703ff028602b901e50184741007170201840480018c03cf6201824c5009160811010e1f060407160b201f16190e040008160b048026290180572b6f0a09160907010313170d1f04091609620052039d6a04800715060006,0xef01c80972091c380007000820120703040703ff29240e1a3a0002d900074a0a0e01b1552e5a03ff03c80e1a1b0003001a1f0000031c020305040e1a060302ea00050603ff3802ed0301ba0f492a0e1a028e0e0e0d01eb038b03ff1b0d1201c719230d1c0f1a023f00242d03048007196e68019801cd1503ff02c42208181600,0x1602040c2004071f060303151f0e04071f1b018810048002f50744071f712501b70701df03ff02d474081e1f041902080a0504081e270008031d0480061d5e16ba01f63fff2fee159b028c071d0c001f180902061d37080b0b01b303ff01f801a6081c0a021f0504010102081c201b0a0f02030200081c2d4f03ff01d7048003,0x3503080007331a03ff2c2a555601b7604a1020030000000003021f020205060b06040f200902e31102b70102c154048002d0028c029a029d6202e701a246102001001f0018020c0501020a000c07040f202fd722ec40805f17fe01a1019001e05e01871fc202a5049e0eb717d302fe10201103f605068105840be34080071f12,0x1a36410221c0012000d048010171f01c5580b01b1537c0f200200020000200201010b06000b05080f2027020187000c337b4e03ff019e01e065029b02b41c0f2001000700000307041f0a0e051114020f200200020002030404031f0100020d201106db370182037906c503983fff05ce05a60ae90adc16fb0c8c0998102001,0xc800bde018103be2c01de10260b01040030133f03ff4503006601c970500f2422004200091221510b200503ff1d10080f2407020803000101000a18040e001f000a10246c02db1d01b65103ff3748152e01f4731a2b1e0410243101040028273f03ff53080102b401e50182560f2202f00d04801f5738701b127f3901830031,0x8518ac40800c9616a507a8018703a605ec058b1ee614be03d005860dc622be102630c30cc63fff08f906df300baa480ea201f116bc049f02de17d504901ca6102667280f394e02db03ff36018503b601e601dd0801a443061026011f061200011813000e101300010004102604b008f902c3178302eb15dc21813fff098c0cf5,0x72d1f041006011602072d0516041f130902072d0100051f0502090404092c03ff018a01b4592f02bc10072b1f02802002af02b801f50480072b01019b3903ff730302eb01fc5c092a010000000120062916180002062004072905160420190902072903030d000f1f0c0e08280401000016010100060203020004200c10262c,0x2000072f018204805a73018e01a838072f0507031f050c02072f0101031f03000d0806092e19853fff1cbc0dfb10fe0afe21d4029c03a6092e03ef018703c502bc03e102fc1f04803a092e03d403ff7f01a0028301aa02e902a746092e0be602d83dd71b870ef102b2408025df20092e04130e1f180a02072d0d011f07060600,0x2cc118a3fff22da11b61030100000000d14071d0b1102081f12080f3050001e004158151e01130003ff1702040f300401c9030c0001ca01fb4303ff2b01e61e018714042210300b0000000c0f031f010e02070200020f3004001f0006040e05060300010403040f30011001000205090f051a051f0208000810300900081215,0xe903a02a127003ea043fff587f041032048001a70518020d01a2077603018e10011403cc5010327602bd1201db492f2402b0038503bc02a8710e048001fd10103201d703ff1f02b6253601e901fb021001b1523901d201905610320102060003050f04000b061f000408001032551eae0f01ad051c9f289a11873bb718e5228f,0x5e02019002800202018f0201018f200202018e01ad7d028003018d15152003018b048001c501c803018a1101200301895a0280480301890280751c0301881e7e028003018803d101c77c038f0480056f01e703ff03ae03641d20024b0e1f10034802e60480024703ff01c901b90390043a3e03ff03c01c043a1704a6001a0501,0x901ac0103ff01b50a01820c01fe01db780901ac1f00040108020208040901ac120b1f100401a8071f12120401a802d8039403ff020401a716150d200401a61f1e0201a00196028002019b1f1e02019902080201981d20020197201e020197020002019603ff460201950f020201951002020194080202019302000201920480,0xa0d01c204807c03cf02f102d80501c020081b17160501c01b0e0b20020501bd02d603ff03bc038f080501b915201b1a000501b90a1d1f0c120501b91d200217060501b8010a0b1f160501b40500031f08100601ad03734f2a3401bb03ff0603b80901ac070302040b1f001c0801ac2d3ebc3fff2af12e8a23d717a021bd0fd4,0x8e0d01c2020000000006021f020309080c01c2504a000f0200351702a40c01f503ff039c0d01c2060400000000030112000f1f1a0d01c203a00287000203ff0003f70373029f7601bc02a80d01c203f531000d01b80001d7511d03af048001e77c0d01c2030700010f00200d040f0104080d01c2170900030d00002002060708,0x402001f00191d1e080c01c3053fff000009c018c90125c1000cd01bf42dc40abc0d01c301ff0000266100019500327001b62a0c01c31f0000040b001100060e16060c01c3089203ee000015d13fff05d831b0048b08b513f91dee03b40d01c31f0400000103040001020202000d01c3081400030a005a1603ff2e31019d01,0x3ce03ff01a76501ac1c03ce01a701ac03ff651c0c01c5370428040502862802860480023030039e0d01c4010a060a1f050605030609090e0d01c4072008000c1f0b00001516000c01c41c00000404003900048002bd1c500c01c30200000000000300201302040c01c302f800004a240003ff00039f03d303e6760c01c31800,0x1b01ad1b01c80a01ca0c0612200601041204140a01c80505200a200a0601c71a19051f06200601c70e018a01b830048003c80e01b80480018a3003c80c01c516191f090a1f1520091a0a200c01c502b83603ee03a703ff038c02b803ee03ff3603a7038c0c01c503ff039f029a7901a401bf0480029901a303a07a01c00c01c5,0x205141f08050802140c01d901cc04807b0901ba01da01cc7b01ba04800901da0c01d9151f0a0000051609002000060c01d9030b0f0b050d0f0d1f030000040d01d8111412141f0d120d09050202020d01d8191f1a0008200700000708000c01d801ad27642701e64a644a3f03ff707001dc0d01d81101be01ad048001be01a3,0x1da110f0e0f1f100e100a1900001a0d01da02b64b374b03cb3537357a048002b702b7019e0d01da029e019201d901924901d101d901d104800383464601c80d01da16022007190e16201902070e0c01d901e90c03ff1e03a201ab01ea048003a10b1d01ac0c01d9048002a9496d3e02e903ff4a3d02aa6e02ea0c01d91f0808,0xdc161f15001f202000000000000c01dc010207020b04070401162020140d01dc060120000d1c06200d01001c0c01db03041d04081f041e070303200c01db0101011420140101200114140c01db1e0804041f0d1d032007030e0c01db13131d190720131d071319200c01db0201824c018202d902db4c02db03ff01af2a2a380d,0x1df1817151f16200601df02080c071e20020c1e0807200c01dd080d0209041f0701030e0a200c01dd04090b1f0d0a040b0d091f0a0c01dd18071f20091e181f0907201e0c01dd018d048002b301eb019f01e5018e02b401a003ff01ec01e60c01dd1f0d1b121605201c150e11060c01dd0b1108110911081120040202020d01,0x802a02802a0601e702f502f603ff01890480018a0601e7200d12040d080512050c0a01e60605050f06100601e301a301a40480028103ff02820601e30f03001000050406000901e201dc029c018f0480029c03c802a5018f02a5740a01e2525101cd01ff01ce02800601e15d5e7a7f7901800601e101ff028001c72d01c82e06,0x1df155204806f01bb446701852001c501db48572301985d57061501f006061f1a1f1a0601ed200f0f090f08080f08080a01ec167e019101a27e01f002ed019102ed04800a01ec0102000200010102000901ea201f0619051a0601e90808050205020601e90a0a162016200601e901a201a25e02805e02800601e701d501d502,0x1301f0020928120192193f522b0c0b0003b003ff23030f03040f081501f00c110e1418060512170a03011f0b060609040000001501f003ea0a4b0480039b5203c907192b2806028e01b2103201a304393c241501f06b2302d801cb4f2701af01e06303853903874c780d028507048003df4701aa1501f02e02dc,0xbf521501f1200214113b14290201b3231f4c071013000280029b1503ff03b61501f002000201030201000b010104000001001011011f1c1501f0010101010402040412090a010303021c0d131f04081501f04d5a614e01b90185584901a3048003c730261b2202f202ba02a8038140041501f001010601000001000000060420,0x40501081f020a000501051211030b0c1501f103071e061606080d1f08080d09090a0504170601121501f10e0101070803090a02040502031f020203000303021501f101a2612c048001b01701c354377f080a02e0145f140120231b0a1501f103d3028a028012018f01bc02bb048001e901bc038603a407080e01bc6b780701,0x1c0c1501f21602aa02c002b501c903ff4e01cf01833e407e230d310001b901b92166441501f20f400b14727f264e029a5202f62f04140503ff02b301ab038d30361501f10409030807050a1408140503000408150e01161f021501f12f1f284f01ab505d197c03ff2201a60853136b02a202ab3d01c101ba1501f10101020509,0x1b46e36018601bc03ff03cc3323280201b301f103a70192533e1501f25037181102114b196514070c0d048003f22029090a040c1501f20e050813180211080906050220130c0607010200001501f21e071620130c1906130202020d010d080f070106021501f2018d7a1502f2038b194c3714776c09048001cf02b03d06390f,0x1a0706010801041501f3020204201b040500050f0e010a150d030a060605021501f301fd01b24d028f02a0102901b8018e03ff029e01e12700275c5601b202ba02b5041501f32422480e27177f7701f73811280f0b1d038f02ee23048002f1018e1501f202020400010107070f0401020100011916012017081501f250173647,0x2f703ff01b3426f3357018b03da01cb028e01b502bc01861501f30191019a0a4f381501e801975001a001811e029b01e303ff4b0645462f161501f3090a000304010e09040a0702110d1f0300030401021501f303bb02f24950272803a003ff5f383d0502da3c03947966137e2f501501f31b18030601021a1f050403001604,0x2a9028a2001e1029e03ff01dd01de004b24281501f47201de6b5703a7048001f167018701935c384a38141e492e01d70194441501f403ff03a955074c4302f302955f23274c01303101925d3301b70180381501f42d74445948115e0d5002e703aa420e332302e1019d03ff02eb02f80c1501f31c018a01a63101b801860187,0x20051110041501f41d70018d521f3101f6028904806101b04d1c180401d05e02ad01cb0186461501f403b001fc01b402e50480019902b101af018101da0199416e02c303b402c201b3018f02b501c4721501f47f19650e56650f4a5903ff03867a50038103d2029501de3a091f2c1501f401d601805601fd02e26301cf019b33,0x8102c001bd02a801d704802a734a13210e635016431b2905231e1501f50414170108090b0a02140b200402050e04080401061501f5048001bf02bf080e03029802f9621a1c011323382e16187101df6e1501f504030a062f2c37386f003d3c030c0f018001ae02ad0703f704801501f401020108030101000112110000010219,0x494006131a0c646f1941280a08116501ee02d302ce01b104801501f52005195601842d7301901b02dc02a63413321d03ff02e3019b01cd01f1241501f501f37e7609323b048002af01cf03a802c860327f4e2e295802a801f2361501f5028202b73402ce0802c64303ca03837e2e4e750389048001c63501fc221c061501f501,0xdb02ea04029003ff019216180402901c031f0a04028c01d302d52080030287200d0302040284048003da2a0302830203200302830f0500040402821f0604020402801120020302800a4704800301ff02c904804e0301ff1f0206020401fe03e13fff03c805e00401fe0f3104800301fd04806d060301fd01ff2c0e120401f80a,0x1672595001b530090201002011000606011f0b020f0e191a0700020202000402bc2e3f12000402bc01100202af2301b501ff01860402ae0203100302a90101200302a70917028003029d0917028003029b01012003029b1f04030604029a152f048003029703f403fd04800302910e100203029106181f04040290019103ff02,0x102200609408029ed0e8220c325cf23950407090302041f0a0406071002d33503ff7402dc6c070715031f08160606071c03cb54048001d001e240070706d807fa3fff0ae601c20cac02a807071f0c020404100207071f07120910010407060d03f2019d601a03ff039a0705200906021f1a060501020603032006031104806c,0x70d03ff01a002a05401b602860196070d014303ff4a03fe01c9039d33038e090c0501a51c048001d71f018b5626090c1f010b0114030202080c03ff260300012a0d160c090c03d51be9140df91ef31c9a4080070b02ca02a76701be04805b01dc070b4603ff01813b4e01ae077340090a1001b10e0288252c048007090b0010,0x4192005010e0607131f0200000202020006091204031f1c0108061101af02cd038d029902ff048001a207110104406c03d7038703ff1e03c809100303e711019b03ff02b627397a090e010700021f0c0e070d5401bc3c02d01203ab0480070d0b871b903fff06ec07d012e20ab4070d201e1002021a02070d0e1f0310161410,0x18c01c902b40480028a09160900041d201c06153202d7191e04802703e00715101d1719171f0207150c140c1c0d1f1a07150408029001db03ff02be018f01ba5009141902f004804a4a01db0a7d5009143fff19c710fe02ec0ac001820d9210e403a209141b1a11010a1e1f1d0e091402bb03ee04e13fff33e001dd0de60713,0x21f060003060902000f2001350702ac01c71b0480071f0420030d091f06071f030002030d1f100c081e012000020611020302091e018b03a104be01a6028908854080071d0501200502020302081c0d2334028001e30001cc07190f0419040c2006190205042002071207173f01a80480019301e502ed50071701ef02d13a7a,0x100030209071f00201d1410261a00200b090a06020a17130c03090a0f240706000d120000000309051f00100b061022010600010102041f000203020001000210220b420334023502f6145e0a6f018f02fd03ff58028610200400040003180206000707171f06100f200209061f010011040201000104000e2003030a070e00,0x2ad01cc0480092c02ad01a25f212301c94a03ff02a2092c3003e9643404804d216501c8092c1a200a04041c04072923cf34e53cf02dc2408033f412a00729020722254f02a303ff0903d009280303040106040502200505050407080c102603e8039e02ac5003ca4001ac0a2b4e03c801963801d2048002b210260c0e060700,0x405040f3016091806200a1402020000080402000a103007010002d40283430480072f12ea01fa03973fff219c17bf38c4072f2009010e101002072f01ed018f786a4301cb03ff038602b0092e0801bf019f2204804d1b271e092e020520010802020502092e070a0520042d030a048002cb3b01ca062d03da02ac047a0502f9,0x8e0310020301891f191e1202057203ff5a02551f13000000000b000000160109031210103305030105000e0b050904000b051f060c1032141f09040f0600000106180118020c02103201ea4d73038e6002bb03ff740001bb1501d4416101ef02b81032060001000406010c050309191f0c0e0f30030000011f14010904080109,0x560d01c203ff42029d019801f20501c023019d010e03ff01e002bc0701ad029e5e4e01806103ff02940701ad01ce03ff135002a9038f018e019f3c0901ac7f03fd1d02b501a004806e0183580901ac0f0a0201a201b9048002019f100a0201991002020196011002019604801202019403ed04800201923a4002019101100201,0x1c501ea000043140504f543408023df01b80aaa0c01c31d000002410703d90301815d048001b80c01c30614a4000020a83fff5018fa440bbd17a908c6160d01c30a0000101f000c00050b04000c01c3090f0000140e19061f070d02000d01c3110e00001f000900011907061a0d01c2048015000201b7000183000c5a01eb3a,0x5a028501c30289048001c3028502895a01c304800c01db0d010e0020021f00001516000c01da019d6370631701d97001d902b903ff64644c0d01d807200800051f0600000d0e000c01d82ad22ad1408015ad3fff15ae0601cb2929401640160601c9060e161f0e170916090c0a01c804807a4e586301f503ff4d64795701f60c,0x204180203200c01dd02011f1704130120030218140c01dd0f0220150619101f0501161a0c01dd020816080c061606011f0606200d01dc019501d92840048002a4019528048001d94002a40c01db048003c303be6901fd02cc048003be01fd03c36902cc0c01db04802102c401c84702cf03ff02c3482201c702d00c01db01c3,0x2000d080102090a1501f001f73201c4038203e8048002de1803814902df01e901d102b37501ee01d559390192381501f0060520191f1a0601ef020a090b0a0c150915200a01ee1c161406161f1614161c0a01e202a602a60404800404800601e10e1315201310061506100a01de08200007000d1f0e000901de020204031820,0x204040e1501f1061103191f14010e000810000203060907010408001501f1020001010502000007010b08010201020a1f081d201501f00100020000000000030205050004020e1e101f09041501f03e624e01887901bd2d7702e102e0039f03e93b01c40b03ff02aa0288038801805c1501f01f060d01060c160510041c1b1a,0x4a1501f1130457373c018f4001c901b502b67201a401d603ff01f6126a03616101b01501f1048002c90d19147301ae187502e9311a019c018701dd01b603d502ea0603f901981501f101f9029a01bd018903e702cd1401db270d019f03ff2568019801f659019c03903f02fe1501f1011f1318040c070205040203050808140c,0x60405010102001501f201cf567703d403ff2b2c4b1f4a01cb0181039c02e338018c7f0c4501bc761501f202bb38028301f70401f303b77002c703ff029401eb53401364273c21039e02fe1501f2031b1f0c010a07180e040102010a080308060803021501f210042f032e0b1301a5612407334b7101c301ac03851f01cf0480,0x28b048001f41501f306070100020205090f1f1c031a0b0e1f0e111200121501f303ec03ff1301f44d01a603f37802f9380f2878235202fa6f028a3f01a0601501f30809010a07020104040b08031f100f0704030803041501f3140c200b07130b09151e110c050a040f000f14070c1501f3140b080f12021310050403022019,0x21501f407020906030310091a0906060e11200e050711060c1501f40d05071520090e000e000b0c040c070504020001021501f402201d000403171700130e0805000511021001090a1501f438723b02ba01c603ff1322355220716d6c01d902c201c57b01913a581501f41c19043136043a5b2115253b4b5901a523038d03b1,0xb13111100080303001b1c031f1c1501f56302cd03b25301f802c901f45c02cf01ba7302b003ff02ac01d401880701902c0c201501f50e0411080912020b0a121805170c0c20160a1200121501f503040c493e292c530601a901a6071a1f0186029003951803ff03e81401f4200818191e03190711020908080f180c07030706,0x970405100302951f1a140302950c060d0320000007029201ff01a601ea0302910d1f0d180402900f0e0403028503e70480038203028301ff01de440301fd01e701985202895f01a9019a01a91003ff1903e501a102d401b1606c0b2801281501f5020203060e070302020d000f0b13200705010a06041501f51e0b1104010620,0xbe0e10070f1f0f0c0702b0028001b957400402ae7a01b304800302ad1b051f1a0402ac201c1b170d0b080702aa6201b304800302a703ff03ca02820302a70f0e080302a7048003d502bd01ea0402a603a204802c03029d100d0e03029d1f0a050804029c15102003029b201f070604029a0a2005170707060702980607200302,0xa75555334001ba0180440b0403ff106810260303061f02000e0203080101000a0104102601000306022005120406011d01030a0610225a01d34201d84502f903ff018c0e2a028c01cb3743051e102203ff02a6019a353f02cc2c071d0a0f001f080804071701f428048019112c08071313041f020206000703020102c0020102,0x60007035801b25703ff2c01e718070320050300090702000802205701b401934b03ff039a07001f0405070c00040700061f190b0c00021313041a1e0101030f1a0a0601041501f3031100001f1c010c12030910020d01c312152001180e00072f010002010120062d0209010f1f0e0007291f0220041402062901f615018201,0xf20060d0201dc01d203bb03b203ff01e801cb58090c03018f004803ff02920286070b05061f00040a00070b1f000700180e191512090a010001050020060901a51ed0190582408038fd0cda07091f0000050602020208081f0a2003070100011c0d200607021f021c060e0007070203ff057201dd04bd40800705010802011f,0xfd0480071302950202c2029501b8048006110a0015100b20061101ad1403ff2624060407113fff20ca18e403f00b962cf004fe071106b1408008ca039816e237971cf6070f0f000203ff01ae01a8060d02a408bd083fff07c80ef60798070d048e119e40800aa40ff029da06dc070d03ff01d202872c7002b42e070d0e020106,0x10130d080800071701ff02bb02c002b6048003da620717010b7a02951501d203ff6c4209160601c503fc03ff02d6039701ee4c020916013501a8048001be038d02db029a0c0916150003000402040420091601977d253d02b9038b01db03ff4209162909880206e0408037cb3cb807151a12180414200607150101c8003b7801,0xfc02eb05dc1ec80ebd03a605b503e43a1024020003000000010f0102001f0302020f2202058f1e118f0101c406bb0fb509ee3fff13d61bfa0cd523c726ce03c21020171220000c0000000000100102070b0210200dae08a706c32c8b3fff1caa06d2071f0e06f5018001c701cb16c13fff1ef014de091c03000201002006191f,0x18414b808cf5410262503ff6002aa052902fc02b10801ec028c02c30313063e102601cb304803ea5040800ea10ffe03b118a608f118d3028303b302c908d4102624471301b71501ae028703ff4867605e071c020e10260c9079408006c50c4911553611935e12e14704b1138d058010240dbc2bbf03d316de0a933fff078108,0x972678092e0df32dfc079e3fff26fd15eb039e072d0e20070600070b1202092c040c08092001001104092c0da70b863fff05c409e20d8201ac072b0602dd0201eb3c05cb408007290a992cf007f6408035ed128302cc07290405070305040219001f000404040e260cfb058c01ef079b09d42bcf3fff06ea10e936e01cea1bd5,0x21c0410320501f200090001e102c2018703db01c5028f14018803ff0296018c10300f0a8c0403ea0308950b8802ed03e21f02bd013fff02ef1848103001a108018c029802db048008072f14051f060a1200072f0b1f0e050806100202092e1d071b141d18012004092e05011e0e08011f1200092e2f5f02e14e04800f01,0x200601ad1f0b000800100d080801ac0a1002019e1f0a02019d122002019b02010196200602019001028002018f150f2003018d02952d0480030189200d0403018803ff56025d0100000000010000000100200000000f32408014ef6d02f41601df149a01850ed43311da01fe2502bc39c209fc10322009000200000a00080008,0x201704040c0d01da4d03ff4e007e04807d0000595a000c01da10100d020d020601c903c60000304c0107a303408027d903c409f60c01c301050000010615041f010304000d01c31a0f00001f001f000711080c120d01c21f0300000c000d05011b200d080d01c20f061d201a0501b861003f03ff018a01fe0601ad0200000e07,0x11000f01111f120b01dd0d2003000f0a0d030f20000a0c01dd130b06041f031405200c03040c01dd01ef01c42b01c403ff03c92b03c903e503a5232302d80d01dc5a2904800901e503be5a048001e5290903be0c01db0480296101d1723c048061722901d13c0c01db080408151504151f0b0202040c01da120a0d0a030d0d0d,0x3ff01bc45028701a5019b01fc1114300182535201db51093a241501f009180c1f1813040c04100a01e80605010702080601e70a0a061006100601e706061f0605000600060901e401c201c101c303ff01c404800601e302ba02ba048003ee048003ee0601e10202011f0207000100080a01e01f20170518060601df12102002,0x1f2070801181701040302070600200d120300030002001501f201e21d137f723301a701a6203e5d264103ff202e370839351c1501f114940c9d05c840801682038f18c90abe078b0ff17201942c8e02b80bf302b82503fa04cd03b301ae1501f1030421175829090b1d0f0104624804800501030a0b041501f002ce01c601be,0x1de575801dd018603e901d602941501f4181c34048003cd324f0b5b01fd01d825019202e301d14701a45a7057181501f30104020f0f1f0100010204040605000400040002021501f3019e01d93b25274d1f6101815b018501e1000c0c5701ef02c703d82804801501f3040104030c0604080c1f1c030102000b0f190a050415,0xf5078009b202af37e507b53f9c17c4408028bb139d7c12a21eae13820bac1bca06cc15801501f50605000204010100021f15090605000504021201f40e020a2009150b03070506000608000403000302021501f41f19050004031711050101040004030a05030b08041501f45703532d018e5d02f804800187019d2f01ce0186,0x3029d4d01bd108003029b4a3903ff018804029a01d83fff0dc90dba05b30aea09b4070292020102030291675a048003028501100201ff0910020301ff03ff26601e0401fe7f760c0301f90f080800040320110d1a14060407040201061210041501f50518110502070a1017110e1f0800070c0d1a0115141501f502ea038c05,0xda14ef1fe6059707f808061f0e0400091607040806040206031f09040408060d0600070a20060533331b01ab0480286e07050317186a4d4304800703012006020805040b0209021f0602040402b41f0602040402b216151f020000060702b04b01f901ff01ae0402ac1f0804020402ac0b1502800302a701032003029d112002,0x9708f709870fed6407130302201d0b090510081266088408a63fff03f107850fd2070f200f050f1d0c0c070c0902200d01070602080c1f0200000002000200090c018a02a6048001d902f501e8060b03200611061d180709010101050b1f14080808012200081e79048007070401b95f03ff050186153a080601aa3fff0e9b23,0x4501a301d928071701b4048056423a029e01820717041a048001fc02fb3301f149038209165103f3391401fd03ff1602f80816020b2004030c110408160a6802ac02ad048003af74038701ee09160f150408080b142010091601f603d5038b03a7038b03ff1807151f0e090b0800061401182004040d0007040914408029c725,0xff21200e1a01a313f12209a10ff04080349b1903cf5d0ee605a64331720f1a02c13fff02943c0e9906951d8217ca0af60bb93ed8099106c813e311e40f1a03b508ef0cf8408038fd02338007191f3c1b657d03ff01b001fa0818350183051203ff02a601ae07170900130e02200617185138048030018b0292071704800901bd,0xc080f2004071101ae5d0480120a02ac3b211602124d02102002473301a2018f01f0031403ff600b4770019f280c10203603fe4501dd019503ff60071f058f408001f202d80cd624e903dc07af02f6091e4301f201e302b2048001a710071d050101010d170920081c041f0003180a040302091c1a000002010c000d01380703,0x1f010c02020001000001000404060f26537c1b029901b301ac0480019875019175019002fc31014a1022150402160153048000103b59018a03e23201a9018c10200100000200052000000305081e04090810205008dd01bb0af101a107c12bef01ac1fc008814525a34080348f19f410d8102003000500031500100300112019,0xf03b01ab006704803101bf01f0092c04190020191416072b010202050d1f100c082a018207ec09fb1ae007cd1099408007290d4e3903ff03d84b01e807290504200300020504082802060201b2020a15062a204a018103ff310612102608b30985068802bd0d8008e60d9f04d640800aa10c950cc108d610eb10f018b8102601,0x385a2301cc613901a103ab03ff01be01da1030040004000402001f040701060b08020f30048001971901d201fa01f81c072f201400080019131304092e079305dd7a408005e301a20da808b501e8092e0d090806030b1f1814092e051601020a200d0712092e0c390194408029b307c319a6072d0404001f0600020202092c01,0x890d1f1403641f0f0f1a043a03ff02b5000d0e0d01b909020502e41901a14102a0028610330d9307ef02af0dbd621ae617c10a9112a906923c17bb0b9b3fff0dc217ec103209b301d964049f6a05a801b6019c408013df0c0789128a0ea704d307f2103201c8332913018d13422101d06001881303ff124e2010320450021901,0x31ee18f21bb71dc606a640800701ad0301010a071f031e0801ac120f1518131e1f0c0801ac200408010405020701ac0c1f010611190809040901ac03fe01cb038704800401a60195048002019a0d200201970280220201961d20020192048003ee0201923fff6e02018f100202018e0d018002018e0f0d0e03018a0f050c0301,0x13fff000016b81ffd0a01b10f1d8431cc05f603a20d01c303ff000001b401ff000b0001e8038c301a0c01c30e3c000401920001f20002aa1701ed03ff029c0d01c2200100000b00070000060d04060d01c20297048002cd0398400501b902e31701ab03b104800501b912060408051f120701ad0b0602200002000701ad33c3,0x9f02d2019f01b20a01c80199019904800282048002820601c70909132013200601c70207060c2016020620070c160c01c520130e090906200e091309060c01c5018101f601d103cb03ff01ab018201d2048001f503cc01ac0c01c50301ae000017460306ee08078104ac11ad40800d01c30100000003001d000705200c0c01c3,0x1d9033f0000240d01da01b75001e0502e01ce01e001ce5f03ff01a601a66c0d01da05048006005303ff540000018f0190000c01da200000051f060000090a000b01da17030d0a2002170d20030a020c01d92013140e1a0c20141a130e0c0c01d904807c10222a019303ff0f297b2101940c01d96a01e802d203ff01e8038701,0x1ff6e000901de2430443302fe0480244402fe303304800c01dd01aa741703d82003ff01a9181f7303d704800c01dd282103ff03894602c72704804522038a02c80c01dd0280048001ff00018503ff018600007d7e000c01dc090d020420120902200d04120c01db130010001f05140f200000060c01db03ff2c6b2c0d01d96b,0x4080b030b100901ea0910061f1011010601020a01e60909100610060601e50910061f1011010601040a01e4050501200503040104020a01e20610050c10200d050d1c0a01e26c018a1303ff018a038d141314580a01e001de02af02eb048002af01f86a02eb6a01f00a01de180c13150c1f0313031e0a01de4802800047006d,0xd0d1e1f0a091c0a1b0807011b0303030708061501f007a618fb21f43fff08ea14c8019417e207e60284730fb911871fa10220e505c601f506fd02f302d21501f014019401a501c1019401c602d901a502d904800a01ee0102000200010102000901ec01100d201009070d07140a01ec200d11000d080811080a0a01ec04030e,0x2b01a67a1501f213040f0f000f1b08131f120d050401060104011a181501f21229362f160c4c521c2d4d6d290701ab632203ff018b018903ae1501f1100115155f100f03018f2501b17e0f122f1601ae03fd7c03df04801501f001ca051c02ea03ff145d1103ae072303a573029501dd4d019101cf02df01c801e21501f0090a,0x2c41501f20602080100000709110e1b0b021e200106040008081501f202b501be75028602a31d02ca01f3544b3a1103ff03946b2f5c2c1c13081501f2048001c702b8028401db28019301fc6801bf01b502f502bb0b02c701cb48018301cd0282341501f24b6701b302971a01ff1d22040480039b6402bb51038f02a002851a,0x2b0030305f01a3028103f503c035039e01b301ea03ff01ec029302a607029e1501f30cc62bcf1f8b118b2ef33fff01db2eb82cde1ad20ffe2ad011f639a327ad0fc701e00de509e407d102941501f3060b0301201e0008080c1b11021915090205140d061501f3040102103b2b29214b1e1d000d1f2d029b01c103dd048001bb,0xc81501f5030401020500090a000201081219021f1e1101f402800599079806f871068503f504ae08a31cb20795159b01e001ec0b2eed23fc0af23fff1bca24b61501f401a61c018a0183030188018201a902ac36124703ff029301eb3a132543083a1501f4130909020807021a170d020c171f080302020102001501f45e018b,0x3f04800301f703ff03d8260301f703040201020104030005060204030f101f140b201401f52d35646e01a839018b7c0e01c2048002bd6101902d01d901ab2d02e703cd661501f50d0e000d0901010306010f0e030f141014031d1f021501f503e401b702ab40276803fe01b502c502a1029d03018237490f03c703b83703ff03,0xc1f1a0702b0141217072005040702b003ae03ff03a3039801ab03100702b01f1e020302af201d130e0402a6191f1003029c01b4028001dd7c04029a7802b109533b03ff02f4070298130d1f1c0402941f141e0302911c200603029101b70e01ff01d404028e2303c703ff03da04028202dd01f604800301ff0f0e040301fd15,0x20004060a1012090c03a6028a04800b01d101fa26070b1904800801ae02c602f53802954c090a0b0402030510050d20090a1f1e190209200607090a1f0104040e020707051a000b1f11020705060207030d1f0c0c08043702a66e03ff2802c901d407031f1800040a160207031f14030202140207010102000302bd09150605,0x40f1a5e02ad0c0284048002f201fc071703ef048003920d0c039601b407170303bc0001f703ce03fb04800715019e36ab0e1dbd40802de614da07151f0f02000415048002b003018e592b1d2408121f0000000000000102091214bd0dd12ac510953fff16fb1aae10c730b2091008a932f903ed11c2408023d4209e070d1f00,0xa601ed02aa1020042700026c250480071f021f0101111e04071f030002030d1f1008081e250bf20e0bb010d714a34080071d622281153fff1d801dc022ce071d3fff218a08f80d921bd21fb008ae071d13a6088902f81ade408016a306bc071d0201c50181048001857502ca02d10180091c1409010a020100080a200b180009,0x3b018501f303ff03aa2e02fe5d356b05018410240116021f0000010301031300020102001022020001200000000000050d020a0d204d18a601b536ce030bbd04f309d03fff0c9018ab10e9018d018b088b03cc10200301c20b03b4005b274e03ff6001c1018507073f1c102002b701e03901c51e240321019e04803803eb1201,0xccf269d0eaf01ae06f50ca82fb80acb04940ae721ba4080028311ed03a1228c102605200a0d020a0a0106081d120009030c10260e06931908a0050a9401d101a40f8107bb071cff28d03fff18b418d01024030004000600000703000d141f0c0c0f244d03a00a01d503019103ff30203102a926143d300410240202a90303e5,0x1ea03ff0e0c5b01862b06092c3fff19ea0cb0028c07b81d9003ae072b05c928c6690ebb3fff1fc309a2072b1a182002001a040729200000000201000400092806020000020703000d021f0c0c0d2602e302b303fc03bf408022018a0199058204867709ce031a9c3de40ca6102615101f060000010003010607020a010e1026,0x4000120062f07060201072004072f01e00196463fff10ac0a07a6072f05050308200800072f03bc0ef62e03d108ad1f813fff17a214d6092e0d0904020e11081120092e050001031f10010710092e020a030d1f0b02072d247e297e5501fd03ff01b401fe092c01031f0401050202082c02048002904f243954510e092c1a,0xe61da508d906b401b02dac02dc13d61583408002e313e7068929ea103202d321eb08e922960d9d0cf913b51cc101ab278f2492408005b80beb5616f8103206000100021f010503010f0d1b0e060f3040800707d101be0ab801d302e576630595250aef01aa21ec1bc02f9010300101021f000002150200060400000402103001,0x3204000a0002010420050103000502040f322007000100200e0102020804080c1c06103225f917e504049a57408016e206b83d520a8806a912e60edd328b09cc10323101fe0c7106744603ff1e4901cb3e0d1f0f2a103220051e0406030d0105110911000e1d2010320b1c17020f0003020100180f04160420103201c025e612,0xc30e03ff000003eb02b14b03e001154702de320d01c301fe2d00007601a403ff2e57071138080d01c3091f020e0401a8642a01ff6a0401a72c9026853fff14d00401a61f0202019f01f5048002019d03ff1e0201910d200203018d3fff058e026901000000040800000006001f0001040f3202000000000b03000d021f0e0c0d,0xaa03ff01c502a501b20c01db200d040507001f03080e06000c01db0820050d0208080502200d080c01db742d03c52d02b601b203c501b203ff01b91b1b7e0d01da200701090f091f0210080a0a0c01d9020c0b1f0618020b060c1f180c01d901ca000003ff03be041f005a01ae36040c01c30c00001f1c000100060a04000c01,0x201101030d030d06140f0d070604021501f1080703080c2005040404080c0303000300010201021501f102010006030908020203041e1f010100000101021401f0150412000307120505050a032016070301050102001501f00918071100120411030a2003050d06010c000a05021501f003a001c503aa02a503ff01b203a003,0x1c001873801e62901bc02de03f30195018803ff02f740019d5d7f01b6361501f205020801050400120e0d0f0302020804201d0c1b021501f10b07010007000a09091f1e0c040c070d12060703081501f106d80f93690b810e8c03ab03af03d0049f04b204fd04d626d340800ae4189a3c0b0eaf4004c81501f1191402040410,0x8050d130a07020518121501f301ba029f654e247202d548028b085d5502d401ac048001b601ad08180284029c1501f325ce22cd03820fda109d43178313be03c77907bc06c01cea3fff239512df09fc08e313920e9f04f01501f34703b703ff01a0594802fa1b02de03b22a03dc04303433018b01bf757e0a1501f301957223,0x8a03d702a07f039e03a559048003906202ac01da2501b3019801d2371806121501f501b4713f01d302ac03ff77502801b63301ea07483f7c3646221d401501f528663d591c3e15533e02d7290382003c3b45182c03ff029e01e21501f405010702030001070910030a0000001010201411021501f3030005030602061f190710,0xd41191a87df1ae0501b305ddff2391f81592f313dd840dff860501b301d7dffeff4393f7980194cc87e50cefc4f65083bc8e0501b203caa475da9679a4ba0fea9e0185c4b60501b209fbb012f2a908f6f726e5a013f2f60501b228d231cf3fff2ef804029a09be05bc11ed0a9f40800b8708880702981f0c010404029602cc01,0x1dcaca5ddfee9739eaf4d60501b719a4a507a5c11fe1c9689c18bc880501b70181c5d9d703faf7fc0185c0d1d365a1daa361a6e2aa0501b6558f8fcb6a9bf1eb158ce2a05ba3a7fc0ef8c9f00501b60b9a840ecbab19e5ae11e5b320b0e00501b643ac85f321bfadaf2f89ad8050f685c60dc9ffd20501b36ce0861589da68e7,0xe879beee14e0fc018eb7d60501cd1da3e55192dc2a8dd344a8ee2785880501cd56aae8a911f8ade168a3968b6c8ba2e25a92f5800501cc4783d8fc3186a29115fdb6e83caea9c20ba887b00501cc0388dc77afea7ab8c616a1aa018dd1940501cc609bcbbf7599b3fc4ff4f8be3af7908225a4bbbe0501b723f4f9c43a88bfa0,0x8c0501cf63ae9612c8ec5fc2fe0eddd4728bea0501cf0ad4c536eef220839921c09e16ebd80501cf019285b09901c993b20190bc9ce770ec94e672b5a8980501ce11adf44ce7985e958c1fe8b86ccfd00501ce29d1d428e3b76e9c308eee07abb60501ce29a7beaf228bb2bb24d8d8e82bf4e4de02cda6ac0501cd79d6da14f8,0x11ecf8fe589bc38218cdb29a0501d109cdd27dfcb0688ea10ca0be15ee8e0501d11ecff80bbcd4198ace05f7ac24c7a40501d13ebdd8ef1886b2b426b7a6bb01dbd7f116aadac20501d00daea0198d8e26bbae37dbe850e8f60501d004829c1fc4fd1bc2e11fe9f024f20501d03eff9def23a3ef872ef8c0944ad3eefc0bd4d1,0xc425d5b1ae0f93b8f37584fee534e8eaa40501d35fedf501afe58c67a29e17ab8a48c2ec0501d324e78f08c4812dd0c125af258cc00501d377a2eff905d7adb27cfa9dab39c4fd9133edcfe00501d21898c5c523ecd58b0bd48fc81c98c9d807d48bb40501d211bae0199fa52ada8639949152b3b80501d23fce90e706e0b99c,0x2998e38805fbb5c45bc5a099239dadc60501d508f1c99d11c3c4a40dbf87dc04ed8cd60484bcc80501d5269dc703f8c629a7d50782d12da09a0501d57d86a0931b9dcc8c0198a3ec9f2da781f31289b5e80501d416f296db1faeed8d08bcd6b214a38f9c0b8bddf40501d403dda807b29d0b8fc62392ef2ac58e0501d4409c94,0x89adafeb018cfaa0a40501d73dedb4eb3ac9bce74eb9ac8b29fdc5c813efefa40501d73baaafe137a6e3b41e93b6b0229782e01993ad840501d71acbd0f93087d7dc4ad3a8d551afdcbb21a884e20501d63a94a5ac0bddb4d22eb6f0da2a99a4eb1ebbf09a0501d662d2bd0188d2c926808c13b7d1019c8a9c0501d638a7f2d4,0xff09dc01da03fb0bb316ec0cb309e2090c535403ff053e01940c070b021f0006120c02070b018d7a2e048042053c070b03ff6c01a44246019e1407072c03ff1a03b06e01e80c07070402e903812003ff03d45d7008062d4080573de711b02dc50290070501e504800382018502a7029a20070103ccf0b73cd7f6e850a2a9bb01,0xb03fff2ae233811de009c41c09162df13906cb01c408f604a809a809c0408009165b01e404018703ff17020713330480441a01b603b901e8070f1a0f1f0b04010102080e1f0a0a030d4080058330f914fe1ab233b01acc070d0b1f040606020e070d1f0e0f02081402070d0101b903ff2e02fe01b502bd019801a0090c029f3f,0x2003000000000007000900010902102401200401000d0520010311080207020010220203be0002a20201ed4080028e0383048318e50b8001bb16950ab70fc610200120002f285d0480071f712203ff161e2e06071f03c71180028a40802eed018908ba071f01080220170004071f0203ff3c0395187a01985b3a091e6c18df3f,0xa010306f02f03a03ff02b701ad1a072d01100213140f20072b1f0200010808020800092a5102e840048003ad018f14072948270f0c02de131f10681e39140546048001be102603836403ff4735045a04720f01b4211601bd2001e210260601000403162003081b0d0e0009040010260200200708010c030b010101040d260600,0x2d01a853020280012e0c01d90300020000100210200004041a0d01c44c018c000002a202ca048002ac02816e01be0392320d01c3201f1518110c0f080801ac1f06025d1bd521b740802da5099727fa0e9f049515ea108e2dba0dac01e5308d06d214d410323819952f01be0c19981fc908cf3fff05b51cd403e0118d02c83004,0x4021501f001150e02051f060c030608010c0e030602090606001501f02009150009040815080e0a01ea090a200f1f100601e344019501cb03ff01d101a44401cb01d1019503ff01a40c01dd3103ff03e303ff02826403e3645703b72b2b038e0d01dc314e03d340018a03ff3203d401894d3f04800c01db01a701ff540201,0x6502fa02936528018f019401f4038702a501da03ff7a10018901ba01e303a02502ed02c81501f516182f384c1303bd3b03fa01bc048002c3019908019201f201985a01dc3401a81501f50193029a01886b620903ed01a802c552028501b3271a0f03e504801a2301be019c1501f3140c0c1f0c030f0909100102020805060d05,0x9c10019003da0fa94080070701a709ab02d8079e3fff14ba098a070704041f0600060207070825400e3801e303ff03d208060103200302b50103200302b303d0089520800302a91f08120804029c03ff32317004029a1c081f0000000207029203ff01b8260301fc060301191f060106030a06020104010001040202001501f5,0x1102020a050720060f0200001f060014070d050e1f04040a06070d048003e001f2181803901c070d1fff0a841282059e0bb410ac09aa070d2508b33fff099c3fea199d33d506b531ec090c0405048001fe03ca02a84003a301ba090c0303ff2501bf2502d04d2e2c090c061a05000920110208090c060e1f06070306070b2304,0x5f811c322a6071702201017030f031808161f040101000a01070209160415010220011e0715011c031f040012071501451d02b82301ed03ff0298720914120d1f14070c0607140f0a13071f1f0809040914048002cb02a947477d06071301031f0d0b130212081201ed069208a73fff369e02f910ee07110913171117200a07,0x140d0610246e04b82c07e30bf13fff2f8e04a82fe408ed07b60c9324eb168d24119c10220f0e05000d01050204080e20020b080410200e05081704080d030504000c03031920102019591703ff02f27622071d51132d1f01d50385019b0480081c030700021f120a07170a01930c02b301e02c0480071702f40a91078e4080,0xe1f07090404061220080b10061030160f0320042f08200a03050c00072f392d0804802d0a6a430e092e01af15540ee7128e0ab14080072d02030a151f0104072d09b6069401813fff0b8001db05fc03d403e2092c04030e0307200629050902037c04800383027c47717f02fe028d60018810240702000f0e0000000509021f,0x110a100501c01120131a040501b9010900001f0e140701ad048067038b01b20401a801ff7000220401a7191f09060401a6051002019f1f1a02019e1f020201951e200201930f0e0201911f131a03018c1f051803018b4b0d0621062a0c0a0480019d003701907125401032030002200310180f07170601050103081032180412,0x200601e71f1f04800e04800e0601e103db0803c00480029d5a03db03c0029d0804805a0c01db02bb0b028c0403ff6d02bc028b04800c036e0c01db351003ff2b03947f36048003930f2c01800c01d90909201020100601c703a42c03a30002e52b02e6000003ff0480000c01c40a000001040036003722018904800c01c31f04,0x3b4836018b41425204800f7f7d018d54581501f002020106030003040407030406200007070706061401f00fbe02be08c304d20dd20ae919c9088e09a106b20dcb01a640803ab12405ae05fe068605ea20018c1501f0019901aa01df01e903e803ff019e019303c201a203b978790f03b13b4947018372681501f01615091f0a,0xa0e1f1002060005050c1501f10702001f02060509010008081f0609141210190d061501f10f120b071d13020d0100091f01060a10050a1a03181501f16502a638039c048002b31801e90177028d07134a65019c7e2c4b7d021501f1130d280d04050e013126634f003e1001ea03da028c03ff019b321501f00e22261f583105,0x2d4028b481501f30301010103020100000101110b1d200b141101f264187c17080f018d018f029f01ec03b501cb2c03d40480295c320178761501f20b06071e1f01020301040b071a1504080700030c081501f23f671130281f01b4028301ef019a02ac08355203ff02a101845e02c810281501f1010005030407040b0b1408,0xc081401f401d951018702ef0480018f01e80401e20e01c301b83001ba0189634024000f121501f41c048003e30b46390381038b0a02cd01d8765f0b53028f2001f013019301a81501f40702050302010a1f15040a0e091119080a120404081501f3019c2201bc01a301bf02e301aa01832403b34b03ff4c019b4d03ce039934,0x37096f66183047028701f803fd02c001bf04801501f5131a0305080d201f00160e080809020b07030804041501f502be01d16b03e51a03ff5d4e106a01b44901f201af4101a4019a0c48014a1501f510293a38072f1f224101e43901a90e0e0002f502a05803ff01dc02a41501f4090a0b010e0006051f160a02140f0c050513,0xff01c05d1e1801cc1a07033fff21dc09b9039204b426f405fc070112200d040402ae028001e301da03029d1003a903ff028a04029c0f90269d01a50acd07cf3fff2ec807029801c8039741029b4303ff02fe07029203ff03d61e030289011b1f1e04028201131f1c0402800c200f060402801f1e020301f70f3948140f26154c,0x93088001c73fff1db6058f08dc071103ff01a20a0b3f01c61607110902ec02ce018f0402a3039e03ff01ce09101f0e0202040f05a505d602df3fff07e602ba1ccc070d14162003071204070b1f080003011e0d1f16090a1f1c0802011a040709068407be0cb20fbf3fff0b8706ba0709018101e302b33fff2805e20cc8070303,0x31606061d03ff01ae04200c01c418071d0120071a0803090400091c0504010401000001010304200000040f1a03ff01c2240943641e071903ff0101952c40100007173fff118c03de14ea19d612cf07fe36e00bbc091620060100000a03010209142c02e403e7018903ff03a97e53019209140f04800101f97103db7a071301,0x3c01801701e20a102003ff01da015f5920142d091a01c801cb384a110192102001ad4a7101fa01842b79333e01ae018e0480003b018a4a10200904071008010703040a0820000308041020031a020d1f170c071f030002030f1f1008081e1f16040c06000000081e0950050f01e9018f0480071d0219002001140a071d13011f,0x1f0a0c0f2403dc0199434a07190b293d6d01bd0392114d028f04801024020006001c1f000e0307051e0607040f2203f2069501af08fe02d03ff93fff0590580c90049f28ad13ad3087128f229e10220114021f01010000020e0d060407020410220200000200020106051f0d04060d200202ff01018d03311b2501d203ff03e2,0x10b011f020810260bbe14a1408015b901880db6199a048b1c0cef099e17aa0183038f04c308bc102603ff02ec5e01a25c090301b702145d02f809456f01ca1026191c077a11048001d11e4f029f1c390c28000a10260fc711d01e159b390bc105da408003c018d904c903b4018b07d835301026010006001405040c05000f03,0xe092c010406062010070204092c0e0a1f06050a02072b61018c347303ff630a072b041f00070b1a00072b1f080201010a0207292e61093003ff4a2a0729180a0903ff2b114807290100000100010120050003000103020f260bf810d2019e038421e05e01f80608862c11d0583d05b640801a98102601010002000006040301,0x5eb6609c45e02f7019f08a0103223040211715825163b019f0903ff42085f24103005010604020f0806200107081b010a0f3006001f0c0306062f041f020f171e06072f0f8436e46e19d009d72ee13fff04dc13f2092e081c000c03171f020a092e03ff642e032d018e18072d0614000c05111f0a14092c2002030008031204,0x40a1f0404010304000d01c37001aa04800a1201be180701ad03ff090003180334543a0901ac01e00b03ff01e20401a71d1b20035a04806502280002ca4e346301a2013e3e039a01940a103216ff3d8e07a2059a33bb12cb328f06a406e218d64c12d50ee527dc408028e6103201fc01c501da2ebb36048d02e340800583,0x8002be01942e3d5303841501f10404030208030d0605040504201b000200060201021501f002bb01ce03ff37039a038d019839029e018c03fd01c46d018a02e77c01fb3c5f4601881501f002cf02e402d00003ff02e304800000393a000c01d806120f1f0614060f06121f140c01c513170c0e0b1f140b0c180d200c01c51c07,0x8202c66c019201fe1501f301c701fe365d322b3c01b37735376d01e704800298461d280d54461501f31e001e271e0901a874029a018b44473601c001f44203ff03bd01f701fa021501f202d102e00e01c401bd0802af7d03ad0299048001e601ac2c01d8018e01870614263a1501f2334b4f79403f753502a34414237e02cb04,0xc06093ce67dc9020a3820180b6d00501b222ff902ad6bb07d7ab3ef9ce14a3920501b203ff01cd4d01920402ae080f1f0e04029a3fff0ccd058d0cd604029a19c140801cd2098f1911a302a20702980c07030600060710050c010e041f1c0409100a030e1501f5751101871d1e025603ff03a936019401ca7d01dd02db01c401,0xbb7db3c4f51084c548cadce834e8e88e0501b633c8e48224d2d581589bb98202aec8ef27819df00501b629edb08b06bbc79914bd8bc637eef4b60e81c4aa0501b361af860cbfc860c4ae0bd4f06d83f60501b302aefc27b2f0198bc10bf8b20ea7b00501b301e4c295e922d0b2f201c1f1e2f757c0f09e7a91a3900501b207c8,0xfa24d8eee40b99b9ca0501cc449375d9e27595ce1bb08a019189ec0501cc5cfed0d50185e0b7ca5fa0f5d836bf8ee426bfc1f20501b73eaceb8e2e83ce8e21f7dd984ab8dc830c8bf0f60501b70ddee1b104f2cca817b2d9810ec6c3f71ca5a5aa0501b73a9de7cf0dafdc8047cdc3d101f9daf1b501ecab95b60501b67dc3c9,0x4ae19058a0f2219eca6bffda0501ce1db5a81efbbd01c693269cce07a1920501ce0ba8fafb06c8c0db08cfe0880db09aa802879fac0501cd74caac1ce98c6d87ea15a6c80189f0f40501cd16fdeb5fc9d83ae9a53bde9e24e0b40501cd01a0e5bfa533badc01a0b284c96beed8e06ca293ba0501cc1ce6939419bfb59903a6dd,0xbb82c60501d0109ede4e9f885ebde406b38454d28a0501d013fbe81ebddb0ac1f33df1d21fb3f60501d021bfa1f71dd0dd971e81d4ae21f0998c30f7960501cf53f7e60a9f9c579fb60dc6ec61bed20501cf0fe5a12987c013c19525abcc15c6aa0501cf01a7a0d1a107a4988a019ffcb9976ac3a4c871e7bcd20501ce0dbfe2,0xd1ed9e0501d253e3f3a417d3a5883c90ce9a3bbe878f23eae2880501d20bc6e1e522bcb4eb16f5d38608daecec19e1c8800501d22ffaa5bd07b3cead10cfeade3996c1ee099c9cb00501d14ccce402b2bf62d9f813dad460a7b80501d10c87cc65e4ce3987a120d5de2cddaa0501d132e5a69313a9fce61fbba9ad079185e01a,0xd0a48b2c8ae9bf05bac5b418ead8ba13a091840501d40cbdf20887df14c5d21993eb219bca0501d42da3d98714e6d0982e9fe5b315e2dcc34386b5ce0501d326fda0d40be4d1cb10acdfe12bc5aee904c88e960501d30592ffcc1e96c8c217cc97ac0bddb0df06cab1940501d36385d68d14a4949277a9ea9f01a4f681af0190,0x13a0b9e22cfae7fe0501d62cecfbcf0af6cf8121f6accd04a58bb606d1c3ce0501d608dfa1a839a6e6fe2f81d2cc1384b5d90aa594b20501d50795cb82038eeaee1ac2af9724e6e5871dd19a860501d50ac0aea103e6ccc8028febdf04c9f5fa05f6b8a80501d575f7a1ed2fb0959c01a5a7b78974f3efe345c3daca0501d426,0x11040a040502111320090c1f080e05011202070507ebd78032b3b4dc54fc9bc9018f9ba7a50187afd0a60501d755edf49144d9d9c361ebe2af38dbeba81d9288ea0501d73ca7d98540e6e6d021cacef21d8bc1aa1f9c97dc0501d70ad2c0881ca1b6cc11cef6c301a0a0fbf50183ffc5aa0501d60df4bec1409ba1df32a6e3a0,0x2b04048002996a018f0f01c37400092a150113001306201410121106150a040f201512160104200407191a200b02020006171f0102070602060008161f0c03020a100207150bbb1cca3010fb3fff03831a07130201a00002cf028201cd048007110b000e041f050f1a0a0910032004020c1b0e070f1e04040202080c1020090c,0x2019006100403018904ff03a40d9c01a108eb0bd71e8f0780028017dd0aa23fff6707a00f9c01a610322d1d2b01e41c0480029c01d00d018201a902af095b08381032029b3001b71401d402e601c001984803e95a03ff0d01b402c816103008200607080a04072f06b029c71b8a3fff2fec13fa02d6072d05061f0204060007,0xee01f2019c03ab0f0f03980d01da14041e191f18141e1f0419180c01c509b611bc000024aa299c408025ba209d0dd417de32a806aa0d01c3030c930707f53fff11981fe60701ad02a14c03ff0212620c0701ad3fff1f069a02970fa603b405f00ffc07820901ac02ac01cd03ff028e0401a80e20000c0401a67f760201a00520,0xe000302021501f402ce0185463f01a4028f01f101c64f7575018603bf048001e2703d0101ad576c1501f1192f1b23301e304802a20193019c1343492a03ca01dd02b503ff40741501f01919200620060601e703ff01870004800001c5018801c6000901e2222e2d03ff2e7b0e2d0e700a01e002ad01ef01ee01ef03ff01f201,0xbf804b0089a0402b204050219001f120702aa03c304801e03029b03ff02aa060302970409400302830304000102000607010302000001050e15140b201401f507140b120d200207040101000504020301010001021501f50202010404011b03200c201309000a100a060e040a1501f50e08060f16050d09031110020d121f0d,0x80070f1c0d0503ff600d02c2070d56039c6b0401a90480029f3072090c5401dc03ff56754b62070b03ff02ce6f028402ae029a0007090949163a03ff01a44807073fff1bae07a07813f52ab011a706cc08061903b70183420c04802a07031f40800af724f404c733c335e92af0080001ff2e16220402b401151f1a0402b23fff,0x3a1011b05762a0303080f1a010306201b001a071901040105071f0c1008180c200604041208071701a9023403e9048003b80615030114010d1f12080814028701a602bd018103ff03ff7401a94e0914131e2503ff039e0d6e0713013718048003e701c3019b5b01fa091204061d171f021c07104702e4049212fc0cd10f9f40,0x19c04080092c4c320703ff580d301e1e092c141b07011d13200102092c11191e16201a0a0729031b011e0b1e1605011320170705030a102204450b57093b02df0a01fc3f0302a90480039f01d001861020099609cd108314a7408009cd2386071f0105011f180802071d03a803d801c43038048052071d09019f024901800480,0x9d01bf6702ab01b803ff1402ec01bd01ee10320e03071806131f08000b010e03050d1410320648023802461a0803ff3a6f1f5401b501841e10302a8a15b92fa40df0408014bc27bc05a803f601d1760f8006fe05d001ca14ec103003c90480442701b0038b0298165a092e07112006080600072d3b9625be380f925f2fa725d7,0x1f0e0a0c1614040d01c310050b100401a601040201a12080018a0201944502801a0301891f0602553fff26d10401e901ec01e7179301a922552cb603931499089723f220d41033554500490703ff02a0353b0c3e772201af2d7e103202c003ff0193340289520405235202fc27038a2a01be2010325601ce01e002a901f32502,0x1a2048014038701cf04803701a2140c01d92008000202091f000107010a0c01d9018f252502d001bd03ff01902601be2602cf04800c01d9018104800182005d03ff5e000001eb01ec000c01d81010020602060601c7160003ff2102c2028315048002c1002202840c01c507100d1b1f09080e200f1c0a0c01c5151400000700,0x408070b01071516191d030c001f12101808061501f0040b101f040a000c04020007070f000f02000301021501f001011d201d200601ed5a5a03a6048003a604800601e70101200020000601e10202071f0d0802070d021f080c01dd1d001c2011061d1c110020060c01db1f020502000d050d00030000020d01da03873701cf,0x807c038403ad03e03303ab7f02ab2001a701887a0289038401ba0187317b5c201501f401f501e01505be06955719e70f8928f108dc0df5059b05eb1d8322ef0efd4080318220ec1fcf019e1501f202010403020004060201030501000905021f07071a1501f10100040a0c09030a08161e1f010e0c0f110e1709061501f10406,0x3ba040280227304800301fd01dd01e00301d301ad252b356227028101da4701fd02c401fa02b43903d703ff281501f51a1e355801d07939201a01e30c01ef01af02cf04807d631b019854441501f5140d051d021f050402060c031009030a0a000400041501f50720170104070720170201040308030203080600061501f504,0x396807030b0d1f1e0402b4200f03020402b40d1f00080402b21b8e1fca0fa320e93fff20cb17bc0702b01b4904800302af201d0d0a0402ac05000c001f01020702aa03ff01ae637404029c0b0110001f020007029862018d048003029702d95b03ff0392040296018601cb048003029501e503ff01ef038c0402902b02c503ff,0x1f080204060802071703160408201e0712140916020b04200e060007154603fd0a03d302fc048020071501b9018a03ff140d01ac22071310151109150e2009040912121b0f0d070d101f14090e0e0a2001010800070d0e082000000802070b0f0c0200002007160a090a11ec3fff06ae1ff60f8e1ae405d00707014a1b03ff50,0x101c9332d3401c2211003c53265530a3610241f0a20030d00000a00080e0904040006102005ae1a9f04fc408038c112aa0cfe071f1f0c0b02000e04071f021f04020e06010706091e074c001d01e501a10480071d1f080401020802071d1d0e05001f040202000016000204080f1a010601200004020c0601050d0005020f1a,0x121a000c01191f1414092c21e23caa08a904d728cf408025a41cdc01e6092c1f080200000c02072b6c34df05b6408004e226fc02dc07290f06200102040007290a1f121600181e060801101604010002102603ac028503ff01b11902ab01ce3741061d7c08646102ce1026051c051205021c1302171f12050504061026290480,0x320543019e572e23180480313820721c018532161032088938ba0901fb5407f80c9c01de02f626892bc505e4408021cd2ba602801030120608000800000101080205011c1a20103006011f080308062f04843fff04fa0ba316da33b40ec2072f1f06060615010f101c092e1f020702061004072d01c203ff30516203b462072d,0x84160d01c30d0d10035a02a414020f1402b402883e048001a72c1702ed317802b6103212a203956305e604ec408004b606da18f12bae0ed17610801a821edd0fee103203ff01d00542205e019610019c2401f901ab1103b302fd5410320616000200001f0604060b030b0004021032081700180009110202020a1d100b012010,0x3cf02d002bb141901bc01a21501f20e0e0b0e0220190603070d0a09000506000200001401f2010103070405020b150a08080c1f180a08060107161501f1190b041f1d070304031304001e12070d01020912101501f006170120020d0601090900010e1201120101060a041501f004804d0000018201a203f501a003a7173301,0xe1501f301a901da305934230f01b701c53569019d01bb048002c46c3d2e784c01c41501f3029d03029f01da02a604801501a2018c02837502f901018d018d500c5a01d20101d01501f323061d3c370401a5710297705b163501d7028d5f048003a0028601dd281501f201db1f01fb02f301e4018f300836048003f70802df6f,0x2c028303c10d03b57f02ff04801a01f1028c02a41f02c61501f52c028402ad01e0029f04800f01f702880199018e02a701f601955f5c1644467701c01501f54403b103f401f10701fa4c014e03ab0480532c764b02a61802bd02f50282741501f401c701e01a01c501943160610101c401bf060480029701e801880183041e0f,0xfebf06cee9a1094a67cda8a0501b305d5922babc41da5b508b0fc0e868e0501b301e5fbfaf31fa8b99c01c6d3c1d76398ebea0182c1a5840501b209a2d671a4d47ac7aa23bb860194dfda0501b2298e962f9ae3068ccd4592a415f7be0501b203ae208002ff168e0402b436d22dfd3fff2af204029a651c48018f5601e501d8,0xb2f801b4abc80501b706cbdd8b05bad7920d86fff50bf5f9f912c1d7880501b734b684d30cea858041a089d3028ba3dcc101feb9d7c20501b67f90ddd70180d8eed101c890fc4896f1e438c1fcee0501b633e1a7c822e59fb756c6c7800b90f222da8ec60501b61fcbf7e90aa8950bdec6b02ba096840bd49e9a0501b36cc5e4,0xa9b3960501cd0bd9ab389fd234b7fb0fc18003e7d40501cd01a6e6a0c103cbc9ca01a39ad6f76ebebafa728a84c40501cc0ba6e49c0aaed8ef788bac0ec186ee0492adfe0501cc04bca4768f807acba41ec2f80194d1fa0501cc59b0bbd70188c0cb8e65dac8ae36cab8fa22e682e00501b74bc0dec12cf4e3ab2ea98ef34a8c,0x97db06fcec9005b6d0fc0501cf59bac60196f659c1c8019df85ad8be0501cf01abe0aba30a81819e01a1dfaa8569f9e7bc73fae8da0501ce73e96accfc69d9920fe9ea7ab6e60501ce22c9861ea28f04a6f62f89c610e7b60501ce0eb6d2ef01f2abe107c3ffc41488a6d205d1d3e40501cd018bc98c56c7c452ebd21dea8801,0xad88b007bf9791079393f205edf19e0501d12ab3cc028c9e36f1ca0eca9a38fde80501d13980f7f913ccc8da25b4af9f03ffe4c217ccad9c0501d00cd18c31a79c3df8a820f1da5298f60501d009aaa819e7c910bda125ab820bc3b80501d015c8ded30f98ebad12a4b29418d4a5ba038bc6e60501cf01c69b9309cce8d80496,0xa79abe0501d304c7909c0fe088ae058ca1b20f9af7970ad3e6fa0501d35fd8f68f12d0dec272a9d4d101b4cf8fa301a1feb0e20501d25dd6ce9c1ce6acba40f0a1e43beedbf51f88afbc0501d2088ab89b1d91c3f115878bd807b692e615dbb18e0501d228c4a4bd10f3eddb12e288ee2ab2bfd001ee9b920501d101a5a2d50d,0xd506dae6ed6fbbbc79b3e104f1f7d201e8ef9e0501d573a9ea9b2ff1c3e801a39bae830184d2838554e0bf9e0501d423b7cfe327a3ba9703ebeab216c9ba9610da80820501d40bf89c08a3d1149bee148df31cb1c60501d42e8ff6dd04d2bda022cbcaa506f1ef98279e87c60501d310f6ccd814abc09518d2dad3159de79504,0xac1e809dbc21acb3ee0501d70cb0f0a018ead1b20cb9e19301aaf6c8ab01928bf6fa0501d6139fac8f4690afbb32f183ac1889b9ca2e86f5f20501d6229294d706e2f0911bafa4c502aabed804b8b1bc0501d60183f58339a3f3f635df9ad202c0e49f03c4d9a20501d503e4bfc908e6b5b20bc8ab9d10caa18314aee0ce0501,0x80071102082006081404070d0901f40128048003c7660709083fff1d018e0acd0c8c03ca03f605a409080286039a67018201e404804007070503f000039e1803ff0182070304d699ec2ec2b4ce5bb7c9bb018ed097f30189f9fe8a0501d75af8dae749d6b7cb64e582a13fea90921b8ecad60501d73facd1a944b9819a238ccd,0xf0a151104092e0c1303051f1600072d17061f030300060008000c01020b020e1026732801843b0c15150601a603804e01de0503ff09019a10240615010c051f03040102100702010200102407021f02020200071f1f0001020a06020600091e020002000520061702ef03330c48224a4c048009160b22e312289e22db178e40,0x2df03ff7c02bc09020104805702a823039b03ad02d8080003151f100402ae05000501080518200709030c080e05060d081d0e121501f4173c24028f01ef03ff1d021b1234485e57044e07480720181501f304000c200000040c04120a01c60714010e04020113181b1108001f100010326d774503ff5901ca14072f1e1f070a,0x1f0b0802060006080209145c02f64701d004804102e3018b02d8091204041f010308060f060c0414021920070d20101c1204190c070c3fff04d435041305aa01d502e401b4090c010d00050f0e20070b25029f029602f5048001b66e0709010400040d1f1e07060b051f000801040706030301092002060705022a2802c6018d,0xf06080c247f600201ef02a40d10054501a15d03ff0b028001cf541022028301d0530e01e7276328347e01e004802001b1784a10200300120b0120061f27048010166602a51e3b18091e1303ff1204713101e801bc585b03f64934019d018e0f1a041c01c30480464b01c2029134091601be02c601c203b001eb03ff03960715,0x2501ac018503ff4703ec0801ac2005170c0401a8091f09160401a70f020201a02102800201963f3a02019103ff6502f603018b693f136b0601d601bb510191320401bb5903ff6c01be10320402001f0200050400092e0e0309000520030b10092c050817060020062b2d12165501dd03ff028001c4082a082017000803070718,0xa01e01d018f1e0003ff0190048000006768000c01dc01e11301e20004801403ff000002e102e2000c01da0c0001ba048000164201ba4202c80a01c61a02190015011600001f20000c01c4408003ee000005b80798189d0aa202fa02d604be0b9e01ea0d01c303ff02df02e53d130393160701ad19180c0d0e04200701ad3d27,0x3028d1f1e020302891f160003028803ff03c678030285019c01ed04800302831f10020301fc01040400030102030e03090000001712061f0e121401f403050b11020f010200201906130517120f02010a081501f202100b0a031802030f0819140d0c0c1f0d120501181501f11f201d151e160601e10608011f081702010206,0x9182b2203ff0409171c071703ff01c23e018a038202dc7f01cc01c80916019603ff0302da03e002cc1007151f0704040e06041c02090a1611040d1f030407090b011f06020400070713200701011e0607030d0a1f02040c0207010405100302ad08130005031f180702980f1e101f04090607029203b20480700302910e1002,0x1a02d203ff01c420071f03ff018a3b2101a102d82c071d287504805101eb3701cc7754091c42770801cb240480038c1301b40292000b22038d01e60f1a02090120000002010600080b0005020f1a6504801101da1601d81c22063303a16f0c03040f1a1aa23fff15ce1dc830a42e94038c071901c304803a01b75e6b147901ae,0x70b031f140d0407290480322f0a111b384a400928516604018e3501e402af019e2502cb03ff01eb7d02c47c461026131b1f0a0a1c1706050b201806100f0e10260f0e1412031e2013060702080206030610260a05041f02140a050708060810060306102203cf035c01ae08150502074c029e0480018e301501bc10221301c9,0x6020b0d17002011140410302016110a0005051e02181a0304121e14103004011f04050c062f2009070509180a090e092e03ff024f070201e42e072d132002030d06020f14092c100e05040a20060c00092c0e1f070e101a06072b010c0304200906072b07e94080059418810cbe1fbb6114a714dc092a041f000a121c060729,0xf2071a110806060c1f040900190613030b06041201f003ff363c01d27e01dd02ba0701ad01a344051b1503a35043048003d901ac4902ad02ed02a678103203ef02a205bd408002a406d71983038c10a409da22fb2fb1019713ad20990a88103203ff03a2150186495801d801f1018b018b161b6e01ba2d421032071e00020204,0xc13200013140f0613180d09020306000f101501f5020f120d000e0204011f1c04060c0710030b19100a1501f40c0d010c07020304000d0a031f120d0908010200021501f301a50b01b102b901c6732a1b0e048003db2402dd6d03c9038e02e52801018c018a1501f20b180c0711191720080602080506000504000102001501,0xa9acc3f98ca0501b31682843bc8aa19a8b30c9df2229ff60501b301e6e9fa911fa3c59c01c7c6b4f566f6e79201869aacb00501b26fe3c60197998d27b5c701b592dc1df9ce0501b20df2e630c89a3ebb822099b250e1cc0501b2192a0f01018e01913c427d02a30802ad018702f704804f01b16201cc2401a81501f50e0e1b,0x1b703ccfbf103b7adc207a1f3d1078ca5a10ad9a1940501b732d9a1cd0cda818a3fb3a2d70290b48ca70283da8b9e0501b67fb8c0f7018286f2b502ceb1c04899d68e39ed9caa0501b632e6deae219f87a35485e5d249e8ec20d59eb80501b618c88ee10180fe8606a6e9ca1feff6b007a7e7d00501b334fdfe15eed95587a4,0x4c82961be2e241fef611dfc25de1d80501cd01a8a09fb10582d7c201a39dc7f16efa8b8a73fce2cc0501cc04bfb4f803e3ba9f5bfad605eec69a028b8bfa0501cc038ec76797e264899a0ed3fe75ebe00501cc58d88db70188ed938467c6efb037b1e9e421a6a3d40501b74ff4cef52ddcab8d31efe6c14be193c20493bbb405,0xf20501cf5581c6098c8d5ca5a001e8b35399920501cf01acffe4f50addc88a01a2a29ceb6af3d9ec75d1a1f60501ce0194d8d87bd3a31985b401cbacd04fd9ae0501ce03888d4cd6ea49cedc0780b453d79e0501ce0beeccb1059ab6ef07fdbba20ed1d0e402e384b20501cd2ab0a701bfa09a018894ab61bc96378bee0501cd,0xc3da0501d102d8bbf635e5c6039ffaee7da4be03d5e0b60501d13be0d7cf128eb79229d2a0bd08c3f4a21ad2abb40501d019bea2079be4e007b5a38208a6850793beda0501d00fd89014e5f5058de52f88cc1aa2d60501d0109eff830d84c2c30dc5effe10e0acbe41adbc0501cf70f7c104fbf1d601d09ae3049cceb403abd6,0xec02a4eea406a1f6af059988c80501d35fb395bf1197acbc70cac1fd01b7d5becd01a6be92920501d261a7cafa1ed4bfd642d38ba23d81edd11eadadfc0501d204f6c7b112f8a4f90e81ddc804f4e2ee0e83c28e0501d2239af1fe1acf9ed018dbe1d721a7b58501f3bcf80501d105e2bbf90ef3e89e08a8a4c30cadffd406cb,0xdd09878ae00501d571ff87f7308eccf801a28dd4ef0188b9869558aab99e0501d420dacebb22a5bbfd01caedc215caa0ec0cdb9b920501d4368ff033f8b16a88a25ed2ef0192cba20501d422e9e2b50483cef013c3ab950ba2e8ae17c6fa880501d30894d1c00be992f911f1ec970e9daadf0688d99e0501d30188ede607bdf6,0x8e18b5b0c80bf7a6b701aed2cacb01969d9a840501d615cce4934981919d33b4ad8a19c78a9e2fba87800501d619ccd5a504d28ff714fac5ad01cad7c00387b8b80501d6069688cb3a9f9dd635c1c4de01b8afd604ddd8f80501d50ddcfccf01afded003e1d5f108cbc88e0591b4c20501d527bb81048696c40580f49b08dfcf,0x4607110e0e1b1c1f0e0b06080c1103ff4e0e1f5b01b6634e090c150a0220051b121606090c09011f02000000070720001d081502060502a9aaea2bc992d45fbdc4c3018db08281018b86d7980501d75fb0e0cb4b8abbb56596b0e945a4eb981a8bf5b40501d7408da8f34797c8d024ecdac01de2bae422aaee900501d70cbe8a,0x380901ac20030a034c0480290314797b2d6f08092a0b04041e0404807101801b01c24701c50f1b13461026030500090202200c030a000d0002020410240f02d23e300c01e803ff03e3019853018d5c190189220c102220180304081e04071d200c090404160207190f0a8a0d3fff0702a407e4071515e502bc3fff04e204ba6e,0x4011f15090b0f021501f50e0c0266570f1a3a1f0f091a03ff02ed0191525304653c2a1501f40906011f0b020c05040800001501060100010202001501f10502020a0302061108201a1b010504090b0601090c1501f004080000121420120f060c1a040d01c30507000020040f1010030904000d01c303ff0132117a1c300180,0x4805b14244d22081c069e2b8d039303e4408004f73c86071503ff01cb01881654086a01861a09143c03a10480552901d854071322456b4d7403ff03b202f77409122b71012203ff01ce01da070d1f14071012120007090d1a0b051f1203090a09081e1e0e04082006070702ab04802603029d02000106080107080116120401,0x530480072d1f1500031c06062d1c3d019e02e703ff113a072d43473013684669260480516163460185018801c4102603fe04801c2801c0384408101403fc2e5801b601fc028e102420021e1701917c2003ff58100501e92330020f22020002010908021f0602000d0102000f2204030709200312071f010200010320061d6713,0xe6220c01c304801e00002c3a01c1521816245a0e0d01c31f1515030119020701ad1f0e00040401a704020201a103ff360201a0201d0803018a4b042004804101fa02fc0287018103875c2b531b4f7a10324c038002d46101eb0a191a2b01f95403bd01d2019202c7048010300196101903ff028a01bb03c4072f0b0106750190,0x602020e12081f170f10001201f21f0b0806070d1a08051108100208080105020b04041501f13a01c7029003ff4601a40a01be3e10077b018701f90002852c0f3717161501f029028401d90480028401936f01d96f02ca0a01ec01b103ff1f0194038e0b01b220038d048001930c0c01dd02df000003ff571202f20c6b01eb01,0x101b20903ff1b140702aa17890baf1dac06a03fff01e86e0702920a121f0a04029003b604804803028d193b048003028905131c0510131006130c07121f120e08000a0200021501f50a02080700080809120402031f110d0401010300041501f40a020c090b150a07021b031f0409031c1904160f041501f30104000c081403,0x140b1f0a1e1512091c040d03200002040006000a0d0005020f1a081f0213030f0100020418060005040f1a1f070c02060a02071903ff0184460190039803867d01ba01d80916048003c4070e01a602e00a0715048002b473100f02f84a071301f515541b280480018101e4019a090a3fff1fbc02d403a905e412ba048a070363,0x102101a0807290413041f0105020d1b08121002010206102607200415060c1501010611120700060410260d0c0d01040c200c0301060c02000006102603ff01a801af626b5f1b2a081802c0028a743a175e10220808010b200f06071f03d30e03ff3e02be03cc30071f0319041c201c10071d01ff4a2f176301ae12071d0401,0x2150917040505002006050014103204806e028501a910624b490185039d0193039d01af03c61201d21030060c00200008080b0203021007080002103002011f080512062f0e200804040c02072f04010f0d1f0402072d3fff1abc0bef02b0029c30f408ca072d0106200106052b08b23fff05a902fe1fec32b80fec0729041f,0x1201d0d061501f114e240800000398120a30db410b203d41fbc3ca6228005ae0d01c30509020f0a030c0701ad01f7210c5d1102a13a4f048001eb3201a702800391721a103201e301da3103ac019a5c019801c001e903ff02890191447103c3018e1032028302e004801103af225101b1216a203750018c4301ec103203041d,0x2c5b7fc0197cdb60501b2079cab7682c86ee69c03e6f679e9bc0501b20a150c1b0911120e1f060c071a13051602140809121501f50701051c03171d1f020e11040312151e1705110c061501f46c01bf5301aa02d6048002b001dd527b018f028b3e2f0e01b4516001b20189281501f21a0b04020d071c1304191b090c050711,0xb4e5f63aebf0f20501b632b4fb82208b9ea352c099a65884ce1fb399d60501b61197f69953a39e02ffafc614eac8fe03d2d2e40501b35ef4d008ee927b9ede2598a001848cf00501b30b84b0398a9624f891098dd41492840501b301e7cd9ff91f98b39c01c8b4ecdb67f2c2f601878af6940501b201c1e19601adeac713f6ce,0x2dada10195c1b4689492278be16eb5d20501cc589de1ef018990ab8868e3e9de37f1a0c620acc1aa0501b7538f84d52eb1849134a5b59b4d9ad3cc05f4b18a0501b702a6a3e902b087fc04d7d7ad04e1bbbf0787dfaa0501b731e680d90cc0b6f43ea6b7cf0292f8e3c70286b8acd40501b67fb7c6a50183a0d6e703e990c248,0x501ce4cc3be5af9f10eb6b364f4ba09fac80501ce0a86dab405d784d2058de8b709bdbe99499c9a0501cd6ddcc019e5820192fbe63f84a601ace0e60501cd27bd91018486f455b797568cee2ecfdc0501cd01a8e0e3e105c4eeb601a39bf5ab6eede68874b2d4be0501cc01c995ae56fbcd7299e0029688d601bf8d880501cc,0xa00501d001c3cabe01e29e8b1ed3cd048af8fe02a8daf20501d00bcde2fe0ab791a008f3a98f0a89faef01c3e88e0501cf73e89e0d9ecd018ec0ca0db9de0181a1fc0501cf1fa88559a1ea1da4ab5ba5c43bfdbe0501cf01ade8e0ad0baad5f401a2be8abb6b8f948676b9e9fa0501ce2082fa5be2e67be5e03d86840198e8e8,0xbdc90b80c5e50898889e02f3f2d0088cd3960501d21ee7f5be22e7b5e21ebce3b31abda38f04aad2ae0501d1078491c30ae9b29a0586d3930ce6f0cc05e2df880501d1039f8ea640ffc403d3cc8c75bdaa0494cbd00501d13d9b94f510e8ceac2cb2c6c70bbffec61ca8ccf20501d008abed0699a2be0690f6ce24ee9d05f4b4,0xe22bb187479ff40501d4188f81db03868cf609e4c7830ba4ade20cead3fa0501d3038ae8da06edd2d90cb585f308d29bf305c7b39a0501d3178ca404fafa8401b9afec03d8d6bb03c1ca9a0501d35fa9849d10b2b3d26fdbb7ef01b8df89b901a8acd5e80501d263b0f9f21faaa19e4486d8d43debf9f91ec1d8dc0501d202e8,0xe4880501d608cbd8933b9f85d835f6d0a203a3a2de05a8b5b60501d50c9d9eff2a84d702b4aae70a92f8ee028aa6900501d50195d1ff01d19af80299a98302d4f1f903eac3fc0501d571d0db83308ed6a201a1dfb1a50189bbc58159aceee00501d41f9592bd1fc7f9af32e6f21588deac0abf9b840501d417c4f61beeeb33b3,0xecffdb018ccf9abf018bc6bde00501d762c8c18b4bbea8c5659befa548eafaac19ddc6e00501d74097e7a948f981f42686d6e81da5bc9e22f2ab8c0501d70caeb09c1895aa840be6f9e501b0d68ee90198c0e4e80501d617af8cbd4afba08b33cc93cc1abfe8f430bbb7980501d611dbf7ab02fea28b0eddd59f0183be8401fa,0x3ac03ff03093103c6283953460e1a1f050308100a061505020902051f0b1a08141f0002010206020208142001170a0e1a0e070d200e0204061002070b0171040480611601c77a00090a1f010200110b120c0e090a1f040102080c02070940802be415fd08ca0ef632f406c00703060c051f020d0207030188dce029d9be8461,0x1daa0cbd0cf009a90a04a106c607a906801030010515042001090208092e01d31903ff775c680e072d21530c64023301aa0901ec321e683703ff019c5c1022160404000e1f1d0a050706010702000f220501ab0b04e00002e87605f606dd08e207a807a93fff02e301c9028810200601b41003ff02fe01a910071d03b7004700,0x86058c05c207c20f01c21804921101c71af2108140800701ad151920000401a7401a0201a17f2a02019d122002019c088001f60201930f05050c043a0d0f2015031407010a0816060017040a1032271a6a09455d01ef381001bd5203ff053a7a0a10320500010004050201000200200200000f300709e83d3fff01850b8a0898,0xc01dd0c2007000c0e0c070c20000e0c01d9420301c8048003083401c83402aa0a01c6032f8c000009a204c2013fff0433ef3ab53ce20ee20d01c3348c2181001a3fff043f813f0eb523f50ed817bc25820d01c229347d04805d5e5149670b2d01f901e701ae280f01c2079108dd04c4018a07961af707843fff029802a27602,0x302915802f803ff4a040290048001eb411e040284010804050401060006151a0400030115091f1518001501f33f1a622c01a503ff2a3f510b2e481859310c12043e34181501f10501160b05010b0e051703170408000f00201d030a1501f01d08201312001e1f110714000c01dd02b101c1544003ff4102b253048001c23f42,0xcf2401fb01de039b039208003fff07f211e0018c0402ba3503ff1a6e0402ba0f0200020402b8010203002000000702b0091f1f160402ac1f0e0202a21c993fff078c0ff40402a203051f140402a0191f100a0402a0408032fb03fe02d40402a01b200203029b6703ff01d3019a04029603b07c03ff03010a1207029272018010,0x3081f1c170809121411050c20050e070b048001a42a0f2701b443018f70090a04eb248122e02edd408016d60de00709364003ff560c6212070701c71cc90bda4b11e712e64080070506bf06bd03b515cf408004fc0ddc0705011b0704002002070307059d1340802287019c0ace07010703ff007f5903e601b207010603ff01,0x220800040001010006200507020405020f2003100d14200902071d0e03a60207201301b80501e125079001873fff04a703f00f1a20000b03090d02071706040203ff01d601a901af0184020914218d14d427d310a93ffd3fff0ec415a709da091402000401072006133fff02b401df018804a803de048601cd0b9c0912020305,0xf603dc01f104af290005af01af08ec08e20cea10260c0007010304020b1f09040f1504100f240307000900091404050304042005020410240e03fc1403e0038712a90fbc048e3fff0b860282691dad04b905f02010220624023d5f03ff02f82202fe453c6102a501af02018a1022230503ff00240005000a1c0b080d0a342210,0x6e098e2a06fe2c08e8039c743fff079c0e8103fb0ab616d310b203d6103003040204000008060c20000f0e0506001030018c04800198335d01b20e072f408028c0640ef22333ff28f326f309da092e021d0604200301050c092c01ef0ded11bc2ec90ac01c4080072b019201f903ff284402c01607290502c73fff04eb16ca02,0x10b70201d00b921db707a80ae60f01c203ff02c9172b18110192028404051c600c01b802800f01c21501091b200501b9092002019a1d201e033f05030003001f120303000407020b010810320c030101070104010c0608011f020402103209b95003f6408008911fa02fb420f9109d30fb0bce05cb0ac503bf09f90f9c1032,0xf060b200c01db102c8900003fff0b8f02942ea801ce0dc31dcd1ce2049a0d01c31500001f05021800050d0e020c01c3020006001f040309080901c20400000a00100012010d1f120c01c24c21000101920403ff010d4702a4028d01840d01c2028f01e2000203ff02019500130397715603940d01c20200408002d9021216ff,0x10060b0b171300130b04070b10041501f20f0c4c01a401cc018f3d01947e02e203ea03ff1f01de01bc028d029d01d402f301ad561501f12401f401bb01a84503801839028d76039d02ce01e501c201ce03ff01e302a4632902f01501f17c1443266e5501cb4049346b0a048003d3022a30302e02081501f00b060f0b0f200b0f,0x18a1501f41e1f0110030a1f0817040102080106180710030a061501f37c019b1f0192732013443001b5743f03ff028c01f30183443f01843b481501f31c4b3103ff02d801a7019b78235f46176b66051c4c6a3d40021501f30f0e012c310501cd7702c7466f292d01e702977704800388028601fb0a1501f2200b14100d0209,0x7b018150070298019202a803ff019c0402902a02f303ff03ae04028c0103200302890f1f1a0302860e3302800302851510200301ff0207200301fd161f19160401f80103200301f70d0a060f05090a09001f011d09160b0606000200021501f50201a101a401b72501de0b566103ff02e4019c2a02b2028701b85d5902cf01c6,0x40800ace07110116081f0e1914070b1d1202000c2003171c090a0205101b1f0400070302050f1020040207010e191f1c0402ba01e6038d03ff038c0402b873048002b101ba0402b80cad0ec31fff1ef60402b419201a190a00000702b003b15103ff03a20402ac1f1000020402a22cfe408037cd1f8204029a019204805d038b,0x2000000000401000a0c0e1020534803ff7f018301ea24071f1f120203050802071d0286048003cf039702bb03b706071d0e200408200a021508091c45081903d10282038f02cb787e0480322f1c029701dc0f1a3fff059906c702ce07b710ef08f807151f01030203070407151a1a04020220060713378634ce0d8803e602cc,0x3003ff01f40f133502802a072d3fff24b834c515b11b8b37c80986072b0210001f05000c0101000f080d0b040810265e01bb03470903ad02a004802a018c5e01931e45233a10260214001f090804040410110c02040502102402f025ea35ea1ad036ad0b9d02db04b903b511e31cfa259502b52fba16d2408010200a061f0008,0x180d6c801939dd433bbe601b492ae0501b22e9c8237888708ec854baba014a3980501b21f100f0e0402ba03ff2b08055301931c20100901ac5c018101c847048001b001b001dc07018c01ba371b7a019b02d610320109070708041f0418091006041d100f3201b04c72019d0d01b401f379019503fe054003ff01d001eb5810,0x184b1f6ed0596949448d7e3d63bda93980501b632bbda881f96f9b751d2d3c053b4a81ec3c5900501b60184e7a413a4b00188daee1797f8019bff9c0501b312bdcb3dfd9220c3a12ff7bc1db9f00501b31cd88d1593e1179fc01ee3ec028bde0501b301e888db991f8b9cba01c8fdbedd68f3b1be0187fecdfa0501b212c78a,0x7eacb20191e2ae32b0c401b0dcf60501cc4388804484937c9555d6d611d2c20501cc57fdfbd70189a9839869d2869c38a6fedc1fd6fcfa0501b755e1c0c12eefe79336b8d3dd4e98d3f607c8ecca0501b70895dd0989ac10f2ff11e6cd19fcac0501b7319db4a30ca1a69c3dbedabf0294c2e5d50288a1bfba0501b67f9be2d7,0x77b3978e0501ce11c4b26fe6be0181aaf029a7da01998e980501ce25c1c226ea9501a8d532b3ae0bc9980501ce01dfe99461f6c813b6fe6abbcd75adc40501cd7eec2deb8b0199db866af18e6beffa0501cd12ba8341f49623c2a730ebf41eb1f00501cd01a8e4aba905fe80c601a2e6aae36ef8c1dc74f6c2a00501cc13b5fe,0xfbffac02edb8e9b0edbdcf41e9bd7b40501d027dcf20999b91ec3ba608cb056f2f60501d013e1bd5ab89446d6d62df39d2cc4f60501d07cdf8415b29e75a8d80dfbf2018adaf80501cf2ca0a128fdd52cc9f42fecc003cc9e0501cf0fdacf2893a413b8b924b5ba14daea0501cf01aeb2eba70c8197dc01a2b1d3c96bb1ffb2,0xd2d0f10fd5b2ea6fa883db01b98dc29901a9b88fb00501d265929cca1fd69dfe45bbfeca3eead08f1f94b2900501d20db0fd34a69126f5940e89ca269cc80501d21bed8182289cf98c22caad97169ab58d05d2cbf40501d146fcf605e19942e79e09f6f13d86840501d116c6e92ca7f001c98941a5ce2adee60501d13e9b88db,0x1093e20501d571d1e3eb30a1a28201a1f385ed0189d2a28d59b1808c0501d41cf0c8ed1d8fa5811edc9613c7caea09c7da9a0501d40ad4940cf7b917cbce13e8ab20dfe60501d4018abf9051aca249e1b4019289fd07caee0501d32399ec4685d350d2ab2de6c30accd80501d322bdcb21d7be17de8116f7f539b5c20501d35f,0xc0d023ace48a0501d70c9affa21881fcf20be6fdcf01b282db9b019a80deaa0501d618c39cc54cbddbc733fabf821b98eaa631a4f1a20501d65bdfbf0ee6cf4cf8ed05948409d2ce0501d60ae6ae8d3c9fddd836ba8f8e0580dfc405e5ceca0501d530919f05abe414a0a316c59819cc880501d503d0a20887b8088cab13e485,0x23979028a1af9a63cbeeb5018c90b4e1018bed9dd00501d765b5b1f94bade5bd658be7a54bd7b09219de81e80501d74088a4d94ac5ff8027999af81cdb]
end FE
namespace FD
open FV FP FQ
noncomputable def fixed (N:ℚ) (p:Zhr):Zhr:=bindAt 29 (constCode N) p
noncomputable def difference (p q:Zhr):Zhr:=trim (Zj [p,scale (-1) q])
abbrev Z34 (v:ℕ → ℝ) (p q:Zhr) :
   eval v (difference p q)=eval v p-eval v q:=by
 rw [difference,eval_trim,Z2x]
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,eval_scale,
   Rat.cast_neg,Rat.cast_one,neg_one_mul,add_zero]
 ring
abbrev eval_same (v:ℕ → ℝ) (p q:Zhr) (h:difference p q=[]) :
   eval v p=eval v q:=by
 have he:=Z34 v p q
 rw [h,eval_nil] at he
 linarith
noncomputable def residual (target:Zhr) (parts:List Zhr):Zhr:=
 difference target (Zj parts)
abbrev Z9s (v:ℕ → ℝ) (target:Zhr) (parts:List Zhr) :
   eval v target=(parts.map (eval v)).sum+eval v (residual target parts):=by
 rw [residual,Z34,Z2x]
 ring
abbrev Z3 (p:Zhr):Prop:= ∀ a ∈ p,
 a.1.length ≤ 3 ∧ a.1 ≠ [] ∧ a.1 ≠ [2] ∧ ∀ i ∈ a.1,i<29
abbrev ResidualOK (p:Zhr):Prop:=
 Z3 p ∧ p.length ≤ 1200 ∧
   Z1h p ≤ (1/3000:ℚ)
abbrev Z9q {n:ℕ} (c:Data n) (p:Zhr) (hp:ResidualOK p) :
   |eval c.raw p| ≤ c.K/1250:=by
 obtain ⟨hs,hl,hc⟩:=hp
 have hY : |c.raw 2| ≤ 1:=by rw [c.raw_Y];exact c.abs_Y
 have hY2:(c.raw 2)^2 ≤ c.K:=by rw [c.raw_Y];exact c.Y_square_le
 have he:=Z9r c.raw c.Z2 c.minor hY hY2 p (by
   intro a ha
   obtain ⟨hdegree,hnil,hY,hvars⟩:=hs a ha
   refine ⟨hdegree,hnil,hY,?_⟩
   intro i hi hne
   exact c.raw_bound i (hvars i hi) hne)
 have hmass':(Z1h p:ℝ) ≤ ((1/3000:ℚ):ℝ):=Rat.cast_le.mpr hc
 have hmass:(Z1h p:ℝ) ≤ 1/3000:=by
   simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hmass'
 have hmul:=mul_le_mul_of_nonneg_right hmass
   (mul_nonneg (by norm_num:(0:ℝ) ≤ 9/4) c.Z2)
 nlinarith [c.Z2]
noncomputable def Z1g (p:Zhr):Zhr:=fixed 9 p
noncomputable def classSlope (p:Zhr):Zhr:=difference (fixed 10 p) (fixed 9 p)
noncomputable def classLeft (p:Zhr):Zhr:=scale 9 (classSlope p)
abbrev AffineOK (p:Zhr):Prop:=
 difference p (Zj [Z1g p,
   mul (subCode (varCode 29) (constCode 9)) (classSlope p)])=[]
abbrev Z9 {n:ℕ} (c:Data n) (p:Zhr) (hp:0 ≤ eval c.raw p)
   (ha:AffineOK p) (z:ℝ) (hz:0 ≤ z) (hNz:c.raw 29*z=9) :
   0 ≤ z*eval c.raw (Z1g p)+(1-z)*eval c.raw (classLeft p):=by
 have he:=eval_same c.raw p _ ha
 simp only [Z2x,List.map_cons,List.map_nil,List.sum_cons,
   List.sum_nil,eval_mul,Z3n,eval_var,eval_const,add_zero] at he
 norm_num only [Rat.cast_ofNat] at he
 have h:=mul_nonneg hz hp
 rw [he] at h
 rw [classLeft,eval_scale]
 norm_num only [Rat.cast_ofNat]
 nlinarith only [h,congrArg (fun a:ℝ=>a*eval c.raw (classSlope p)) hNz]
abbrev Z4d {n:ℕ} (c:Data n) (p:Zhr)
   (hp:0 ≤ eval c.raw p) (hf:difference p (fixed 9 p)=[]) :
   0 ≤ eval c.raw (fixed 9 p):=by
 rw [←eval_same c.raw p (fixed 9 p) hf]
 exact hp
abbrev Zak (c:Data 7) (target positive:Zhr)
   (hp:0 ≤ eval c.raw positive)
   (hr:ResidualOK (residual target [fixed 7 positive,scale (1/1000) (varCode 0)])) :
   0 ≤ eval c.raw target:=by
 have hfix:eval c.raw (fixed 7 positive)=eval c.raw positive:=
   Z36 c positive
 have hb:=Z9q c _ hr
 have he:=Z9s c.raw target [fixed 7 positive,scale (1/1000) (varCode 0)]
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,eval_scale,
   eval_var,add_zero] at he
 rw [hfix,c.raw_K] at he
 norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at he
 nlinarith [c.Z2,(abs_le.mp hb).1]
end FD
namespace F4
noncomputable def B6 (i:Fin 7) (u:ℝ):ℝ:=
 (Nat.choose 6 i.val:ℝ)*u^i.val*(1-u)^(6-i.val)
noncomputable def B5 (i:Fin 6) (u:ℝ):ℝ:=
 (Nat.choose 5 i.val:ℝ)*u^i.val*(1-u)^(5-i.val)
abbrev Z1 (i:Fin 7) {u:ℝ} (hu:0 ≤ u) (hu1:u ≤ 1) :
   0 ≤ B6 i u:=by
 unfold B6
 exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu _))
   (pow_nonneg (sub_nonneg.mpr hu1) _)
abbrev Z0 (i:Fin 6) {u:ℝ} (hu:0 ≤ u) (hu1:u ≤ 1) :
   0 ≤ B5 i u:=by
 unfold B5
 exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu _))
   (pow_nonneg (sub_nonneg.mpr hu1) _)
abbrev sum_B6 (u:ℝ) : ∑ i:Fin 7,B6 i u=1:=by
 norm_num [Fin.sum_univ_succ,B6,Nat.choose] <;> ring
noncomputable def carried (f:Fin 7 → ℝ) (g h:Fin 6 → ℝ) (i:Fin 7):ℝ:=
 f i+Fin.cases 0 g i+
   if hi:i.val<6 then ((6-i.val:ℕ):ℝ)/(i.val+1)*h ⟨i.val,hi⟩ else 0
set_option maxHeartbeats 1000000 in
abbrev Zeb (j:Fin 6) (u:ℝ) :
   B6 j.succ u=((6:ℝ)/(j.val+1))*B5 j u*u:=by
 fin_cases j <;> norm_num [B6,B5,Nat.choose] <;> ring
set_option maxHeartbeats 1000000 in
abbrev Zec (j:Fin 6) (u:ℝ) :
   B6 j.castSucc u*(((6-j.val:ℕ):ℝ)/(j.val+1))=
     ((6:ℝ)/(j.val+1))*B5 j u*(1-u):=by
 fin_cases j <;> norm_num [B6,B5,Nat.choose] <;> ring
set_option maxHeartbeats 1000000 in
abbrev Zz (f:Fin 7 → ℝ) (g h:Fin 6 → ℝ) (u:ℝ) :
   (∑ i:Fin 7,B6 i u*carried f g h i)=
     (∑ i:Fin 7,B6 i u*f i)+
     ∑ j:Fin 6,((6:ℝ)/(j.val+1))*B5 j u*(u*g j+(1-u)*h j):=by
 have hg:(∑ i:Fin 7,B6 i u*Fin.cases 0 g i)=
     ∑ j:Fin 6,((6:ℝ)/(j.val+1))*B5 j u*(u*g j):=by
   rw [Fin.sum_univ_succ]
   simp only [Fin.cases_zero,Fin.cases_succ,mul_zero,zero_add]
   apply Finset.sum_congr rfl
   intro j hj
   rw [Zeb j u]
   exact mul_assoc _ _ _
 have hh:(∑ i:Fin 7,B6 i u*
     (if hi:i.val<6 then ((6-i.val:ℕ):ℝ)/(i.val+1)*h ⟨i.val,hi⟩ else 0))=
     ∑ j:Fin 6,((6:ℝ)/(j.val+1))*B5 j u*((1-u)*h j):=by
   rw [Fin.sum_univ_castSucc]
   simp only [Fin.val_last,show ¬(6:ℕ)<6 by decide,dif_neg,dite_false,mul_zero,add_zero]
   apply Finset.sum_congr rfl
   intro j hj
   simp only [Fin.val_castSucc,dif_pos j.isLt]
   rw [←mul_assoc,Zec j u]
   exact mul_assoc _ _ _
 simp only [carried,mul_add,Finset.sum_add_distrib]
 rw [hg,hh]
 exact add_assoc _ _ _
abbrev Zy (f:Fin 7 → ℝ) (g h:Fin 6 → ℝ) {u:ℝ}
   (hu:0 ≤ u) (hu1:u ≤ 1) (hf : ∀ i,0 ≤ f i)
   (hgh : ∀ j,0 ≤ u*g j+(1-u)*h j) :
   0 ≤ ∑ i:Fin 7,B6 i u*carried f g h i:=by
 rw [Zz]
 apply add_nonneg
 · exact Finset.sum_nonneg (fun i _=>mul_nonneg (Z1 i hu hu1) (hf i))
 · apply Finset.sum_nonneg
   intro j hj
   exact mul_nonneg (mul_nonneg (by positivity) (Z0 j hu hu1)) (hgh j)
abbrev Z9t (R:Fin 7 → ℝ) (C:ℝ) {u:ℝ}
   (hu:0 ≤ u) (hu1:u ≤ 1) (hR : ∀ i,-C ≤ R i) :
   -C ≤ ∑ i:Fin 7,B6 i u*R i:=by
 calc
   -C=(∑ i:Fin 7,B6 i u)*(-C):=by rw [sum_B6,one_mul]
   _ = ∑ i:Fin 7,B6 i u*(-C):=by rw [Finset.sum_mul]
   _ ≤ ∑ i:Fin 7,B6 i u*R i:=
     Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hR i) (Z1 i hu hu1))
abbrev glue_lower (P f:Fin 7 → ℝ) (g h:Fin 6 → ℝ) (R:Fin 7 → ℝ)
   (C:ℝ) {u:ℝ} (hu:0 ≤ u) (hu1:u ≤ 1)
   (hf : ∀ i,0 ≤ f i) (hgh : ∀ j,0 ≤ u*g j+(1-u)*h j)
   (hR : ∀ i,-C ≤ R i) (hP : ∀ i,P i=carried f g h i+R i) :
   -C ≤ ∑ i:Fin 7,B6 i u*P i:=by
 have hc:=Zy f g h hu hu1 hf hgh
 have hr:=Z9t R C hu hu1 hR
 have heq:(∑ i:Fin 7,B6 i u*P i)=
     (∑ i:Fin 7,B6 i u*carried f g h i)+(∑ i:Fin 7,B6 i u*R i):=by
   simp_rw [hP,mul_add]
   exact Finset.sum_add_distrib
 linarith
end F4
namespace F5
noncomputable def C2 (d:ℝ):=d*(d+1)/2
noncomputable def C3 (d:ℝ):=d*(d+1)*(d+2)/6
noncomputable def C4 (d:ℝ):=d*(d+1)*(d+2)*(d+3)/24
noncomputable def C5 (d:ℝ):=d*(d+1)*(d+2)*(d+3)*(d+4)/120
noncomputable def tail (d:ℝ):=d*(d+1)*(d+2)*(d+3)*(d+4)*(d+5)/120
noncomputable def series (d z:ℝ):ℝ:=
 1+d*z+C2 d*z^2+C3 d*z^3+C4 d*z^4+C5 d*z^5
noncomputable def seriesDeriv (d z:ℝ):ℝ:=
 d+2*C2 d*z+3*C3 d*z^2+4*C4 d*z^3+5*C5 d*z^4
noncomputable def lowerKernel (d t:ℝ):ℝ:=t*series d (1-t)
abbrev Zaf (d z:ℝ) :
   d*series d z-(1-z)*seriesDeriv d z=tail d*z^5:=by
 unfold series seriesDeriv C2 C3 C4 C5 tail
 ring
abbrev Z53 (d t:ℝ) :
   HasDerivAt (fun u:ℝ=>series d (1-u)) (-seriesDeriv d (1-t)) t:=by
 have h:=(hasDerivAt_id t).const_sub 1
 have hsum:=(((((h.const_mul d).const_add 1).add
   ((h.pow 2).const_mul (C2 d))).add ((h.pow 3).const_mul (C3 d))).add
   ((h.pow 4).const_mul (C4 d))).add ((h.pow 5).const_mul (C5 d))
 convert hsum using 1 <;> first | rfl | (dsimp [series,seriesDeriv]; first | rfl | ring)
abbrev Z52 {d t:ℝ} (ht:0 < t) :
   HasDerivAt (fun u:ℝ=>u^d*series d (1-u))
     (t^(d-1)*tail d*(1-t)^5) t:=by
 have h:=(Real.hasDerivAt_rpow_const (x:=t) (p:=d) (Or.inl ht.ne')).mul (Z53 d t)
 have hsplit:t^d=t^(d-1)*t:=by
   calc
     t^d=t^((d-1)+1):=by congr 1; ring
     _=t^(d-1)*t^((1:ℝ)):=Real.rpow_add ht _ _
     _=t^(d-1)*t:=by rw [Real.rpow_one]
 convert h using 1 <;> first
 | rfl
 | rw [hsplit]
   have hid:=Zaf d (1-t)
   simp only [sub_sub_cancel] at hid
   nlinarith [congrArg (fun a:ℝ=>t^(d-1)*a) hid]
abbrev lower_bound {d t:ℝ} (hd:0 ≤ d) (ht:0 ≤ t) (ht1:t ≤ 1) :
   lowerKernel d t ≤ t^(1-d):=by
 rcases ht.eq_or_lt with hz | ht
 · subst t
   unfold lowerKernel
   rw [zero_mul]
   exact Real.rpow_nonneg le_rfl _
 · let f:ℝ → ℝ:=fun u=>u^d*series d (1-u)
   have hcont:ContinuousOn f (Set.Icc t 1):=by
     intro u hu
     exact (Z52 (d:=d) (lt_of_lt_of_le ht hu.1)).continuousAt.continuousWithinAt
   have hmono:MonotoneOn f (Set.Icc t 1):=by
     apply monotoneOn_of_deriv_nonneg (convex_Icc t 1) hcont
     · intro u hu
       have hui:u ∈ Set.Icc t 1:=interior_subset hu
       exact (Z52 (d:=d) (lt_of_lt_of_le ht hui.1)).differentiableAt.differentiableWithinAt
     · intro u hu
       have hui:u ∈ Set.Icc t 1:=interior_subset hu
       have hup:0 < u:=lt_of_lt_of_le ht hui.1
       change 0 ≤ deriv (fun u:ℝ=>u^d*series d (1-u)) u
       rw [(Z52 (d:=d) hup).deriv]
       have hu1:0 ≤ 1-u:=sub_nonneg.mpr hui.2
       unfold tail
       positivity
   have hle:=hmono (show t ∈ Set.Icc t 1 from ⟨le_rfl,ht1⟩)
     (show 1 ∈ Set.Icc t 1 from ⟨ht1,le_rfl⟩) ht1
   have hright:f 1=1:=by simp [f,series]
   rw [hright] at hle
   have hm:=mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht.le (1-d))
   have hpow:t^(1-d)*t^d=t:=by
     rw [←Real.rpow_add ht]
     convert Real.rpow_one t using 1 <;> ring
   calc
     lowerKernel d t=t^(1-d)*(t^d*series d (1-t)):=by
       unfold lowerKernel
       rw [←mul_assoc,hpow]
     _ ≤ t^(1-d)*1:=hm
     _ = t^(1-d):=mul_one _
abbrev frame_bound {N:ℕ} (hN:1 ≤ N) {p t:ℝ}
   (hp:0 < p) (hpu:p ≤ 2-4/(3*(N:ℝ)))
   (ht:0 ≤ t) (ht1:t ≤ 1) :
   lowerKernel (2/(3*(N:ℝ))) t ≤ t^(p/2):=by
 have hn:(1:ℝ) ≤ N:=by exact_mod_cast hN
 have hd:0 ≤ (2/(3*(N:ℝ)):ℝ):=by positivity
 have hpositive:0 < 1-2/(3*(N:ℝ)):=by
   have hh:(2/(3*(N:ℝ)):ℝ) < 1:=(div_lt_one (by positivity)).mpr (by linarith)
   linarith
 have h:=lower_bound hd ht ht1
 have hcoef:(4/(3*(N:ℝ)):ℝ) = 2*(2/(3*(N:ℝ))):=by ring
 rw [hcoef] at hpu
 have hexp:p/2 ≤ 1-2/(3*(N:ℝ)):=by linarith
 have hpow:t^(1-2/(3*(N:ℝ))) ≤ t^(p/2):=by
   rcases ht.eq_or_lt with hz | hz
   · subst t
     rw [Real.zero_rpow hpositive.ne',Real.zero_rpow (by linarith)]
   · exact Real.rpow_le_rpow_of_exponent_ge hz ht1 hexp
 exact h.trans hpow
end F5
namespace F2
abbrev Z2i {K S H J E:ℝ} (hK0:0 ≤ K) (hK:K ≤ 7/8)
   (hOdd:1 ≤ S+K)
   (hH:(1057/1536:ℝ)*K*(5-K)-(2043/5120:ℝ)*K ≤ H)
   (hJ:K*(5-K)/4-9*K/32 ≤ J)
   (hE:(S-1)/2+H/5+J/50 ≤ E) :
   (299/102400:ℝ)*K ≤ E:=by
 have hproduct:0 ≤ K*(7/8-K):=mul_nonneg hK0 (by linarith)
 nlinarith
end F2
namespace F6
noncomputable def C2 (d:ℝ):=d*(d+1)/2
noncomputable def C3 (d:ℝ):=d*(d+1)*(d+2)/6
noncomputable def C4 (d:ℝ):=d*(d+1)*(d+2)*(d+3)/24
noncomputable def C5 (d:ℝ):=d*(d+1)*(d+2)*(d+3)*(d+4)/120
noncomputable def C6 (d:ℝ):=d*(d+1)*(d+2)*(d+3)*(d+4)*(d+5)/720
noncomputable def C7 (d:ℝ):=d*(d+1)*(d+2)*(d+3)*(d+4)*(d+5)*(d+6)/5040
noncomputable def tail (d:ℝ):=d*(d+1)*(d+2)*(d+3)*(d+4)*(d+5)*(d+6)*(d+7)/5040
noncomputable def series (d z:ℝ):ℝ:=
 1+d*z+C2 d*z^2+C3 d*z^3+C4 d*z^4+C5 d*z^5+C6 d*z^6+C7 d*z^7
noncomputable def seriesDeriv (d z:ℝ):ℝ:=
 d+2*C2 d*z+3*C3 d*z^2+4*C4 d*z^3+5*C5 d*z^4+6*C6 d*z^5+7*C7 d*z^6
noncomputable def lowerKernel (d t:ℝ):ℝ:=t*series d (1-t)
abbrev Zaf (d z:ℝ) :
   d*series d z-(1-z)*seriesDeriv d z=tail d*z^7:=by
 unfold series seriesDeriv C2 C3 C4 C5 C6 C7 tail
 ring
abbrev Z53 (d t:ℝ) :
   HasDerivAt (fun u:ℝ=>series d (1-u)) (-seriesDeriv d (1-t)) t:=by
 have h:=(hasDerivAt_id t).const_sub 1
 have hsum:=((((((((h.const_mul d).const_add 1).add ((h.pow 2).const_mul (C2 d))).add ((h.pow 3).const_mul (C3 d))).add ((h.pow 4).const_mul (C4 d))).add ((h.pow 5).const_mul (C5 d))).add ((h.pow 6).const_mul (C6 d))).add ((h.pow 7).const_mul (C7 d)))
 convert hsum using 1 <;> first | rfl | (dsimp [series,seriesDeriv]; first | rfl | ring)
abbrev Z52 {d t:ℝ} (ht:0 < t) :
   HasDerivAt (fun u:ℝ=>u^d*series d (1-u))
     (t^(d-1)*tail d*(1-t)^7) t:=by
 have h:=(Real.hasDerivAt_rpow_const (x:=t) (p:=d) (Or.inl ht.ne')).mul (Z53 d t)
 have hsplit:t^d=t^(d-1)*t:=by
   calc
     t^d=t^((d-1)+1):=by congr 1; ring
     _=t^(d-1)*t^((1:ℝ)):=Real.rpow_add ht _ _
     _=t^(d-1)*t:=by rw [Real.rpow_one]
 convert h using 1 <;> first
 | rfl
 | rw [hsplit]
   have hid:=Zaf d (1-t)
   simp only [sub_sub_cancel] at hid
   nlinarith [congrArg (fun a:ℝ=>t^(d-1)*a) hid]
abbrev lower_bound {d t:ℝ} (hd:0 ≤ d) (ht:0 ≤ t) (ht1:t ≤ 1) :
   lowerKernel d t ≤ t^(1-d):=by
 rcases ht.eq_or_lt with hz | ht
 · subst t
   unfold lowerKernel
   rw [zero_mul]
   exact Real.rpow_nonneg le_rfl _
 · let f:ℝ → ℝ:=fun u=>u^d*series d (1-u)
   have hcont:ContinuousOn f (Set.Icc t 1):=by
     intro u hu
     exact (Z52 (d:=d) (lt_of_lt_of_le ht hu.1)).continuousAt.continuousWithinAt
   have hmono:MonotoneOn f (Set.Icc t 1):=by
     apply monotoneOn_of_deriv_nonneg (convex_Icc t 1) hcont
     · intro u hu
       have hui:u ∈ Set.Icc t 1:=interior_subset hu
       exact (Z52 (d:=d) (lt_of_lt_of_le ht hui.1)).differentiableAt.differentiableWithinAt
     · intro u hu
       have hui:u ∈ Set.Icc t 1:=interior_subset hu
       have hup:0 < u:=lt_of_lt_of_le ht hui.1
       change 0 ≤ deriv (fun u:ℝ=>u^d*series d (1-u)) u
       rw [(Z52 (d:=d) hup).deriv]
       have hu1:0 ≤ 1-u:=sub_nonneg.mpr hui.2
       unfold tail
       positivity
   have hle:=hmono (show t ∈ Set.Icc t 1 from ⟨le_rfl,ht1⟩)
     (show 1 ∈ Set.Icc t 1 from ⟨ht1,le_rfl⟩) ht1
   have hright:f 1=1:=by simp [f,series]
   rw [hright] at hle
   have hm:=mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht.le (1-d))
   have hpow:t^(1-d)*t^d=t:=by
     rw [←Real.rpow_add ht]
     convert Real.rpow_one t using 1 <;> ring
   calc
     lowerKernel d t=t^(1-d)*(t^d*series d (1-t)):=by
       unfold lowerKernel
       rw [←mul_assoc,hpow]
     _ ≤ t^(1-d)*1:=hm
     _ = t^(1-d):=mul_one _
abbrev frame_bound {N:ℕ} (hN:1 ≤ N) {p t:ℝ}
   (hp:0 < p) (hpu:p ≤ 2-4/(3*(N:ℝ)))
   (ht:0 ≤ t) (ht1:t ≤ 1) :
   lowerKernel (2/(3*(N:ℝ))) t ≤ t^(p/2):=by
 have hn:(1:ℝ) ≤ N:=by exact_mod_cast hN
 have hd:0 ≤ (2/(3*(N:ℝ)):ℝ):=by positivity
 have hpositive:0 < 1-2/(3*(N:ℝ)):=by
   have hh:(2/(3*(N:ℝ)):ℝ) < 1:=(div_lt_one (by positivity)).mpr (by linarith)
   linarith
 have h:=lower_bound hd ht ht1
 have hcoef:(4/(3*(N:ℝ)):ℝ) = 2*(2/(3*(N:ℝ))):=by ring
 rw [hcoef] at hpu
 have hexp:p/2 ≤ 1-2/(3*(N:ℝ)):=by linarith
 have hpow:t^(1-2/(3*(N:ℝ))) ≤ t^(p/2):=by
   rcases ht.eq_or_lt with hz | hz
   · subst t
     rw [Real.zero_rpow hpositive.ne',Real.zero_rpow (by linarith)]
   · exact Real.rpow_le_rpow_of_exponent_ge hz ht1 hexp
 exact h.trans hpow
end F6
namespace F6
abbrev Z4e {p t:ℝ} (hp:0 < p) (hpu:p ≤ 89/50)
   (ht:0 ≤ t) (ht1:t ≤ 1):lowerKernel (11/100) t ≤ t^(p/2):=by
 have h:=lower_bound (d:=11/100) (by norm_num) ht ht1
 have hpow:t^(1-(11/100:ℝ)) ≤ t^(p/2):=by
   rcases ht.eq_or_lt with hz | hz
   · subst t
     rw [Real.zero_rpow (by norm_num),Real.zero_rpow (by linarith)]
   · exact Real.rpow_le_rpow_of_exponent_ge hz ht1 (by linarith)
 exact h.trans hpow
end F6
namespace FW
noncomputable def logFive (t:ℝ):ℝ:=
 t*((1-t)+(1-t)^2/2+(1-t)^3/3+(1-t)^4/4+(1-t)^5/5)
abbrev Z48 {t:ℝ} (ht:0 < t) (ht1:t ≤ 1) :
   (1-t)+(1-t)^2/2+(1-t)^3/3+(1-t)^4/4+(1-t)^5/5 ≤ -Real.log t:=by
 have hu : |1-t| < 1:=by rw [abs_of_nonneg (by linarith)]; linarith
 have hs:=Real.hasSum_pow_div_log_of_abs_lt_one hu
 have hsum:=sum_le_hasSum (Finset.range 5)
   (fun i _=>div_nonneg (pow_nonneg (show 0 ≤ 1-t by linarith) _) (by positivity)) hs
 norm_num [Finset.sum_range_succ] at hsum
 simpa only [sub_sub_cancel] using hsum
abbrev Z85 {t d:ℝ} (ht:0 ≤ t) (ht1:t ≤ 1)
   (hd:0 ≤ d) (hd2:d < 2) :
   t+(d/2)*logFive t ≤ t^(1-d/2):=by
 rcases ht.eq_or_lt with h0 | hp
 · subst t
   have hexp:(1-d/2:ℝ) ≠ 0:=by linarith
   simp [logFive,Real.zero_rpow hexp]
 · have hl:=Z48 hp ht1
   have he:=Real.add_one_le_exp (-(d/2)*Real.log t)
   have hmul:=mul_le_mul_of_nonneg_left he ht
   have hform:Real.exp (Real.log t*(1-d/2)) =
       t*Real.exp (-(d/2)*Real.log t):=by
     rw [show Real.log t*(1-d/2) = Real.log t+(-(d/2)*Real.log t) by ring,
       Real.exp_add,Real.exp_log hp]
   rw [Real.rpow_def_of_pos hp,hform]
   unfold logFive
   have hmono:=mul_le_mul_of_nonneg_left hl (show 0 ≤ (d/2)*t by positivity)
   nlinarith
abbrev frame_bound {N:ℕ} (hN:1 ≤ N) {p t:ℝ}
   (hp:0 < p) (hpu:p ≤ 2-4/(3*(N:ℝ)))
   (ht:0 ≤ t) (ht1:t ≤ 1) :
   t+(2/(3*(N:ℝ)))*logFive t ≤ t^(p/2):=by
 have hn:(1:ℝ) ≤ N:=by exact_mod_cast hN
 have hd:0 ≤ 4/(3*(N:ℝ)):=by positivity
 have hd2:(4/(3*(N:ℝ)):ℝ) < 2:=by
   apply (div_lt_iff₀ (by positivity)).mpr
   linarith
 have h:=Z85 ht ht1 hd hd2
 have hexp:p/2 ≤ 1-(4/(3*(N:ℝ)))/2:=by linarith
 have hpow:t^(1-(4/(3*(N:ℝ)))/2) ≤ t^(p/2):=by
   rcases ht.eq_or_lt with hz | hz
   · subst t
     rw [Real.zero_rpow (by linarith),Real.zero_rpow (by linarith)]
   · exact Real.rpow_le_rpow_of_exponent_ge hz ht1 hexp
 have hcoef:(4/(3*(N:ℝ)):ℝ)/2 = 2/(3*(N:ℝ)):=by ring
 rw [hcoef] at h hpow
 exact h.trans hpow
end FW
namespace FW
abbrev Z8l {t d:ℝ} (ht:0 ≤ t) (ht1:t ≤ 1)
   (hd:0 ≤ d) (hd1:d < 1) :
   t+d*logFive t+(d^2/2)*t*(1-t)^2 ≤ t^(1-d):=by
 rcases ht.eq_or_lt with hzero | htpos
 · subst t
   simp [logFive,Real.zero_rpow (by linarith:(1-d:ℝ) ≠ 0)]
 · let L:ℝ:= -Real.log t
   have hL0:0 ≤ L:=by dsimp [L];linarith [Real.log_nonpos ht ht1]
   have hL:1-t ≤ L:=by
     dsimp [L]
     linarith [Real.log_le_sub_one_of_pos htpos]
   have hsum:=Z48 htpos ht1
   have hlin:=mul_le_mul_of_nonneg_left hsum hd
   have hquad:d^2*(1-t)^2 ≤ (d*L)^2:=by
     have hsq:(1-t)^2 ≤ L^2:=by nlinarith
     have h:=mul_le_mul_of_nonneg_left hsq (sq_nonneg d)
     nlinarith
   have he:=Real.quadratic_le_exp_of_nonneg (mul_nonneg hd hL0)
   have hlower:1+d*((1-t)+(1-t)^2/2+(1-t)^3/3+(1-t)^4/4+(1-t)^5/5)+
       (d^2/2)*(1-t)^2 ≤ Real.exp (d*L):=by
     change d*((1-t)+(1-t)^2/2+(1-t)^3/3+(1-t)^4/4+(1-t)^5/5) ≤ d*L at hlin
     nlinarith
   have hm:=mul_le_mul_of_nonneg_left hlower ht
   have hid:t^(1-d)=t*Real.exp (d*L):=by
     rw [Real.rpow_def_of_pos htpos,
       show Real.log t*(1-d)=Real.log t+d*L by dsimp [L];ring,
       Real.exp_add,Real.exp_log htpos]
   rw [hid]
   unfold logFive
   nlinarith
abbrev Z4c {p t:ℝ} (hp:0 < p) (hpu:p ≤ 8/5)
   (ht:0 ≤ t) (ht1:t ≤ 1) :
   t+logFive t/5+t*(1-t)^2/50 ≤ t^(p/2):=by
 have h:=Z8l ht ht1 (d:=1/5) (by norm_num) (by norm_num)
 have hpow:t^(1-(1/5:ℝ)) ≤ t^(p/2):=by
   rcases ht.eq_or_lt with hz | hz
   · subst t
     rw [Real.zero_rpow (by norm_num),Real.zero_rpow (by linarith:p/2 ≠ 0)]
   · exact Real.rpow_le_rpow_of_exponent_ge hz ht1 (by linarith)
 have h':t+logFive t/5+t*(1-t)^2/50 ≤ t^(1-(1/5:ℝ)):=by
   convert h using 1 <;> ring
 exact h'.trans hpow
end FW
namespace F2
abbrev Z2q {K E:ℝ} (hKmax:K ≤ 5/2) (hE:E ≤ 0)
   (hLower : -1/2+(5477/38400:ℝ)*K*(5-K)-(9/1600:ℝ)*K ≤ E):K ≤ 7/8:=by
 by_contra h
 have hK:(7/8:ℝ) < K:=lt_of_not_ge h
 have hp:0 ≤ (K-7/8)*(33/8-K):=mul_nonneg (by linarith) (by linarith)
 nlinarith
end F2
namespace FK
open FV FP
abbrev Z2y (v:ℕ → ℝ) (d t:Zhr) :
   eval v (Zn d t 5)=F5.lowerKernel (eval v d) (eval v t):=by
 simp only [Zn,eval_mul,Z2x,List.map_map,Function.comp_def,
   Z3k,Z3e,Z3n,eval_const]
 norm_num only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
   List.sum_append,List.sum_cons,List.sum_nil,eval_mul,Z3k,Z3e,
   Z3n,eval_const,risingValue,F5.lowerKernel,F5.series,
   F5.C2,F5.C3,F5.C4,F5.C5]
 all_goals ring
abbrev Z2z (v:ℕ → ℝ) (d t:Zhr) :
   eval v (Zn d t 7)=F6.lowerKernel (eval v d) (eval v t):=by
 simp only [Zn,eval_mul,Z2x,List.map_map,Function.comp_def,
   Z3k,Z3e,Z3n,eval_const]
 norm_num only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
   List.sum_append,List.sum_cons,List.sum_nil,eval_mul,Z3k,Z3e,
   Z3n,eval_const,risingValue,F6.lowerKernel,F6.series,
   F6.C2,F6.C3,F6.C4,F6.C5,
   F6.C6,F6.C7]
 all_goals ring
abbrev Z3a (v:ℕ → ℝ) (t:Zhr) :
   eval v (logFiveCode t)=FW.logFive (eval v t):=by
 simp only [logFiveCode,eval_mul,Z2x,List.map_map,Function.comp_def,
   eval_scale,Z3e,Z3n,eval_const]
 norm_num only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
   List.sum_append,List.sum_cons,List.sum_nil,eval_scale,Z3e,Z3n,
   eval_const,FW.logFive]
 all_goals ring
abbrev Z31 {n r:ℕ} (c:FQ.Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (i j:Fin r) :
   eval (Fg.environment c v x) (Z14 i j)=
     (1+c.x (x i)*c.x (x j)+c.y (x i)*c.y (x j))/2:=by
 simp only [Z14,eval_scale,Z2x,List.map_cons,List.map_nil,
   List.sum_cons,List.sum_nil,add_zero,eval_mul,eval_const,eval_var,
   Fg.Z2u,Fg.Z2v]
 norm_num
 ring
end FK
namespace FC
open FV FP
structure Circle (n:ℕ) where
 x:Fin n → ℝ
 y:Fin n → ℝ
 unit : ∀ i,(x i)^2+(y i)^2=1
 centered : ∑ i,x i*y i=0
namespace Circle
noncomputable def moment {n:ℕ} (c:Circle n) (a b:ℕ):ℝ:=
 ∑ i,(c.x i)^a*(c.y i)^b
noncomputable def raw {n:ℕ} (c:Circle n):ℕ → ℝ
 | 0=>c.moment 0 2
 | 1=>1-c.moment 1 0
 | 2=>c.moment 0 1
 | 3=>c.moment 1 2
 | 4=>c.moment 0 3
 | 5=>c.moment 2 2
 | 6=>c.moment 2 4
 | 7=>c.moment 2 6
 | 8=>c.moment 1 3
 | 9=>c.moment 1 5
 | 10=>c.moment 1 7
 | 11=>c.moment 1 4
 | 12=>c.moment 1 6
 | 13=>c.moment 0 5
 | 14=>c.moment 0 7
 | 29=>n
 | _=>0
abbrev x_step {n:ℕ} (c:Circle n) (a b:ℕ) :
   c.moment (a+2) b=c.moment a b-c.moment a (b+2):=by
 unfold moment
 rw [←Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 calc
   _ = ((c.x i)^2+(c.y i)^2)*(c.x i)^a*(c.y i)^b-(c.x i)^a*(c.y i)^(b+2):=by
     simp only [pow_add,pow_two]
     ring
   _ = _:=by rw [c.unit i];ring
abbrev y_step {n:ℕ} (c:Circle n) (b:ℕ) :
   c.moment 0 (b+2)=c.moment 0 b-c.moment 2 b:=by
 have h:=c.x_step 0 b
 norm_num only [zero_add] at h
 linarith
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev eval_base {n:ℕ} (c:Circle n) (a b:ℕ) (ha:a ≤ 1) (ht:a+b ≤ 8) :
   eval c.raw (baseCode a b 0)=c.moment a b:=by
 have hzero:c.moment 0 0=(n:ℝ):=by simp [moment]
 have hcenter:c.moment 1 1=0:=by simpa only [moment,pow_one] using c.centered
 have h4:c.moment 0 4=c.moment 0 2-c.moment 2 2:=c.y_step 2
 have h6:c.moment 0 6=c.moment 0 2-c.moment 2 2-c.moment 2 4:=by
   have h:=c.y_step 4;rw [h4] at h;exact h
 have h8:c.moment 0 8=c.moment 0 2-c.moment 2 2-c.moment 2 4-c.moment 2 6:=by
   have h:=c.y_step 6;rw [h6] at h;exact h
 have hb:b ≤ 8:=by omega
 interval_cases a <;> interval_cases b <;>
   first | omega | (simp [baseCode,eval_add,eval_scale,raw,h4,h6,h8,hzero,hcenter] <;> ring)
set_option maxHeartbeats 1000000 in
abbrev Zf5 {n:ℕ} (c:Circle n) (fuel a b:ℕ)
   (hw:a<fuel) (ht:a+b ≤ 8) :
   eval c.raw (Zf4 fuel a b 0)=c.moment a b:=by
 induction fuel generalizing a b with
 | zero=>omega
 | succ fuel ih=>
   simp only [Zf4,show ¬ (2:ℕ) ≤ 0 by omega,if_false]
   by_cases ha:2 ≤ a
   · simp only [if_pos ha]
     rw [eval_add,eval_scale,ih (a-2) b (by omega) (by omega),
       ih (a-2) (b+2) (by omega) (by omega)]
     have h:=c.x_step (a-2) b
     have h0:a-2+2=a:=by omega
     rw [h0] at h
     norm_num
     linarith
   · simp only [if_neg ha]
     exact eval_base c a b (by omega) ht
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev eval_reduce {n:ℕ} (c:Circle n) (a b:ℕ) (ht:a+b ≤ 8) :
   eval c.raw (reduceCode a b 0)=c.moment a b:=by
 exact Zf5 c (a+1) a b (by omega) ht
abbrev Z3h {n:ℕ} (c:Circle n) (v:ℕ → ℝ)
   (hv : ∀ i,i<30 → v i=c.raw i) (a b:ℕ) (ht:a+b ≤ 8) :
   eval v (reduceCode a b 0)=c.moment a b:=by
 rw [Z33 v c.raw 30 _ hv (Zu a b 0 (by omega))]
 exact eval_reduce c a b ht
end Circle
export Circle (moment raw x_step y_step eval_base eval_reduce Z3h)
end FC
namespace FC.Circle
variable {n:ℕ} (c:FC.Circle n)
noncomputable def K:ℝ:=c.moment 0 2
noncomputable def X:ℝ:=c.moment 1 0
noncomputable def Y:ℝ:=c.moment 0 1
noncomputable def S:ℝ:=c.X^2+c.Y^2
abbrev Z2:0 ≤ c.K:=by
 change 0 ≤ ∑ i,(c.x i)^0*(c.y i)^2
 exact Finset.sum_nonneg (fun i _=>by positivity)
abbrev x_bounds (i:Fin n) : -1 ≤ c.x i ∧ c.x i ≤ 1:=by
 constructor <;> nlinarith [c.unit i,sq_nonneg (c.y i),sq_nonneg (c.x i-1),sq_nonneg (c.x i+1)]
abbrev y_bounds (i:Fin n) : -1 ≤ c.y i ∧ c.y i ≤ 1:=by
 constructor <;> nlinarith [c.unit i,sq_nonneg (c.x i),sq_nonneg (c.y i-1),sq_nonneg (c.y i+1)]
abbrev abs_x (i:Fin n) : |c.x i| ≤ 1:=abs_le.mpr (c.x_bounds i)
abbrev abs_y (i:Fin n) : |c.y i| ≤ 1:=abs_le.mpr (c.y_bounds i)
abbrev abs_X (hS:c.S ≤ 1) : |c.X| ≤ 1:=by
 dsimp [S] at hS
 nlinarith [sq_abs c.X,sq_nonneg c.Y,sq_nonneg (|c.X|-1)]
abbrev abs_Y (hS:c.S ≤ 1) : |c.Y| ≤ 1:=by
 dsimp [S] at hS
 nlinarith [sq_abs c.Y,sq_nonneg c.X,sq_nonneg (|c.Y|-1)]
abbrev Z6r (hn:Odd n):1 ≤ c.X^2+c.K:=by
 have h:=FR.Z6q hn c.x c.x_bounds
 have hs:(∑ i,(1-(c.x i)^2))=c.K:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp only [K,moment,pow_zero,one_mul]
   linarith [c.unit i]
 rw [hs] at h
 simpa only [X,moment,pow_one,pow_zero,mul_one] using h
abbrev Z6 (hn:Odd n) (hS:c.S ≤ 1):c.Y^2 ≤ c.K:=by
 have h:=c.Z6r hn
 dsimp [S] at hS
 linarith
abbrev Z65 (a b:ℕ) (hb:2 ≤ b) : |c.moment a b| ≤ c.K:=by
 apply (Finset.abs_sum_le_sum_abs _ _).trans
 apply Finset.sum_le_sum
 intro i hi
 obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hb
 have ha : |c.x i|^a ≤ 1:=pow_le_one₀ (abs_nonneg _) (c.abs_x i)
 have hd : |c.y i|^d ≤ 1:=pow_le_one₀ (abs_nonneg _) (c.abs_y i)
 change |(c.x i)^a*(c.y i)^(2+d)| ≤ (c.x i)^0*(c.y i)^2
 rw [pow_zero,one_mul,abs_mul,abs_pow,abs_pow,pow_add,sq_abs]
 have h:=mul_le_mul (mul_le_mul_of_nonneg_right ha (sq_nonneg (c.y i))) hd
   (pow_nonneg (abs_nonneg _) _) (by positivity)
 nlinarith
abbrev third_lower (hn:Odd n) (hS:c.S ≤ 1) :
   c.S-9*c.K ≤ (c.X-4*c.raw 3)^2+(3*c.Y-4*c.raw 4)^2:=by
 have hU : |c.raw 3| ≤ c.K:=by simpa only [raw] using c.Z65 1 2 (by norm_num)
 exact FH.Zbe (c.abs_X hS) hU (c.Z6 hn hS)
abbrev fifth_lower (hn:Odd n) (hS:c.S ≤ 1) :
   c.S-57*c.K ≤ (c.X-12*c.raw 3+16*c.raw 11)^2+
     (5*c.Y-20*c.raw 4+16*c.raw 13)^2:=by
 have hU : |c.raw 3| ≤ c.K:=by simpa only [raw] using c.Z65 1 2 (by norm_num)
 have hU2 : |c.raw 11| ≤ c.K:=by simpa only [raw] using c.Z65 1 4 (by norm_num)
 exact FH.Z47 (c.abs_X hS) hU hU2 (c.Z6 hn hS)
end FC.Circle
namespace FJ
abbrev Z7b {n:ℕ} (a b:Fin n → ℝ)
   (hunit : ∀ i,(a i)^2+(b i)^2=1) :
   (∑ i,a i)^2+(∑ i,b i)^2 ≤ (n:ℝ)^2:=by
 have ha:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _:Fin n=>(1:ℝ)) a
 have hb:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _:Fin n=>(1:ℝ)) b
 simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
   nsmul_eq_mul,mul_one] at ha hb
 have hs:(∑ i,(a i)^2)+(∑ i,(b i)^2)=(n:ℝ):=by
   rw [←Finset.sum_add_distrib]
   simp only [hunit,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
 have hm:(n:ℝ)*(∑ i,(a i)^2)+(n:ℝ)*(∑ i,(b i)^2)=(n:ℝ)^2:=by
   rw [←mul_add,hs,pow_two]
 calc
   (∑ i,a i)^2+(∑ i,b i)^2 ≤
       (n:ℝ)*(∑ i,(a i)^2)+(n:ℝ)*(∑ i,(b i)^2):=add_le_add ha hb
   _ = (n:ℝ)^2:=hm
end FJ
namespace FC.Circle
variable {n:ℕ} (c:FC.Circle n)
noncomputable def Z4w:ℝ:=
 ((n:ℝ)-8*c.raw 5)^2+(-8*c.raw 8)^2
noncomputable def harmonicSix:ℝ:=
 ((n:ℝ)-2*c.K-16*c.raw 5+32*c.raw 6)^2+(-32*c.raw 8+32*c.raw 9)^2
noncomputable def Z4z:ℝ:=(c.X-4*c.raw 3)^2+(3*c.Y-4*c.raw 4)^2
noncomputable def Z4t:ℝ:=
 (c.X-12*c.raw 3+16*c.raw 11)^2+(5*c.Y-20*c.raw 4+16*c.raw 13)^2
abbrev four_point {x y:ℝ} (hc:x^2+y^2=1) :
   (1-8*x^2*y^2)^2+(4*x*y-8*x*y^3)^2=1:=by
 linear_combination (64*x^2*y^4)*hc
abbrev six_point {x y:ℝ} (hc:x^2+y^2=1) :
   (1-2*y^2-16*x^2*y^2+32*x^2*y^4)^2+(6*x*y-32*x*y^3+32*x*y^5)^2=1:=by
 linear_combination (1024*x^2*y^8-1024*x^2*y^6+256*x^2*y^4+4*y^2)*hc
abbrev Z4x:c.Z4w ≤ (n:ℝ)^2:=by
 have h:=FJ.Z7b
   (fun i=>1-8*(c.x i)^2*(c.y i)^2)
   (fun i=>4*c.x i*c.y i-8*c.x i*(c.y i)^3)
   (fun i=>four_point (c.unit i))
 have hr:(∑ i,(1-8*(c.x i)^2*(c.y i)^2))=(n:ℝ)-8*c.raw 5:=by
   simp only [raw,moment,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
     Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
 have hi:(∑ i,(4*c.x i*c.y i-8*c.x i*(c.y i)^3))=-8*c.raw 8:=by
   simp_rw [mul_assoc]
   rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,c.centered]
   simp only [raw,moment,pow_one,mul_zero,zero_mul,zero_sub,neg_mul]
 rw [hr,hi] at h
 exact h
abbrev Z4y:c.harmonicSix ≤ (n:ℝ)^2:=by
 have h:=FJ.Z7b
   (fun i=>1-2*(c.y i)^2-16*(c.x i)^2*(c.y i)^2+32*(c.x i)^2*(c.y i)^4)
   (fun i=>6*c.x i*c.y i-32*c.x i*(c.y i)^3+32*c.x i*(c.y i)^5)
   (fun i=>six_point (c.unit i))
 have hr:(∑ i,(1-2*(c.y i)^2-16*(c.x i)^2*(c.y i)^2+32*(c.x i)^2*(c.y i)^4))=
     (n:ℝ)-2*c.K-16*c.raw 5+32*c.raw 6:=by
   simp_rw [mul_assoc]
   simp only [raw,moment,K,pow_zero,one_mul,Finset.sum_add_distrib,
     Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
     Fintype.card_fin,nsmul_eq_mul,mul_one]
 have hi:(∑ i,(6*c.x i*c.y i-32*c.x i*(c.y i)^3+32*c.x i*(c.y i)^5))=
     -32*c.raw 8+32*c.raw 9:=by
   simp_rw [mul_assoc]
   rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
     ←Finset.mul_sum,←Finset.mul_sum,c.centered]
   simp only [raw,moment,pow_one,mul_zero,zero_mul,zero_sub,neg_mul]
 rw [hr,hi] at h
 exact h
abbrev Z51:0 ≤ c.Z4z:=by
 unfold Z4z
 positivity
abbrev Z4v:0 ≤ c.Z4t:=by
 unfold Z4t
 positivity
abbrev Z50 (hn:Odd n) (hS:c.S ≤ 1):c.S-9*c.K ≤ c.Z4z:=
 c.third_lower hn hS
abbrev Z4u (hn:Odd n) (hS:c.S ≤ 1):c.S-57*c.K ≤ c.Z4t:=
 c.fifth_lower hn hS
end FC.Circle
namespace FH
abbrev Z9w {N K S B C D F H:ℝ}
   (hB:0 ≤ B) (hD:0 ≤ D) (hC:C ≤ N^2) (hF:F ≤ N^2)
   (hH:H=(173/960:ℝ)*N^2-(577/15360:ℝ)*S-
     (1057/6144:ℝ)*(N-2*K)^2+(223/6144:ℝ)*B-
     (31/3840:ℝ)*C+(13/10240:ℝ)*D-(1/10240:ℝ)*F) :
   (1057/1536:ℝ)*K*(N-K)-(577/15360:ℝ)*S ≤ H:=by
 rw [hH]
 nlinarith
end FH
namespace Ff
open FV FP Fa Fc
noncomputable def sCode:Zhr:=sumCode [square xCode,square (varCode 2)]
noncomputable def threeCode:Zhr:=sumCode [square (subCode xCode (scale 4 (varCode 3))),
 square (subCode (scale 3 (varCode 2)) (scale 4 (varCode 4)))]
noncomputable def fourCode:Zhr:=sumCode [square (subCode (varCode 29) (scale 8 (varCode 5))),
 square (scale (-8) (varCode 8))]
noncomputable def fiveCode:Zhr:=sumCode [square (sumCode [xCode,scale (-12) (varCode 3),scale 16 (varCode 11)]),
 square (sumCode [scale 5 (varCode 2),scale (-20) (varCode 4),scale 16 (varCode 13)])]
noncomputable def sixCode:Zhr:=sumCode [square (sumCode [varCode 29,scale (-2) (varCode 0),
 scale (-16) (varCode 5),scale 32 (varCode 6)]),
 square (sumCode [scale (-32) (varCode 8),scale 32 (varCode 9)])]
noncomputable def entropyCode:Zhr:=sumCode [scale (173/960) (square (varCode 29)),
 scale (-577/15360) sCode,scale (-1057/6144) (square (subCode (varCode 29) (scale 2 (varCode 0)))),
 scale (223/6144) threeCode,scale (-31/3840) fourCode,
 scale (13/10240) fiveCode,scale (-1/10240) sixCode]
noncomputable def j2Code:Zhr:=sumCode [scale (1/4) (mul (varCode 0) (subCode (varCode 29) (varCode 0))),
 scale (1/32) (subCode threeCode sCode)]
abbrev Z2n:Zj [entropyCode]=FX.entropy:=by
 decide +kernel
abbrev Z5e:Zj [j2Code]=FX.j2:=by
 decide +kernel
open FC
abbrev Z3r {n:ℕ} (c:Circle n):eval c.raw xCode=c.X:=by
 simp only [xCode,Z34,eval_const,eval_var,Circle.raw,Circle.X]
 norm_num
abbrev eval_s {n:ℕ} (c:Circle n):eval c.raw sCode=c.S:=by
 simp only [sCode,Z3o,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
   eval_square,Z3r,eval_var,Circle.raw,Circle.Y,add_zero,Circle.S]
abbrev eval_three {n:ℕ} (c:Circle n):eval c.raw threeCode=c.Z4z:=by
 norm_num [threeCode,Z3o,eval_square,Z3n,Z3r,
   eval_scale,eval_var,Circle.Z4z,Circle.Y,Circle.raw]
abbrev eval_four {n:ℕ} (c:Circle n):eval c.raw fourCode=c.Z4w:=by
 norm_num [fourCode,Z3o,eval_square,Z3n,eval_scale,eval_var,
   Circle.Z4w,Circle.raw]
abbrev eval_five {n:ℕ} (c:Circle n):eval c.raw fiveCode=c.Z4t:=by
 norm_num [fiveCode,Z3o,eval_square,Z3n,Z3r,
   eval_scale,eval_var,Circle.Z4t,Circle.Y,Circle.raw] <;> ring
abbrev eval_six {n:ℕ} (c:Circle n):eval c.raw sixCode=c.harmonicSix:=by
 norm_num [sixCode,Z3o,eval_square,Z3n,eval_scale,eval_var,
   Circle.harmonicSix,Circle.K,Circle.raw] <;> ring
abbrev Z2o {n:ℕ} (c:Circle n) :
   eval c.raw FX.entropy=(173/960:ℝ)*(n:ℝ)^2-(577/15360:ℝ)*c.S-
     (1057/6144:ℝ)*((n:ℝ)-2*c.K)^2+(223/6144:ℝ)*c.Z4z-
     (31/3840:ℝ)*c.Z4w+(13/10240:ℝ)*c.Z4t-(1/10240:ℝ)*c.harmonicSix:=by
 rw [←Z2n,Z2x]
 norm_num [entropyCode,Z3o,eval_scale,eval_square,Z3n,eval_var,
   eval_s,eval_three,eval_four,eval_five,eval_six,Circle.raw,Circle.K]
 ring
abbrev rough_lower {n:ℕ} (c:Circle n) :
   (1057/1536:ℝ)*c.K*((n:ℝ)-c.K)-(577/15360:ℝ)*c.S ≤
     eval c.raw FX.entropy:=
 FH.Z9w c.Z51 c.Z4v
   c.Z4x c.Z4y (Z2o c)
abbrev Z90 {n:ℕ} (c:Circle n) (hn:Odd n) (hS:c.S ≤ 1) :
   (1057/1536:ℝ)*c.K*((n:ℝ)-c.K)-(2043/5120:ℝ)*c.K ≤
     eval c.raw FX.entropy:=
 FH.Z45 c.Z4x c.Z4y
   (c.Z50 hn hS) (c.Z4u hn hS) (Z2o c)
abbrev j2_identity {n:ℕ} (c:Circle n) :
   eval c.raw FX.j2=c.K*((n:ℝ)-c.K)/4+(c.Z4z-c.S)/32:=by
 rw [←Z5e,Z2x]
 norm_num [j2Code,Z3o,eval_scale,eval_mul,Z3n,eval_var,
   eval_three,eval_s,Circle.raw,Circle.K]
 ring
abbrev Z5f {n:ℕ} (c:Circle n) (hn:Odd n) (hS:c.S ≤ 1) :
   c.K*((n:ℝ)-c.K)/4-9*c.K/32 ≤ eval c.raw FX.j2:=
 FH.Zac (c.Z50 hn hS) (j2_identity c)
end Ff
namespace FI
open FV FP FU Fg
abbrev PointMap (n:ℕ):=Fin n → Fin 3 → ℝ
noncomputable def pointPower {n:ℕ} (f:PointMap n) (i:Fin n) (e:Zht):ℝ:=
 (f i 0)^e.a*(f i 1)^e.b*(f i 2)^e.d
noncomputable def monomial {n r:ℕ} (f:PointMap n) (x:Fin r → Fin n)
   (e:Z5 r):ℝ:= ∏ j,pointPower f (x j) (e j)
noncomputable def value {n r:ℕ} (v:ℕ → ℝ) (f:PointMap n)
   (x:Fin r → Fin n) (p:Zhs r):ℝ:=
 (p.map fun a=>eval v a.1*monomial f x a.2).sum
abbrev eval_monomial {n r:ℕ} (v:ℕ → ℝ) (f:PointMap n)
   (e:Z5 r)
   (he : ∀ j,eval v (reduceCode (e j).a (e j).b (e j).d)=∑ i,pointPower f i (e j)) :
   eval v (Z6c e)=∑ x:Fin r → Fin n,monomial f x e:=by
 simp only [Z6c,Z3f,List.map_ofFn,List.prod_ofFn,
   Function.comp_apply,he]
 exact Fintype.prod_sum (fun j i=>pointPower f i (e j))
abbrev eval_integral {n r:ℕ} (v:ℕ → ℝ) (f:PointMap n) (p:Zhs r)
   (hp : ∀ a ∈ p,∀ j,
     eval v (reduceCode (a.2 j).a (a.2 j).b (a.2 j).d)=∑ i,pointPower f i (a.2 j)) :
   eval v (Fg.integral p)=∑ x:Fin r → Fin n,value v f x p:=by
 rw [Fg.integral,Z2x]
 revert hp
 induction p with
 | nil=>intro hp;simp [value]
 | cons a p ih=>
   intro hp
   have ht:=ih (fun b hb=>hp b (by simp [hb]))
   simp only [List.map_cons,List.sum_cons,eval_mul]
   rw [eval_monomial v f a.2 (hp a (by simp)),ht]
   simp only [value,List.map_cons,List.sum_cons,Finset.sum_add_distrib,←Finset.mul_sum]
noncomputable def environment {n r:ℕ} (f:PointMap n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (i:ℕ):ℝ:=
 if i<31 then v i else
   if hj:(i-31)/3<r then
     f (x ⟨(i-31)/3,hj⟩) ⟨(i-31)%3,Nat.mod_lt _ (by norm_num)⟩
   else 0
abbrev Z2t {n r:ℕ} (f:PointMap n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (i:ℕ) (hi:i<31):environment f v x i=v i:=by
 simp only [environment,if_pos hi]
abbrev Z2s {n r:ℕ} (f:PointMap n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (j:Fin r) (k:Fin 3) :
   environment f v x (31+3*j.val+k.val)=f (x j) k:=by
 have hn : ¬31+3*j.val+k.val<31:=by omega
 have hd:(31+3*j.val+k.val-31)/3=j.val:=by omega
 have hm:(31+3*j.val+k.val-31)%3=k.val:=by omega
 simp only [environment,if_neg hn,hd,hm,dif_pos j.isLt]
abbrev Z2u {n r:ℕ} (f:PointMap n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (j:Fin r):environment f v x (31+3*j.val)=f (x j) 0:=by
 simpa only [Fin.val_zero,Nat.add_zero] using Z2s f v x j (0:Fin 3)
abbrev Z2v {n r:ℕ} (f:PointMap n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (j:Fin r):environment f v x (32+3*j.val)=f (x j) 1:=by
 have h:=Z2s f v x j (1:Fin 3)
 rw [show 31+3*j.val+(1:Fin 3).val=32+3*j.val by omega] at h
 exact h
abbrev environment_u {n r:ℕ} (f:PointMap n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (j:Fin r):environment f v x (33+3*j.val)=f (x j) 2:=by
 have h:=Z2s f v x j (2:Fin 3)
 rw [show 31+3*j.val+(2:Fin 3).val=33+3*j.val by omega] at h
 exact h
abbrev Z28 {n r:ℕ} (f:PointMap n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (j:Fin r) (e:Zht) :
   ((Z26 j.val e).map (environment f v x)).prod=pointPower f (x j) e:=by
 simp only [Z26,List.map_append,List.prod_append,List.map_replicate,
   List.prod_replicate,Z2u,Z2v,environment_u,pointPower]
abbrev Z2a {n r:ℕ} (f:PointMap n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (e:Z5 r) :
   ((Z27 e).map (environment f v x)).prod=monomial f x e:=by
 simp only [Z27,List.map_flatten,List.prod_flatten,List.map_map,
   List.map_ofFn,List.prod_ofFn,Function.comp_apply,Z28,monomial]
abbrev eval_encode {n r:ℕ} (v:ℕ → ℝ) (f:PointMap n) (x:Fin r → Fin n)
   (p:Zhs r) (hp : ∀ a ∈ p,Bounded 31 a.1) :
   eval (environment f v x) (Fg.encode p)=value v f x p:=by
 rw [Fg.encode,Z2x]
 simp only [List.map_map,Function.comp_apply]
 unfold value
 congr 1
 apply List.map_congr_left
 intro a ha
 change eval (environment f v x) (mul a.1 [(Z27 a.2,1)])=
   eval v a.1*monomial f x a.2
 have hc:eval (environment f v x) a.1=eval v a.1:=
   Z33 _ _ 31 _ (fun i hi=>Z2t f v x i hi) (hp a ha)
 rw [eval_mul,hc]
 simp only [eval_cons,eval_nil,Rat.cast_one,one_mul,add_zero,Z2a]
abbrev Z5c {n r:ℕ} (v:ℕ → ℝ) (f:PointMap n)
   (p:Zhs r) (q:Zhr)
   (hreduce : ∀ a ∈ p,∀ j,
     eval v (reduceCode (a.2 j).a (a.2 j).b (a.2 j).d)=∑ i,pointPower f i (a.2 j))
   (hcoefficients : ∀ a ∈ p,Bounded 31 a.1) (hcheck:Fg.encode p=q) :
   eval v (Fg.integral p)=
     ∑ x:Fin r → Fin n,eval (environment f v x) q:=by
 rw [eval_integral v f p hreduce]
 apply Finset.sum_congr rfl
 intro x hx
 rw [←hcheck,eval_encode v f x p hcoefficients]
end FI
namespace FC
open FV FU Fg
noncomputable def Circle.pointMap {n:ℕ} (c:Circle n):FI.PointMap n:=
 fun i=> ![c.x i,c.y i,0]
abbrev Z5c {n r:ℕ} (c:Circle n) (v:ℕ → ℝ)
   (hv : ∀ i,i<30 → v i=c.raw i) (p:Zhs r) (q:Zhr)
   (hdegree : ∀ a ∈ p,∀ j,(a.2 j).degree ≤ 8)
   (hxy : ∀ a ∈ p,∀ j,(a.2 j).d=0)
   (hcoefficients : ∀ a ∈ p,Bounded 31 a.1) (hcheck:Fg.encode p=q) :
   eval v (Fg.integral p)=
     ∑ x:Fin r → Fin n,eval (FI.environment c.pointMap v x) q:=by
 apply FI.Z5c v c.pointMap p q ?_ hcoefficients hcheck
 intro a ha j
 have hd:=hxy a ha j
 have hdeg:=hdegree a ha j
 have hm:=Z3h c v hv (a.2 j).a (a.2 j).b (by
   unfold Zht.degree at hdeg
   omega)
 rw [hd]
 simpa [FI.pointPower,Circle.pointMap,hd,moment] using hm
end FC
namespace Fj
noncomputable def pairEquiv (α:Type*):(Fin 2 → α) ≃ α × α where
 toFun f:=(f 0,f 1)
 invFun a:= ![a.1,a.2]
 left_inv f:=by funext i;fin_cases i <;> rfl
 right_inv a:=by cases a;rfl
noncomputable def tripleEquiv (α:Type*):(Fin 3 → α) ≃ α × α × α where
 toFun f:=(f 0,f 1,f 2)
 invFun a:= ![a.1,a.2.1,a.2.2]
 left_inv f:=by funext i;fin_cases i <;> rfl
 right_inv a:=by cases a with | mk a bc=>cases bc;rfl
abbrev sum_pair {α:Type*} [Fintype α] (f:(Fin 2 → α) → ℝ) :
   (∑ x,f x)=∑ a:α,∑ b:α,f ![a,b]:=by
 have h:=((pairEquiv α).symm.sum_comp f).symm
 change (∑ x,f x)=∑ ab:α × α,f ![ab.1,ab.2] at h
 simpa only [Fintype.sum_prod_type] using h
abbrev sum_triple {α:Type*} [Fintype α] (f:(Fin 3 → α) → ℝ) :
   (∑ x,f x)=∑ a:α,∑ b:α,∑ c:α,f ![a,b,c]:=by
 have h:=((tripleEquiv α).symm.sum_comp f).symm
 change (∑ x,f x)=∑ abc:α × α × α,f ![abc.1,abc.2.1,abc.2.2] at h
 simpa only [Fintype.sum_prod_type] using h
end Fj
namespace FB
open FC FV FU FP FK
noncomputable def affinity {n:ℕ} (c:Circle n) (i j:Fin n):ℝ:=
 (1+c.x i*c.x j+c.y i*c.y j)/2
noncomputable def powerSum {n:ℕ} (c:Circle n) (p:ℝ):ℝ:=
 ∑ i,∑ j,(affinity c i j)^(p/2)
noncomputable def excess {n:ℕ} (c:Circle n) (p:ℝ):ℝ:=
 powerSum c p-((n:ℝ)^2+1)/2
abbrev Za {n:ℕ} (c:Circle n) (i j:Fin n) :
   0 ≤ affinity c i j ∧ affinity c i j ≤ 1:=by
 have h:=abs_le.mp (FT.Z1z (c.unit i) (c.unit j))
 unfold affinity
 constructor <;> linarith
abbrev Zc {n:ℕ} (c:Circle n) (i:Fin n):affinity c i i=1:=by
 unfold affinity
 nlinarith [c.unit i]
abbrev Zb {n:ℕ} (c:Circle n) (i j:Fin n):affinity c i j=affinity c j i:=by
 unfold affinity
 ring
abbrev Zb7 {n:ℕ} (c:Circle n) :
   (∑ i,∑ j,affinity c i j)=((n:ℝ)^2+c.S)/2:=by
 have hx:(∑ i,∑ j,c.x i*c.x j)=c.X^2:=by
   rw [←Finset.sum_mul_sum]
   simp only [Circle.X,Circle.moment,pow_one,pow_zero,mul_one,pow_two]
 have hy:(∑ i,∑ j,c.y i*c.y j)=c.Y^2:=by
   rw [←Finset.sum_mul_sum]
   simp only [Circle.Y,Circle.moment,pow_one,pow_zero,one_mul,pow_two]
 simp only [affinity,←Finset.sum_div,Finset.sum_add_distrib]
 rw [hx,hy]
 simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Circle.S]
 ring
abbrev Z84 {p t:ℝ} (hp:0 < p) (hp2:p ≤ 2)
   (ht:0 ≤ t) (ht1:t ≤ 1):t ≤ t^(p/2):=by
 rcases ht.eq_or_lt with hz | ht
 · subst t
   rw [Real.zero_rpow (by linarith:p/2 ≠ 0)]
 · calc
     t=t^(1:ℝ):=(Real.rpow_one t).symm
     _ ≤ t^(p/2):=Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
abbrev first_bound {n:ℕ} (c:Circle n) {p:ℝ} (hp:0 < p) (hp2:p ≤ 2)
   (hE:excess c p ≤ 0):c.S ≤ 1:=by
 have hs:(∑ i,∑ j,affinity c i j) ≤ powerSum c p:=by
   exact Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>
     Z84 hp hp2 (Za c i j).1 (Za c i j).2))
 rw [Zb7] at hs
 unfold excess at hE
 linarith
abbrev Z2w {n r:ℕ} (c:Circle n) (v:ℕ → ℝ) (x:Fin r → Fin n)
   (i j:Fin r) :
   eval (FI.environment c.pointMap v x) (Z14 i j)=affinity c (x i) (x j):=by
 simp only [Z14,eval_scale,Z2x,List.map_cons,List.map_nil,
   List.sum_cons,List.sum_nil,add_zero,eval_mul,eval_const,eval_var,
   FI.Z2u,FI.Z2v]
 norm_num [Circle.pointMap,affinity]
 ring
abbrev entropy_sum {n:ℕ} (c:Circle n) :
   eval c.raw FX.entropy=∑ i,∑ j,FW.logFive (affinity c i j):=by
 have h:=FC.Z5c c c.raw (fun i hi=>rfl)
   Fh.logFive _ Fh.Z5u Fh.Z5x
   Fh.Z5t Fh.Z5v
 rw [FX.Z5w,FX.Z2n,Fj.sum_pair] at h
 simpa only [Z3a,Z2w,Matrix.cons_val_zero,Matrix.cons_val_one] using h
abbrev j2_sum {n:ℕ} (c:Circle n) :
   eval c.raw FX.j2=∑ i,∑ j,affinity c i j*(1-affinity c i j)^2:=by
 have h:=FC.Z5c c c.raw (fun i hi=>rfl)
   Fh.jTwo _ Fh.jTwo_degree Fh.Z5j
   Fh.Z5g Fh.Z5h
 rw [FX.Z5i,FX.Z5e,Fj.sum_pair] at h
 simpa only [eval_mul,Z3e,Z3n,eval_const,Z2w,
   Rat.cast_one,Matrix.cons_val_zero,Matrix.cons_val_one] using h
abbrev qSeven_sum {n:ℕ} (c:Circle n) :
   eval c.raw FX.qSevenRaw=∑ i,∑ j,
     F6.lowerKernel (11/100) (affinity c i j):=by
 have h:=FC.Z5c c c.raw (fun i hi=>rfl)
   Fh.qSeven _ Fh.Z8h Fh.Z8k
   Fh.Z8g Fh.Z8i
 rw [FX.Z8j,Fj.sum_pair] at h
 simpa only [Z2z,eval_const,Z2w,Rat.cast_div,Rat.cast_ofNat,
   Matrix.cons_val_zero,Matrix.cons_val_one] using h
abbrev Z2r {n:ℕ} (c:Circle n) {p d:ℝ}
   (hp:0 < p) (hd:0 ≤ d) (hd1:d < 1) (hpd:p/2 ≤ 1-d) :
   (c.S-1)/2+d*eval c.raw FX.entropy ≤ excess c p:=by
 have hpw (i j:Fin n) :
     affinity c i j+d*FW.logFive (affinity c i j) ≤ (affinity c i j)^(p/2):=by
   have h:=FW.Z85
     (Za c i j).1 (Za c i j).2
     (d:=2*d) (by linarith) (by linarith)
   have hpow:(affinity c i j)^(1-d) ≤ (affinity c i j)^(p/2):=by
     rcases (Za c i j).1.eq_or_lt with hz | ht
     · rw [←hz,Real.zero_rpow (by linarith:1-d ≠ 0),Real.zero_rpow (by linarith:p/2 ≠ 0)]
     · exact Real.rpow_le_rpow_of_exponent_ge ht (Za c i j).2 hpd
   have h':affinity c i j+d*FW.logFive (affinity c i j) ≤
       (affinity c i j)^(1-d):=by convert h using 1 <;> ring
   exact h'.trans hpow
 have hs:=Finset.sum_le_sum (fun i (_:i ∈ Finset.univ)=>
   Finset.sum_le_sum (fun j (_:j ∈ Finset.univ)=>hpw i j))
 simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hs
 rw [Zb7,←entropy_sum] at hs
 unfold excess powerSum
 linarith
abbrev Z4b (c:Circle 5) {p:ℝ} (hp:0 < p) (hpu:p ≤ 8/5) :
   (c.S-1)/2+eval c.raw FX.entropy/5+eval c.raw FX.j2/50 ≤ excess c p:=by
 have hs:=Finset.sum_le_sum (fun i (_:i ∈ Finset.univ)=>
   Finset.sum_le_sum (fun j (_:j ∈ Finset.univ)=>
     FW.Z4c hp hpu
       (Za c i j).1 (Za c i j).2))
 simp only [Finset.sum_add_distrib,←Finset.sum_div] at hs
 rw [Zb7,←entropy_sum,←j2_sum] at hs
 unfold excess powerSum
 norm_num at hs ⊢
 linarith
end FB
namespace FO
abbrev Z63 {N K s D:ℝ} (hN:7 ≤ N)
   (hK0:0 ≤ K) (hKhalf:K ≤ N/2) (hs:0 ≤ s)
   (hD:(1057/6144:ℝ)*(N^2-(N-2*K)^2)-(577/15360:ℝ)*s ≤ D)
   (henergy:s+4/(3*N)*D ≤ 1):K ≤ 3/2:=by
 have hn:0 < N:=by linarith
 have hmul:=mul_le_mul_of_nonneg_left henergy (show 0 ≤ 3*N by positivity)
 have hform:3*N*(s+4/(3*N)*D)=3*N*s+4*D:=by field_simp [hn.ne'] <;> ring
 rw [hform] at hmul
 have hcoef:0 ≤ (11520*N-577)*s:=mul_nonneg (by linarith) hs
 have hquad:1057*K*(N-K) ≤ 1152*N:=by nlinarith
 by_contra h
 have hk:3/2 < K:=lt_of_not_ge h
 have hp:0 < (K-3/2)*(N-K-3/2):=mul_pos (by linarith) (by linarith)
 nlinarith
end FO
namespace FA
open FC FB FV
abbrev Z4 {n:ℕ} (c:Circle n):0 ≤ c.S:=by unfold Circle.S;positivity
abbrev five (c:Circle 5) (hKhalf:c.K ≤ 5/2) {p:ℝ}
   (hp:0 < p) (hpu:p ≤ 8/5):0 ≤ excess c p:=by
 by_contra hbad
 have hE:excess c p ≤ 0:=le_of_lt (lt_of_not_ge hbad)
 have hS:=first_bound c hp (by linarith) hE
 have hH:=Ff.rough_lower c
 have hJ:=Ff.Z5f c (by decide) hS
 have hP:=Z4b c hp hpu
 have hS0:=Z4 c
 have hK0:=c.Z2
 have hminorLower : -1/2+(5477/38400:ℝ)*c.K*(5-c.K)-(9/1600:ℝ)*c.K ≤ excess c p:=by
   norm_num at hH hJ
   nlinarith
 have hminor:=F2.Z2q hKhalf hE hminorLower
 have hHref:=Ff.Z90 c (by decide) hS
 have hOdd:1 ≤ c.S+c.K:=by
   have h:=c.Z6r (by decide)
   unfold Circle.S
   nlinarith [sq_nonneg c.Y]
 have hmargin:=F2.Z2i hK0 hminor hOdd hHref hJ hP
 nlinarith
abbrev seven_minor (c:Circle 7) (hKhalf:c.K ≤ 7/2) {p:ℝ}
   (hp:0 < p) (hpu:p ≤ 89/50) (hE:excess c p ≤ 0):c.K ≤ 9/8:=by
 have hP:=Z2r c hp (d:=11/100) (by norm_num) (by norm_num) (by linarith)
 have hH:=Ff.rough_lower c
 have hS0:=Z4 c
 have hLower : -1/2+(11627/153600:ℝ)*c.K*(7-c.K) ≤ excess c p:=by
   norm_num at hH
   nlinarith
 exact F3.Z61 hKhalf hE hLower
abbrev Zc8 {n:ℕ} (c:Circle n) (hn:7 ≤ n)
   (hKhalf:c.K ≤ (n:ℝ)/2) {p:ℝ}
   (hp:0 < p) (hpu:p ≤ 2-4/(3*(n:ℝ))) (hE:excess c p ≤ 0):c.K ≤ 3/2:=by
 have hnr:(7:ℝ) ≤ n:=by exact_mod_cast hn
 have hn0:(0:ℝ) < n:=by linarith
 have hd:0 ≤ (2/(3*(n:ℝ)):ℝ):=by positivity
 have hd1:(2/(3*(n:ℝ)):ℝ) < 1:=by
   apply (div_lt_one (by positivity)).mpr
   linarith
 have hr:(4/(3*(n:ℝ)):ℝ)=2*(2/(3*(n:ℝ))):=by ring
 have hP:=Z2r c hp hd hd1 (by rw [hr] at hpu;linarith:p/2 ≤ 1-2/(3*(n:ℝ)))
 have hH:=Ff.rough_lower c
 have hD:(1057/6144:ℝ)*((n:ℝ)^2-((n:ℝ)-2*c.K)^2)-(577/15360:ℝ)*c.S ≤
     eval c.raw FX.entropy:=by nlinarith
 have henergy:c.S+4/(3*(n:ℝ))*eval c.raw FX.entropy ≤ 1:=by
   rw [hr]
   nlinarith only [hP,hE]
 exact FO.Z63 hnr c.Z2 hKhalf (Z4 c) hD henergy
abbrev Z3x {n:ℕ} (c:Circle n) (hn:Odd n) (hn7:7 ≤ n)
   (hKhalf:c.K ≤ (n:ℝ)/2) {p:ℝ} (hp:0 < p) (hp2:p < 2)
   (hsize:1 ≤ (1-p/2)*((n:ℝ)-2)):0 ≤ excess c p:=by
 by_contra hbad
 have hE:excess c p ≤ 0:=le_of_lt (lt_of_not_ge hbad)
 let d:ℝ:=1-p/2
 have hd:0 < d:=by dsimp [d];linarith
 have hd1:d < 1:=by dsimp [d];linarith
 have hnr:(7:ℝ) ≤ n:=by exact_mod_cast hn7
 have hn0:(0:ℝ) < n:=by linarith
 have hdN:(2/(3*(n:ℝ)):ℝ) ≤ d:=by
   apply (div_le_iff₀ (by positivity)).mpr
   change 1 ≤ d*((n:ℝ)-2) at hsize
   nlinarith
 have hpu:p ≤ 2-4/(3*(n:ℝ)):=by
   rw [show (4/(3*(n:ℝ)):ℝ)=2*(2/(3*(n:ℝ))) by ring]
   dsimp [d] at hdN
   linarith
 have hS:=first_bound c hp (by linarith) hE
 have hminor:=Zc8 c hn7 hKhalf hp hpu hE
 have hP:=Z2r c hp hd.le hd1 (by dsimp [d];linarith)
 have hH:=Ff.Z90 c hn hS
 have hOdd:1 ≤ c.S+c.K:=by
   have h:=c.Z6r hn
   unfold Circle.S
   nlinarith [sq_nonneg c.Y]
 have hLow:=FH.Z3v hd.le c.Z2 hminor hOdd hH hP
 have hcoef:0 ≤ -1/2+d*((1057/1536:ℝ)*((n:ℝ)-3/2)-(2043/5120:ℝ)):=by
   change 1 ≤ d*((n:ℝ)-2) at hsize
   nlinarith
 have hnon:=mul_nonneg c.Z2 hcoef
 nlinarith
end FA
namespace F0
abbrev Configuration (n:ℕ):=Fin n → Fin 2 → ℝ
noncomputable def unit {n:ℕ} (X:Configuration n):Prop:=
 ∀ i,∑ c:Fin 2,X i c^2=1
noncomputable def dot {n:ℕ} (X:Configuration n) (i j:Fin n):ℝ:=
 ∑ c:Fin 2,X i c*X j c
noncomputable def potential {n:ℕ} (p:ℝ) (X:Configuration n):ℝ:=
 ∑ i,∑ j ∈ Finset.univ.erase i,|dot X i j|^p
abbrev unit_two {n:ℕ} {X:Configuration n} (hX:unit X) (i:Fin n) :
   X i 0^2+X i 1^2=1:=by
 simpa only [Fin.sum_univ_two] using hX i
abbrev dot_two {n:ℕ} (X:Configuration n) (i j:Fin n) :
   dot X i j=X i 0*X j 0+X i 1*X j 1:=by
 simp only [dot,Fin.sum_univ_two]
abbrev dot_self {n:ℕ} {X:Configuration n} (hX:unit X) (i:Fin n) :
   dot X i i=1:=by
 simpa only [dot,←pow_two] using hX i
abbrev dot_bound {n:ℕ} {X:Configuration n} (hX:unit X) (i j:Fin n) :
   |dot X i j| ≤ 1:=by
 rw [dot_two]
 exact FT.Z1z (unit_two hX i) (unit_two hX j)
abbrev offdiag_sum {n:ℕ} (f:Fin n → Fin n → ℝ) :
   (∑ i,∑ j ∈ Finset.univ.erase i,f i j)=
     (∑ i,∑ j,f i j)-∑ i,f i i:=by
 have he (i:Fin n):(∑ j ∈ Finset.univ.erase i,f i j)=
     (∑ j,f i j)-f i i:=by
   have h:=Finset.sum_erase_add Finset.univ (f i) (Finset.mem_univ i)
   linarith
 simp_rw [he]
 rw [Finset.sum_sub_distrib]
abbrev Z83 {n:ℕ} {X:Configuration n} (hX:unit X) (p:ℝ) :
   potential p X=(∑ i,∑ j,(dot X i j^2)^(p/2))-(n:ℝ):=by
 simp_rw [potential,←FT.Za3]
 rw [offdiag_sum]
 simp only [dot_self hX,one_pow,Real.one_rpow,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul,mul_one]
abbrev Z81 {n:ℕ} {X:Configuration n} (hX:unit X)
   {p q:ℝ} (hp:0 < p) (hpq:p ≤ q):potential q X ≤ potential p X:=by
 apply Finset.sum_le_sum
 intro i hi
 apply Finset.sum_le_sum
 intro j hj
 have hd:=dot_bound hX i j
 by_cases hz:dot X i j=0
 · simp only [hz,abs_zero,Real.zero_rpow (by linarith:q ≠ 0),Real.zero_rpow hp.ne',le_refl]
 · exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hz) hd hpq
abbrev Z12 {n:ℕ} {X:Configuration n} (hX:unit X) :
   ∃ x y:Fin n → ℝ,
     (∀ i,(x i)^2+(y i)^2=1) ∧
     (∑ i,x i*y i)=0 ∧ (∑ i,(y i)^2) ≤ (n:ℝ)/2 ∧
     ∀ i j,(dot X i j)^2=(1+x i*x j+y i*y j)/2:=by
 let z:Fin n → ℂ:=fun i=>
   ((X i 0^2-X i 1^2:ℝ):ℂ)+Complex.I*((2*X i 0*X i 1:ℝ):ℂ)
 have hz (i:Fin n) : ‖z i‖=1:=by
   have hc:=FT.Z22 (unit_two hX i)
   have hs:=Complex.sq_norm (z i)
   have hnorm:Complex.normSq (z i)=1:=by
     simpa only [z,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.I_mul_re,
       Complex.I_mul_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add,pow_two] using hc
   have hsq : ‖z i‖^2=1:=by
     exact hs.trans hnorm
   nlinarith [norm_nonneg (z i),sq_nonneg (‖z i‖-1)]
 obtain ⟨w,hw,hc,hm,hK⟩:=FT.Z10 z hz
 refine ⟨fun i=>(w*z i).re,fun i=>(w*z i).im,hc,hm,hK,?_⟩
 intro i j
 have hr:=FT.Z9v w (z i) (z j) hw
 have hd:=FT.doubled_dot (unit_two hX i) (unit_two hX j)
 have hre (i:Fin n):(z i).re=X i 0^2-X i 1^2:=by
   simp only [z,Complex.add_re,Complex.I_mul_re,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero]
 have him (i:Fin n):(z i).im=2*X i 0*X i 1:=by
   simp only [z,Complex.add_im,Complex.I_mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_add]
 rw [hre,him,hre,him] at hr
 rw [dot_two]
 nlinarith
end F0
namespace F0
abbrev Point:=Fin 2 → ℝ
noncomputable def pointUnit (u:Point):Prop:= ∑ c,u c^2=1
noncomputable def pointKernel (p:ℝ) (u v:Point):ℝ:= |∑ c,u c*v c|^p
noncomputable def clusters (k:ℕ) (u v w:Point):Configuration (k+k+1):=
 Fin.cons u (Fin.append (fun _:Fin k=>v) (fun _:Fin k=>w))
abbrev Zb8 (k:ℕ) (u v w:Point) (f:Point → ℝ) :
   (∑ i,f (clusters k u v w i))=f u+(k:ℝ)*f v+(k:ℝ)*f w:=by
 simp only [clusters,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
 rw [Fin.sum_univ_add]
 simp only [Fin.append_left,Fin.append_right,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
 ring
abbrev Zc9 (k:ℕ) (u v w:Point) (hu:pointUnit u)
   (hv:pointUnit v) (hw:pointUnit w):unit (clusters k u v w):=by
 intro i
 refine Fin.cases ?_ (fun j=> ?_) i
 · simpa only [clusters,Fin.cons_zero,pointUnit] using hu
 · refine Fin.addCases (fun j=> ?_) (fun j=> ?_) j
   · simpa only [clusters,Fin.cons_succ,Fin.append_left,pointUnit] using hv
   · simpa only [clusters,Fin.cons_succ,Fin.append_right,pointUnit] using hw
abbrev Z7d (p:ℝ) (u v:Point):pointKernel p u v=pointKernel p v u:=by
 simp only [pointKernel,mul_comm]
abbrev Z7e (p:ℝ) (u:Point) (hu:pointUnit u):pointKernel p u u=1:=by
 have hself:(∑ c,u c*u c)=1:=by simpa only [←pow_two,pointUnit] using hu
 simp only [pointKernel,hself,abs_one,Real.one_rpow]
abbrev Z80 {n:ℕ} {X:Configuration n} (hX:unit X) (p:ℝ) :
   potential p X=(∑ i,∑ j,pointKernel p (X i) (X j))-(n:ℝ):=by
 unfold potential
 rw [offdiag_sum]
 have hself:(∑ i,|dot X i i|^p)=(n:ℝ):=by
   simp only [dot_self hX,abs_one,Real.one_rpow,Finset.sum_const,Finset.card_univ,
     Fintype.card_fin,nsmul_eq_mul,mul_one]
 rw [hself]
 rfl
abbrev Z82 (k:ℕ) (u v w:Point) (hu:pointUnit u)
   (hv:pointUnit v) (hw:pointUnit w) (p:ℝ) :
   potential p (clusters k u v w)=2*(k:ℝ)*(k-1)+
     2*(k:ℝ)*(pointKernel p u v+pointKernel p u w)+
     2*(k:ℝ)^2*pointKernel p v w:=by
 rw [Z80 (Zc9 k u v w hu hv hw)]
 rw [Zb8 k u v w (fun a=> ∑ j,pointKernel p a (clusters k u v w j))]
 simp_rw [Zb8]
 rw [Z7e p u hu,Z7e p v hv,Z7e p w hw,
   Z7d p v u,Z7d p w u,Z7d p w v]
 push_cast
 ring
noncomputable def axis0:Point:= ![1,0]
noncomputable def axis1:Point:= ![0,1]
noncomputable def plusPoint (a b:ℝ):Point:= ![a,b]
noncomputable def minusPoint (a b:ℝ):Point:= ![a,-b]
abbrev axis0_unit:pointUnit axis0:=by norm_num [pointUnit,axis0,Fin.sum_univ_two]
abbrev axis1_unit:pointUnit axis1:=by norm_num [pointUnit,axis1,Fin.sum_univ_two]
abbrev Z7c {a b:ℝ} (h:a^2+b^2=1):pointUnit (plusPoint a b):=by
 simpa [pointUnit,plusPoint,Fin.sum_univ_two] using h
abbrev Z64 {a b:ℝ} (h:a^2+b^2=1):pointUnit (minusPoint a b):=by
 simpa [pointUnit,minusPoint,Fin.sum_univ_two] using h
abbrev Zi (k:ℕ) {p:ℝ} (hp:0 < p) :
   potential p (clusters k axis0 axis0 axis1)=2*(k:ℝ)^2:=by
 rw [Z82 k axis0 axis0 axis1 axis0_unit axis0_unit axis1_unit]
 norm_num [pointKernel,axis0,axis1,Fin.sum_univ_two,Real.zero_rpow hp.ne']
 ring
abbrev Zb9 (k:ℕ) {a b:ℝ} (h:a^2+b^2=1) (p:ℝ) :
   potential p (clusters k axis0 (plusPoint a b) (minusPoint a b))=
     2*(k:ℝ)*(k-1)+4*(k:ℝ)*|a|^p+2*(k:ℝ)^2*|a^2-b^2|^p:=by
 rw [Z82 k axis0 (plusPoint a b) (minusPoint a b) axis0_unit
   (Z7c h) (Z64 h)]
 have h1:pointKernel p axis0 (plusPoint a b)=|a|^p:=by
   simp [pointKernel,axis0,plusPoint,Fin.sum_univ_two]
 have h2:pointKernel p axis0 (minusPoint a b)=|a|^p:=by
   simp [pointKernel,axis0,minusPoint,Fin.sum_univ_two]
 have h3:pointKernel p (plusPoint a b) (minusPoint a b)=|a^2-b^2|^p:=by
   have he:(∑ c,plusPoint a b c*minusPoint a b c)=a^2-b^2:=by
     norm_num [plusPoint,minusPoint,Fin.sum_univ_two]
     ring
   simp only [pointKernel,he]
 rw [h1,h2,h3]
 ring
abbrev Zbo (k:ℕ) (hk:1 ≤ k) :
   ∃ X:Configuration (k+k+1),unit X ∧ potential 2 X < 2*(k:ℝ)^2:=by
 have hkp:(0:ℝ) < k:=by exact_mod_cast (by omega:0 < k)
 have hk1:(1:ℝ) ≤ k:=by exact_mod_cast hk
 have hkn:(k:ℝ) ≠ 0:=hkp.ne'
 let a:ℝ:=Real.sqrt ((2*(k:ℝ)-1)/(4*(k:ℝ)))
 let b:ℝ:=Real.sqrt ((2*(k:ℝ)+1)/(4*(k:ℝ)))
 have ha:a^2=(2*(k:ℝ)-1)/(4*(k:ℝ)):=
   Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
 have hb:b^2=(2*(k:ℝ)+1)/(4*(k:ℝ)):=Real.sq_sqrt (by positivity)
 have hc:a^2+b^2=1:=by rw [ha,hb];field_simp [hkn] <;> ring
 refine ⟨clusters k axis0 (plusPoint a b) (minusPoint a b),
   Zc9 k _ _ _ axis0_unit (Z7c hc) (Z64 hc),?_⟩
 have he:=Zb9 k hc (2:ℝ)
 have hr (r:ℝ) : |r|^(2:ℝ)=r^2:=by
   simpa only [Real.rpow_two,sq_abs] using (Real.rpow_two |r|)
 rw [hr,hr,ha,hb] at he
 have hid:2*(k:ℝ)*(k-1)+4*(k:ℝ)*((2*(k:ℝ)-1)/(4*(k:ℝ)))+
     2*(k:ℝ)^2*((2*(k:ℝ)-1)/(4*(k:ℝ))-(2*(k:ℝ)+1)/(4*(k:ℝ)))^2=
     2*(k:ℝ)^2-1/2:=by field_simp [hkn] <;> ring
 rw [hid] at he
 linarith
end F0
namespace Fl
open Real
abbrev Z40 (x:ℝ) (hx:x < 1) :
   exp x ≤ (1-x)⁻¹:=by
 have hp:0 < 1-x:=by linarith
 apply (le_log_iff_exp_le (inv_pos.mpr hp)).mp
 rw [log_inv]
 linarith [log_le_sub_one_of_pos hp]
abbrev Z5z:log 2 ≤ (7/10:ℝ):=by
 linarith [log_two_lt_d9]
abbrev Z5l {m:ℝ} (hm:256 ≤ m) :
   log m/m ≤ (7/320:ℝ):=by
 have he:exp 1 ≤ (256:ℝ):=by linarith [exp_one_lt_three]
 have hmono:log m/m ≤ log (256:ℝ)/256:=
   log_div_self_antitoneOn he (he.trans hm) hm
 have h256:log (256:ℝ) = 8*log 2:=by
   rw [show (256:ℝ) = 2^8 by norm_num,log_pow]
   norm_num
 rw [h256] at hmono
 nlinarith [Z5z]
abbrev Z4a {m:ℝ} (hm:256 ≤ m) :
   m^(4/(3*m)) ≤ (240/233:ℝ):=by
 have hp:0 < m:=by linarith
 have hlog:log m*(4/(3*m)) ≤ (7/240:ℝ):=by
   calc
     log m*(4/(3*m)) = (4/3:ℝ)*(log m/m):=by field_simp <;> ring
     _ ≤ (4/3:ℝ)*(7/320):=mul_le_mul_of_nonneg_left (Z5l hm) (by norm_num)
     _ = 7/240:=by norm_num
 rw [rpow_def_of_pos hp]
 calc
   exp (log m*(4/(3*m))) ≤ exp (7/240):=exp_le_exp.mpr hlog
   _ ≤ (1-(7/240:ℝ))⁻¹:=Z40 _ (by norm_num)
   _ = 240/233:=by norm_num
abbrev Z8y {m:ℝ} (hm:256 ≤ m) :
   0 < 1/m ∧ 1/m ≤ (1/256:ℝ):=by
 have hp:0 < m:=by linarith
 exact ⟨one_div_pos.mpr hp,one_div_le_one_div_of_le (by norm_num) hm⟩
abbrev Zad {m:ℝ} (hm:256 ≤ m) :
   log (2*m/(m-1)) ≤ (359/510:ℝ):=by
 have hp:0 < m-1:=by linarith
 have hi:1/(m-1) ≤ (1/255:ℝ):=
   one_div_le_one_div_of_le (by norm_num) (by linarith)
 have hid:2*m/(m-1) = 2*(1+1/(m-1)):=by field_simp <;> ring
 rw [hid,log_mul (by norm_num) (by positivity)]
 have hl:=log_le_sub_one_of_pos (show 0 < 1+1/(m-1) by positivity)
 linarith [Z5z]
abbrev Zae {m:ℝ} (hm:256 ≤ m) :
   (2*m/(m-1))^(2/(3*m)) ≤ 1+(471/1000:ℝ)*(1/m):=by
 have hp:0 < m:=by linarith
 have hp1:0 < m-1:=by linarith
 obtain ⟨hx0,hx⟩ :=Z8y hm
 have hlog:log (2*m/(m-1))*(2/(3*m)) ≤ (359/765:ℝ)*(1/m):=by
   calc
     log (2*m/(m-1))*(2/(3*m)) ≤ (359/510:ℝ)*(2/(3*m)):=
       mul_le_mul_of_nonneg_right (Zad hm) (by positivity)
     _ = (359/765:ℝ)*(1/m):=by ring
 have hsmall:(359/765:ℝ)*(1/m) < 1:=by nlinarith
 have hpoly:0 ≤ (1/m)*((471/1000:ℝ)-359/765-(359/765)*(471/1000)*(1/m)):=by
   apply mul_nonneg hx0.le
   nlinarith
 have hden:0 < 1-(359/765:ℝ)*(1/m):=by linarith
 have hinv:(1-(359/765:ℝ)*(1/m))⁻¹ ≤ 1+(471/1000:ℝ)*(1/m):=by
   rw [←one_div]
   apply (div_le_iff₀ hden).mpr
   nlinarith [hpoly]
 rw [rpow_def_of_pos (by positivity)]
 exact (exp_le_exp.mpr hlog).trans ((Z40 _ hsmall).trans hinv)
abbrev Z41 {m:ℝ} (hm:256 ≤ m) :
   (m-3)/(2*m^2)*m^(4/(3*m)) +
     (1-1/m)*(2*m/(m-1))^(2/(3*m)) < 1:=by
 have hp:0 < m:=by linarith
 obtain ⟨hx0,hx⟩ :=Z8y hm
 have hcoef:0 ≤ (m-3)/(2*m^2):=div_nonneg (by linarith) (by positivity)
 have hcoef2:(m-3)/(2*m^2) ≤ (1/m)/2:=by
   calc
     (m-3)/(2*m^2) ≤ m/(2*m^2):=
       div_le_div_of_nonneg_right (by linarith) (by positivity)
     _ = (1/m)/2:=by field_simp <;> ring
 have hfirst:(m-3)/(2*m^2)*m^(4/(3*m)) ≤ (120/233:ℝ)*(1/m):=by
   calc
     (m-3)/(2*m^2)*m^(4/(3*m)) ≤ (m-3)/(2*m^2)*(240/233:ℝ):=
       mul_le_mul_of_nonneg_left (Z4a hm) hcoef
     _ ≤ ((1/m)/2)*(240/233:ℝ):=
       mul_le_mul_of_nonneg_right hcoef2 (by norm_num)
     _ = (120/233:ℝ)*(1/m):=by ring
 have hsecond:(1-1/m)*(2*m/(m-1))^(2/(3*m)) ≤
     1-(529/1000:ℝ)*(1/m):=by
   calc
     (1-1/m)*(2*m/(m-1))^(2/(3*m)) ≤
         (1-1/m)*(1+(471/1000:ℝ)*(1/m)):=
       mul_le_mul_of_nonneg_left (Zae hm) (by linarith)
     _ ≤ 1-(529/1000:ℝ)*(1/m):=by nlinarith [sq_nonneg (1/m)]
 nlinarith
end Fl
namespace Fm
open Real
abbrev Z8n {x y:ℝ} (hx:0 ≤ x) (hy:0 ≤ y)
   (m n:ℕ) (hn:0 < n) (h:x^m ≤ y^n) :
   x^((m:ℝ)/(n:ℝ)) ≤ y:=by
 apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hx _) hy (by exact_mod_cast hn:0 < (n:ℝ))).mp
 rw [←Real.rpow_mul hx,div_mul_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt hn):(n:ℝ) ≠ 0)]
 simpa only [Real.rpow_natCast] using h
abbrev Z8o {x y:ℝ} (hx:0 ≤ x) (hy:0 ≤ y)
   (m n:ℕ) (hn:0 < n) (h:x^m < y^n) :
   x^((m:ℝ)/(n:ℝ)) < y:=by
 apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg hx _) hy (by exact_mod_cast hn:0 < (n:ℝ))).mp
 rw [←Real.rpow_mul hx,div_mul_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt hn):(n:ℝ) ≠ 0)]
 simpa only [Real.rpow_natCast] using h
abbrev Z75:(1/5:ℝ)^((89:ℝ)/50) < 57/1000:=by
 apply Z8o (by norm_num) (by norm_num) 89 50 (by norm_num)
 norm_num
abbrev Z76:(2/5:ℝ)^((89:ℝ)/100) < 177/400:=by
 apply Z8o (by norm_num) (by norm_num) 89 100 (by norm_num)
 norm_num
abbrev Z74:4+8*(1/5:ℝ)^((89:ℝ)/50)+8*(2/5:ℝ)^((89:ℝ)/100) < 8:=by
 linarith [Z75,Z76]
end Fm
namespace Fk
abbrev certificate (m u v:ℕ):Prop:=
 m^4 * 1000000^(3*m) ≤ u^(3*m) ∧
 (2*m)^2 * 1000000^(3*m) ≤ (m-1)^2 * v^(3*m) ∧
 (m-3)*u+2*m*(m-1)*v < 2*m*m*1000000
abbrev cert_5:certificate 5 1536003 1129949:=by
 decide +kernel
abbrev cert_7:certificate 7 1448676 1084041:=by
 decide +kernel
abbrev cert_9:certificate 9 1384744 1061910:=by
 decide +kernel
abbrev cert_11:certificate 11 1337302 1048946:=by
 decide +kernel
abbrev cert_13:certificate 13 1300921 1040448:=by
 decide +kernel
abbrev cert_15:certificate 15 1272160 1034454:=by
 decide +kernel
abbrev cert_17:certificate 17 1248838 1030001:=by
 decide +kernel
abbrev cert_19:certificate 19 1229525 1026565:=by
 decide +kernel
abbrev cert_21:certificate 21 1213251 1023834:=by
 decide +kernel
abbrev cert_23:certificate 23 1199336 1021610:=by
 decide +kernel
abbrev cert_25:certificate 25 1187290 1019766:=by
 decide +kernel
abbrev cert_27:certificate 27 1176752 1018211:=by
 decide +kernel
abbrev cert_29:certificate 29 1167446 1016883:=by
 decide +kernel
abbrev cert_31:certificate 31 1159164 1015735:=by
 decide +kernel
abbrev cert_33:certificate 33 1151740 1014733:=by
 decide +kernel
abbrev cert_35:certificate 35 1145043 1013850:=by
 decide +kernel
abbrev cert_37:certificate 37 1138969 1013068:=by
 decide +kernel
abbrev cert_39:certificate 39 1133432 1012369:=by
 decide +kernel
abbrev cert_41:certificate 41 1128362 1011741:=by
 decide +kernel
abbrev cert_43:certificate 43 1123700 1011174:=by
 decide +kernel
abbrev cert_45:certificate 45 1119397 1010659:=by
 decide +kernel
abbrev cert_47:certificate 47 1115413 1010189:=by
 decide +kernel
abbrev cert_49:certificate 49 1111711 1009759:=by
 decide +kernel
abbrev cert_51:certificate 51 1108262 1009364:=by
 decide +kernel
abbrev cert_53:certificate 53 1105041 1008999:=by
 decide +kernel
abbrev cert_55:certificate 55 1102023 1008662:=by
 decide +kernel
abbrev cert_57:certificate 57 1099191 1008349:=by
 decide +kernel
abbrev cert_59:certificate 59 1096527 1008058:=by
 decide +kernel
abbrev cert_61:certificate 61 1094016 1007787:=by
 decide +kernel
abbrev cert_63:certificate 63 1091645 1007533:=by
 decide +kernel
abbrev cert_65:certificate 65 1089402 1007295:=by
 decide +kernel
abbrev cert_67:certificate 67 1087276 1007072:=by
 decide +kernel
abbrev cert_69:certificate 69 1085259 1006862:=by
 decide +kernel
abbrev cert_71:certificate 71 1083342 1006664:=by
 decide +kernel
abbrev cert_73:certificate 73 1081517 1006477:=by
 decide +kernel
abbrev cert_75:certificate 75 1079778 1006301:=by
 decide +kernel
abbrev cert_77:certificate 77 1078119 1006134:=by
 decide +kernel
abbrev cert_79:certificate 79 1076534 1005975:=by
 decide +kernel
abbrev cert_81:certificate 81 1075018 1005825:=by
 decide +kernel
abbrev cert_83:certificate 83 1073566 1005681:=by
 decide +kernel
abbrev cert_85:certificate 85 1072175 1005545:=by
 decide +kernel
abbrev cert_87:certificate 87 1070840 1005415:=by
 decide +kernel
abbrev cert_89:certificate 89 1069559 1005291:=by
 decide +kernel
abbrev cert_91:certificate 91 1068327 1005173:=by
 decide +kernel
abbrev cert_93:certificate 93 1067142 1005060:=by
 decide +kernel
abbrev cert_95:certificate 95 1066001 1004951:=by
 decide +kernel
abbrev cert_97:certificate 97 1064902 1004847:=by
 decide +kernel
abbrev cert_99:certificate 99 1063843 1004748:=by
 decide +kernel
abbrev cert_101:certificate 101 1062820 1004652:=by
 decide +kernel
abbrev cert_103:certificate 103 1061833 1004560:=by
 decide +kernel
abbrev cert_105:certificate 105 1060880 1004472:=by
 decide +kernel
abbrev cert_107:certificate 107 1059958 1004387:=by
 decide +kernel
abbrev cert_109:certificate 109 1059066 1004306:=by
 decide +kernel
abbrev cert_111:certificate 111 1058202 1004227:=by
 decide +kernel
abbrev cert_113:certificate 113 1057366 1004151:=by
 decide +kernel
abbrev cert_115:certificate 115 1056556 1004078:=by
 decide +kernel
abbrev cert_117:certificate 117 1055770 1004007:=by
 decide +kernel
abbrev cert_119:certificate 119 1055008 1003939:=by
 decide +kernel
abbrev cert_121:certificate 121 1054268 1003873:=by
 decide +kernel
abbrev cert_123:certificate 123 1053550 1003809:=by
 decide +kernel
abbrev cert_125:certificate 125 1052852 1003747:=by
 decide +kernel
abbrev cert_127:certificate 127 1052174 1003687:=by
 decide +kernel
abbrev cert_129:certificate 129 1051514 1003629:=by
 decide +kernel
abbrev cert_131:certificate 131 1050873 1003573:=by
 decide +kernel
abbrev cert_133:certificate 133 1050248 1003519:=by
 decide +kernel
abbrev cert_135:certificate 135 1049640 1003466:=by
 decide +kernel
abbrev cert_137:certificate 137 1049048 1003415:=by
 decide +kernel
abbrev cert_139:certificate 139 1048472 1003365:=by
 decide +kernel
abbrev cert_141:certificate 141 1047910 1003317:=by
 decide +kernel
abbrev cert_143:certificate 143 1047361 1003270:=by
 decide +kernel
abbrev cert_145:certificate 145 1046827 1003224:=by
 decide +kernel
abbrev cert_147:certificate 147 1046305 1003180:=by
 decide +kernel
abbrev cert_149:certificate 149 1045796 1003137:=by
 decide +kernel
abbrev cert_151:certificate 151 1045299 1003095:=by
 decide +kernel
abbrev cert_153:certificate 153 1044814 1003054:=by
 decide +kernel
abbrev cert_155:certificate 155 1044340 1003014:=by
 decide +kernel
abbrev cert_157:certificate 157 1043876 1002975:=by
 decide +kernel
abbrev cert_159:certificate 159 1043423 1002938:=by
 decide +kernel
abbrev cert_161:certificate 161 1042981 1002901:=by
 decide +kernel
abbrev cert_163:certificate 163 1042547 1002865:=by
 decide +kernel
abbrev cert_165:certificate 165 1042124 1002830:=by
 decide +kernel
abbrev cert_167:certificate 167 1041709 1002795:=by
 decide +kernel
abbrev cert_169:certificate 169 1041303 1002762:=by
 decide +kernel
abbrev cert_171:certificate 171 1040906 1002729:=by
 decide +kernel
abbrev cert_173:certificate 173 1040517 1002698:=by
 decide +kernel
abbrev cert_175:certificate 175 1040136 1002666:=by
 decide +kernel
abbrev cert_177:certificate 177 1039762 1002636:=by
 decide +kernel
abbrev cert_179:certificate 179 1039396 1002606:=by
 decide +kernel
abbrev cert_181:certificate 181 1039038 1002577:=by
 decide +kernel
abbrev cert_183:certificate 183 1038686 1002549:=by
 decide +kernel
abbrev cert_185:certificate 185 1038341 1002521:=by
 decide +kernel
abbrev cert_187:certificate 187 1038003 1002494:=by
 decide +kernel
abbrev cert_189:certificate 189 1037672 1002467:=by
 decide +kernel
abbrev cert_191:certificate 191 1037346 1002441:=by
 decide +kernel
abbrev cert_193:certificate 193 1037027 1002416:=by
 decide +kernel
abbrev cert_195:certificate 195 1036713 1002391:=by
 decide +kernel
abbrev cert_197:certificate 197 1036405 1002366:=by
 decide +kernel
abbrev cert_199:certificate 199 1036103 1002342:=by
 decide +kernel
abbrev cert_201:certificate 201 1035806 1002319:=by
 decide +kernel
abbrev cert_203:certificate 203 1035514 1002296:=by
 decide +kernel
abbrev cert_205:certificate 205 1035228 1002273:=by
 decide +kernel
abbrev cert_207:certificate 207 1034946 1002251:=by
 decide +kernel
abbrev cert_209:certificate 209 1034670 1002229:=by
 decide +kernel
abbrev cert_211:certificate 211 1034398 1002208:=by
 decide +kernel
abbrev cert_213:certificate 213 1034131 1002187:=by
 decide +kernel
abbrev cert_215:certificate 215 1033868 1002167:=by
 decide +kernel
abbrev cert_217:certificate 217 1033609 1002146:=by
 decide +kernel
abbrev cert_219:certificate 219 1033355 1002127:=by
 decide +kernel
abbrev cert_221:certificate 221 1033105 1002107:=by
 decide +kernel
abbrev cert_223:certificate 223 1032859 1002088:=by
 decide +kernel
abbrev cert_225:certificate 225 1032617 1002070:=by
 decide +kernel
abbrev cert_227:certificate 227 1032378 1002051:=by
 decide +kernel
abbrev cert_229:certificate 229 1032144 1002033:=by
 decide +kernel
abbrev cert_231:certificate 231 1031913 1002015:=by
 decide +kernel
abbrev cert_233:certificate 233 1031685 1001998:=by
 decide +kernel
abbrev cert_235:certificate 235 1031462 1001981:=by
 decide +kernel
abbrev cert_237:certificate 237 1031241 1001964:=by
 decide +kernel
abbrev cert_239:certificate 239 1031024 1001948:=by
 decide +kernel
abbrev cert_241:certificate 241 1030810 1001931:=by
 decide +kernel
abbrev cert_243:certificate 243 1030600 1001915:=by
 decide +kernel
abbrev cert_245:certificate 245 1030392 1001900:=by
 decide +kernel
abbrev cert_247:certificate 247 1030187 1001884:=by
 decide +kernel
abbrev cert_249:certificate 249 1029986 1001869:=by
 decide +kernel
abbrev cert_251:certificate 251 1029787 1001854:=by
 decide +kernel
abbrev cert_253:certificate 253 1029591 1001839:=by
 decide +kernel
abbrev cert_255:certificate 255 1029398 1001825:=by
 decide +kernel
end Fk
namespace Fk
abbrev Zca (m u v:ℕ) (hm:5 ≤ m) (hc:certificate m u v) :
   ((m:ℝ)-3)/(2*(m:ℝ)^2)*(m:ℝ)^(4/(3*(m:ℝ)))+
     (1-1/(m:ℝ))*(2*(m:ℝ)/((m:ℝ)-1))^(2/(3*(m:ℝ))) < 1:=by
 have hm0:(0:ℝ) < m:=by exact_mod_cast (by omega:0 < m)
 have hmr:(5:ℝ) ≤ m:=by exact_mod_cast hm
 have hm1:(0:ℝ) < (m:ℝ)-1:=by linarith
 have hm3:(0:ℝ) ≤ (m:ℝ)-3:=by linarith
 have hn:0 < 3*m:=by omega
 have hfirstInt:(m:ℝ)^4*(1000000:ℝ)^(3*m) ≤ (u:ℝ)^(3*m):=by
   exact_mod_cast hc.1
 have hfirstPower:(m:ℝ)^4 ≤ ((u:ℝ)/1000000)^(3*m):=by
   rw [div_pow]
   exact (le_div_iff₀ (by positivity)).mpr hfirstInt
 have hfirst:=Fm.Z8n hm0.le (by positivity)
   4 (3*m) hn hfirstPower
 have hfirst':(m:ℝ)^(4/(3*(m:ℝ))) ≤ (u:ℝ)/1000000:=by
   simpa only [Nat.cast_mul,Nat.cast_ofNat] using hfirst
 have hsub1:((m-1:ℕ):ℝ)=(m:ℝ)-1:=by
   simpa only [Nat.cast_one] using (Nat.cast_sub (R:=ℝ) (show (1:ℕ) ≤ m by omega))
 have hsub3:((m-3:ℕ):ℝ)=(m:ℝ)-3:=by
   simpa only [Nat.cast_ofNat] using (Nat.cast_sub (R:=ℝ) (show (3:ℕ) ≤ m by omega))
 have hsecondInt:(2*(m:ℝ))^2*(1000000:ℝ)^(3*m) ≤
     ((m:ℝ)-1)^2*(v:ℝ)^(3*m):=by
   have h:(((2*m)^2*1000000^(3*m):ℕ):ℝ) ≤
       (((m-1)^2*v^(3*m):ℕ):ℝ):=by exact_mod_cast hc.2.1
   simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hsub1] using h
 have hsecondPower:(2*(m:ℝ)/((m:ℝ)-1))^2 ≤ ((v:ℝ)/1000000)^(3*m):=by
   rw [div_pow,div_pow]
   apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
   simpa only [mul_comm] using hsecondInt
 have hsecond:=Fm.Z8n (by positivity) (by positivity)
   2 (3*m) hn hsecondPower
 have hsecond':(2*(m:ℝ)/((m:ℝ)-1))^(2/(3*(m:ℝ))) ≤ (v:ℝ)/1000000:=by
   simpa only [Nat.cast_mul,Nat.cast_ofNat] using hsecond
 have hthird:((m:ℝ)-3)*(u:ℝ)+2*(m:ℝ)*((m:ℝ)-1)*(v:ℝ)<
     2*(m:ℝ)*(m:ℝ)*1000000:=by
   have h:((((m-3)*u+2*m*(m-1)*v):ℕ):ℝ)<((2*m*m*1000000:ℕ):ℝ):=by
     exact_mod_cast hc.2.2
   simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hsub1,hsub3] using h
 have hp1:((m:ℝ)-3)/(2*(m:ℝ)^2)*(m:ℝ)^(4/(3*(m:ℝ))) ≤
     ((m:ℝ)-3)/(2*(m:ℝ)^2)*((u:ℝ)/1000000):=
   mul_le_mul_of_nonneg_left hfirst' (div_nonneg hm3 (by positivity))
 have hp2:=mul_le_mul_of_nonneg_left hsecond' (show 0 ≤ 1-1/(m:ℝ) by
   have hi:1/(m:ℝ) ≤ 1:=(div_le_one hm0).mpr (by linarith)
   linarith)
 have hrat:((m:ℝ)-3)/(2*(m:ℝ)^2)*((u:ℝ)/1000000)+
     (1-1/(m:ℝ))*((v:ℝ)/1000000)<1:=by
   apply (mul_lt_mul_iff_of_pos_right (show 0 < 2*(m:ℝ)^2*1000000 by positivity)).mp
   have hid :
       (((m:ℝ)-3)/(2*(m:ℝ)^2)*((u:ℝ)/1000000)+
         (1-1/(m:ℝ))*((v:ℝ)/1000000))*(2*(m:ℝ)^2*1000000)=
       ((m:ℝ)-3)*(u:ℝ)+2*(m:ℝ)*((m:ℝ)-1)*(v:ℝ):=by
     field_simp [hm0.ne'] <;> ring
   rw [hid]
   nlinarith only [hthird]
 linarith only [hp1,hp2,hrat]
end Fk
namespace Fk
noncomputable def smallData:Fin 126 → ℕ × ℕ:= ![(1536003,1129949),(1448676,1084041),(1384744,1061910),(1337302,1048946),(1300921,1040448),(1272160,1034454),(1248838,1030001),(1229525,1026565),(1213251,1023834),(1199336,1021610),(1187290,1019766),(1176752,1018211),(1167446,1016883),(1159164,1015735),(1151740,1014733),(1145043,1013850),(1138969,1013068),(1133432,1012369),(1128362,1011741),(1123700,1011174),(1119397,1010659),(1115413,1010189),(1111711,1009759),(1108262,1009364),(1105041,1008999),(1102023,1008662),(1099191,1008349),(1096527,1008058),(1094016,1007787),(1091645,1007533),(1089402,1007295),(1087276,1007072),(1085259,1006862),(1083342,1006664),(1081517,1006477),(1079778,1006301),(1078119,1006134),(1076534,1005975),(1075018,1005825),(1073566,1005681),(1072175,1005545),(1070840,1005415),(1069559,1005291),(1068327,1005173),(1067142,1005060),(1066001,1004951),(1064902,1004847),(1063843,1004748),(1062820,1004652),(1061833,1004560),(1060880,1004472),(1059958,1004387),(1059066,1004306),(1058202,1004227),(1057366,1004151),(1056556,1004078),(1055770,1004007),(1055008,1003939),(1054268,1003873),(1053550,1003809),(1052852,1003747),(1052174,1003687),(1051514,1003629),(1050873,1003573),(1050248,1003519),(1049640,1003466),(1049048,1003415),(1048472,1003365),(1047910,1003317),(1047361,1003270),(1046827,1003224),(1046305,1003180),(1045796,1003137),(1045299,1003095),(1044814,1003054),(1044340,1003014),(1043876,1002975),(1043423,1002938),(1042981,1002901),(1042547,1002865),(1042124,1002830),(1041709,1002795),(1041303,1002762),(1040906,1002729),(1040517,1002698),(1040136,1002666),(1039762,1002636),(1039396,1002606),(1039038,1002577),(1038686,1002549),(1038341,1002521),(1038003,1002494),(1037672,1002467),(1037346,1002441),(1037027,1002416),(1036713,1002391),(1036405,1002366),(1036103,1002342),(1035806,1002319),(1035514,1002296),(1035228,1002273),(1034946,1002251),(1034670,1002229),(1034398,1002208),(1034131,1002187),(1033868,1002167),(1033609,1002146),(1033355,1002127),(1033105,1002107),(1032859,1002088),(1032617,1002070),(1032378,1002051),(1032144,1002033),(1031913,1002015),(1031685,1001998),(1031462,1001981),(1031241,1001964),(1031024,1001948),(1030810,1001931),(1030600,1001915),(1030392,1001900),(1030187,1001884),(1029986,1001869),(1029787,1001854),(1029591,1001839),(1029398,1001825)]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Zay (i:Fin 126):certificate (2*i.val+5) (smallData i).1 (smallData i).2:=by
 fin_cases i
 · exact cert_5
 · exact cert_7
 · exact cert_9
 · exact cert_11
 · exact cert_13
 · exact cert_15
 · exact cert_17
 · exact cert_19
 · exact cert_21
 · exact cert_23
 · exact cert_25
 · exact cert_27
 · exact cert_29
 · exact cert_31
 · exact cert_33
 · exact cert_35
 · exact cert_37
 · exact cert_39
 · exact cert_41
 · exact cert_43
 · exact cert_45
 · exact cert_47
 · exact cert_49
 · exact cert_51
 · exact cert_53
 · exact cert_55
 · exact cert_57
 · exact cert_59
 · exact cert_61
 · exact cert_63
 · exact cert_65
 · exact cert_67
 · exact cert_69
 · exact cert_71
 · exact cert_73
 · exact cert_75
 · exact cert_77
 · exact cert_79
 · exact cert_81
 · exact cert_83
 · exact cert_85
 · exact cert_87
 · exact cert_89
 · exact cert_91
 · exact cert_93
 · exact cert_95
 · exact cert_97
 · exact cert_99
 · exact cert_101
 · exact cert_103
 · exact cert_105
 · exact cert_107
 · exact cert_109
 · exact cert_111
 · exact cert_113
 · exact cert_115
 · exact cert_117
 · exact cert_119
 · exact cert_121
 · exact cert_123
 · exact cert_125
 · exact cert_127
 · exact cert_129
 · exact cert_131
 · exact cert_133
 · exact cert_135
 · exact cert_137
 · exact cert_139
 · exact cert_141
 · exact cert_143
 · exact cert_145
 · exact cert_147
 · exact cert_149
 · exact cert_151
 · exact cert_153
 · exact cert_155
 · exact cert_157
 · exact cert_159
 · exact cert_161
 · exact cert_163
 · exact cert_165
 · exact cert_167
 · exact cert_169
 · exact cert_171
 · exact cert_173
 · exact cert_175
 · exact cert_177
 · exact cert_179
 · exact cert_181
 · exact cert_183
 · exact cert_185
 · exact cert_187
 · exact cert_189
 · exact cert_191
 · exact cert_193
 · exact cert_195
 · exact cert_197
 · exact cert_199
 · exact cert_201
 · exact cert_203
 · exact cert_205
 · exact cert_207
 · exact cert_209
 · exact cert_211
 · exact cert_213
 · exact cert_215
 · exact cert_217
 · exact cert_219
 · exact cert_221
 · exact cert_223
 · exact cert_225
 · exact cert_227
 · exact cert_229
 · exact cert_231
 · exact cert_233
 · exact cert_235
 · exact cert_237
 · exact cert_239
 · exact cert_241
 · exact cert_243
 · exact cert_245
 · exact cert_247
 · exact cert_249
 · exact cert_251
 · exact cert_253
 · exact cert_255
abbrev small_upper (m:ℕ) (hm:5 ≤ m) (hm256:m<256) (hOdd:Odd m) :
   ((m:ℝ)-3)/(2*(m:ℝ)^2)*(m:ℝ)^(4/(3*(m:ℝ)))+
     (1-1/(m:ℝ))*(2*(m:ℝ)/((m:ℝ)-1))^(2/(3*(m:ℝ))) < 1:=by
 let i:Fin 126:= ⟨(m-5)/2,by omega⟩
 have he:m=2*i.val+5:=by rcases hOdd with ⟨k,hk⟩;dsimp [i];omega
 have hc:=Zay i
 rw [←he] at hc
 exact Zca m _ _ hm hc
abbrev all_upper (m:ℕ) (hm:5 ≤ m) (hOdd:Odd m) :
   ((m:ℝ)-3)/(2*(m:ℝ)^2)*(m:ℝ)^(4/(3*(m:ℝ)))+
     (1-1/(m:ℝ))*(2*(m:ℝ)/((m:ℝ)-1))^(2/(3*(m:ℝ))) < 1:=by
 by_cases hsmall:m<256
 · exact small_upper m hm hsmall hOdd
 · exact Fl.Z41 (by exact_mod_cast (by omega:256 ≤ m))
end Fk
namespace Fn
open F0
abbrev Z8z {m:ℝ} (hm:0 < m) (d:ℝ) :
   (1/m)^(2-d)=m^d/m^2:=by
 calc
   (1/m)^(2-d)=m^(-(2-d)):=by rw [one_div,Real.rpow_neg_eq_inv_rpow]
   _ = m^(d-2):=by congr 1 <;> ring
   _ = m^d/m^2:=by rw [Real.rpow_sub hm];norm_num
abbrev Z6v {b:ℝ} (hb:0 < b) (d:ℝ) :
   b^(1-d)=b*(1/b)^d:=by
 rw [Real.rpow_sub hb,Real.rpow_one,Real.div_rpow (by norm_num) hb.le,Real.one_rpow]
 ring
abbrev Z4g (k:ℕ) (hk:1 ≤ k) :
   ∃ X:Configuration (k+k+1),unit X ∧
     potential (2-4/(3*((2*k+3:ℕ):ℝ))) X < 2*(k:ℝ)^2:=by
 let m:ℕ:=2*k+3
 have hm:5 ≤ m:=by dsimp [m];omega
 have hmOdd:Odd m:=by refine ⟨k+1,?_⟩;dsimp [m];omega
 have hmr:(5:ℝ) ≤ m:=by exact_mod_cast hm
 have hm0:(0:ℝ) < m:=by linarith
 have hm1:(0:ℝ) < (m:ℝ)-1:=by linarith
 have hkp:(0:ℝ) < k:=by exact_mod_cast (by omega:0 < k)
 have hkm:(m:ℝ)=2*(k:ℝ)+3:=by dsimp [m];push_cast;ring
 let a:ℝ:=Real.sqrt (((m:ℝ)-1)/(2*(m:ℝ)))
 let b:ℝ:=Real.sqrt (((m:ℝ)+1)/(2*(m:ℝ)))
 have ha:a^2=((m:ℝ)-1)/(2*(m:ℝ)):=Real.sq_sqrt (by positivity)
 have hb:b^2=((m:ℝ)+1)/(2*(m:ℝ)):=Real.sq_sqrt (by positivity)
 have hc:a^2+b^2=1:=by rw [ha,hb];field_simp [hm0.ne'] <;> ring
 have hdiff:a^2-b^2=-(1/(m:ℝ)):=by rw [ha,hb];field_simp [hm0.ne'] <;> ring
 let p:ℝ:=2-4/(3*(m:ℝ))
 have hap : |a|^p=(((m:ℝ)-1)/(2*(m:ℝ)))*
     (2*(m:ℝ)/((m:ℝ)-1))^(2/(3*(m:ℝ))):=by
   calc
     |a|^p=(a^2)^(p/2):=(FT.Za3 (a:=a) (p:=p)).symm
     _ = (((m:ℝ)-1)/(2*(m:ℝ)))^(1-2/(3*(m:ℝ))):=by rw [ha];congr 1;dsimp [p];ring
     _ = (((m:ℝ)-1)/(2*(m:ℝ)))*(1/(((m:ℝ)-1)/(2*(m:ℝ))))^(2/(3*(m:ℝ))):=
       Z6v (by positivity) _
     _ = _:=by congr 2 <;> field_simp [hm0.ne',hm1.ne'] <;> ring
 have hdp : |a^2-b^2|^p=(m:ℝ)^(4/(3*(m:ℝ)))/(m:ℝ)^2:=by
   rw [hdiff,abs_neg,abs_of_pos (one_div_pos.mpr hm0)]
   exact Z8z hm0 _
 let X:=clusters k axis0 (plusPoint a b) (minusPoint a b)
 have hX:unit X:=Zc9 k _ _ _ axis0_unit (Z7c hc) (Z64 hc)
 have he:potential p X=2*(k:ℝ)^2+2*(k:ℝ)*
     ((((m:ℝ)-3)/(2*(m:ℝ)^2)*(m:ℝ)^(4/(3*(m:ℝ)))+
       (1-1/(m:ℝ))*(2*(m:ℝ)/((m:ℝ)-1))^(2/(3*(m:ℝ))))-1):=by
   rw [show potential p X=potential p (clusters k axis0 (plusPoint a b) (minusPoint a b)) by rfl,
     Zb9 k hc p,hap,hdp,hkm]
   field_simp [show 2*(k:ℝ)+3 ≠ 0 by linarith]
   ring
 have hu:=Fk.all_upper m hm hmOdd
 refine ⟨X,hX,?_⟩
 change potential p X < 2*(k:ℝ)^2
 rw [he]
 nlinarith
abbrev Z79:(1/2:ℝ)^((8:ℝ)/5)<1/3:=by
 apply Fm.Z8o (by norm_num) (by norm_num) 8 5 (by norm_num)
 norm_num
abbrev Z7a : ∃ X:Configuration 3,unit X ∧ potential (8/5) X<2:=by
 let a:ℝ:=1/2
 let b:ℝ:=Real.sqrt (3/4)
 have ha:a^2=1/4:=by norm_num [a]
 have hb:b^2=3/4:=Real.sq_sqrt (by norm_num)
 have hc:a^2+b^2=1:=by rw [ha,hb];norm_num
 refine ⟨clusters 1 axis0 (plusPoint a b) (minusPoint a b),
   Zc9 _ _ _ _ axis0_unit (Z7c hc) (Z64 hc),?_⟩
 rw [Zb9 1 hc (8/5),ha,hb]
 norm_num [a,abs_of_pos (by norm_num:(0:ℝ)<1/2)]
 linarith [Z79]
abbrev Z77 : ∃ X:Configuration 5,unit X ∧ potential (89/50) X<8:=by
 let a:ℝ:=Real.sqrt (2/5)
 let b:ℝ:=Real.sqrt (3/5)
 have ha:a^2=2/5:=Real.sq_sqrt (by norm_num)
 have hb:b^2=3/5:=Real.sq_sqrt (by norm_num)
 have hc:a^2+b^2=1:=by rw [ha,hb];norm_num
 refine ⟨clusters 2 axis0 (plusPoint a b) (minusPoint a b),
   Zc9 _ _ _ _ axis0_unit (Z7c hc) (Z64 hc),?_⟩
 rw [Zb9 2 hc (89/50),
   ←FT.Za3 (a:=a) (p:=89/50),ha,hb]
 norm_num
 linarith [Fm.Z74]
end Fn
namespace Fi
open Filter
open scoped Topology
noncomputable def pfx (good:ℕ → ℝ → Prop) (k:ℕ):Set ℝ:=
 {q | ∀ p,0 < p → p < q → good k p}
noncomputable def threshold (good:ℕ → ℝ → Prop) (k:ℕ):ℝ:=
 sSup (pfx good k)
abbrev Z87 (good:ℕ → ℝ → Prop) (k:ℕ):(pfx good k).Nonempty:=by
 refine ⟨0,?_⟩
 intro p hp hp0
 linarith
abbrev Z86 (good:ℕ → ℝ → Prop) (k:ℕ) (hbad : ¬good k 2) :
   BddAbove (pfx good k):=by
 refine ⟨2,?_⟩
 intro q hq
 by_contra hq2
 exact hbad (hq 2 (by norm_num) (lt_of_not_ge hq2))
abbrev Zbl (good:ℕ → ℝ → Prop) (k:ℕ) (hbad : ¬good k 2) :
   threshold good k ≤ 2:=by
 apply csSup_le (Z87 good k)
 intro q hq
 by_contra hq2
 exact hbad (hq 2 (by norm_num) (lt_of_not_ge hq2))
abbrev Zbk (good:ℕ → ℝ → Prop) (k:ℕ)
   (hbad : ¬good (k+1) 2)
   (hstep : ∀ p,0 < p → good k p → good (k+1) p) :
   threshold good k ≤ threshold good (k+1):=by
 apply csSup_le (Z87 good k)
 intro q hq
 apply le_csSup (Z86 good (k+1) hbad)
 intro p hp hpq
 exact hstep p hp (hq p hp hpq)
abbrev Zbi (good:ℕ → ℝ → Prop)
   (hbad : ∀ k,1 ≤ k → ¬good k 2)
   (hstep : ∀ k,1 ≤ k → ∀ p,0 < p → good k p → good (k+1) p) :
   MonotoneOn (threshold good) (Set.Ici 1):=by
 intro i hi j hj hij
 change 1 ≤ i at hi
 have hs (k:ℕ) (hk:1 ≤ k):threshold good k ≤ threshold good (k+1):=
   Zbk good k (hbad (k+1) (by omega)) (hstep k hk)
 clear hj
 induction j,hij using Nat.le_induction with
 | base=>exact le_rfl
 | succ k hik ih=>exact ih.trans (hs k (by omega))
abbrev Zbf (good:ℕ → ℝ → Prop) (k:ℕ)
   (hbad : ¬good k 2)
   (hdown : ∀ p q,0 < p → p ≤ q → good k q → good k p)
   {q:ℝ} (hq:good k q):q ≤ threshold good k:=by
 apply le_csSup (Z86 good k hbad)
 intro p hp hpq
 exact hdown p q hp hpq.le hq
abbrev Zbh (good:ℕ → ℝ → Prop)
   (hbad : ∀ k,1 ≤ k → ¬good k 2)
   (hdown : ∀ k p q,0 < p → p ≤ q → good k q → good k p)
   (heventual : ∀ p:ℝ,0 < p → p < 2 → ∃ K:ℕ,∀ k ≥ K,good k p) :
   Tendsto (threshold good) atTop (nhds 2):=by
 apply Metric.tendsto_atTop.mpr
 intro ε hε
 let p:ℝ:=2-min (ε/2) 1
 have hp:0 < p:=by dsimp [p];have h:=min_le_right (ε/2) (1:ℝ);linarith
 have hp2:p < 2:=by
   have hmin:0 < min (ε/2) (1:ℝ):=lt_min (by linarith) (by norm_num)
   dsimp [p];linarith
 obtain ⟨K,hK⟩:=heventual p hp hp2
 refine ⟨max K 1,?_⟩
 intro k hk
 have hk1:1 ≤ k:=(le_max_right K 1).trans hk
 have hkK:K ≤ k:=(le_max_left K 1).trans hk
 have hu:=Zbl good k (hbad k hk1)
 have hl:=Zbf good k (hbad k hk1) (hdown k) (hK k hkK)
 rw [Real.dist_eq,abs_of_nonpos (by linarith:threshold good k-2 ≤ 0)]
 have hmin:=min_le_left (ε/2) (1:ℝ)
 dsimp [p] at hl
 linarith
end Fi
namespace F0
noncomputable def Good (k:ℕ) (p:ℝ):Prop:=
 ∀ X:Configuration (k+k+1),unit X → 2*(k:ℝ)^2 ≤ potential p X
abbrev good_down (k:ℕ) (p q:ℝ) (hp:0 < p) (hpq:p ≤ q) (hq:Good k q) :
   Good k p:=by
 intro X hX
 exact (hq X hX).trans (Z81 hX hp hpq)
abbrev Z6k (k:ℕ) (hk:1 ≤ k) : ¬Good k 2:=by
 intro h
 obtain ⟨X,hX,hE⟩:=Zbo k hk
 exact not_lt_of_ge (h X hX) hE
abbrev Zcb {k:ℕ} {p q:ℝ} (hq:0 < q)
   (hgood:Good k p)
   (hbad : ∃ X:Configuration (k+k+1),unit X ∧ potential q X<2*(k:ℝ)^2):p<q:=by
 by_contra hnot
 obtain ⟨X,hX,hE⟩:=hbad
 have hpq:q ≤ p:=le_of_not_gt hnot
 have hmono:=Z81 hX hq hpq
 have hg:=hgood X hX
 linarith
abbrev Z4k {p:ℝ} (h:Good 1 p):p<8/5:=by
 apply Zcb (by norm_num) h
 simpa only [Nat.cast_one,one_pow,mul_one] using Fn.Z7a
abbrev Z4n {p:ℝ} (h:Good 2 p):p<89/50:=by
 apply Zcb (by norm_num) h
 convert Fn.Z77 using 1 <;> norm_num
abbrev Z4h {k:ℕ} (hk:1 ≤ k) {p:ℝ} (h:Good k p) :
   p<2-4/(3*((2*k+3:ℕ):ℝ)):=by
 have hnr:(5:ℝ) ≤ ((2*k+3:ℕ):ℝ):=by exact_mod_cast (by omega:5 ≤ 2*k+3)
 have hp0:0 < 2-4/(3*((2*k+3:ℕ):ℝ)):=by
   have hdiv:(4/(3*((2*k+3:ℕ):ℝ)):ℝ) < 2:=by
     apply (div_lt_iff₀ (by positivity)).mpr
     linarith
   linarith
 exact Zcb hp0 h (Fn.Z4g k hk)
abbrev Z11 {n:ℕ} {X:Configuration n} (hX:unit X) :
   ∃ c:FC.Circle n,c.K ≤ (n:ℝ)/2 ∧
     ∀ i j,(dot X i j)^2=FB.affinity c i j:=by
 obtain ⟨x,y,hc,hcenter,hK,hpair⟩:=Z12 hX
 let c:FC.Circle n:= ⟨x,y,hc,hcenter⟩
 refine ⟨c,?_,hpair⟩
 simpa only [FC.Circle.K,FC.Circle.moment,pow_zero,one_mul] using hK
abbrev Z3y {k:ℕ} {X:Configuration (k+k+1)} (hX:unit X)
   (c:FC.Circle (k+k+1))
   (hpair : ∀ i j,(dot X i j)^2=FB.affinity c i j) (p:ℝ) :
   potential p X-2*(k:ℝ)^2=FB.excess c p:=by
 rw [Z83 hX]
 simp_rw [hpair]
 unfold FB.excess FB.powerSum
 push_cast
 ring
abbrev good_five {p:ℝ} (hp:0 < p) (hpu:p ≤ 8/5):Good 2 p:=by
 intro X hX
 obtain ⟨c,hK,hpair⟩:=Z11 hX
 have h:=FA.five c hK hp hpu
 rw [←Z3y hX c hpair p] at h
 linarith
abbrev Z3w {p:ℝ} (hp:0 < p) (hp2:p<2) :
   ∃ K:ℕ,∀ k≥K,Good k p:=by
 have hd:0 < 1-p/2:=by linarith
 obtain ⟨K,hK⟩:=exists_nat_gt (2+1/(1-p/2))
 refine ⟨max K 3,?_⟩
 intro k hk X hX
 have hkK:K ≤ k:=(le_max_left K 3).trans hk
 have hk3:3 ≤ k:=(le_max_right K 3).trans hk
 have hkKr:(K:ℝ) ≤ k:=by exact_mod_cast hkK
 have hkr:(3:ℝ) ≤ k:=by exact_mod_cast hk3
 obtain ⟨c,hhalf,hpair⟩:=Z11 hX
 have hsize:1 ≤ (1-p/2)*(((k+k+1:ℕ):ℝ)-2):=by
   have hnum:1/(1-p/2) ≤ ((k+k+1:ℕ):ℝ)-2:=by push_cast;linarith
   have hmul:=mul_le_mul_of_nonneg_left hnum hd.le
   rw [mul_one_div_cancel hd.ne'] at hmul
   exact hmul
 have hnOdd:Odd (k+k+1):= ⟨k,by omega⟩
 have h:=FA.Z3x c hnOdd (by omega) hhalf hp hp2 hsize
 rw [←Z3y hX c hpair p] at h
 linarith
abbrev Zbn
   (hstep : ∀ k,1 ≤ k → ∀ p,0 < p → Good k p → Good (k+1) p) :
   MonotoneOn (Fi.threshold Good) (Set.Ici 1) ∧
     Filter.Tendsto (Fi.threshold Good) Filter.atTop (nhds 2):=by
 exact ⟨Fi.Zbi Good Z6k hstep,
   Fi.Zbh Good Z6k good_down (fun p hp hp2=>Z3w hp hp2)⟩
end F0
namespace FQ
abbrev Zar (x:ℝ):0 ≤ Fd.sign x*x:=by
 by_cases hx:0 ≤ x
 · simp only [Fd.sign,if_pos hx,one_mul]
   exact hx
 · simp only [Fd.sign,if_neg hx,neg_one_mul]
   linarith
abbrev Z1p {n:ℕ} (hn:Odd n) (x y:Fin n → ℝ)
   (hc : ∀ i,(x i)^2+(y i)^2=1) (hm : ∑ i,x i*y i=0)
   (hS:(∑ i,x i)^2+(∑ i,y i)^2 ≤ 1) (hK : ∑ i,(y i)^2 ≤ 3/2) :
   ∃ c:Data n,c.K=(∑ i,(y i)^2) ∧
     ∀ i j,c.x i*c.x j+c.y i*c.y j=x i*x j+y i*y j:=by
 have hX : |∑ i,x i| ≤ 1:=by
   nlinarith [sq_abs (∑ i,x i),sq_nonneg (∑ i,y i),sq_nonneg (|∑ i,x i|-1)]
 rcases Fd.Zas hn x y hc hX hK with hpop | hpop
 · let c:Data n:= {
     x:=fun i=> -x i
     y:=fun i=> -y i
     sigma:=fun i=> -Fd.sign (x i)
     circle:=fun i=>by simpa only [neg_sq] using hc i
     signs:=fun i=>by
       rcases Fd.sign_cases (x i) with hs | hs
       · right;rw [hs] <;> norm_num
       · left;rw [hs] <;> norm_num
     alignment:=fun i=>by simpa only [neg_mul_neg] using Zar (x i)
     population:=by rw [Finset.sum_neg_distrib,hpop] <;> norm_num
     centered:=by simpa only [neg_mul_neg] using hm
     odd:=hn
     first:=by simpa only [Finset.sum_neg_distrib,neg_sq] using hS
     minor:=by simpa only [neg_sq] using hK }
   refine ⟨c,?_,?_⟩
   · simp only [K,c,neg_sq]
   · intro i j
     simp only [c,neg_mul_neg]
 · let c:Data n:= {
     x:=x
     y:=y
     sigma:=fun i=>Fd.sign (x i)
     circle:=hc
     signs:=fun i=>Fd.sign_cases (x i)
     alignment:=fun i=>Zar (x i)
     population:=hpop
     centered:=hm
     odd:=hn
     first:=hS
     minor:=hK }
   exact ⟨c,rfl,fun _ _=>rfl⟩
end FQ
namespace FV
abbrev XYCode (p:Zhr):Prop:= ∀ a ∈ p,∀ i ∈ a.1,i<15 ∨ 29 ≤ i
abbrev Z32 (v w:ℕ → ℝ) (p:Zhr)
   (hv : ∀ i,i<15 ∨ 29 ≤ i → v i=w i) (hp:XYCode p):eval v p=eval w p:=by
 revert hp
 induction p with
 | nil=>intro hp;rfl
 | cons a p ih=>
   intro hp
   have hm:a.1.map v=a.1.map w:=List.map_congr_left (fun i hi=>
     hv i (hp a (by simp) i hi))
   rw [eval_cons,eval_cons,hm,ih (fun b hb=>hp b (by simp [hb]))]
end FV
namespace FQ
open FV
noncomputable def Data.circleModel {n:ℕ} (c:Data n):FC.Circle n:=
 ⟨c.x,c.y,c.circle,c.centered⟩
abbrev Data.Z18 {n:ℕ} (c:Data n) (i:ℕ) (hi:i<15 ∨ 29 ≤ i) :
   c.circleModel.raw i=c.raw i:=by
 rcases hi with hi | hi
 · interval_cases i <;>
     simp only [Data.circleModel,FC.Circle.raw,FC.Circle.moment,
       raw,moment,pow_zero,mul_one]
 · by_cases he:i=29
   · subst i;rfl
   · obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le (by omega:30 ≤ i)
     have hieq:i=j+30:=by omega
     rw [hieq]
     rfl
abbrev Data.Z17 {n:ℕ} (c:Data n) (p:Zhr) (hp:XYCode p) :
   eval c.circleModel.raw p=eval c.raw p:=Z32 _ _ p (c.Z18) hp
abbrev Z2d:XYCode FX.energy7:=by decide +kernel
abbrev Data.Z16 (c:Data 7) :
   eval c.circleModel.raw FX.energy7=eval c.raw FX.energy7:=
 c.Z17 _ Z2d
end FQ
namespace FC
open FQ
abbrev Z1q {n:ℕ} (c:Circle n) (hn:Odd n) (hS:c.S ≤ 1)
   {κ:ℝ} (hK:c.K ≤ κ) (hκ:κ ≤ 3/2) :
   ∃ d:Data n,d.K ≤ κ ∧
     ∀ i j,FB.affinity d.circleModel i j=FB.affinity c i j:=by
 have hs:(∑ i,c.x i)^2+(∑ i,c.y i)^2 ≤ 1:=by
   simpa only [Circle.S,Circle.X,Circle.Y,Circle.moment,pow_zero,pow_one,mul_one,one_mul] using hS
 have hk:(∑ i,(c.y i)^2) ≤ 3/2:=by
   have h:=hK.trans hκ
   simpa only [Circle.K,Circle.moment,pow_zero,one_mul] using h
 obtain ⟨d,hKeq,hpair⟩:=Z1p hn c.x c.y c.unit c.centered hs hk
 refine ⟨d,?_,?_⟩
 · have hKC:d.K=c.K:=by
     simpa only [Circle.K,Circle.moment,pow_zero,one_mul] using hKeq
   rw [hKC]
   exact hK
 · intro i j
   unfold FB.affinity
   change (1+d.x i*d.x j+d.y i*d.y j)/2=(1+c.x i*c.x j+c.y i*c.y j)/2
   have h:=hpair i j
   linarith
end FC
namespace FB
open FC FV FP
abbrev Z2f (c:Circle 7) :
   eval c.raw FX.energy7=(∑ i,∑ j,
     F6.lowerKernel (11/100) (affinity c i j))-25:=by
 rw [←FX.Z2c,Z2x]
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Z3n,eval_const,add_zero]
 rw [eval_bindAt,eval_const]
 have he:Function.update c.raw 29 ((7:ℚ):ℝ)=c.raw:=by
   funext i
   by_cases hi:i=29
   · subst i;simp [Circle.raw]
   · simp [hi]
 rw [he,qSeven_sum]
 norm_num
abbrev Z2e (c:Circle 7) {p:ℝ} (hp:0 < p) (hpu:p ≤ 89/50) :
   eval c.raw FX.energy7 ≤ excess c p:=by
 rw [Z2f]
 have hs:=Finset.sum_le_sum (fun i (_:i ∈ Finset.univ)=>
   Finset.sum_le_sum (fun j (_:j ∈ Finset.univ)=>
     F6.Z4e hp hpu
       (Za c i j).1 (Za c i j).2))
 unfold excess powerSum
 norm_num
 linarith
end FB
namespace F0
open FB FQ FV
abbrev Z4l
   (hcertificate : ∀ c:Data 7,c.K ≤ (9/8:ℝ) → eval c.raw FX.energy7 ≤ 0 →
     0 ≤ eval c.raw FX.energy7)
   {p:ℝ} (hp:0 < p) (hpu:p ≤ 89/50):Good 3 p:=by
 intro X hX
 by_contra hbad
 obtain ⟨c,hhalf,hpair⟩:=Z11 hX
 have hE:excess c p<0:=by
   rw [←Z3y hX c hpair p]
   linarith
 have hS:=first_bound c hp (by linarith) hE.le
 have hminor:=FA.seven_minor c hhalf hp hpu hE.le
 obtain ⟨d,hK,hpaird⟩:=FC.Z1q c (by decide) hS hminor (by norm_num)
 have he:excess d.circleModel p=excess c p:=by
   unfold excess powerSum
   simp_rw [hpaird]
 have hQ:=Z2e d.circleModel hp hpu
 rw [d.Z16,he] at hQ
 have hc:=hcertificate d hK (hQ.trans hE.le)
 linarith
end F0
namespace FS
noncomputable def energy {α:Type*} (S:Finset α) (f:α → α → ℝ):ℝ:=
 (∑ i ∈ S,∑ j ∈ S,f i j)-(S.card:ℝ)
abbrev Z2j {α:Type*} (S:Finset α) (f g:α → α → ℝ)
   (hfg : ∀ i j,f i j ≤ g i j):energy S f ≤ energy S g:=by
 unfold energy
 exact sub_le_sub_right
   (Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hfg i j))) _
abbrev Z2g {α:Type*} [DecidableEq α] (S:Finset α) (f:α → α → ℝ)
   (hdiag : ∀ i,f i i=1) (hsym : ∀ i j,f i j=f j i)
   (a:α) (ha:a ∉ S) :
   energy (insert a S) f=energy S f+2*(∑ j ∈ S,f a j):=by
 unfold energy
 rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha]
 simp_rw [Finset.sum_insert ha]
 rw [Finset.sum_add_distrib]
 have he:(∑ i ∈ S,f i a)=∑ i ∈ S,f a i:=
   Finset.sum_congr rfl (fun i _=>hsym i a)
 rw [he,hdiag a]
 push_cast
 ring
abbrev Z2h {α:Type*} [DecidableEq α] (S:Finset α) (f:α → α → ℝ)
   (hdiag : ∀ i,f i i=1) (hsym : ∀ i j,f i j=f j i)
   (a b:α) (hab:a ≠ b) (ha:a ∉ S) (hb:b ∉ S) :
   energy (insert a (insert b S)) f=energy S f+
     2*(f a b+∑ j ∈ S,(f a j+f b j)):=by
 rw [Z2g (insert b S) f hdiag hsym a (by simp [hab,ha]),
   Z2g S f hdiag hsym b hb,Finset.sum_insert hb,Finset.sum_add_distrib]
 ring
noncomputable def rest {n:ℕ} (a b:Fin n):Finset (Fin n):=(Finset.univ.erase a).erase b
abbrev Z6l {n:ℕ} (a b:Fin n):a ∉ rest a b:=by simp [rest]
abbrev Z6m {n:ℕ} (a b:Fin n):b ∉ rest a b:=by simp [rest]
abbrev insert_rest {n:ℕ} (a b:Fin n) (hab:a ≠ b) :
   insert a (insert b (rest a b))=Finset.univ:=by
 have hb:b ∈ Finset.univ.erase a:=by simp [Ne.symm hab]
 rw [rest,Finset.insert_erase hb,Finset.insert_erase (Finset.mem_univ a)]
abbrev rest_card {n:ℕ} (a b:Fin n) (hab:a ≠ b):(rest a b).card+2=n:=by
 have h:=congrArg Finset.card (insert_rest a b hab)
 rw [Finset.card_insert_of_notMem (by simp [hab,Z6l a b]),
   Finset.card_insert_of_notMem (Z6m a b)] at h
 simpa using h
noncomputable def row {n:ℕ} (f:Fin n → Fin n → ℝ) (a:Fin n):ℝ:=
 (∑ j,f a j)-1
abbrev Z9e {n:ℕ} (f:Fin n → Fin n → ℝ)
   (hdiag : ∀ i,f i i=1) (hsym : ∀ i j,f i j=f j i)
   (a b:Fin n) (hab:a ≠ b) :
   row f a+row f b-f a b=f a b+∑ j ∈ rest a b,(f a j+f b j):=by
 have ha:=Z6l a b
 have hb:=Z6m a b
 have hrow (i:Fin n):(∑ j,f i j)=f i a+f i b+∑ j ∈ rest a b,f i j:=by
   rw [←insert_rest a b hab,Finset.sum_insert (by simp [hab,ha]),Finset.sum_insert hb]
   ring
 unfold row
 rw [hrow a,hrow b,hdiag a,hdiag b,hsym b a,Finset.sum_add_distrib]
 ring
abbrev Z2k {n:ℕ} (f:Fin n → Fin n → ℝ)
   (hdiag : ∀ i,f i i=1) (hsym : ∀ i j,f i j=f j i)
   (a b:Fin n) (hab:a ≠ b) :
   energy Finset.univ f=energy (rest a b) f+2*(row f a+row f b-f a b):=by
 rw [Z9e f hdiag hsym a b hab,←insert_rest a b hab]
 exact Z2h (rest a b) f hdiag hsym a b hab
   (Z6l a b) (Z6m a b)
abbrev Z9d {n:ℕ} (f g:Fin n → Fin n → ℝ)
   (hfdiag : ∀ i,f i i=1) (hfsym : ∀ i j,f i j=f j i)
   (hgdiag : ∀ i,g i i=1) (hgsym : ∀ i j,g i j=g j i)
   (hfg : ∀ i j,f i j ≤ g i j) (a b:Fin n) (hab:a ≠ b) :
   row f a+row f b-f a b ≤ row g a+row g b-g a b:=by
 rw [Z9e f hfdiag hfsym a b hab,Z9e g hgdiag hgsym a b hab]
 exact add_le_add (hfg a b) (Finset.sum_le_sum (fun i _=>add_le_add (hfg a i) (hfg b i)))
abbrev Z7z {n:ℕ} (w e:Fin n → Fin n → ℝ)
   (hw : ∀ i j,0 ≤ w i j) (hdiag : ∀ i,w i i=0)
   (hpositive:0 < ∑ i,∑ j,w i j*e i j) :
   ∃ a b,a ≠ b ∧ 0 < e a b:=by
 classical
 by_contra h
 push_neg at h
 have hn:(∑ i,∑ j,w i j*e i j) ≤ 0:=by
   apply Finset.sum_nonpos
   intro i hi
   apply Finset.sum_nonpos
   intro j hj
   by_cases hij:i=j
   · subst j
     rw [hdiag i,zero_mul] <;> exact le_rfl
   · exact mul_nonpos_of_nonneg_of_nonpos (hw i j) (h i j hij)
 linarith
end FS
namespace F0
open FS
abbrev Z9u {n m:ℕ} {X:Configuration n} (hX:unit X) (p:ℝ)
   (S:Finset (Fin n)) (hcard:S.card=m) :
   ∃ Y:Configuration m,unit Y ∧
     potential p Y=energy S (fun i j=>pointKernel p (X i) (X j)):=by
 classical
 let e:Fin m ≃ S:=(Finset.equivFinOfCardEq hcard).symm
 let Y:Configuration m:=fun i=>X (e i).val
 have hY:unit Y:=fun i=>hX (e i).val
 refine ⟨Y,hY,?_⟩
 rw [Z80 hY]
 have hsum:(∑ i,∑ j,pointKernel p (Y i) (Y j))=
     ∑ a ∈ S,∑ b ∈ S,pointKernel p (X a) (X b):=by
   calc
     _ = ∑ i:Fin m,∑ b:S,pointKernel p (X (e i).val) (X b.val):=by
       apply Finset.sum_congr rfl
       intro i hi
       exact e.sum_comp (fun b:S=>pointKernel p (X (e i).val) (X b.val))
     _ = ∑ a:S,∑ b:S,pointKernel p (X a.val) (X b.val):=
       e.sum_comp (fun a:S=> ∑ b:S,pointKernel p (X a.val) (X b.val))
     _ = _:=by
       trans ∑ a ∈ S,∑ b:S,pointKernel p (X a) (X b.val)
       · exact Finset.sum_coe_sort S
           (fun a:Fin n=> ∑ b:S,pointKernel p (X a) (X b.val))
       · apply Finset.sum_congr rfl
         intro a ha
         exact Finset.sum_coe_sort S (fun b:Fin n=>pointKernel p (X a) (X b))
 rw [hsum]
 unfold energy
 rw [hcard]
abbrev Z2l {n:ℕ} {X:Configuration n} (hX:unit X) (p:ℝ) :
   energy Finset.univ (fun i j=>pointKernel p (X i) (X j))=potential p X:=by
 rw [Z80 hX]
 simp only [energy,Finset.card_univ,Fintype.card_fin]
abbrev Z78 {n m:ℕ} (hn:n=m+2) (p A:ℝ)
   (hparent : ∀ Y:Configuration m,unit Y → A ≤ potential p Y)
   {X:Configuration n} (hX:unit X) (a b:Fin n) (hab:a ≠ b)
   (hcost:(m:ℝ) < row (fun i j=>pointKernel p (X i) (X j)) a+
     row (fun i j=>pointKernel p (X i) (X j)) b-pointKernel p (X a) (X b)) :
   A+2*(m:ℝ) < potential p X:=by
 have hc:(rest a b).card=m:=by have h:=rest_card a b hab;omega
 obtain ⟨Y,hY,hE⟩:=Z9u hX p (rest a b) hc
 have hp:=hparent Y hY
 rw [hE] at hp
 have he:=Z2k (fun i j=>pointKernel p (X i) (X j))
   (fun i=>Z7e p (X i) (hX i))
   (fun i j=>Z7d p (X i) (X j)) a b hab
 rw [Z2l hX p] at he
 linarith
abbrev Z44 {n m:ℕ} (hn:n=m+2) (p A:ℝ)
   (hparent : ∀ Y:Configuration m,unit Y → A ≤ potential p Y)
   {X:Configuration n} (hX:unit X)
   (q w:Fin n → Fin n → ℝ)
   (hqdiag : ∀ i,q i i=1) (hqsym : ∀ i j,q i j=q j i)
   (hqf : ∀ i j,q i j ≤ pointKernel p (X i) (X j))
   (hw : ∀ i j,0 ≤ w i j) (hwdiag : ∀ i,w i i=0)
   (hdual:0 ≤
     (∑ i,∑ j,w i j*(row q i+row q j-q i j-(m:ℝ)))/(n:ℝ)+
       (energy Finset.univ q-(A+2*(m:ℝ)))) :
   A+2*(m:ℝ) ≤ potential p X:=by
 by_contra hbad
 have hbad':potential p X < A+2*(m:ℝ):=lt_of_not_ge hbad
 have hEq:energy Finset.univ q < A+2*(m:ℝ):=by
   have hm:=Z2j Finset.univ q (fun i j=>pointKernel p (X i) (X j)) hqf
   rw [Z2l hX p] at hm
   exact hm.trans_lt hbad'
 have hnpos:(0:ℝ) < n:=by exact_mod_cast (by omega:0 < n)
 have hfrac:0 <
     (∑ i,∑ j,w i j*(row q i+row q j-q i j-(m:ℝ)))/(n:ℝ):=by linarith
 have hnum:0 < ∑ i,∑ j,w i j*(row q i+row q j-q i j-(m:ℝ)):=by
   have h:=(lt_div_iff₀ hnpos).mp hfrac
   simpa using h
 obtain ⟨a,b,hab,hcost⟩:=Z7z w
   (fun i j=>row q i+row q j-q i j-(m:ℝ)) hw hwdiag hnum
 have hmono:=Z9d q (fun i j=>pointKernel p (X i) (X j))
   hqdiag hqsym (fun i=>Z7e p (X i) (hX i))
   (fun i j=>Z7d p (X i) (X j)) hqf a b hab
 have hactual:(m:ℝ) < row (fun i j=>pointKernel p (X i) (X j)) a+
     row (fun i j=>pointKernel p (X i) (X j)) b-pointKernel p (X a) (X b):=by linarith
 have he:=Z78 hn p A hparent hX a b hab hactual
 linarith
end F0
namespace FG
open FV FP FQ FK Fg
noncomputable def values {n:ℕ} (c:Data n):ℕ → ℝ:=Z6z c (1/(n:ℝ))
noncomputable def affinity {n:ℕ} (c:Data n) (i j:Fin n):ℝ:=
 (1+c.x i*c.x j+c.y i*c.y j)/2
noncomputable def q {n:ℕ} (c:Data n) (i j:Fin n):ℝ:=
 F5.lowerKernel (2/(3*(n:ℝ))) (affinity c i j)
noncomputable def weight {n:ℕ} (c:Data n) (i j:Fin n):ℝ:=(1-affinity c i j)^2
abbrev values_raw {n:ℕ} (c:Data n) (i:ℕ) (hi:i<30):values c i=c.raw i:=
 Z72 c _ i hi
abbrev Zce {n:ℕ} (c:Data n):values c 29=(n:ℝ):=Z70 c _
abbrev Zcf {n:ℕ} (c:Data n):values c 30=1/(n:ℝ):=Z71 c _
abbrev Z2w {n r:ℕ} (c:Data n) (x:Fin r → Fin n) (i j:Fin r) :
   eval (environment c (values c) x) (Z14 i j)=affinity c (x i) (x j):=
 Z31 c (values c) x i j
abbrev eval_delta {n r:ℕ} (c:Data n) (x:Fin r → Fin n) :
   eval (environment c (values c) x) (scale (2/3) (varCode 30))=2/(3*(n:ℝ)):=by
 rw [eval_scale,eval_var,Z2t c _ x 30 (by norm_num),Zcf]
 norm_num
 ring
abbrev eval_q {n r:ℕ} (c:Data n) (x:Fin r → Fin n) (i j:Fin r) :
   eval (environment c (values c) x)
     (Zn (scale (2/3) (varCode 30)) (Z14 i j) 5)=q c (x i) (x j):=by
 rw [Z2y,eval_delta,Z2w]
 rfl
abbrev eval_weight {n r:ℕ} (c:Data n) (x:Fin r → Fin n) (i j:Fin r) :
   eval (environment c (values c) x)
     (powerCode (subCode (constCode 1) (Z14 i j)) 2)=weight c (x i) (x j):=by
 rw [Z3e,Z3n,eval_const,Z2w]
 norm_num
 rfl
abbrev q_sum {n:ℕ} (c:Data n) :
   eval (values c) FX.qFiveRaw=∑ i,∑ j,q c i j:=by
 have h:=Z5d c (values c) (values_raw c) Fh.qFive _
   Fh.Z8c Fh.Z8b Fh.Z8d
 rw [FX.Z8e,Fj.sum_pair] at h
 simpa only [eval_q,Matrix.cons_val_zero,Matrix.cons_val_one] using h
abbrev weight_sum {n:ℕ} (c:Data n) :
   eval (values c) FX.weightRaw=∑ i,∑ j,weight c i j:=by
 have h:=Z5d c (values c) (values_raw c) Fh.weight _
   Fh.Zcj Fh.Zci Fh.Zck
 rw [FX.Zcl,Fj.sum_pair] at h
 simpa only [eval_weight,Matrix.cons_val_zero,Matrix.cons_val_one] using h
abbrev Zd2 {n:ℕ} (c:Data n) :
   eval (values c) FX.Zco=∑ i,∑ j,weight c i j*q c i j:=by
 have h:=Fg.eval_integral c (values c) (values_raw c)
   Fh.Zcn Fh.Zcq
 have hw (x:Fin 2 → Fin n) :
     value c (values c) x Fh.Zcn=weight c (x 0) (x 1)*q c (x 0) (x 1):=by
   rw [Fh.Zcn,Fh.Zdr]
   rw [←eval_encode c (values c) x Fh.weight Fh.Zci,
     ←eval_encode c (values c) x Fh.qFive Fh.Z8b]
   simp only [Fh.Zck,Fh.Z8d,eval_weight,eval_q]
 rw [FX.Zcs] at h
 simp_rw [hw] at h
 rw [Fj.sum_pair] at h
 simpa only [Matrix.cons_val_zero,Matrix.cons_val_one] using h
abbrev Zd3 {n:ℕ} (c:Data n) :
   eval (values c) FX.Zcv=∑ i,∑ j,∑ k,
     weight c i j*(q c i k+q c j k):=by
 have h:=Fg.eval_integral c (values c) (values_raw c)
   Fh.Zcu Fh.Zcx
 have hw (x:Fin 3 → Fin n) :
     value c (values c) x Fh.Zcu=
       weight c (x 0) (x 1)*(q c (x 0) (x 2)+q c (x 1) (x 2)):=by
   rw [Fh.Zcu,Fh.Zdr,
     Fh.Zdp,
     Fh.Zds c (values c) x Fh.weight 0 1 (by decide),
     Fh.Zds c (values c) x Fh.qFive 0 2 (by decide),
     Fh.Zds c (values c) x Fh.qFive 1 2 (by decide)]
   rw [←eval_encode c (values c) ![x 0,x 1] Fh.weight Fh.Zci,
     ←eval_encode c (values c) ![x 0,x 2] Fh.qFive Fh.Z8b,
     ←eval_encode c (values c) ![x 1,x 2] Fh.qFive Fh.Z8b]
   simp only [Fh.Zck,Fh.Z8d,
     eval_weight,eval_q,Matrix.cons_val_zero,Matrix.cons_val_one]
 rw [FX.Zcz] at h
 simp_rw [hw] at h
 rw [Fj.sum_triple] at h
 simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
   Matrix.head_cons,Matrix.tail_cons] using h
abbrev Za2 {n:ℕ} (c:Data n) :
   (∑ i,∑ j,weight c i j*(FS.row (q c) i+
     FS.row (q c) j-q c i j-((n:ℝ)-2)))=
     (∑ i,∑ j,∑ k,weight c i j*(q c i k+q c j k))-
       (∑ i,∑ j,weight c i j*q c i j)-(n:ℝ)*(∑ i,∑ j,weight c i j):=by
 have hp (i j:Fin n):weight c i j*(FS.row (q c) i+
     FS.row (q c) j-q c i j-((n:ℝ)-2))=
     (∑ k,weight c i j*(q c i k+q c j k))-weight c i j*q c i j-(n:ℝ)*weight c i j:=by
   rw [←Finset.mul_sum,Finset.sum_add_distrib]
   unfold FS.row
   ring
 simp_rw [hp,Finset.sum_sub_distrib,←Finset.mul_sum]
abbrev Z24 {n:ℕ} (c:Data n) :
   eval (values c) FX.dual=
     (∑ i,∑ j,weight c i j*(FS.row (q c) i+
       FS.row (q c) j-q c i j-((n:ℝ)-2)))/(n:ℝ)+
     (FS.energy Finset.univ (q c)-((n:ℝ)-1)^2/2):=by
 rw [←FX.Z23,FX.dualCode,Z2x]
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,eval_mul,
   eval_scale,Z2x,Z3e,Z3n,eval_const,eval_var,
   Zce,Zcf,Zd3,Zd2,weight_sum,q_sum,
   Rat.cast_neg,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,neg_one_mul,add_zero]
 rw [Za2]
 simp only [FS.energy,Finset.card_univ,Fintype.card_fin]
 ring
abbrev Z25 {n:ℕ} (c:Data n) (hn:0<n)
   (h:0 ≤ eval (values c) FX.bernstein) :
   0 ≤ (∑ i,∑ j,weight c i j*(FS.row (q c) i+
       FS.row (q c) j-q c i j-((n:ℝ)-2)))/(n:ℝ)+
     (FS.energy Finset.univ (q c)-((n:ℝ)-1)^2/2):=by
 rw [←Z24]
 rw [FX.eval_dual (values c) (Z73 c hn)]
 exact h
end FG
namespace F0
open FV FQ FB
abbrev Z4j
   (hcertificate : ∀ n:ℕ,9 ≤ n → ∀ d:Data n,
     0 ≤ eval (FG.values d) FX.bernstein)
   {k:ℕ} (hk:3 ≤ k) {p:ℝ} (hp:0 < p) (hparent:Good k p):Good (k+1) p:=by
 intro X hX
 by_contra hbad
 let n:ℕ:=(k+1)+(k+1)+1
 let m:ℕ:=k+k+1
 have hn:n=m+2:=by dsimp [n,m];omega
 have hn9:9 ≤ n:=by dsimp [n];omega
 have hpu:p ≤ 2-4/(3*(n:ℝ)):=by
   have h:=Z4h (by omega:1 ≤ k) hparent
   have he:2*k+3=n:=by dsimp [n];omega
   simpa only [he] using h.le
 have hp2:p ≤ 2:=by
   have hnreal:(0:ℝ) < n:=by exact_mod_cast (by omega:0<n)
   have hd:(0:ℝ) ≤ 4/(3*(n:ℝ)):=by positivity
   linarith
 obtain ⟨c,hhalf,hpair⟩:=Z11 hX
 have hE:excess c p<0:=by rw [←Z3y hX c hpair p];linarith
 have hS:=first_bound c hp hp2 hE.le
 have hminor:=FA.Zc8 c (by omega) hhalf hp hpu hE.le
 have hnOdd:Odd n:=by refine ⟨k+1,?_⟩;dsimp [n];omega
 obtain ⟨d,hK,hpaird⟩:=FC.Z1q c hnOdd hS hminor le_rfl
 have hdPair (i j:Fin n):(dot X i j)^2=FG.affinity d i j:=
   (hpair i j).trans (hpaird i j).symm
 have hqdiag (i:Fin n):FG.q d i i=1:=by
   change F5.lowerKernel _ (affinity d.circleModel i i)=1
   rw [Zc]
   simp [F5.lowerKernel,F5.series]
 have hqsym (i j:Fin n):FG.q d i j=FG.q d j i:=by
   unfold FG.q
   congr 1
   exact Zb d.circleModel i j
 have hqf (i j:Fin n):FG.q d i j ≤ pointKernel p (X i) (X j):=by
   change F5.lowerKernel _ (FG.affinity d i j) ≤ |dot X i j|^p
   rw [←FT.Za3,hdPair]
   exact F5.frame_bound (by omega) hp hpu
     (Za d.circleModel i j).1 (Za d.circleModel i j).2
 have hw (i j:Fin n):0 ≤ FG.weight d i j:=sq_nonneg _
 have hwdiag (i:Fin n):FG.weight d i i=0:=by
   change (1-affinity d.circleModel i i)^2=0
   rw [Zc]
   norm_num
 have hdual:=FG.Z25 d (by omega)
   (hcertificate n hn9 d)
 have hNm:(n:ℝ)-2=(m:ℝ):=by
   have h:(n:ℝ)=(m:ℝ)+2:=by exact_mod_cast hn
   linarith
 have hAxis:((n:ℝ)-1)^2/2=2*(k:ℝ)^2+2*(m:ℝ):=by
   dsimp [n,m]
   push_cast
   ring
 rw [hNm,hAxis] at hdual
 have hresult:=Z44 hn p (2*(k:ℝ)^2) hparent hX
   (FG.q d) (FG.weight d) hqdiag hqsym hqf hw hwdiag hdual
 have hTarget:2*(k:ℝ)^2+2*(m:ℝ)=2*((k+1:ℕ):ℝ)^2:=by
   dsimp [m]
   push_cast
   ring
 rw [hTarget] at hresult
 exact hbad hresult
abbrev Z4m
   (hseven : ∀ c:Data 7,c.K ≤ (9/8:ℝ) → eval c.raw FX.energy7 ≤ 0 →
     0 ≤ eval c.raw FX.energy7)
   (hlarge : ∀ n:ℕ,9 ≤ n → ∀ d:Data n,
     0 ≤ eval (FG.values d) FX.bernstein) :
   ∀ k,1 ≤ k → ∀ p,0 < p → Good k p → Good (k+1) p:=by
 intro k hk p hp hparent
 by_cases hk1:k=1
 · subst k
   exact good_five hp (Z4k hparent).le
 · by_cases hk2:k=2
   · subst k
     exact Z4l hseven hp (Z4n hparent).le
   · exact Z4j hlarge (by omega) hp hparent
abbrev Zbm
   (hseven : ∀ c:Data 7,c.K ≤ (9/8:ℝ) → eval c.raw FX.energy7 ≤ 0 →
     0 ≤ eval c.raw FX.energy7)
   (hlarge : ∀ n:ℕ,9 ≤ n → ∀ d:Data n,
     0 ≤ eval (FG.values d) FX.bernstein) :
   MonotoneOn (Fi.threshold Good) (Set.Ici 1) ∧
     Filter.Tendsto (Fi.threshold Good) Filter.atTop (nhds 2):=
 Zbn (Z4m hseven hlarge)
end F0
namespace F8
open FV FP FQ
abbrev Z1i {n:ℕ} (c:Data n) (i:Fin 7) :
   eval (FG.values c) (FX.coefficients.getD i.val [])=
     eval c.raw (FX.coefficients.getD i.val []):=by
 apply Z33 _ _ 29 _ ?_ (FX.Z1j i)
 intro j hj
 exact FG.values_raw c j (by omega)
abbrev Zm {n:ℕ} (c:Data n) :
   eval (FG.values c) FX.bernstein=
     (∑ i:Fin 7,F4.B6 i (9/(n:ℝ))*
       eval c.raw (FX.coefficients.getD i.val []))+(c.K+c.Y^2)/1000:=by
 rw [FX.Zl]
 rw [FX.Zk,eval_add,Z2x]
 simp only [List.map_map,Function.comp_def,eval_mul,eval_scale,
   FK.Z3e,Z3n,eval_const,eval_var,
   FG.Zcf]
 have h0:=Z1i c (⟨0,by decide⟩:Fin 7)
 have h1:=Z1i c (⟨1,by decide⟩:Fin 7)
 have h2:=Z1i c (⟨2,by decide⟩:Fin 7)
 have h3:=Z1i c (⟨3,by decide⟩:Fin 7)
 have h4:=Z1i c (⟨4,by decide⟩:Fin 7)
 have h5:=Z1i c (⟨5,by decide⟩:Fin 7)
 have h6:=Z1i c (⟨6,by decide⟩:Fin 7)
 have hv0:FG.values c 0=c.K:=by rw [FG.values_raw c 0 (by norm_num),c.raw_K]
 have hv2:FG.values c 2=c.Y:=by rw [FG.values_raw c 2 (by norm_num),c.raw_Y]
 norm_num only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
   List.sum_append,List.sum_cons,List.sum_nil,Fin.sum_univ_succ,Fin.sum_univ_zero,
   F4.B6,Nat.choose,Fin.val_zero,Fin.val_succ,add_zero,zero_add,
   pow_zero,pow_one,Rat.cast_natCast,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at h0 h1 h2 h3 h4 h5 h6 ⊢
 rw [h0,h1,h2,h3,h4,h5,h6]
 simp only [eval_scale,eval_add,eval_var,FK.Z3e,hv0,hv2]
 norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
 ring
end F8
namespace F9
open FV FP FQ FD FE
noncomputable def Zah:Zhr:=sumTerms (9/8) FX.energy7 templates
 (Zag (9/8)) directions sevenTerms
noncomputable def Zai:Zhr:=residual FX.energy7
 [fixed 7 Zah,scale (1/1000) (varCode 0)]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev energyEven:FY.evenCode FX.energy7=FX.energy7:=by
 decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev sevenCheck:ResidualOK Zai:=by decide +kernel
abbrev seven (c:Data 7) (hκ:c.K ≤ (9/8:ℝ))
   (hE:eval c.raw FX.energy7 ≤ 0):0 ≤ eval c.raw FX.energy7:=by
 have havg:=Z35 c FX.energy7
 rw [energyEven] at havg
 have hER:eval c.reflection.raw FX.energy7 ≤ 0:=by linarith
 have hp:=Zb6 c (9/8) FX.energy7 templates (Zag (9/8))
   directions hκ hE hER sevenTerms
 exact Zak c FX.energy7 Zah hp sevenCheck
noncomputable def Z9c:Fin 7 → List Term:=
 ![Zbu,Zbw,Zby,Zc0,Zc2,Zc4,Zc6]
noncomputable def classTerms:Fin 6 → List Term:=
 ![Zbv,Zbx,Zbz,Zc1,Zc3,Zc5]
noncomputable def Z93 (i:Fin 7):Zhr:=sumTerms (3/2) [] templates (Zc7 (3/2)) directions (Z9c i)
noncomputable def classActual (i:Fin 6):Zhr:=sumTerms (3/2) [] templates (Zc7 (3/2)) directions (classTerms i)
noncomputable def regular (i:Fin 7):Zhr:=fixed 9 (Z93 i)
noncomputable def endpoints (i:Fin 6):Zhr:=Z1g (classActual i)
noncomputable def lefts (i:Fin 6):Zhr:=classLeft (classActual i)
noncomputable def Zx (f:Fin 7 → Zhr) (g h:Fin 6 → Zhr):Fin 7 → List Zhr:=
 ![[f 0,scale 6 (h 0)],
   [f 1,g 0,scale (5/2) (h 1)],
   [f 2,g 1,scale (4/3) (h 2)],
   [f 3,g 2,scale (3/4) (h 3)],
   [f 4,g 3,scale (2/5) (h 4)],
   [f 5,g 4,scale (1/6) (h 5)],
   [f 6,g 5]]
abbrev Z30 (v:ℕ → ℝ) (f:Fin 7 → Zhr) (g h:Fin 6 → Zhr) (i:Fin 7) :
   ((Zx f g h i).map (eval v)).sum=
     F4.carried (fun j=>eval v (f j)) (fun j=>eval v (g j))
       (fun j=>eval v (h j)) i:=by
 fin_cases i <;> norm_num [Zx,F4.carried,eval_scale] <;> ring
noncomputable def residuals (i:Fin 7):Zhr:=residual (FX.coefficients.getD i.val [])
 (Zx regular endpoints lefts i)
abbrev Z94 {n:ℕ} (c:Data n) (i:Fin 7) :
   0 ≤ eval c.raw (Z93 i):=
 Zb6 c (3/2) [] templates (Zc7 (3/2)) directions c.minor
   (by simp) (by simp) (Z9c i)
abbrev Z19 {n:ℕ} (c:Data n) (i:Fin 6) :
   0 ≤ eval c.raw (classActual i):=
 Zb6 c (3/2) [] templates (Zc7 (3/2)) directions c.minor
   (by simp) (by simp) (classTerms i)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z95:difference (Z93 0) (regular 0)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z96:difference (Z93 1) (regular 1)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z97:difference (Z93 2) (regular 2)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z98:difference (Z93 3) (regular 3)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z99:difference (Z93 4) (regular 4)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z9a:difference (Z93 5) (regular 5)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z9b:difference (Z93 6) (regular 6)=[]:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z1a:AffineOK (classActual 0):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z1b:AffineOK (classActual 1):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z1c:AffineOK (classActual 2):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z1d:AffineOK (classActual 3):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z1e:AffineOK (classActual 4):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z1f:AffineOK (classActual 5):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z9j:ResidualOK (residuals 0):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z9k:ResidualOK (residuals 1):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z9l:ResidualOK (residuals 2):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z9m:ResidualOK (residuals 3):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z9n:ResidualOK (residuals 4):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z9o:ResidualOK (residuals 5):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Z9p:ResidualOK (residuals 6):=by decide +kernel
abbrev regularFree (i:Fin 7):difference (Z93 i) (regular i)=[]:=by
 fin_cases i
 · exact Z95
 · exact Z96
 · exact Z97
 · exact Z98
 · exact Z99
 · exact Z9a
 · exact Z9b
abbrev classAffine (i:Fin 6):AffineOK (classActual i):=by
 fin_cases i
 · exact Z1a
 · exact Z1b
 · exact Z1c
 · exact Z1d
 · exact Z1e
 · exact Z1f
abbrev Z9i (i:Fin 7):ResidualOK (residuals i):=by
 fin_cases i
 · exact Z9j
 · exact Z9k
 · exact Z9l
 · exact Z9m
 · exact Z9n
 · exact Z9o
 · exact Z9p
abbrev large {n:ℕ} (hn:9 ≤ n) (c:Data n) :
   0 ≤ eval (FG.values c) FX.bernstein:=by
 let z:ℝ:=9/(n:ℝ)
 have hnr:(9:ℝ) ≤ n:=by exact_mod_cast hn
 have hn0:(0:ℝ) < n:=by linarith
 have hz:0 ≤ z:=by dsimp [z]; positivity
 have hz1:z ≤ 1:=by dsimp [z]; exact (div_le_one hn0).mpr hnr
 have hNz:c.raw 29*z=9:=by
   change (n:ℝ)*(9/(n:ℝ))=9
   field_simp [hn0.ne']
 let f:Fin 7 → ℝ:=fun i=>eval c.raw (regular i)
 let g:Fin 6 → ℝ:=fun i=>eval c.raw (endpoints i)
 let h:Fin 6 → ℝ:=fun i=>eval c.raw (lefts i)
 let R:Fin 7 → ℝ:=fun i=>eval c.raw (residuals i)
 let P:Fin 7 → ℝ:=fun i=>eval c.raw (FX.coefficients.getD i.val [])
 have hf : ∀ i,0 ≤ f i:=fun i=>
   Z4d c (Z93 i) (Z94 c i) (regularFree i)
 have hgh : ∀ i,0 ≤ z*g i+(1-z)*h i:=fun i=>
   Z9 c (classActual i) (Z19 c i) (classAffine i) z hz hNz
 have hR : ∀ i,-(c.K/1250) ≤ R i:=fun i=>
   (abs_le.mp (Z9q c (residuals i) (Z9i i))).1
 have hP : ∀ i,P i=F4.carried f g h i+R i:=by
   intro i
   have he:=Z9s c.raw (FX.coefficients.getD i.val [])
     (Zx regular endpoints lefts i)
   rw [Z30] at he
   exact he
 have hglue:=F4.glue_lower P f g h R (c.K/1250) hz hz1 hf hgh hR hP
 change -(c.K/1250) ≤ ∑ i:Fin 7,F4.B6 i (9/(n:ℝ))*
   eval c.raw (FX.coefficients.getD i.val []) at hglue
 rw [F8.Zm]
 nlinarith only [hglue,c.Z2,sq_nonneg c.Y]
end F9
namespace F0
noncomputable def Z9f (k:ℕ):Configuration (k+k+1):=
 fun i c=>if c=(if i.val ≤ k then 0 else 1) then 1 else 0
abbrev axis0_apply (c:Fin 2):axis0 c=(if c=0 then 1 else 0):=by
 fin_cases c <;> rfl
abbrev axis1_apply (c:Fin 2):axis1 c=(if c=1 then 1 else 0):=by
 fin_cases c <;> rfl
abbrev Z9g (k:ℕ):Z9f k=clusters k axis0 axis0 axis1:=by
 funext i c
 refine Fin.cases ?_ (fun j=> ?_) i
 · simpa only [Z9f,Fin.val_zero,Nat.zero_le,if_true,clusters,Fin.cons_zero]
     using (axis0_apply c).symm
 · refine Fin.addCases (fun a=> ?_) (fun b=> ?_) j
   · have ha:a.val+1 ≤ k:=by omega
     simpa only [Z9f,Fin.val_succ,Fin.val_castAdd,ha,if_true,
       clusters,Fin.cons_succ,Fin.append_left] using (axis0_apply c).symm
   · have hb : ¬k+b.val+1 ≤ k:=by omega
     simpa only [Z9f,Fin.val_succ,Fin.val_natAdd,hb,if_false,
       clusters,Fin.cons_succ,Fin.append_right] using (axis1_apply c).symm
abbrev Z9h (k:ℕ) {p:ℝ} (hp:0<p) :
   potential p (Z9f k)=2*(k:ℝ)^2:=by
 rw [Z9g]
 exact Zi k hp
end F0
namespace FZ
open F0 FV FQ
abbrev Zaz (k:ℕ) {p:ℝ} (hp:0<p) :
   OMA.S_arxiv_2212_04444.framePotential p (OMA.S_arxiv_2212_04444.repeatedAxes k)=2*(k:ℝ)^2:=by
 let E:ℕ → ℝ:=fun N=>F0.potential p
   (fun (i:Fin N) (c:Fin 2)=>if c=(if i.val ≤ k then 0 else 1) then 1 else 0)
 change E (2*k+1)=2*(k:ℝ)^2
 rw [show 2*k+1=k+k+1 by omega]
 exact F0.Z9h k hp
abbrev Z4i (k:ℕ) {p:ℝ} (hp:0<p):Good k p ↔
   ∀ X:OMA.S_arxiv_2212_04444.Configuration (2*k+1),
     OMA.S_arxiv_2212_04444.UnitConfiguration X →
     OMA.S_arxiv_2212_04444.framePotential p (OMA.S_arxiv_2212_04444.repeatedAxes k) ≤
       OMA.S_arxiv_2212_04444.framePotential p X:=by
 rw [Zaz k hp]
 let G:ℕ → Prop:=fun N=> ∀ X:F0.Configuration N,
   F0.unit X → 2*(k:ℝ)^2 ≤ F0.potential p X
 change G (k+k+1) ↔ G (2*k+1)
 rw [show 2*k+1=k+k+1 by omega]
abbrev Zbg (k:ℕ) :
   Fi.threshold Good k=OMA.S_arxiv_2212_04444.transition k:=by
 unfold Fi.threshold Fi.pfx OMA.S_arxiv_2212_04444.transition
 congr 1
 ext q
 constructor
 · intro h p hp hpq
   exact (Z4i k hp).mp (h p hp hpq)
 · intro h p hp hpq
   exact (Z4i k hp).mpr (h p hp hpq)
abbrev Zba
   (hseven : ∀ c:Data 7,c.K ≤ (9/8:ℝ) → eval c.raw FX.energy7 ≤ 0 →
     0 ≤ eval c.raw FX.energy7)
   (hlarge : ∀ n:ℕ,9 ≤ n → ∀ d:Data n,
     0 ≤ eval (FG.values d) FX.bernstein) :
   type_of% @OMA.S_arxiv_2212_04444.main:=by
 have h:=F0.Zbm hseven hlarge
 have he:Fi.threshold Good=OMA.S_arxiv_2212_04444.transition:=
   funext Zbg
 rw [he] at h
 exact h
end FZ
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_04444.main := by
 exact FZ.Zba F9.seven (fun n hn d => F9.large hn d)
end
