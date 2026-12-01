import OMAStatements.S_arxiv_2212_04444
noncomputable section
namespace F31
abbrev Code := List (List ℕ × ℚ)
noncomputable def eval (v : ℕ → ℝ) (p : Code) : ℝ :=
  (p.map fun t => (t.2:ℝ)*(t.1.map v).prod).sum
@[simp] lemma eval_nil (v : ℕ → ℝ) : eval v []=0 := rfl
@[simp] lemma eval_cons (v : ℕ → ℝ) (a : List ℕ × ℚ) (p : Code) :
    eval v (a::p)=(a.2:ℝ)*(a.1.map v).prod+eval v p := rfl
@[simp] lemma eval_append (v : ℕ → ℝ) (p q : Code) :
    eval v (p++q)=eval v p+eval v q := by simp [eval]
noncomputable def encode (xs : List ℕ) : ℕ := xs.foldr (fun i n => i+1+64*n) 0
noncomputable def merge : ℕ → Code → Code → Code
  | 0,p,q => p++q
  | _+1,[],q => q
  | _+1,p,[] => p
  | fuel+1,a::p,b::q =>
      if a.1=b.1 then (a.1,a.2+b.2)::merge fuel p q
      else if encode a.1<encode b.1 then a::merge fuel p (b::q)
      else b::merge fuel (a::p) q
def eval_merge (v : ℕ → ℝ) (fuel : ℕ) (p q : Code) :
    eval v (merge fuel p q)=eval v p+eval v q := by
  induction fuel generalizing p q with
  | zero => simp [merge]
  | succ fuel ih =>
    cases p with
    | nil => simp [merge]
    | cons a p =>
      cases q with
      | nil => simp [merge]
      | cons b q =>
        by_cases heq : a.1=b.1
        · simp only [merge,heq,if_true,eval_cons,ih,Rat.cast_add]
          ring
        · by_cases hlt : encode a.1<encode b.1
          · simp only [merge,heq,hlt,if_false,if_true,eval_cons,ih]
            ring
          · simp only [merge,heq,hlt,if_false,eval_cons,ih]
            ring
noncomputable def add (p q : Code) : Code := merge (p.length+q.length) p q
def eval_add (v : ℕ → ℝ) (p q : Code) :
    eval v (add p q)=eval v p+eval v q := eval_merge v _ p q
noncomputable def scale (c : ℚ) (p : Code) : Code := p.map fun t => (t.1,c*t.2)
def eval_scale (v : ℕ → ℝ) (c : ℚ) (p : Code) :
    eval v (scale c p)=(c:ℝ)*eval v p := by
  induction p with
  | nil => simp [scale]
  | cons a p ih =>
    simp only [scale] at ih
    simp only [scale,List.map_cons,eval_cons,ih,Rat.cast_mul]
    ring
noncomputable def subCode (p q : Code) : Code := add p (scale (-1) q)
def zZ3n (v : ℕ → ℝ) (p q : Code) :
    eval v (subCode p q)=eval v p-eval v q := by
  rw [subCode,eval_add,eval_scale]
  norm_num
  ring
noncomputable def trim : Code → Code
  | [] => []
  | a::p => if a.2=0 then trim p else a::trim p
def eval_trim (v : ℕ → ℝ) (p : Code) : eval v (trim p)=eval v p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    by_cases h : a.2=0
    · simp only [trim,h,if_true,eval_cons,Rat.cast_zero,zero_mul,zero_add,ih]
    · simp only [trim,h,if_false,eval_cons,ih]
def eval_fold (v : ℕ → ℝ) (ps : List Code) (acc : Code) :
    eval v (ps.foldl add acc)=eval v acc+(ps.map (eval v)).sum := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons,ih,eval_add,List.map_cons,List.sum_cons]
    ring
end F31
namespace F31
noncomputable def pairCodes : List Code → List Code
  | [] => []
  | [p] => [p]
  | p::q::ps => add p q::pairCodes ps
def zZ3d (v : ℕ → ℝ) : ∀ ps : List Code,
    ((pairCodes ps).map (eval v)).sum=(ps.map (eval v)).sum
  | [] => by simp [pairCodes]
  | [p] => by simp [pairCodes]
  | p::q::ps => by
    simp only [pairCodes,List.map_cons,List.sum_cons,eval_add,zZ3d v ps]
    ring
noncomputable def treeSum : ℕ → List Code → Code
  | 0,ps => ps.foldl add []
  | _+1,[] => []
  | _+1,[p] => p
  | fuel+1,p::q::ps => treeSum fuel (pairCodes (p::q::ps))
def zZ3q (v : ℕ → ℝ) (fuel : ℕ) (ps : List Code) :
    eval v (treeSum fuel ps)=(ps.map (eval v)).sum := by
  induction fuel generalizing ps with
  | zero => simp [treeSum,eval_fold]
  | succ fuel ih =>
    cases ps with
    | nil => simp [treeSum]
    | cons p ps =>
      cases ps with
      | nil => simp [treeSum]
      | cons q ps =>
        rw [treeSum,ih,zZ3d]
noncomputable def zZj (ps : List Code) : Code := trim (treeSum ps.length ps)
def zZ2x (v : ℕ → ℝ) (ps : List Code) :
    eval v (zZj ps)=(ps.map (eval v)).sum := by
  rw [zZj,eval_trim,zZ3q]
end F31
namespace F31
noncomputable def monomMerge : ℕ → List ℕ → List ℕ → List ℕ
  | 0,a,b => a++b
  | _+1,[],b => b
  | _+1,a,[] => a
  | fuel+1,a::as,b::bs =>
      if a ≤ b then a::monomMerge fuel as (b::bs)
      else b::monomMerge fuel (a::as) bs
def zZcc (v : ℕ → ℝ) (fuel : ℕ) (a b : List ℕ) :
    ((monomMerge fuel a b).map v).prod=(a.map v).prod*(b.map v).prod := by
  induction fuel generalizing a b with
  | zero => simp [monomMerge]
  | succ fuel ih =>
    cases a with
    | nil => simp [monomMerge]
    | cons a as =>
      cases b with
      | nil => simp [monomMerge]
      | cons b bs =>
        by_cases h : a ≤ b
        · simp only [monomMerge,h,if_true,List.map_cons,List.prod_cons,ih]
          ring
        · simp only [monomMerge,h,if_false,List.map_cons,List.prod_cons,ih]
          ring
noncomputable def monomMul (a b : List ℕ) : List ℕ := monomMerge (a.length+b.length) a b
def zZcd (v : ℕ → ℝ) (a b : List ℕ) :
    ((monomMul a b).map v).prod=(a.map v).prod*(b.map v).prod :=
  zZcc v _ a b
noncomputable def rowProducts (a : List ℕ × ℚ) (q : Code) : List Code :=
  q.map fun b => [(monomMul a.1 b.1,a.2*b.2)]
def zZ3l (v : ℕ → ℝ) (a : List ℕ × ℚ) (q : Code) :
    ((rowProducts a q).map (eval v)).sum=
      ((a.2:ℝ)*(a.1.map v).prod)*eval v q := by
  induction q with
  | nil => simp [rowProducts]
  | cons b q ih =>
    change eval v [(monomMul a.1 b.1,a.2*b.2)]+
      ((rowProducts a q).map (eval v)).sum=
      ((a.2:ℝ)*(a.1.map v).prod)*((b.2:ℝ)*(b.1.map v).prod+eval v q)
    rw [ih]
    simp only [eval_cons,eval_nil,add_zero,Rat.cast_mul,zZcd]
    ring
noncomputable def rawProducts : Code → Code → List Code
  | [],_ => []
  | a::p,q => rowProducts a q++rawProducts p q
def zZ3g (v : ℕ → ℝ) (p q : Code) :
    ((rawProducts p q).map (eval v)).sum=eval v p*eval v q := by
  induction p with
  | nil => simp [rawProducts]
  | cons a p ih =>
    simp only [rawProducts,List.map_append,List.sum_append,zZ3l,ih,eval_cons]
    ring
noncomputable def mul (p q : Code) : Code := zZj (rawProducts p q)
def eval_mul (v : ℕ → ℝ) (p q : Code) :
    eval v (mul p q)=eval v p*eval v q := by
  rw [mul,zZ2x,zZ3g]
end F31
namespace F31
open scoped BigOperators
noncomputable def gramCode {n r : ℕ} (R : Fin n → Fin r → ℤ) (M : Fin n → Fin n → Code) : Code :=
  zZj ((List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
    if (∑ k,R i k*R j k : ℤ)=0 then [] else
      scale ((∑ k,R i k*R j k : ℤ):ℚ) (M i j)).flatten)
def zZ37 {n r : ℕ} (v : ℕ → ℝ)
    (R : Fin n → Fin r → ℤ) (M : Fin n → Fin n → Code) :
    eval v (gramCode R M)=
      ∑ i,∑ j,(∑ k,(R i k:ℝ)*(R j k:ℝ))*eval v (M i j) := by
  have hskip (a : ℤ) (p : Code) :
      eval v (if a=0 then [] else scale (a:ℚ) p)=(a:ℝ)*eval v p := by
    by_cases h : a=0 <;> simp [h,eval_scale]
  simp only [gramCode,zZ2x,List.map_flatten,List.sum_flatten,
    List.map_ofFn,List.sum_ofFn,Function.comp_apply,hskip]
  push_cast <;> rfl
def zZ4o {n r : ℕ} (v : ℕ → ℝ)
    (R : Fin n → Fin r → ℤ) (M : Fin n → Fin n → Code)
    (hM : ∀ a : Fin n → ℝ,0 ≤ ∑ i,∑ j,a i*a j*eval v (M i j)) :
    0 ≤ eval v (gramCode R M) := by
  rw [zZ37]
  simp_rw [Finset.sum_mul]
  have heq : (∑ i : Fin n,∑ j : Fin n,∑ k : Fin r,
      (R i k:ℝ)*(R j k:ℝ)*eval v (M i j)) =
      ∑ k : Fin r,∑ i : Fin n,∑ j : Fin n,
      (R i k:ℝ)*(R j k:ℝ)*eval v (M i j) := by
    calc
      _ = ∑ i : Fin n,∑ k : Fin r,∑ j : Fin n,
          (R i k:ℝ)*(R j k:ℝ)*eval v (M i j) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [heq]
  exact Finset.sum_nonneg (fun k _ => hM (fun i => (R i k:ℝ)))
end F31
open scoped BigOperators
namespace F27
noncomputable def energy {n : ℕ} (s : ℝ) (x : Fin n → ℝ) : ℝ :=
  (s+∑ i,x i)^2+∑ i,(1-(x i)^2)
def zZ9x (n : ℕ) : ∀ (s : ℝ) (x : Fin n → ℝ),
    (∀ i,-1 ≤ x i ∧ x i ≤ 1) →
    ∃ v : Fin n → ℝ,(∀ i,v i = -1 ∨ v i = 1) ∧ energy s v ≤ energy s x := by
  induction n with
  | zero =>
    intro s x hx
    exact ⟨x,fun i => Fin.elim0 i,le_rfl⟩
  | succ n ih =>
    intro s x hx
    let y : Fin n → ℝ := fun i => x i.succ
    let T : ℝ := s+∑ i,y i
    by_cases hT : 0 ≤ T
    · obtain ⟨v,hv,hvle⟩ := ih (s-1) y (fun i => hx i.succ)
      refine ⟨Fin.cons (-1) v,?_,?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simpa only [Fin.cons_succ] using hv j
      · have hm : 0 ≤ 2*T*(x 0+1) :=
          mul_nonneg (by linarith) (by linarith [(hx 0).1])
        have hhead : energy (s-1) y ≤ energy s x := by
          unfold energy
          rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
          change (s-1+∑ i,y i)^2+∑ i,(1-(y i)^2) ≤
            (s+(x 0+∑ i,y i))^2+(1-(x 0)^2+∑ i,(1-(y i)^2))
          dsimp [T] at hm
          nlinarith
        have hround : energy s (Fin.cons (-1) v) = energy (s-1) v := by
          simp only [energy,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
          ring
        rw [hround]
        exact hvle.trans hhead
    · obtain ⟨v,hv,hvle⟩ := ih (s+1) y (fun i => hx i.succ)
      refine ⟨Fin.cons 1 v,?_,?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simpa only [Fin.cons_succ] using hv j
      · have hm : 0 ≤ 2*(-T)*(1-x 0) :=
          mul_nonneg (by linarith) (by linarith [(hx 0).2])
        have hhead : energy (s+1) y ≤ energy s x := by
          unfold energy
          rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
          change (s+1+∑ i,y i)^2+∑ i,(1-(y i)^2) ≤
            (s+(x 0+∑ i,y i))^2+(1-(x 0)^2+∑ i,(1-(y i)^2))
          dsimp [T] at hm
          nlinarith
        have hround : energy s (Fin.cons 1 v) = energy (s+1) v := by
          simp only [energy,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
          ring
        rw [hround]
        exact hvle.trans hhead
def zZch {n : ℕ} (hn : Odd n) (v : Fin n → ℝ)
    (hv : ∀ i,v i = -1 ∨ v i = 1) : 1 ≤ energy 0 v := by
  classical
  let S := Finset.univ.filter (fun i : Fin n => v i = 1)
  have hpoint (i : Fin n) : v i = 2*(if v i = 1 then (1 : ℝ) else 0)-1 := by
    rcases hv i with h | h <;> norm_num [h]
  have hsum : ∑ i,v i = 2*(S.card : ℝ)-(n : ℝ) := by
    calc
      ∑ i,v i = ∑ i,(2*(if v i = 1 then (1 : ℝ) else 0)-1) :=
        Finset.sum_congr rfl (fun i _ => hpoint i)
      _ = 2*(∑ i,(if v i = 1 then (1 : ℝ) else 0))-(n : ℝ) := by
        rw [Finset.sum_sub_distrib,← Finset.mul_sum]
        simp
      _ = 2*(S.card : ℝ)-(n : ℝ) := by
        simp [Finset.sum_ite,S]
  have hneq : (2*(S.card : ℤ)-(n : ℤ)) ≠ 0 := by
    rcases hn with ⟨k,hk⟩
    omega
  have hInt : (1 : ℤ) ≤ (2*(S.card : ℤ)-(n : ℤ))^2 := by
    have hcases : 2*(S.card : ℤ)-(n : ℤ) ≤ -1 ∨ 1 ≤ 2*(S.card : ℤ)-(n : ℤ) := by omega
    rcases hcases with h | h <;> nlinarith
  have hReal : (1 : ℝ) ≤ (2*(S.card : ℝ)-(n : ℝ))^2 := by exact_mod_cast hInt
  have hzero : (∑ i,(1-(v i)^2)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rcases hv i with h | h <;> norm_num [h]
  simpa only [energy,zero_add,hzero,add_zero,hsum] using hReal
def zZ6q {n : ℕ} (hn : Odd n) (x : Fin n → ℝ)
    (hx : ∀ i,-1 ≤ x i ∧ x i ≤ 1) :
    1 ≤ (∑ i,x i)^2+∑ i,(1-(x i)^2) := by
  obtain ⟨v,hv,h⟩ := zZ9x n 0 x hx
  simpa only [energy,zero_add] using (zZch hn v hv).trans h
end F27
namespace F26
open scoped BigOperators
structure Data (n : ℕ) where
  x : Fin n → ℝ
  y : Fin n → ℝ
  sigma : Fin n → ℝ
  circle : ∀ i,(x i)^2+(y i)^2=1
  signs : ∀ i,sigma i = -1 ∨ sigma i=1
  alignment : ∀ i,0 ≤ sigma i*x i
  population : ∑ i,sigma i=1
  centered : ∑ i,x i*y i=0
  odd : Odd n
  first : (∑ i,x i)^2+(∑ i,y i)^2 ≤ 1
  minor : ∑ i,(y i)^2 ≤ 3/2
namespace Data
variable {n : ℕ} (c : Data n)
noncomputable def K : ℝ := ∑ i,(c.y i)^2
noncomputable def X : ℝ := ∑ i,c.x i
noncomputable def Y : ℝ := ∑ i,c.y i
noncomputable def u (i : Fin n) : ℝ := c.sigma i-c.x i
def zZ2 : 0 ≤ c.K := Finset.sum_nonneg (fun i _ => sq_nonneg _)
def K_le : c.K ≤ 3/2 := c.minor
def zZ7l (i : Fin n) : -1 ≤ c.x i ∧ c.x i ≤ 1 := by
  constructor <;> nlinarith [c.circle i,sq_nonneg (c.y i),
    sq_nonneg (c.x i-1),sq_nonneg (c.x i+1)]
def zZ7m (i : Fin n) : -1 ≤ c.y i ∧ c.y i ≤ 1 := by
  constructor <;> nlinarith [c.circle i,sq_nonneg (c.x i),
    sq_nonneg (c.y i-1),sq_nonneg (c.y i+1)]
def abs_x (i : Fin n) : |c.x i| ≤ 1 := abs_le.mpr (c.zZ7l i)
def abs_y (i : Fin n) : |c.y i| ≤ 1 := abs_le.mpr (c.zZ7m i)
def abs_X : |c.X| ≤ 1 := by
  have h:=c.first
  change c.X^2+c.Y^2 ≤ 1 at h
  nlinarith [sq_abs c.X,sq_nonneg c.Y,sq_nonneg (|c.X|-1)]
def abs_Y : |c.Y| ≤ 1 := by
  have h:=c.first
  change c.X^2+c.Y^2 ≤ 1 at h
  nlinarith [sq_abs c.Y,sq_nonneg c.X,sq_nonneg (|c.Y|-1)]
def Y_square_le : c.Y^2 ≤ c.K := by
  have h:=F27.zZ6q c.odd c.x c.zZ7l
  have hf:=c.first
  change c.X^2+c.Y^2 ≤ 1 at hf
  change 1 ≤ c.X^2+∑ i,(1-(c.x i)^2) at h
  have hsum : (∑ i,(1-(c.x i)^2))=c.K := by
    apply Finset.sum_congr rfl
    intro i hi
    nlinarith [c.circle i]
  rw [hsum] at h
  linarith
def zZ9z (i : Fin n) : |c.u i| ≤ (c.y i)^2 := by
  have hx:=c.zZ7l i
  have ha:=c.alignment i
  rcases c.signs i with hs | hs
  · have hn : c.x i ≤ 0 := by rw [hs] at ha; linarith
    have hp : 0 ≤ (-c.x i)*(1+c.x i) :=
      mul_nonneg (by linarith) (by linarith [hx.1])
    dsimp [u]
    rw [hs,abs_of_nonpos (by linarith [hx.1] : -1-c.x i ≤ 0)]
    nlinarith [c.circle i]
  · have hn : 0 ≤ c.x i := by rw [hs] at ha; simpa using ha
    have hp : 0 ≤ c.x i*(1-c.x i) :=
      mul_nonneg hn (by linarith [hx.2])
    dsimp [u]
    rw [hs,abs_of_nonneg (by linarith [hx.2] : 0 ≤ 1-c.x i)]
    nlinarith [c.circle i]
def zZa1 (i : Fin n) :
    (c.u i)^2=(c.y i)^2-2*c.x i*c.u i := by
  rcases c.signs i with hs | hs <;> dsimp [u] <;> rw [hs] <;> nlinarith [c.circle i]
def zZd4 (i : Fin n) : 0 ≤ c.x i*c.u i := by
  have hx:=c.zZ7l i
  have ha:=c.alignment i
  rcases c.signs i with hs | hs
  · have hn : c.x i ≤ 0 := by rw [hs] at ha; linarith
    dsimp [u];rw [hs]
    exact mul_nonneg_of_nonpos_of_nonpos hn (by linarith [hx.1])
  · have hn : 0 ≤ c.x i := by rw [hs] at ha;simpa using ha
    dsimp [u];rw [hs]
    exact mul_nonneg hn (by linarith [hx.2])
def sum_u : (∑ i,c.u i)=1-c.X := by
  simp only [u,Finset.sum_sub_distrib,c.population,X]
def zZ8 (f : Fin n → ℝ) (hf : ∀ i,|f i| ≤ (c.y i)^2) :
    |∑ i,f i| ≤ c.K := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hf i))
def zZ7i (a b : ℕ) (hb : 2 ≤ b) (i : Fin n) :
    |(c.x i)^a*(c.y i)^b| ≤ (c.y i)^2 := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hb
  have hp : |c.x i|^a ≤ 1 := pow_le_one₀ (abs_nonneg _) (c.abs_x i)
  have hq : |c.y i|^d ≤ 1 := pow_le_one₀ (abs_nonneg _) (c.abs_y i)
  calc
    |(c.x i)^a*(c.y i)^(2+d)|=|c.x i|^a*(c.y i)^2*|c.y i|^d := by
      rw [abs_mul,abs_pow,abs_pow,pow_add,sq_abs]
      ring
    _ ≤ 1*(c.y i)^2*1 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) hq
        (pow_nonneg (abs_nonneg _) _) (by positivity)
    _ = (c.y i)^2 := by ring
def zZ66 (a b : ℕ) (hb : 2 ≤ b) :
    |∑ i,(c.x i)^a*(c.y i)^b| ≤ c.K :=
  c.zZ8 _ (c.zZ7i a b hb)
def zZ7k (a b : ℕ) (i : Fin n) :
    |(c.x i)^a*(c.y i)^b*c.u i| ≤ (c.y i)^2 := by
  have hp : |c.x i|^a ≤ 1 := pow_le_one₀ (abs_nonneg _) (c.abs_x i)
  have hq : |c.y i|^b ≤ 1 := pow_le_one₀ (abs_nonneg _) (c.abs_y i)
  rw [abs_mul,abs_mul,abs_pow,abs_pow]
  calc
    |c.x i|^a*|c.y i|^b*|c.u i| ≤ (1*1)*(c.y i)^2 :=
      mul_le_mul (mul_le_mul hp hq (pow_nonneg (abs_nonneg _) _) (by norm_num))
        (c.zZ9z i) (abs_nonneg _) (by norm_num)
    _ = (c.y i)^2 := by ring
def zZa0 (a b : ℕ) :
    |∑ i,(c.x i)^a*(c.y i)^b*c.u i| ≤ c.K :=
  c.zZ8 _ (c.zZ7k a b)
end Data
export Data (K X Y u zZ2 K_le zZ7l zZ7m abs_x abs_y abs_X abs_Y Y_square_le zZ9z zZa1 zZd4 sum_u zZ8 zZ7i zZ66 zZ7k zZa0)
end F26
namespace F29
def zZ22 {a b : ℝ} (h : a^2+b^2=1) :
    (a^2-b^2)^2+(2*a*b)^2=1 := by
  have hid : (a^2-b^2)^2+(2*a*b)^2=(a^2+b^2)^2 := by ring
  rw [hid,h]
  norm_num
def doubled_dot {a b c d : ℝ} (hab : a^2+b^2=1) (hcd : c^2+d^2=1) :
    (a^2-b^2)*(c^2-d^2)+(2*a*b)*(2*c*d)=2*(a*c+b*d)^2-1 := by
  have hid : (a^2-b^2)*(c^2-d^2)+(2*a*b)*(2*c*d)=
      2*(a*c+b*d)^2-(a^2+b^2)*(c^2+d^2) := by ring
  rw [hid,hab,hcd]
  ring
def zZ1z {a b c d : ℝ} (hab : a^2+b^2=1) (hcd : c^2+d^2=1) :
    |a*c+b*d| ≤ 1 := by
  have hc : (a*c+b*d)^2 ≤ 1 := by
    have hid : (a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2=(a*d-b*c)^2 := by ring
    rw [hab,hcd] at hid
    nlinarith [sq_nonneg (a*d-b*c)]
  nlinarith [sq_abs (a*c+b*d),sq_nonneg (|a*c+b*d|-1)]
def zZa3 {a p : ℝ} : (a^2)^(p/2)=|a|^p := by
  rw [←sq_abs a,←Real.rpow_natCast |a| 2,←Real.rpow_mul (abs_nonneg a)]
  congr 1
  ring
open scoped BigOperators
def zZ4s (A : ℂ) :
    ∃ w : ℂ,‖w‖=1 ∧ w^2*A=(‖A‖:ℂ) := by
  let w : ℂ := Complex.exp (((-Complex.arg A/2:ℝ):ℂ)*Complex.I)
  have hw : ‖w‖=1 := Complex.norm_exp_ofReal_mul_I _
  have he : w^2*Complex.exp ((Complex.arg A:ℂ)*Complex.I)=1 := by
    dsimp [w]
    rw [pow_two,←Complex.exp_add,←Complex.exp_add]
    convert Complex.exp_zero using 1 <;> congr 1 <;> push_cast <;> ring
  refine ⟨w,hw,?_⟩
  calc
    w^2*A=w^2*((‖A‖:ℂ)*Complex.exp ((Complex.arg A:ℂ)*Complex.I)) :=
      congrArg (fun z : ℂ => w^2*z) (Complex.norm_mul_exp_arg_mul_I A).symm
    _ = (‖A‖:ℂ)*(w^2*Complex.exp ((Complex.arg A:ℂ)*Complex.I)) := by ring
    _ = (‖A‖:ℂ) := by rw [he,mul_one]
def zZ10 {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i,‖z i‖=1) :
    ∃ w : ℂ,‖w‖=1 ∧
      (∀ i,((w*z i).re)^2+((w*z i).im)^2=1) ∧
      (∑ i,(w*z i).re*(w*z i).im)=0 ∧
      (∑ i,((w*z i).im)^2) ≤ (n:ℝ)/2 := by
  obtain ⟨w,hw,hA⟩:=zZ4s (∑ i,(z i)^2)
  have hs : (∑ i,(w*z i)^2)=((‖∑ i,(z i)^2‖:ℝ):ℂ) := by
    simpa only [mul_pow,←Finset.mul_sum] using hA
  have hc (i : Fin n) : ((w*z i).re)^2+((w*z i).im)^2=1 := by
    have hn : ‖w*z i‖=1 := by rw [norm_mul,hw,hz i,one_mul]
    have he:=Complex.sq_norm (w*z i)
    rw [hn] at he
    simpa only [Complex.normSq_apply,one_pow,pow_two,one_mul] using he.symm
  have him := congrArg Complex.im hs
  have hre := congrArg Complex.re hs
  have himsum : (∑ i,(w*z i)^2).im=∑ i,((w*z i)^2).im :=
    map_sum Complex.imAddGroupHom _ _
  have hresum : (∑ i,(w*z i)^2).re=∑ i,((w*z i)^2).re :=
    map_sum Complex.reAddGroupHom _ _
  have himpoint (a : ℂ) : (a^2).im=2*(a.re*a.im) := by
    simp only [pow_two,Complex.mul_im]
    ring
  have hrepoint (a : ℂ) : (a^2).re=a.re^2-a.im^2 := by
    simp only [pow_two,Complex.mul_re]
  have hcross : (∑ i,(w*z i).re*(w*z i).im)=0 := by
    rw [himsum] at him
    simp only [himpoint,Complex.ofReal_im] at him
    rw [←Finset.mul_sum] at him
    linarith
  have hsum : (∑ i,((w*z i).re)^2)+(∑ i,((w*z i).im)^2)=(n:ℝ) := by
    rw [←Finset.sum_add_distrib]
    simp only [hc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hd : 0 ≤ (∑ i,((w*z i).re)^2)-(∑ i,((w*z i).im)^2) := by
    have he : (∑ i,((w*z i).re)^2)-(∑ i,((w*z i).im)^2)=
        ‖∑ i,(z i)^2‖ := by
      rw [hresum] at hre
      simpa only [hrepoint,Complex.ofReal_re,Finset.sum_sub_distrib] using hre
    rw [he]
    exact norm_nonneg _
  exact ⟨w,hw,hc,hcross,by linarith⟩
def zZ9v (w z q : ℂ) (hw : ‖w‖=1) :
    (w*z).re*(w*q).re+(w*z).im*(w*q).im=z.re*q.re+z.im*q.im := by
  have hn:=Complex.sq_norm w
  rw [hw] at hn
  have hn' : w.re^2+w.im^2=1 := by
    simpa only [Complex.normSq_apply,one_pow,pow_two,one_mul] using hn.symm
  simp only [Complex.mul_re,Complex.mul_im]
  calc
    _ = (w.re^2+w.im^2)*(z.re*q.re+z.im*q.im) := by ring
    _ = z.re*q.re+z.im*q.im := by rw [hn',one_mul]
end F29
namespace F26
open scoped BigOperators
namespace Data
variable {n : ℕ}
noncomputable def moment (c : Data n) (a b d : ℕ) : ℝ :=
  ∑ i,(c.x i)^a*(c.y i)^b*(c.u i)^d
def zZ6a (c : Data n) (a b d : ℕ) :
    c.moment (a+2) b d=c.moment a b d-c.moment a (b+2) d := by
  unfold moment
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = ((c.x i)^2+(c.y i)^2)*(c.x i)^a*(c.y i)^b*(c.u i)^d-
        (c.x i)^a*(c.y i)^(b+2)*(c.u i)^d := by
      simp only [pow_add,pow_two]
      ring
    _ = _ := by rw [c.circle i];ring
def zZ69 (c : Data n) (a b d : ℕ) :
    c.moment a b (d+2)=c.moment a (b+2) d-2*c.moment (a+1) b (d+1) := by
  unfold moment
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show (c.u i)^(d+2)=(c.u i)^d*(c.u i)^2 by rw [pow_add],c.zZa1]
  simp only [pow_add,pow_one,pow_two]
  ring
def zZ6b (c : Data n) (b : ℕ) :
    c.moment 0 (b+2) 0=c.moment 0 b 0-c.moment 2 b 0 := by
  have h:=c.zZ6a 0 b 0
  norm_num only [zero_add] at h
  linarith
def moment_zero (c : Data n) : c.moment 0 0 0=(n:ℝ) := by
  simp [moment]
def zZ67 (c : Data n) : c.moment 1 1 0=0 := by
  simpa only [moment,pow_one,pow_zero,mul_one] using c.centered
def zZ68 (c : Data n) : c.moment 0 0 1=1-c.moment 1 0 0 := by
  simpa only [moment,pow_one,pow_zero,one_mul,mul_one,X] using c.sum_u
noncomputable def raw (c : Data n) : ℕ → ℝ
  | 0 => c.moment 0 2 0
  | 1 => 1-c.moment 1 0 0
  | 2 => c.moment 0 1 0
  | 3 => c.moment 1 2 0
  | 4 => c.moment 0 3 0
  | 5 => c.moment 2 2 0
  | 6 => c.moment 2 4 0
  | 7 => c.moment 2 6 0
  | 8 => c.moment 1 3 0
  | 9 => c.moment 1 5 0
  | 10 => c.moment 1 7 0
  | 11 => c.moment 1 4 0
  | 12 => c.moment 1 6 0
  | 13 => c.moment 0 5 0
  | 14 => c.moment 0 7 0
  | 15 => c.moment 0 1 1
  | 16 => c.moment 0 2 1
  | 17 => c.moment 0 3 1
  | 18 => c.moment 0 4 1
  | 19 => c.moment 0 5 1
  | 20 => c.moment 0 6 1
  | 21 => c.moment 0 7 1
  | 22 => c.moment 1 0 1
  | 23 => c.moment 1 1 1
  | 24 => c.moment 1 2 1
  | 25 => c.moment 1 3 1
  | 26 => c.moment 1 4 1
  | 27 => c.moment 1 5 1
  | 28 => c.moment 1 6 1
  | 29 => n
  | _ => 0
def raw_K (c : Data n) : c.raw 0=c.K := by
  simp only [raw,moment,pow_zero,one_mul,mul_one,K]
def raw_Y (c : Data n) : c.raw 2=c.Y := by
  simp only [raw,moment,pow_zero,pow_one,one_mul,mul_one,Y]
def raw_bound (c : Data n) (i : ℕ) (hi : i<29) (hY : i ≠ 2) :
    |c.raw i| ≤ c.K := by
  have hm (a b : ℕ) (hb : 2 ≤ b) : |c.moment a b 0| ≤ c.K := by
    simpa only [moment,pow_zero,mul_one] using c.zZ66 a b hb
  have hu (a b : ℕ) : |c.moment a b 1| ≤ c.K := by
    simpa only [moment,pow_one] using c.zZa0 a b
  have ht : |1-c.moment 1 0 0| ≤ c.K := by
    rw [←c.zZ68]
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
export Data (moment zZ6a zZ69 zZ6b moment_zero zZ67 zZ68 raw raw_K raw_Y raw_bound)
end F26
namespace F25
open F31 F26
noncomputable def varCode (i : ℕ) : Code := [([i],1)]
noncomputable def constCode (q : ℚ) : Code := [([],q)]
@[simp] lemma eval_var (v : ℕ → ℝ) (i : ℕ) : eval v (varCode i)=v i := by
  simp [varCode,eval]
@[simp] lemma eval_const (v : ℕ → ℝ) (q : ℚ) : eval v (constCode q)=(q:ℝ) := by
  simp [constCode,eval]
noncomputable def baseCode (a b d : ℕ) : Code :=
  match a,d with
  | 0,0 => match b with
    | 0 => varCode 29
    | 1 => varCode 2
    | 2 => varCode 0
    | 3 => varCode 4
    | 4 => add (varCode 0) (scale (-1) (varCode 5))
    | 5 => varCode 13
    | 6 => add (add (varCode 0) (scale (-1) (varCode 5))) (scale (-1) (varCode 6))
    | 7 => varCode 14
    | 8 => add (add (add (varCode 0) (scale (-1) (varCode 5)))
        (scale (-1) (varCode 6))) (scale (-1) (varCode 7))
    | _ => []
  | 1,0 => match b with
    | 0 => add (constCode 1) (scale (-1) (varCode 1))
    | 1 => []
    | 2 => varCode 3
    | 3 => varCode 8
    | 4 => varCode 11
    | 5 => varCode 9
    | 6 => varCode 12
    | 7 => varCode 10
    | _ => []
  | 0,1 => if b=0 then varCode 1 else varCode (14+b)
  | 1,1 => varCode (22+b)
  | _,_ => []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def eval_base {n : ℕ} (c : Data n) (a b d : ℕ)
    (ha : a ≤ 1) (hd : d ≤ 1) (ht : a+b+d ≤ 8) :
    eval c.raw (baseCode a b d)=c.moment a b d := by
  have h4 : c.moment 0 4 0=c.moment 0 2 0-c.moment 2 2 0 := c.zZ6b 2
  have h6 : c.moment 0 6 0=c.moment 0 2 0-c.moment 2 2 0-c.moment 2 4 0 := by
    have h:=c.zZ6b 4
    rw [h4] at h
    exact h
  have h8 : c.moment 0 8 0=c.moment 0 2 0-c.moment 2 2 0-
      c.moment 2 4 0-c.moment 2 6 0 := by
    have h:=c.zZ6b 6
    rw [h6] at h
    exact h
  have hb : b ≤ 8 := by omega
  interval_cases a <;> interval_cases d <;> interval_cases b <;>
    first | omega | (simp [baseCode,eval_add,eval_scale,raw,h4,h6,h8,
      moment_zero,zZ67,zZ68] <;> ring)
noncomputable def reduceCode (a b d : ℕ) : Code :=
  if hd : 2 ≤ d then
    add (reduceCode a (b+2) (d-2)) (scale (-2) (reduceCode (a+1) b (d-1)))
  else if ha : 2 ≤ a then
    add (reduceCode (a-2) b d) (scale (-1) (reduceCode (a-2) (b+2) d))
  else baseCode a b d
termination_by a+2*d
decreasing_by all_goals omega
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def eval_reduce {n : ℕ} (c : Data n) (a b d : ℕ) (ht : a+b+d ≤ 8) :
    eval c.raw (reduceCode a b d)=c.moment a b d := by
  unfold reduceCode
  split_ifs with hd ha
  · rw [eval_add,eval_scale,eval_reduce c a (b+2) (d-2) (by omega),
      eval_reduce c (a+1) b (d-1) (by omega)]
    have h:=c.zZ69 a b (d-2)
    have h0 : d-2+2=d := by omega
    have h1 : d-2+1=d-1 := by omega
    rw [h0,h1] at h
    norm_num
    linarith
  · rw [eval_add,eval_scale,eval_reduce c (a-2) b d (by omega),
      eval_reduce c (a-2) (b+2) d (by omega)]
    have h:=c.zZ6a (a-2) b d
    have h0 : a-2+2=a := by omega
    rw [h0] at h
    norm_num
    linarith
  · exact eval_base c a b d (by omega) (by omega) ht
termination_by a+2*d
decreasing_by all_goals omega
end F25
namespace F31
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ1u (v : ℕ → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hK1 : K ≤ 3/2)
    (hY : |v 2| ≤ 1) (hY2 : (v 2)^2 ≤ K)
    (m : List ℕ) (hdegree : m.length ≤ 3) (hnil : m ≠ []) (hYsingle : m ≠ [2])
    (hraw : ∀ i ∈ m,i ≠ 2 → |v i| ≤ K) :
    |(m.map v).prod| ≤ (9/4:ℝ) * K := by
  have hwide (i : ℕ) (hi : i ∈ m) : |v i| ≤ 3/2 := by
    by_cases he : i=2
    · subst i
      exact hY.trans (by norm_num)
    · exact (hraw i hi he).trans hK1
  have hYY : |v 2| * |v 2| ≤ K := by simpa only [←pow_two,sq_abs] using hY2
  have hC : K ≤ (9/4:ℝ) * K := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 9/4 by norm_num) hK
  have hC15 : (3/2:ℝ) * K ≤ (9/4:ℝ) * K :=
    mul_le_mul_of_nonneg_right (by norm_num) hK
  have hKsq : K * K ≤ (3/2:ℝ) * K := mul_le_mul_of_nonneg_right hK1 hK
  cases m with
  | nil => contradiction
  | cons a m =>
    cases m with
    | nil =>
      have ha : a ≠ 2 := by intro ha;subst a;exact hYsingle rfl
      simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
        using (hraw a (by simp) ha).trans hC
    | cons b m =>
      cases m with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,abs_mul]
        by_cases ha : a=2
        · subst a
          by_cases hb : b=2
          · subst b
            exact hYY.trans hC
          · calc
              |v 2| * |v b| ≤ 1 * K :=
                mul_le_mul hY (hraw b (by simp) hb) (abs_nonneg _) (by norm_num)
              _ = K := one_mul K
              _ ≤ (9/4:ℝ) * K := hC
        · calc
            |v a| * |v b| ≤ K * (3/2) :=
              mul_le_mul (hraw a (by simp) ha) (hwide b (by simp)) (abs_nonneg _) hK
            _ = (3/2:ℝ) * K := mul_comm _ _
            _ ≤ (9/4:ℝ) * K := hC15
      | cons d m =>
        have hm : m=[] := by
          cases m with
          | nil => rfl
          | cons e es => simp only [List.length_cons] at hdegree;omega
        subst m
        simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,abs_mul]
        by_cases ha : a=2
        · subst a
          by_cases hb : b=2
          · subst b
            by_cases hd : d=2
            · subst d
              calc
                |v 2| * (|v 2| * |v 2|) = (|v 2| * |v 2|) * |v 2| := (mul_assoc _ _ _).symm
                _ ≤ K * 1 := mul_le_mul hYY hY (abs_nonneg _) hK
                _ = K := mul_one K
                _ ≤ (9/4:ℝ) * K := hC
            · calc
                |v 2| * (|v 2| * |v d|) = (|v 2| * |v 2|) * |v d| := (mul_assoc _ _ _).symm
                _ ≤ K * K := mul_le_mul hYY (hraw d (by simp) hd) (abs_nonneg _) hK
                _ ≤ (3/2:ℝ) * K := hKsq
                _ ≤ (9/4:ℝ) * K := hC15
          · calc
              |v 2| * (|v b| * |v d|) = (|v 2| * |v b|) * |v d| := (mul_assoc _ _ _).symm
              _ ≤ (1 * K) * (3/2) :=
                mul_le_mul
                  (mul_le_mul hY (hraw b (by simp) hb) (abs_nonneg _) (by norm_num))
                  (hwide d (by simp)) (abs_nonneg _) (by simpa only [one_mul] using hK)
              _ = (3/2:ℝ) * K := by ring
              _ ≤ (9/4:ℝ) * K := hC15
        · calc
            |v a| * (|v b| * |v d|) ≤ K * ((3/2) * (3/2)) :=
              mul_le_mul (hraw a (by simp) ha)
                (mul_le_mul (hwide b (by simp)) (hwide d (by simp)) (abs_nonneg _) (by norm_num))
                (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hK
            _ = (9/4:ℝ) * K := by ring
noncomputable def zZ1h (p : Code) : ℚ := (p.map fun a => |a.2|).sum
def zZ9r (v : ℕ → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hK1 : K ≤ 3/2)
    (hY : |v 2| ≤ 1) (hY2 : (v 2)^2 ≤ K)
    (p : Code)
    (hp : ∀ a ∈ p,a.1.length ≤ 3 ∧ a.1 ≠ [] ∧ a.1 ≠ [2] ∧
      ∀ i ∈ a.1,i ≠ 2 → |v i| ≤ K) :
    |eval v p| ≤ (zZ1h p:ℝ) * ((9/4:ℝ) * K) := by
  revert hp
  induction p with
  | nil => intro hp;simp [zZ1h]
  | cons a p ih =>
    intro hp
    have ha:=hp a (by simp)
    have hm:=zZ1u v hK hK1 hY hY2 a.1 ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
    have ht:=ih (fun b hb => hp b (by simp [hb]))
    have he:=abs_add_le ((a.2:ℝ) * (a.1.map v).prod) (eval v p)
    have hmul:=mul_le_mul_of_nonneg_left hm (abs_nonneg (a.2:ℝ))
    rw [eval_cons]
    simp only [abs_mul] at he
    have hmass : (zZ1h (a::p):ℝ)=abs (a.2:ℝ)+(zZ1h p:ℝ) := by
      simp [zZ1h,Rat.cast_abs]
    rw [hmass]
    calc
      _ ≤ abs (a.2:ℝ) * |(a.1.map v).prod|+|eval v p| := he
      _ ≤ abs (a.2:ℝ) * ((9/4:ℝ) * K)+(zZ1h p:ℝ) * ((9/4:ℝ) * K) :=
        add_le_add hmul ht
      _ = (abs (a.2:ℝ)+(zZ1h p:ℝ)) * ((9/4:ℝ) * K) :=
        (add_mul _ _ _).symm
end F31
namespace F30
open scoped BigOperators
open F31 F26 F25
structure Exponent where
  a : ℕ
  b : ℕ
  d : ℕ
deriving DecidableEq,Repr
noncomputable def Exponent.degree (e : Exponent) : ℕ := e.a+e.b+e.d
noncomputable def Exponent.add (e f : Exponent) : Exponent := ⟨e.a+f.a,e.b+f.b,e.d+f.d⟩
noncomputable def Exponent.value {n : ℕ} (c : Data n) (i : Fin n) (e : Exponent) : ℝ :=
  (c.x i)^e.a*(c.y i)^e.b*(c.u i)^e.d
def Exponent.value_add {n : ℕ} (c : Data n) (i : Fin n) (e f : Exponent) :
    (e.add f).value c i=e.value c i*f.value c i := by
  simp only [Exponent.add,Exponent.value,pow_add]
  ring
abbrev PointCode := List (ℚ × Exponent)
noncomputable def pointValue {n : ℕ} (c : Data n) (i : Fin n) (w : PointCode) : ℝ :=
  (w.map fun a => (a.1:ℝ)*a.2.value c i).sum
noncomputable def shift (w : PointCode) (e : Exponent) : PointCode :=
  w.map fun a => (a.1,a.2.add e)
def zZ7h {n : ℕ} (c : Data n) (i : Fin n) (w : PointCode) (e : Exponent) :
    pointValue c i (shift w e)=pointValue c i w*e.value c i := by
  induction w with
  | nil => simp [pointValue,shift]
  | cons a w ih =>
    simp only [shift,List.map_cons,pointValue,List.sum_cons,List.map_map,
      Function.comp_apply] at ih ⊢
    simp only [Exponent.value_add]
    rw [ih]
    ring
noncomputable def pointScale (q : ℚ) (w : PointCode) : PointCode := w.map fun a => (q*a.1,a.2)
def zZ7g {n : ℕ} (c : Data n) (i : Fin n) (q : ℚ) (w : PointCode) :
    pointValue c i (pointScale q w)=(q:ℝ)*pointValue c i w := by
  induction w with
  | nil => simp [pointValue,pointScale]
  | cons a w ih =>
    simp only [pointScale,List.map_cons,pointValue,List.sum_cons,Rat.cast_mul] at ih ⊢
    rw [ih]
    ring
noncomputable def pointMul (p q : PointCode) : PointCode :=
  p.flatMap fun a => pointScale a.1 (shift q a.2)
def zZ7f {n : ℕ} (c : Data n) (i : Fin n) (p q : PointCode) :
    pointValue c i (pointMul p q)=pointValue c i p*pointValue c i q := by
  induction p with
  | nil => simp [pointMul,pointValue]
  | cons a p ih =>
    have happ (s t : PointCode) : pointValue c i (s++t)=pointValue c i s+pointValue c i t := by
      simp [pointValue]
    rw [pointMul,List.flatMap_cons,happ,zZ7g,zZ7h]
    change (a.1:ℝ)*(pointValue c i q*a.2.value c i)+pointValue c i (pointMul p q)=_
    rw [ih]
    simp only [pointValue,List.map_cons,List.sum_cons]
    ring
noncomputable def integral (w : PointCode) : Code :=
  zZj (w.map fun a => scale a.1 (reduceCode a.2.a a.2.b a.2.d))
def eval_integral {n : ℕ} (c : Data n) (w : PointCode)
    (hw : ∀ a ∈ w,a.2.degree ≤ 8) :
    eval c.raw (integral w)=∑ i,pointValue c i w := by
  rw [integral,zZ2x]
  revert hw
  induction w with
  | nil => intro hw;simp [pointValue]
  | cons a w ih =>
    intro hw
    have ha:=hw a (by simp)
    have ht:=ih (fun b hb => hw b (by simp [hb]))
    simp only [List.map_cons,List.sum_cons,eval_scale]
    rw [eval_reduce c a.2.a a.2.b a.2.d ha,ht]
    simp only [pointValue,List.map_cons,List.sum_cons,Finset.sum_add_distrib,
      moment,Exponent.value,←Finset.mul_sum]
def zZ38 {n : ℕ} (c : Data n) (w : PointCode) (e : Exponent)
    (hw : ∀ a ∈ shift w e,a.2.degree ≤ 8) :
    eval c.raw (integral (shift w e))=∑ i,pointValue c i w*e.value c i := by
  rw [eval_integral c _ hw]
  exact Finset.sum_congr rfl (fun i _ => zZ7h c i w e)
noncomputable def gramMatrix {r : ℕ} (w : PointCode) (f : Fin r → Exponent) :
    Fin r → Fin r → Code := fun i j => integral (shift w ((f i).add (f j)))
def zZ8x {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (f : κ → ι → ℝ) (a : κ → ℝ) :
    (∑ i,∑ j,a i*a j*(∑ k,w k*f i k*f j k))=
      ∑ k,w k*(∑ i,a i*f i k)^2 := by
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ i,∑ k,∑ j,a i*a j*(w k*f i k*f j k) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ k,∑ i,∑ j,a i*a j*(w k*f i k*f j k) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [pow_two,Finset.sum_mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
def zZ4p {n r : ℕ} (c : Data n) (w : PointCode)
    (f : Fin r → Exponent) (hw : ∀ i,0 ≤ pointValue c i w)
    (hdegree : ∀ i j,∀ a ∈ shift w ((f i).add (f j)),a.2.degree ≤ 8)
    (a : Fin r → ℝ) :
    0 ≤ ∑ i,∑ j,a i*a j*eval c.raw (gramMatrix w f i j) := by
  have he (i j : Fin r) : eval c.raw (gramMatrix w f i j)=
      ∑ k,pointValue c k w*(f i).value c k*(f j).value c k := by
    rw [gramMatrix,zZ38 c w _ (hdegree i j)]
    exact Finset.sum_congr rfl (fun k _ => by rw [Exponent.value_add];ring)
  simp_rw [he]
  rw [zZ8x]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
noncomputable def zZb0 : Fin 13 → PointCode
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
def zZb1 {n : ℕ} (c : Data n) (j : Fin 13) (i : Fin n) :
    0 ≤ pointValue c i (zZb0 j) := by
  have hx:=c.zZ7l i
  have hy:=c.zZ7m i
  have hr:=c.zZa1 i
  have hu:=c.zZd4 i
  have hdplus : 0 ≤ (c.u i+(c.y i)^2-c.x i*c.u i)/2 := by
    rcases c.signs i with hs | hs <;> dsimp [u] <;> rw [hs] <;> nlinarith [c.circle i]
  have hdminus : 0 ≤ (-c.u i+(c.y i)^2-c.x i*c.u i)/2 := by
    rcases c.signs i with hs | hs <;> dsimp [u] <;> rw [hs] <;> nlinarith [c.circle i]
  have hsp : 0 ≤ 1+c.x i+c.u i := by
    dsimp [u]
    rcases c.signs i with hs | hs <;> rw [hs] <;> linarith
  have hsm : 0 ≤ 1-c.x i-c.u i := by
    dsimp [u]
    rcases c.signs i with hs | hs <;> rw [hs] <;> linarith
  fin_cases j <;> norm_num [zZb0,pointValue,Exponent.value] <;>
    nlinarith [sq_nonneg (c.x i),sq_nonneg (c.y i),sq_nonneg (c.u i)]
end F30
namespace F31
abbrev Bounded (b : ℕ) (p : Code) : Prop := ∀ a ∈ p,∀ i ∈ a.1,i<b
def bounded_nil (b : ℕ) : Bounded b [] := by simp [Bounded]
def zZr (b : ℕ) (a : List ℕ × ℚ) (p : Code) :
    Bounded b (a::p) ↔ (∀ i ∈ a.1,i<b) ∧ Bounded b p := by simp [Bounded]
def zZp {b : ℕ} {p q : Code} (hp : Bounded b p) (hq : Bounded b q) :
    Bounded b (p++q) := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact hp a ha
  · exact hq a ha
def zZs (b fuel : ℕ) (p q : Code) (hp : Bounded b p) (hq : Bounded b q) :
    Bounded b (merge fuel p q) := by
  induction fuel generalizing p q with
  | zero => exact zZp hp hq
  | succ fuel ih =>
    cases p with
    | nil => exact hq
    | cons a p =>
      obtain ⟨ha,hp⟩:= (zZr b a p).mp hp
      cases q with
      | nil => exact (zZr b a p).mpr ⟨ha,hp⟩
      | cons c q =>
        obtain ⟨hc,hq⟩:= (zZr b c q).mp hq
        by_cases he : a.1=c.1
        · simp only [merge,he,if_true]
          apply (zZr _ _ _).mpr
          exact ⟨by simpa only [he] using ha,ih p q hp hq⟩
        · by_cases hl : encode a.1<encode c.1
          · simp only [merge,he,hl,if_false,if_true]
            apply (zZr _ _ _).mpr
            exact ⟨ha,ih p (c::q) hp ((zZr _ _ _).mpr ⟨hc,hq⟩)⟩
          · simp only [merge,he,hl,if_false]
            apply (zZr _ _ _).mpr
            exact ⟨hc,ih (a::p) q ((zZr _ _ _).mpr ⟨ha,hp⟩) hq⟩
def bounded_add {b : ℕ} {p q : Code} (hp : Bounded b p) (hq : Bounded b q) :
    Bounded b (add p q) := zZs b _ p q hp hq
def zZv {b : ℕ} (r : ℚ) {p : Code} (hp : Bounded b p) :
    Bounded b (scale r p) := by
  intro a ha
  obtain ⟨c,hc,rfl⟩:=List.mem_map.mp ha
  exact hp c hc
def zZ33 (v w : ℕ → ℝ) (b : ℕ) (p : Code)
    (hv : ∀ i,i<b → v i=w i) (hp : Bounded b p) : eval v p=eval w p := by
  revert hp
  induction p with
  | nil => intro hp;rfl
  | cons a p ih =>
    intro hp
    obtain ⟨ha,hp⟩:=(zZr b a p).mp hp
    have hm : a.1.map v=a.1.map w := List.map_congr_left (fun i hi => hv i (ha i hi))
    rw [eval_cons,eval_cons,hm,ih hp]
end F31
namespace F25
open F31 F26
def zZq (a b d : ℕ) (ha : a ≤ 1) (hd : d ≤ 1) (ht : a+b+d ≤ 8) :
    Bounded 30 (baseCode a b d) := by
  have hb : b ≤ 8 := by omega
  interval_cases a <;> interval_cases d <;> interval_cases b <;>
    first | omega | decide +kernel
def zZu (a b d : ℕ) (ht : a+b+d ≤ 8) : Bounded 30 (reduceCode a b d) := by
  unfold reduceCode
  split_ifs with hd ha
  · exact bounded_add (zZu a (b+2) (d-2) (by omega))
      (zZv (-2) (zZu (a+1) b (d-1) (by omega)))
  · exact bounded_add (zZu (a-2) b d (by omega))
      (zZv (-1) (zZu (a-2) (b+2) d (by omega)))
  · exact zZq a b d (by omega) (by omega) ht
termination_by a+2*d
decreasing_by all_goals omega
def zZ3i {n : ℕ} (c : Data n) (v : ℕ → ℝ)
    (hv : ∀ i,i<30 → v i=c.raw i) (a b d : ℕ) (ht : a+b+d ≤ 8) :
    eval v (reduceCode a b d)=c.moment a b d := by
  rw [zZ33 v c.raw 30 _ hv (zZu a b d ht)]
  exact eval_reduce c a b d ht
end F25
namespace F42
open scoped BigOperators
open F31 F25 F26 F30
abbrev zZ5 (r : ℕ) := Fin r → Exponent
abbrev TensorCode (r : ℕ) := List (Code × zZ5 r)
noncomputable def zZ89 : List Code → Code
  | [] => constCode 1
  | p::ps => mul p (zZ89 ps)
def zZ3f (v : ℕ → ℝ) (ps : List Code) :
    eval v (zZ89 ps)=(ps.map (eval v)).prod := by
  induction ps with
  | nil => simp [zZ89]
  | cons p ps ih => simp only [zZ89,eval_mul,ih,List.map_cons,List.prod_cons]
noncomputable def zZ6d {n r : ℕ} (c : Data n) (x : Fin r → Fin n)
    (e : zZ5 r) : ℝ := ∏ j,(e j).value c (x j)
noncomputable def value {n r : ℕ} (c : Data n) (v : ℕ → ℝ)
    (x : Fin r → Fin n) (p : TensorCode r) : ℝ :=
  (p.map fun a => eval v a.1*zZ6d c x a.2).sum
noncomputable def zZ6c {r : ℕ} (e : zZ5 r) : Code :=
  zZ89 (List.ofFn fun j => reduceCode (e j).a (e j).b (e j).d)
def zZ3b {n r : ℕ} (c : Data n) (v : ℕ → ℝ)
    (hv : ∀ i,i<30 → v i=c.raw i) (e : zZ5 r)
    (he : ∀ j,(e j).degree ≤ 8) :
    eval v (zZ6c e)=∑ x : Fin r → Fin n,zZ6d c x e := by
  have hmoment (j : Fin r) :
      eval v (reduceCode (e j).a (e j).b (e j).d)=∑ i,(e j).value c i := by
    rw [zZ3i c v hv _ _ _ (he j)]
    rfl
  simp only [zZ6c,zZ3f,List.map_ofFn,List.prod_ofFn,
    Function.comp_apply,hmoment]
  exact Fintype.prod_sum (fun j i => (e j).value c i)
noncomputable def integral {r : ℕ} (p : TensorCode r) : Code :=
  zZj (p.map fun a => mul a.1 (zZ6c a.2))
def eval_integral {n r : ℕ} (c : Data n) (v : ℕ → ℝ)
    (hv : ∀ i,i<30 → v i=c.raw i) (p : TensorCode r)
    (hp : ∀ a ∈ p,∀ j,(a.2 j).degree ≤ 8) :
    eval v (integral p)=∑ x : Fin r → Fin n,value c v x p := by
  rw [integral,zZ2x]
  revert hp
  induction p with
  | nil => intro hp;simp [value]
  | cons a p ih =>
    intro hp
    have ha:=hp a (by simp)
    have ht:=ih (fun b hb => hp b (by simp [hb]))
    simp only [List.map_cons,List.sum_cons,eval_mul]
    rw [zZ3b c v hv a.2 ha,ht]
    simp only [value,List.map_cons,List.sum_cons,Finset.sum_add_distrib,←Finset.mul_sum]
noncomputable def zZ26 (j : ℕ) (e : Exponent) : List ℕ :=
  List.replicate e.a (31+3*j)++List.replicate e.b (32+3*j)++List.replicate e.d (33+3*j)
noncomputable def zZ27 {r : ℕ} (e : zZ5 r) : List ℕ :=
  (List.ofFn fun j => zZ26 j.val (e j)).flatten
noncomputable def encode {r : ℕ} (p : TensorCode r) : Code :=
  zZj (p.map fun a => mul a.1 [(zZ27 a.2,1)])
noncomputable def environment {n r : ℕ} (c : Data n) (v : ℕ → ℝ)
    (x : Fin r → Fin n) (i : ℕ) : ℝ :=
  if i<31 then v i else
    if hj : (i-31)/3<r then
      match (i-31)%3 with
      | 0 => c.x (x ⟨(i-31)/3,hj⟩)
      | 1 => c.y (x ⟨(i-31)/3,hj⟩)
      | _ => c.u (x ⟨(i-31)/3,hj⟩)
    else 0
def zZ2t {n r : ℕ} (c : Data n) (v : ℕ → ℝ)
    (x : Fin r → Fin n) (i : ℕ) (hi : i<31) : environment c v x i=v i := by
  simp only [environment,if_pos hi]
def zZ2u {n r : ℕ} (c : Data n) (v : ℕ → ℝ)
    (x : Fin r → Fin n) (j : Fin r) : environment c v x (31+3*j.val)=c.x (x j) := by
  have hn : ¬31+3*j.val<31 := by omega
  have hd : (31+3*j.val-31)/3=j.val := by omega
  have hm : (31+3*j.val-31)%3=0 := by omega
  simp only [environment,if_neg hn,hd,hm,dif_pos j.isLt]
def zZ2v {n r : ℕ} (c : Data n) (v : ℕ → ℝ)
    (x : Fin r → Fin n) (j : Fin r) : environment c v x (32+3*j.val)=c.y (x j) := by
  have hn : ¬32+3*j.val<31 := by omega
  have hd : (32+3*j.val-31)/3=j.val := by omega
  have hm : (32+3*j.val-31)%3=1 := by omega
  simp only [environment,if_neg hn,hd,hm,dif_pos j.isLt]
def environment_u {n r : ℕ} (c : Data n) (v : ℕ → ℝ)
    (x : Fin r → Fin n) (j : Fin r) : environment c v x (33+3*j.val)=c.u (x j) := by
  have hn : ¬33+3*j.val<31 := by omega
  have hd : (33+3*j.val-31)/3=j.val := by omega
  have hm : (33+3*j.val-31)%3=2 := by omega
  simp only [environment,if_neg hn,hd,hm,dif_pos j.isLt]
def zZ29 {n r : ℕ} (c : Data n) (v : ℕ → ℝ)
    (x : Fin r → Fin n) (j : Fin r) (e : Exponent) :
    ((zZ26 j.val e).map (environment c v x)).prod=e.value c (x j) := by
  simp only [zZ26,List.map_append,List.prod_append,List.map_replicate,
    List.prod_replicate,zZ2u,zZ2v,environment_u,Exponent.value]
def zZ2b {n r : ℕ} (c : Data n) (v : ℕ → ℝ)
    (x : Fin r → Fin n) (e : zZ5 r) :
    ((zZ27 e).map (environment c v x)).prod=zZ6d c x e := by
  simp only [zZ27,List.map_flatten,List.prod_flatten,List.map_map,
    List.map_ofFn,List.prod_ofFn,Function.comp_apply,zZ29,zZ6d]
def eval_encode {n r : ℕ} (c : Data n) (v : ℕ → ℝ) (x : Fin r → Fin n)
    (p : TensorCode r) (hp : ∀ a ∈ p,Bounded 31 a.1) :
    eval (environment c v x) (encode p)=value c v x p := by
  rw [encode,zZ2x]
  simp only [List.map_map,Function.comp_apply]
  unfold value
  congr 1
  apply List.map_congr_left
  intro a ha
  change eval (environment c v x) (mul a.1 [(zZ27 a.2,1)])=
    eval v a.1*zZ6d c x a.2
  have hc : eval (environment c v x) a.1=eval v a.1 :=
    zZ33 _ _ 31 _ (fun i hi => zZ2t c v x i hi) (hp a ha)
  rw [eval_mul,hc]
  simp only [eval_cons,eval_nil,Rat.cast_one,one_mul,add_zero,zZ2b]
def zZ5d {n r : ℕ} (c : Data n) (v : ℕ → ℝ)
    (hv : ∀ i,i<30 → v i=c.raw i) (p : TensorCode r) (q : Code)
    (hdegree : ∀ a ∈ p,∀ j,(a.2 j).degree ≤ 8)
    (hcoefficients : ∀ a ∈ p,Bounded 31 a.1) (hcheck : encode p=q) :
    eval v (integral p)=∑ x : Fin r → Fin n,eval (environment c v x) q := by
  rw [eval_integral c v hv p hdegree]
  apply Finset.sum_congr rfl
  intro x hx
  rw [←hcheck,eval_encode c v x p hcoefficients]
end F42
namespace F31
open F25
noncomputable def bind (ρ : ℕ → Code) (p : Code) : Code :=
  zZj (p.map fun a => scale a.2 (F42.zZ89 (a.1.map ρ)))
def eval_bind (v : ℕ → ℝ) (ρ : ℕ → Code) (p : Code) :
    eval v (bind ρ p)=eval (fun i => eval v (ρ i)) p := by
  rw [bind,zZ2x]
  simp only [List.map_map,Function.comp_apply]
  change (p.map (fun a => eval v (scale a.2 (F42.zZ89 (a.1.map ρ))))).sum=
    (p.map (fun a => (a.2:ℝ)*(a.1.map (fun i => eval v (ρ i))).prod)).sum
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [eval_scale,F42.zZ3f]
  simp only [List.map_map,Function.comp_apply]
  rfl
noncomputable def bindAt (i : ℕ) (replacement : Code) (p : Code) : Code :=
  bind (fun j => if j=i then replacement else varCode j) p
def eval_bindAt (v : ℕ → ℝ) (i : ℕ) (replacement p : Code) :
    eval v (bindAt i replacement p)=eval (Function.update v i (eval v replacement)) p := by
  rw [bindAt,eval_bind]
  congr 1
  funext j
  by_cases hj : j=i
  · subst j;simp
  · simp [hj]
end F31
namespace F26
noncomputable def zZ6z {n : ℕ} (c : Data n) (inverse : ℝ) : ℕ → ℝ :=
  Function.update c.raw 30 inverse
def zZ72 {n : ℕ} (c : Data n) (inverse : ℝ) (i : ℕ) (hi : i<30) :
    zZ6z c inverse i=c.raw i := by
  simp [zZ6z,ne_of_lt hi]
def zZ70 {n : ℕ} (c : Data n) (inverse : ℝ) :
    zZ6z c inverse 29=(n:ℝ) := by simp [zZ6z,raw]
def zZ71 {n : ℕ} (c : Data n) (inverse : ℝ) :
    zZ6z c inverse 30=inverse := by simp [zZ6z]
def zZ73 {n : ℕ} (c : Data n) (hn : 0 < n) :
    zZ6z c (1/(n:ℝ)) 29*zZ6z c (1/(n:ℝ)) 30=1 := by
  rw [zZ70,zZ71]
  exact mul_one_div_cancel (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)
def zZ36 (c : Data 7) (p : F31.Code) :
    F31.eval c.raw (F31.bindAt 29 (F25.constCode 7) p)=
      F31.eval c.raw p := by
  rw [F31.eval_bindAt,F25.eval_const]
  have he : Function.update c.raw 29 ((7:ℚ):ℝ)=c.raw := by
    funext i
    by_cases hi : i=29
    · subst i;simp [raw]
    · simp [hi]
  rw [he]
end F26
open scoped BigOperators
namespace F39
noncomputable def sign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
def sign_cases (x : ℝ) : sign x = -1 ∨ sign x = 1 := by
  unfold sign
  split <;> simp
def sign_sq (x : ℝ) : (sign x)^2 = 1 := by
  rcases sign_cases x with h | h <;> norm_num [h]
def zZ9z {x y : ℝ} (hc : x^2+y^2=1) :
    |sign x-x| ≤ y^2 := by
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg y,sq_nonneg (x-1),sq_nonneg (x+1)]
  by_cases h : 0 ≤ x
  · have hp : 0 ≤ x*(1-x) := mul_nonneg h (by linarith [hx.2])
    rw [sign,if_pos h,abs_of_nonneg (by linarith [hx.2] : 0 ≤ 1-x)]
    nlinarith
  · have hn : x ≤ 0 := le_of_not_ge h
    have hp : 0 ≤ (-x)*(1+x) := mul_nonneg (by linarith) (by linarith [hx.1])
    rw [sign,if_neg h,abs_of_nonpos (by linarith [hx.1] : -1-x ≤ 0)]
    nlinarith
def zZa1 {x y : ℝ} (hc : x^2+y^2=1) :
    2*x*(sign x-x)+(sign x-x)^2=y^2 := by
  nlinarith [sign_sq x]
def zZas {n : ℕ} (hn : Odd n) (x y : Fin n → ℝ)
    (hc : ∀ i,(x i)^2+(y i)^2=1)
    (hX : |∑ i,x i| ≤ 1) (hK : ∑ i,(y i)^2 ≤ 3/2) :
    (∑ i,sign (x i)) = -1 ∨ (∑ i,sign (x i)) = 1 := by
  classical
  let P := Finset.univ.filter (fun i : Fin n => sign (x i) = 1)
  have hpoint (i : Fin n) : sign (x i) =
      2*(if sign (x i)=1 then (1:ℝ) else 0)-1 := by
    rcases sign_cases (x i) with h | h <;> norm_num [h]
  have hsum : ∑ i,sign (x i)=2*(P.card:ℝ)-(n:ℝ) := by
    calc
      ∑ i,sign (x i) = ∑ i,(2*(if sign (x i)=1 then (1:ℝ) else 0)-1) :=
        Finset.sum_congr rfl (fun i _ => hpoint i)
      _ = 2*(∑ i,if sign (x i)=1 then (1:ℝ) else 0)-(n:ℝ) := by
        rw [Finset.sum_sub_distrib,← Finset.mul_sum]
        simp
      _ = 2*(P.card:ℝ)-(n:ℝ) := by simp [P]
  have herr : |∑ i,(sign (x i)-x i)| ≤ 3/2 := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun i _ => zZ9z (hc i))).trans hK)
  have hbound : |∑ i,sign (x i)| ≤ 5/2 := by
    calc
      |∑ i,sign (x i)| = |(∑ i,x i)+∑ i,(sign (x i)-x i)| := by
        rw [Finset.sum_sub_distrib]; congr 1; ring
      _ ≤ |∑ i,x i|+|∑ i,(sign (x i)-x i)| := abs_add_le _ _
      _ ≤ 5/2 := by linarith
  have hreal : (-3:ℝ) < 2*(P.card:ℝ)-(n:ℝ) ∧
      2*(P.card:ℝ)-(n:ℝ) < 3 := by
    rw [hsum] at hbound
    constructor <;> linarith [(abs_le.mp hbound).1,(abs_le.mp hbound).2]
  have hint : (-3:ℤ) < 2*(P.card:ℤ)-(n:ℤ) ∧
      2*(P.card:ℤ)-(n:ℤ) < 3 := by exact_mod_cast hreal
  have hcases : 2*(P.card:ℤ)-(n:ℤ) = -1 ∨
      2*(P.card:ℤ)-(n:ℤ) = 1 := by
    rcases hn with ⟨k,hk⟩
    omega
  rcases hcases with h | h
  · left; rw [hsum]; exact_mod_cast h
  · right; rw [hsum]; exact_mod_cast h
def zZd1 {n : ℕ} (w f : Fin n → ℝ) (hw : ∀ i,0 ≤ w i) :
    (∑ i,w i*f i)^2 ≤ (∑ i,w i)*(∑ i,w i*(f i)^2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ => hw i
  · intro i hi
    exact mul_nonneg (hw i) (sq_nonneg (f i))
  · intro i hi
    nlinarith [sq_nonneg (w i*f i)]
end F39
namespace F1
open scoped BigOperators
def zZ6j {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i,0 ≤ a i) :
    ∑ i,(a i)^2 ≤ (∑ i,a i)^2 := by
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => ha i)
end F1
namespace F1
open scoped BigOperators
def zZbc (n : ℕ) : ∀ a : Fin n → ℝ,
    (∀ i,0 ≤ a i) →
    0 ≤ (∑ i,a i)^3-3*(∑ i,a i)*(∑ i,(a i)^2)+2*(∑ i,(a i)^3) := by
  induction n with
  | zero => intro a ha; simp
  | succ n ih =>
    intro a ha
    let b : Fin n → ℝ := fun i => a i.succ
    have h1:=ih b (fun i => ha i.succ)
    have h2:=zZ6j b (fun i => ha i.succ)
    have h3 : 0 ≤ 3*a 0*((∑ i,b i)^2-∑ i,(b i)^2) :=
      mul_nonneg (mul_nonneg (by norm_num) (ha 0)) (sub_nonneg.mpr h2)
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    change 0 ≤ (a 0+∑ i,b i)^3-3*(a 0+∑ i,b i)*((a 0)^2+∑ i,(b i)^2)+
      2*((a 0)^3+∑ i,(b i)^3)
    nlinarith
end F1
namespace F40
open scoped BigOperators
def zZw {f t q : ℝ} {m : ℕ} (ht : 0 ≤ t) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hid : 1-f^2=t^m*q) :
    -1 ≤ f ∧ f ≤ 1 ∧ 1-f^2 ≤ t^m := by
  have hd0 : 0 ≤ t^m*q := mul_nonneg (pow_nonneg ht m) hq0
  have hs : f^2 ≤ 1 := by nlinarith
  have hlo : -1 ≤ f := by nlinarith [sq_nonneg (f+1)]
  have hhi : f ≤ 1 := by nlinarith [sq_nonneg (f-1)]
  refine ⟨hlo,hhi,?_⟩
  calc
    1-f^2 = t^m*q := hid
    _ ≤ t^m*1 := mul_le_mul_of_nonneg_left hq1 (pow_nonneg ht m)
    _ = t^m := mul_one _
noncomputable def S1 (t : ℝ) : ℝ := 1+t/2
noncomputable def Q1 (t : ℝ) : ℝ := 3/4+t/4
noncomputable def R1 (_t : ℝ) : ℝ := 1/4
noncomputable def S2 (t : ℝ) : ℝ := 1+t/2+3*t^2/8
noncomputable def Q2 (t : ℝ) : ℝ := 5/8+15*t/64+9*t^2/64
noncomputable def R2 (t : ℝ) : ℝ := 3/8+9*t/64
noncomputable def S3 (t : ℝ) : ℝ := 1+t/2+3*t^2/8+5*t^3/16
noncomputable def Q3 (t : ℝ) : ℝ := 35/64+7*t/32+35*t^2/256+25*t^3/256
noncomputable def R3 (t : ℝ) : ℝ := 29/64+15*t/64+25*t^2/256
def zZam {x y : ℝ} (hc : x^2+y^2=1) :
    -1 ≤ x*S1 (y^2) ∧ x*S1 (y^2) ≤ 1 ∧
      1-(x*S1 (y^2))^2 ≤ y^4 := by
  have ht0 : 0 ≤ y^2 := sq_nonneg y
  have ht1 : y^2 ≤ 1 := by nlinarith [sq_nonneg x]
  have hx : x^2=1-y^2 := by linarith
  have hq0 : 0 ≤ Q1 (y^2) := by unfold Q1; positivity
  have hr0 : 0 ≤ R1 (y^2) := by unfold R1; positivity
  have hrem : 1-Q1 (y^2)=(1-y^2)*R1 (y^2) := by unfold Q1 R1; ring
  have hrem0 : 0 ≤ (1-y^2)*R1 (y^2) := mul_nonneg (sub_nonneg.mpr ht1) hr0
  have hq1 : Q1 (y^2) ≤ 1 := by linarith
  have hid : 1-(x*S1 (y^2))^2=(y^2)^2*Q1 (y^2) := by
    rw [mul_pow,hx]
    unfold S1 Q1
    ring
  have h := zZw ht0 hq0 hq1 hid
  convert h using 1 <;> ring
def odd_sign1 {n : ℕ} (hn : Odd n) (x y : Fin n → ℝ)
    (hc : ∀ i,(x i)^2+(y i)^2=1) :
    1 ≤ (∑ i,x i*S1 ((y i)^2))^2+∑ i,(y i)^4 := by
  have hb (i : Fin n) := zZam (hc i)
  have hodd := F27.zZ6q hn
    (fun i => x i*S1 ((y i)^2)) (fun i => ⟨(hb i).1,(hb i).2.1⟩)
  exact hodd.trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _ => (hb i).2.2)))
def zZan {x y : ℝ} (hc : x^2+y^2=1) :
    -1 ≤ x*S2 (y^2) ∧ x*S2 (y^2) ≤ 1 ∧
      1-(x*S2 (y^2))^2 ≤ y^6 := by
  have ht0 : 0 ≤ y^2 := sq_nonneg y
  have ht1 : y^2 ≤ 1 := by nlinarith [sq_nonneg x]
  have hx : x^2=1-y^2 := by linarith
  have hq0 : 0 ≤ Q2 (y^2) := by unfold Q2; positivity
  have hr0 : 0 ≤ R2 (y^2) := by unfold R2; positivity
  have hrem : 1-Q2 (y^2)=(1-y^2)*R2 (y^2) := by unfold Q2 R2; ring
  have hrem0 : 0 ≤ (1-y^2)*R2 (y^2) := mul_nonneg (sub_nonneg.mpr ht1) hr0
  have hq1 : Q2 (y^2) ≤ 1 := by linarith
  have hid : 1-(x*S2 (y^2))^2=(y^2)^3*Q2 (y^2) := by
    rw [mul_pow,hx]
    unfold S2 Q2
    ring
  have h := zZw ht0 hq0 hq1 hid
  convert h using 1 <;> ring
def odd_sign2 {n : ℕ} (hn : Odd n) (x y : Fin n → ℝ)
    (hc : ∀ i,(x i)^2+(y i)^2=1) :
    1 ≤ (∑ i,x i*S2 ((y i)^2))^2+∑ i,(y i)^6 := by
  have hb (i : Fin n) := zZan (hc i)
  have hodd := F27.zZ6q hn
    (fun i => x i*S2 ((y i)^2)) (fun i => ⟨(hb i).1,(hb i).2.1⟩)
  exact hodd.trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _ => (hb i).2.2)))
def zZao {x y : ℝ} (hc : x^2+y^2=1) :
    -1 ≤ x*S3 (y^2) ∧ x*S3 (y^2) ≤ 1 ∧
      1-(x*S3 (y^2))^2 ≤ y^8 := by
  have ht0 : 0 ≤ y^2 := sq_nonneg y
  have ht1 : y^2 ≤ 1 := by nlinarith [sq_nonneg x]
  have hx : x^2=1-y^2 := by linarith
  have hq0 : 0 ≤ Q3 (y^2) := by unfold Q3; positivity
  have hr0 : 0 ≤ R3 (y^2) := by unfold R3; positivity
  have hrem : 1-Q3 (y^2)=(1-y^2)*R3 (y^2) := by unfold Q3 R3; ring
  have hrem0 : 0 ≤ (1-y^2)*R3 (y^2) := mul_nonneg (sub_nonneg.mpr ht1) hr0
  have hq1 : Q3 (y^2) ≤ 1 := by linarith
  have hid : 1-(x*S3 (y^2))^2=(y^2)^4*Q3 (y^2) := by
    rw [mul_pow,hx]
    unfold S3 Q3
    ring
  have h := zZw ht0 hq0 hq1 hid
  convert h using 1 <;> ring
def odd_sign3 {n : ℕ} (hn : Odd n) (x y : Fin n → ℝ)
    (hc : ∀ i,(x i)^2+(y i)^2=1) :
    1 ≤ (∑ i,x i*S3 ((y i)^2))^2+∑ i,(y i)^8 := by
  have hb (i : Fin n) := zZao (hc i)
  have hodd := F27.zZ6q hn
    (fun i => x i*S3 ((y i)^2)) (fun i => ⟨(hb i).1,(hb i).2.1⟩)
  exact hodd.trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _ => (hb i).2.2)))
end F40
namespace F17
def zZ7 {X U K : ℝ} (hX : |X| ≤ 1) (hU : |U| ≤ K) :
    |X*U| ≤ K := by
  calc
    |X * U| = |X| * |U| := abs_mul _ _
    _ ≤ 1*K := mul_le_mul hX hU (abs_nonneg U) (by norm_num)
    _=K := one_mul _
def zZbe {X Y U Z K : ℝ} (hX : |X| ≤ 1) (hU : |U| ≤ K)
    (hY : Y^2 ≤ K) :
    X^2+Y^2-9*K ≤ (X-4*U)^2+(3*Y-4*Z)^2 := by
  have hprod : X*U ≤ K := (le_abs_self _).trans (zZ7 hX hU)
  nlinarith [sq_nonneg (4*U),sq_nonneg (3*Y-4*Z)]
def zZ47 {X Y U U₂ Z Z₅ K : ℝ} (hX : |X| ≤ 1)
    (hU : |U| ≤ K) (hU₂ : |U₂| ≤ K) (hY : Y^2 ≤ K) :
    X^2+Y^2-57*K ≤ (X-12*U+16*U₂)^2+(5*Y-20*Z+16*Z₅)^2 := by
  have hprod : X*U ≤ K := (le_abs_self _).trans (zZ7 hX hU)
  have hprod₂ : -K ≤ X*U₂ := (abs_le.mp (zZ7 hX hU₂)).1
  nlinarith [sq_nonneg (12*U-16*U₂),sq_nonneg (5*Y-20*Z+16*Z₅)]
def zZ45 {N K S B C D F H : ℝ}
    (hC : C ≤ N^2) (hF : F ≤ N^2)
    (hB : S-9*K ≤ B) (hD : S-57*K ≤ D)
    (hH : H=(173/960 : ℝ)*N^2-(577/15360 : ℝ)*S-
      (1057/6144 : ℝ)*(N-2*K)^2+(223/6144 : ℝ)*B-
      (31/3840 : ℝ)*C+(13/10240 : ℝ)*D-(1/10240 : ℝ)*F) :
    (1057/1536 : ℝ)*K*(N-K)-(2043/5120 : ℝ)*K ≤ H := by
  rw [hH]
  nlinarith
def zZac {N K S B J : ℝ} (hB : S-9*K ≤ B)
    (hJ : J=K*(N-K)/4+(B-S)/32) :
    K*(N-K)/4-9*K/32 ≤ J := by
  rw [hJ]
  linarith
def zZ63 {d K E : ℝ} (hd : 0 ≤ d) (hdmax : d ≤ 2/15)
    (hKd : d*K ≤ 1/3) (hE : E ≤ 0)
    (hLower : -1/2+
      (3*d^4+62*d^3+553*d^2+2806*d+8456)*K*(2/3-d*K)/12288 ≤ E) :
    K ≤ 3/2 := by
  by_contra h
  have hK : (3/2 : ℝ) < K := lt_of_not_ge h
  let P : ℝ := 3*d^4+62*d^3+553*d^2+2806*d+8456
  let B : ℝ := K*(2/3-d*K)
  have hcorner : 0 ≤ (K-3/2)*(2/3-d*K-3*d/2) :=
    mul_nonneg (by linarith) (by linarith)
  have hB : 1-9*d/4 ≤ B := by dsimp [B]; nlinarith [hcorner]
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hP : 8456+2806*d ≤ P := by
    have hr : 0 ≤ 3*d^4+62*d^3+553*d^2 := by positivity
    dsimp [P]
    linarith
  have hb0 : 0 ≤ 1-9*d/4 := by linarith
  have hPB := mul_le_mul hP hB hb0 hP0
  have hfactor : 0 ≤ (2/15-d)*(16220+(12627/2 : ℝ)*(2/15+d)) := by
    apply mul_nonneg (by linarith)
    positivity
  have hM : (463582/75 : ℝ) ≤ (8456+2806*d)*(1-9*d/4) := by
    nlinarith [hfactor]
  have hLB : -1/2+P*B/12288 ≤ E := by
    simpa only [P,B,mul_assoc] using hLower
  nlinarith
def zZ3v {N K S H d E : ℝ} (hd : 0 ≤ d) (hK : 0 ≤ K)
    (hKmax : K ≤ 3/2) (hOdd : 1 ≤ S+K)
    (hH : (1057/1536 : ℝ)*K*(N-K)-(2043/5120 : ℝ)*K ≤ H)
    (hE : (S-1)/2+d*H ≤ E) :
    K*(-1/2+d*((1057/1536 : ℝ)*(N-3/2)-(2043/5120 : ℝ))) ≤ E := by
  have hmul := mul_le_mul_of_nonneg_left hH hd
  have hrem : 0 ≤ d*(1057/1536 : ℝ)*K*(3/2-K) := by
    apply mul_nonneg
    · positivity
    · linarith
  nlinarith
def zZ5p {K V W T X Y U Z : ℝ}
    (hP : 0 ≤ K+X^2-1-X*U/2+V/2+(U^2-W)/16)
    (hU : U^2 ≤ (3/2 : ℝ)*V) (hZ : Z^2 ≤ (3/2 : ℝ)*(K-V)) :
    (127/5760 : ℝ)*K+Y^2/4+(49/1920 : ℝ)*V+W/1152+T/960 ≤
      (X^2-1)/2+Y^2-K/4-(X*U+Y*Z)/4+
      (4627/5760 : ℝ)*K+(559/1920 : ℝ)*V-(35/1152 : ℝ)*W+T/960 := by
  have hs : 0 ≤ (3/4 : ℝ)*(Y-Z/6)^2 := by positivity
  nlinarith
end F17
namespace F26
open scoped BigOperators
namespace Data
variable {n : ℕ} (c : Data n)
noncomputable def rootFour (t : ℝ) : ℝ :=
  t*(1+(1-t)/2+3*(1-t)^2/8+5*(1-t)^3/16)
def rootFour_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : rootFour (x^2) ≤ x := by
  have hpoly : 0 ≤ x*(1-x)^4*(5*x^3+20*x^2+29*x+16)/16 := by positivity
  have hid : x-rootFour (x^2)=x*(1-x)^4*(5*x^3+20*x^2+29*x+16)/16 := by
    unfold rootFour
    ring
  linarith
def zZ6w (i : Fin n) :
    c.u i ≤ (c.y i)^2-(c.x i)^2*(c.y i)^2/2-
      3*(c.x i)^2*(c.y i)^4/8-5*(c.x i)^2*(c.y i)^6/16 := by
  have hroot:=rootFour_le (abs_nonneg (c.x i)) (c.abs_x i)
  rw [sq_abs] at hroot
  have hu : c.u i ≤ 1-|c.x i| := by
    have hx:=c.zZ7l i
    have ha:=c.alignment i
    rcases c.signs i with hs | hs
    · have hn : c.x i ≤ 0 := by rw [hs] at ha;linarith
      simp only [u,hs,abs_of_nonpos hn]
      linarith [hx.1]
    · have hn : 0 ≤ c.x i := by rw [hs] at ha;simpa using ha
      simp only [u,hs,abs_of_nonneg hn]
      linarith
  have hid : 1-rootFour ((c.x i)^2)=
      (c.y i)^2-(c.x i)^2*(c.y i)^2/2-
      3*(c.x i)^2*(c.y i)^4/8-5*(c.x i)^2*(c.y i)^6/16 := by
    rw [show (c.x i)^2=1-(c.y i)^2 by linarith [c.circle i]]
    unfold rootFour
    ring
  linarith
def oriented_L1 :
    0 ≤ c.X+c.K-c.raw 5/2-3*c.raw 6/8-5*c.raw 7/16-1 := by
  have h:=Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => c.zZ6w i)
  rw [c.sum_u] at h
  simp_rw [mul_assoc] at h
  simp only [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum] at h
  have h' : 1-c.X ≤ c.K-c.raw 5/2-3*c.raw 6/8-5*c.raw 7/16 := by
    simpa only [raw,moment,pow_zero,mul_one,K] using h
  linarith
def zZ1r (i : Fin n) {lam : ℝ} (hlam0 : -1/2 ≤ lam) (hlam1 : lam ≤ 1) :
    -1 ≤ c.x i*(1-lam*(c.y i)^2) ∧ c.x i*(1-lam*(c.y i)^2) ≤ 1 := by
  have hy : (c.y i)^2 ≤ 1 := by nlinarith [c.circle i,sq_nonneg (c.x i)]
  have hlo : 0 ≤ 1-lam*(c.y i)^2 := by
    have h:=mul_nonneg (sub_nonneg.mpr hlam1) (sq_nonneg (c.y i))
    nlinarith
  have hhi : 1-lam*(c.y i)^2 ≤ 1+(c.y i)^2/2 := by
    have h:=mul_nonneg (show 0 ≤ lam+1/2 by linarith) (sq_nonneg (c.y i))
    nlinarith
  have habscircle : |c.x i|^2+(c.y i)^2=1 := by rw [sq_abs];exact c.circle i
  have hsign:=(F40.zZam habscircle).2.1
  have hb : |c.x i*(1-lam*(c.y i)^2)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hlo]
    exact (mul_le_mul_of_nonneg_left hhi (abs_nonneg _)).trans (by
      simpa only [F40.S1] using hsign)
  exact abs_le.mp hb
def zZ6p {lam : ℝ} (hlam0 : -1/2 ≤ lam) (hlam1 : lam ≤ 1) :
    0 ≤ c.K+c.X^2-1-2*lam*c.X*c.raw 3+2*lam*c.raw 5+
      lam^2*((c.raw 3)^2-c.raw 6) := by
  have h:=F27.zZ6q c.odd
    (fun i => c.x i*(1-lam*(c.y i)^2))
    (fun i => c.zZ1r i hlam0 hlam1)
  have hs : (∑ i,c.x i*(1-lam*(c.y i)^2))=c.X-lam*c.raw 3 := by
    simp only [raw,moment,pow_one,pow_zero,mul_one,X]
    calc
      _ = ∑ i,(c.x i-lam*(c.x i*(c.y i)^2)) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by rw [Finset.sum_sub_distrib,Finset.mul_sum]
  have hd : (∑ i,(1-(c.x i*(1-lam*(c.y i)^2))^2))=
      c.K+2*lam*c.raw 5-lam^2*c.raw 6 := by
    simp only [raw,moment,pow_zero,mul_one,K]
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    linear_combination -(c.circle i)
  rw [hs,hd] at h
  nlinarith
def zZ3s (a b : ℕ) : 0 ≤ c.moment (2*a) (2*b) 0 := by
  unfold moment
  apply Finset.sum_nonneg
  intro i hi
  rw [show 2*a=a*2 by omega,show 2*b=b*2 by omega,pow_mul,pow_mul]
  positivity
def zZav (i : Fin n) : (c.x i)^2*(c.y i)^2/2 ≤ c.x i*c.u i := by
  let a:=c.sigma i*c.x i
  have ha : 0 ≤ a := c.alignment i
  have hpos : 0 ≤ a*(1-a)^2*(a+2)/2 := by positivity
  have hid : c.x i*c.u i-(c.x i)^2*(c.y i)^2/2=a*(1-a)^2*(a+2)/2 := by
    have hy : (c.y i)^2=1-(c.x i)^2 := by linarith [c.circle i]
    rcases c.signs i with hs | hs <;> dsimp [a,u] <;> rw [hs,hy] <;> ring
  linarith
def zZ8q : c.raw 5/2 ≤ c.raw 22 ∧ c.raw 22 ≤ c.K/2 := by
  have hlow:=Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => c.zZav i)
  have hsum : (∑ i,(c.u i)^2)=c.K-2*c.raw 22 := by
    simp only [K,raw,moment,pow_one,pow_zero,mul_one]
    simp_rw [c.zZa1]
    simp_rw [mul_assoc]
    rw [Finset.sum_sub_distrib,Finset.mul_sum]
  have hnon : 0 ≤ ∑ i,(c.u i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  constructor
  · simpa only [raw,moment,pow_one,pow_zero,mul_one,←Finset.sum_div] using hlow
  · linarith
end Data
export Data (rootFour rootFour_le zZ6w oriented_L1 zZ1r zZ6p zZ3s zZav zZ8q)
end F26
namespace F3
def zZ61 {K E : ℝ} (hKmax : K ≤ 7/2) (hE : E ≤ 0)
    (hLower : -1/2+(11627/153600:ℝ)*K*(7-K) ≤ E) : K ≤ 9/8 := by
  by_contra h
  have hK : (9/8:ℝ) < K := lt_of_not_ge h
  have hp : 0 ≤ (K-9/8)*(47/8-K) := mul_nonneg (by linarith) (by linarith)
  nlinarith
end F3
namespace F26.Data
open scoped BigOperators
open F26
variable {n : ℕ} (c : Data n)
def sum_y_four : (∑ i,(c.y i)^4)=c.K-c.raw 5 := by
  have h:=c.zZ6b 2
  simpa only [moment,raw,pow_zero,one_mul,mul_one,K] using h
def sum_y_six : (∑ i,(c.y i)^6)=c.K-c.raw 5-c.raw 6 := by
  have h:=c.zZ6b 4
  simp only [moment,raw,pow_zero,one_mul,mul_one] at h
  rw [c.sum_y_four] at h
  simpa only [raw,moment,pow_zero,mul_one,K] using h
def sum_y_eight : (∑ i,(c.y i)^8)=c.K-c.raw 5-c.raw 6-c.raw 7 := by
  have h:=c.zZ6b 6
  simp only [moment,raw,pow_zero,one_mul,mul_one] at h
  rw [c.sum_y_six] at h
  simpa only [raw,moment,pow_zero,mul_one,K] using h
def cauchy_U : (c.raw 3)^2 ≤ (3/2:ℝ)*c.raw 5 := by
  have h:=F39.zZd1 (fun i => (c.y i)^2) c.x (fun i => sq_nonneg _)
  have hu : (∑ i,(c.y i)^2*c.x i)=c.raw 3 := by
    simp only [raw,moment,pow_one,pow_zero,mul_one]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hv : (∑ i,(c.y i)^2*(c.x i)^2)=c.raw 5 := by
    simp only [raw,moment,pow_zero,mul_one]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hu,hv] at h
  change (c.raw 3)^2 ≤ c.K*c.raw 5 at h
  have hv0 : 0 ≤ c.raw 5 := by simpa only [raw] using c.zZ3s 1 1
  exact h.trans (mul_le_mul_of_nonneg_right c.minor hv0)
def cauchy_Z : (c.raw 4)^2 ≤ (3/2:ℝ)*(c.K-c.raw 5) := by
  have h:=F39.zZd1 (fun i => (c.y i)^2) c.y (fun i => sq_nonneg _)
  have hz : (∑ i,(c.y i)^2*c.y i)=c.raw 4 := by
    simp only [raw,moment,pow_zero,one_mul,mul_one]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have h4 : (∑ i,(c.y i)^2*(c.y i)^2)=c.K-c.raw 5 := by
    rw [←c.sum_y_four]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hz,h4] at h
  change (c.raw 4)^2 ≤ c.K*(c.K-c.raw 5) at h
  have hv0 : 0 ≤ c.K-c.raw 5 := by
    rw [←c.sum_y_four]
    exact Finset.sum_nonneg (fun i _ => by positivity)
  exact h.trans (mul_le_mul_of_nonneg_right c.minor hv0)
noncomputable def zZ5m : ℝ :=
  (c.X^2-1)/2+c.Y^2-c.K/4-(c.X*c.raw 3+c.Y*c.raw 4)/4+
  (4627/5760:ℝ)*c.K+(559/1920:ℝ)*c.raw 5-(35/1152:ℝ)*c.raw 6+c.raw 7/960
def zZ5o :
    (127/5760:ℝ)*c.K+c.Y^2/4+(49/1920:ℝ)*c.raw 5+c.raw 6/1152+c.raw 7/960 ≤
      c.zZ5m := by
  have h:=c.zZ6p (lam:=1/4) (by norm_num) (by norm_num)
  have hp : 0 ≤ c.K+c.X^2-1-c.X*c.raw 3/2+c.raw 5/2+((c.raw 3)^2-c.raw 6)/16 := by
    convert h using 1 <;> ring
  exact F17.zZ5p hp c.cauchy_U c.cauchy_Z
def zZ5n : c.K/64 ≤ c.zZ5m := by
  have h:=c.zZ5o
  have hv : 0 ≤ c.raw 5 := by simpa only [raw] using c.zZ3s 1 1
  have hw : 0 ≤ c.raw 6 := by simpa only [raw] using c.zZ3s 1 2
  have ht : 0 ≤ c.raw 7 := by simpa only [raw] using c.zZ3s 1 3
  nlinarith [c.zZ2,sq_nonneg c.Y]
def zZ6s : 1 ≤ (c.X+c.raw 3/2)^2+c.K-c.raw 5 := by
  have h:=F40.odd_sign1 c.odd c.x c.y c.circle
  have hp (i : Fin n) : c.x i*F40.S1 ((c.y i)^2)=
      c.x i+c.x i*(c.y i)^2/2 := by unfold F40.S1;ring
  have hs : (∑ i,c.x i*F40.S1 ((c.y i)^2))=c.X+c.raw 3/2 := by
    simp_rw [hp,Finset.sum_add_distrib,←Finset.sum_div]
    simp only [X,raw,moment,pow_one,pow_zero,mul_one]
  rw [hs,c.sum_y_four] at h
  linarith
def zZ6u : 1 ≤ (c.X+c.raw 3/2+3*c.raw 11/8)^2+c.K-c.raw 5-c.raw 6 := by
  have h:=F40.odd_sign2 c.odd c.x c.y c.circle
  have hp (i : Fin n) : c.x i*F40.S2 ((c.y i)^2)=
      c.x i+c.x i*(c.y i)^2/2+(3/8:ℝ)*(c.x i*(c.y i)^4) := by
    unfold F40.S2
    ring
  have hs : (∑ i,c.x i*F40.S2 ((c.y i)^2))=
      c.X+c.raw 3/2+3*c.raw 11/8 := by
    simp_rw [hp,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum]
    simp only [X,raw,moment,pow_one,pow_zero,mul_one]
    ring
  rw [hs,c.sum_y_six] at h
  linarith
def zZ6t :
    1 ≤ (c.X+c.raw 3/2+3*c.raw 11/8+5*c.raw 12/16)^2+c.K-c.raw 5-c.raw 6-c.raw 7 := by
  have h:=F40.odd_sign3 c.odd c.x c.y c.circle
  have hp (i : Fin n) : c.x i*F40.S3 ((c.y i)^2)=
      c.x i+c.x i*(c.y i)^2/2+(3/8:ℝ)*(c.x i*(c.y i)^4)+
        (5/16:ℝ)*(c.x i*(c.y i)^6) := by
    unfold F40.S3
    ring
  have hs : (∑ i,c.x i*F40.S3 ((c.y i)^2))=
      c.X+c.raw 3/2+3*c.raw 11/8+5*c.raw 12/16 := by
    simp_rw [hp,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum]
    simp only [X,raw,moment,pow_one,pow_zero,mul_one]
    ring
  rw [hs,c.sum_y_eight] at h
  linarith
end F26.Data
namespace F36
open F31 F25 F26
open scoped BigOperators
noncomputable def difference (p q : Code) : Code := subCode p q
noncomputable def square (p : Code) : Code := mul p p
noncomputable def xCode : Code := difference (constCode 1) (varCode 1)
noncomputable def firstCode : Code := difference (difference (constCode 1) (square xCode)) (square (varCode 2))
noncomputable def l1Code : Code := zZj [varCode 0,scale (-1) (varCode 1),
  scale (-1/2) (varCode 5),scale (-3/8) (varCode 6),scale (-5/16) (varCode 7)]
@[simp] lemma zZ34 (v : ℕ → ℝ) (p q : Code) :
    eval v (difference p q)=eval v p-eval v q := by
  exact zZ3n v p q
@[simp] lemma eval_square (v : ℕ → ℝ) (p : Code) :
    eval v (square p)=(eval v p)^2 := by rw [square,eval_mul,pow_two]
@[simp] lemma eval_x {n : ℕ} (c : Data n) : eval c.raw xCode=c.X := by
  simp only [xCode,zZ34,eval_const,eval_var,raw,moment,pow_one,pow_zero,mul_one,X]
  norm_num
noncomputable def linearCode (κ : ℚ) (j : Fin 20) : Code :=
  match j.val with
  | 0 => varCode 1
  | 1 => varCode 0
  | 2 => difference (constCode κ) (varCode 0)
  | 3 => varCode 5
  | 4 => varCode 6
  | 5 => varCode 7
  | 6 => difference (varCode 0) (varCode 5)
  | 7 => difference (difference (varCode 0) (varCode 5)) (varCode 6)
  | 8 => difference (difference (difference (varCode 0) (varCode 5))
      (varCode 6)) (varCode 7)
  | 9 => difference (varCode 5) (varCode 6)
  | 10 => difference (varCode 6) (varCode 7)
  | 11 => difference (varCode 0) (varCode 1)
  | 12 => add (constCode 1) (varCode 2)
  | 13 => difference (constCode 1) (varCode 2)
  | 14 => varCode 22
  | 15 => difference (scale (1/2) (varCode 0)) (varCode 22)
  | 16 => difference (varCode 22) (scale (1/2) (varCode 5))
  | 17 => add (constCode 1) xCode
  | 18 => difference (constCode (3/2)) (varCode 0)
  | _ => constCode 1
def zZ5r {n : ℕ} (c : Data n) (κ : ℚ) (hκ : c.K ≤ (κ:ℝ))
    (j : Fin 20) : 0 ≤ eval c.raw (linearCode κ j) := by
  have hK:=c.zZ2
  have hKmax:=c.K_le
  have hX:=abs_le.mp c.abs_X
  have hY:=abs_le.mp c.abs_Y
  have ht:=abs_le.mp (c.raw_bound 1 (by norm_num) (by norm_num))
  have hV : 0 ≤ c.raw 5 := by simpa only [raw] using c.zZ3s 1 1
  have hW : 0 ≤ c.raw 6 := by simpa only [raw] using c.zZ3s 1 2
  have hT : 0 ≤ c.raw 7 := by simpa only [raw] using c.zZ3s 1 3
  have h4:=c.zZ6b 2
  have h6:=c.zZ6b 4
  have h8:=c.zZ6b 6
  have hVdiff:=c.zZ6a 2 2 0
  have hWdiff:=c.zZ6a 2 4 0
  have h40:=c.zZ3s 0 2
  have h60:=c.zZ3s 0 3
  have h80:=c.zZ3s 0 4
  have h42:=c.zZ3s 2 1
  have h44:=c.zZ3s 2 2
  change 0 ≤ c.moment 0 4 0 at h40
  change 0 ≤ c.moment 0 6 0 at h60
  change 0 ≤ c.moment 0 8 0 at h80
  change 0 ≤ c.moment 4 2 0 at h42
  change 0 ≤ c.moment 4 4 0 at h44
  have hH:=c.zZ8q
  have htX : c.raw 1=1-c.X := by simp only [raw,moment,pow_one,pow_zero,mul_one,X]
  have hKraw:=c.raw_K
  have hYraw:=c.raw_Y
  change c.moment 0 4 0=c.raw 0-c.raw 5 at h4
  change c.moment 0 6 0=c.moment 0 4 0-c.raw 6 at h6
  change c.moment 0 8 0=c.moment 0 6 0-c.raw 7 at h8
  change c.moment 4 2 0=c.raw 5-c.raw 6 at hVdiff
  change c.moment 4 4 0=c.raw 6-c.raw 7 at hWdiff
  fin_cases j <;>
    norm_num [linearCode,zZ34,eval_add,eval_scale,eval_const,eval_var,eval_x] <;>
    linarith
noncomputable def signedIndex (i : Fin 28) : ℕ := if i.val<2 then i.val else i.val+1
def zZat (i : Fin 28) : signedIndex i<29 := by
  unfold signedIndex
  split_ifs <;> omega
def zZau (i : Fin 28) : signedIndex i ≠ 2 := by
  unfold signedIndex
  split_ifs <;> omega
noncomputable def zZ8p (i : Fin 28) (negative : Bool) : Code :=
  add (varCode 0) (scale (if negative then -1 else 1) (varCode (signedIndex i)))
def zZ8r {n : ℕ} (c : Data n) (i : Fin 28) (negative : Bool) :
    0 ≤ eval c.raw (zZ8p i negative) := by
  have h:=abs_le.mp (c.raw_bound (signedIndex i) (zZat i) (zZau i))
  rw [zZ8p,eval_add,eval_scale,eval_var,eval_var,c.raw_K]
  cases negative <;> norm_num <;> linarith
noncomputable def zZo (i : Fin 28) (imaginary negative : Bool) : Code :=
  add (varCode 0) (scale (if negative then -1 else 1)
    (mul (if imaginary then varCode 2 else xCode) (varCode (signedIndex i))))
def zZt {n : ℕ} (c : Data n) (i : Fin 28)
    (imaginary negative : Bool) : 0 ≤ eval c.raw (zZo i imaginary negative) := by
  have hi:=c.raw_bound (signedIndex i) (zZat i) (zZau i)
  have hX:=abs_le.mp (F17.zZ7 c.abs_X hi)
  have hY:=abs_le.mp (F17.zZ7 c.abs_Y hi)
  cases imaginary <;> cases negative <;>
    norm_num [zZo,eval_add,eval_scale,eval_mul,eval_var,eval_x,c.raw_K,c.raw_Y] <;>
    linarith
def zZ49 {n : ℕ} (c : Data n) : 0 ≤ eval c.raw firstCode := by
  have h:=c.first
  change c.X^2+c.Y^2 ≤ 1 at h
  rw [firstCode,zZ34,zZ34,eval_const,eval_square,eval_square,
    eval_x,eval_var,c.raw_Y]
  norm_num
  linarith
def zZ5k {n : ℕ} (c : Data n) : 0 ≤ eval c.raw l1Code := by
  have h:=c.oriented_L1
  rw [l1Code,zZ2x]
  norm_num [eval_scale,eval_var]
  rw [c.raw_K]
  have htX : c.raw 1=1-c.X := by simp only [raw,moment,pow_one,pow_zero,mul_one,X]
  rw [htX]
  linarith
end F36
namespace F7
open F31
open scoped BigOperators
inductive Nonnegative (α : Type*) where
  | leaf (a : α)
  | mul (a b : Nonnegative α)
  | scale (numerator denominator : ℕ) (a : Nonnegative α)
  | square (p : Code)
deriving Repr
noncomputable def Nonnegative.polynomial {α : Type*} (atom : α → Code) : Nonnegative α → Code
  | .leaf a => atom a
  | .mul a b => F31.mul (a.polynomial atom) (b.polynomial atom)
  | .scale n d a => F31.scale ((n:ℚ)/(d:ℚ)) (a.polynomial atom)
  | .square p => F31.mul p p
def Nonnegative.sound {α : Type*} (v : ℕ → ℝ) (atom : α → Code)
    (hatom : ∀ a,0 ≤ eval v (atom a)) (e : Nonnegative α) :
    0 ≤ eval v (e.polynomial atom) := by
  induction e with
  | leaf a => exact hatom a
  | mul a b ha hb =>
    rw [Nonnegative.polynomial,eval_mul]
    exact mul_nonneg ha hb
  | scale n d a ha =>
    rw [Nonnegative.polynomial,eval_scale]
    exact mul_nonneg (by positivity) ha
  | square p =>
    rw [Nonnegative.polynomial,eval_mul]
    exact mul_self_nonneg _
end F7
namespace F38
open scoped BigOperators
open F31 F26 F25 F36 F30
noncomputable def sumCode (ps : List Code) : Code := zZj ps
@[simp] lemma zZ3o (v : ℕ → ℝ) (ps : List Code) :
    eval v (sumCode ps)=(ps.map (eval v)).sum := zZ2x v ps
noncomputable def leadingCode : Code := sumCode [
  scale (1/2) (subCode (square xCode) (constCode 1)),square (varCode 2),
  scale (-1/4) (varCode 0),scale (-1/4) (mul xCode (varCode 3)),
  scale (-1/4) (mul (varCode 2) (varCode 4)),scale (4627/5760) (varCode 0),
  scale (559/1920) (varCode 5),scale (-35/1152) (varCode 6),scale (1/960) (varCode 7)]
def zZ39 {n : ℕ} (c : Data n) : eval c.raw leadingCode=c.zZ5m := by
  simp only [leadingCode,zZ3o,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,eval_scale,zZ3n,eval_square,eval_mul,eval_x,eval_const,
    eval_var,c.raw_K,c.raw_Y]
  unfold Data.zZ5m
  norm_num
  ring
noncomputable def refinedCode : Code := subCode leadingCode (sumCode [scale (127/5760) (varCode 0),
  scale (1/4) (square (varCode 2)),scale (49/1920) (varCode 5),
  scale (1/1152) (varCode 6),scale (1/960) (varCode 7)])
noncomputable def lambda : Fin 7 → ℚ := ![-1/2,-1/4,0,1/8,1/4,1/2,1]
noncomputable def oddCubeCode (j : Fin 7) : Code := sumCode [varCode 0,square xCode,constCode (-1),
  scale (-2*lambda j) (mul xCode (varCode 3)),scale (2*lambda j) (varCode 5),
  scale ((lambda j)^2) (subCode (square (varCode 3)) (varCode 6))]
def zZ6n {n : ℕ} (c : Data n) (j : Fin 7) :
    0 ≤ eval c.raw (oddCubeCode j) := by
  have hlo : (-1/2:ℝ) ≤ (lambda j:ℝ) := by fin_cases j <;> norm_num [lambda]
  have hhi : (lambda j:ℝ) ≤ 1 := by fin_cases j <;> norm_num [lambda]
  have h:=c.zZ6p hlo hhi
  convert h using 1
  simp only [oddCubeCode,zZ3o,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,eval_scale,zZ3n,eval_square,eval_mul,eval_x,eval_const,
    eval_var,c.raw_K,c.raw_Y,Rat.cast_neg,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_one,add_zero]
  ring
noncomputable def signPart : Fin 3 → Code
  | ⟨0,_⟩ => sumCode [xCode,scale (1/2) (varCode 3)]
  | ⟨1,_⟩ => sumCode [xCode,scale (1/2) (varCode 3),scale (3/8) (varCode 11)]
  | ⟨2,_⟩ => sumCode [xCode,scale (1/2) (varCode 3),scale (3/8) (varCode 11),
      scale (5/16) (varCode 12)]
noncomputable def zZaq : Fin 3 → Code
  | ⟨0,_⟩ => subCode (varCode 0) (varCode 5)
  | ⟨1,_⟩ => subCode (subCode (varCode 0) (varCode 5)) (varCode 6)
  | ⟨2,_⟩ => subCode (subCode (subCode (varCode 0) (varCode 5)) (varCode 6)) (varCode 7)
noncomputable def oddSignCode (j : Fin 3) : Code := sumCode [square (signPart j),zZaq j,constCode (-1)]
def zZ6o {n : ℕ} (c : Data n) (j : Fin 3) :
    0 ≤ eval c.raw (oddSignCode j) := by
  have h1:=c.zZ6s
  have h2:=c.zZ6u
  have h3:=c.zZ6t
  fin_cases j <;>
    norm_num [oddSignCode,signPart,zZaq,zZ3o,zZ3n,
      eval_square,eval_x,eval_var,eval_const,eval_scale,c.raw_K] <;> nlinarith
noncomputable def thirdCode : Code := sumCode [
  square (subCode xCode (scale 4 (varCode 3))),
  square (subCode (scale 3 (varCode 2)) (scale 4 (varCode 4))),
  scale (-1) (square xCode),scale (-1) (square (varCode 2)),scale 9 (varCode 0)]
noncomputable def fifthCode : Code := sumCode [
  square (sumCode [xCode,scale (-12) (varCode 3),scale 16 (varCode 11)]),
  square (sumCode [scale 5 (varCode 2),scale (-20) (varCode 4),scale 16 (varCode 13)]),
  scale (-1) (square xCode),scale (-1) (square (varCode 2)),scale 57 (varCode 0)]
def zZbd {n : ℕ} (c : Data n) : 0 ≤ eval c.raw thirdCode := by
  have hU:=c.raw_bound 3 (by norm_num) (by norm_num)
  have h:=F17.zZbe (Z:=c.raw 4) c.abs_X hU c.Y_square_le
  norm_num [thirdCode,zZ3o,zZ3n,eval_square,eval_x,eval_var,
    eval_const,eval_scale,c.raw_K,c.raw_Y]
  linarith
def zZ46 {n : ℕ} (c : Data n) : 0 ≤ eval c.raw fifthCode := by
  have hU:=c.raw_bound 3 (by norm_num) (by norm_num)
  have hU2:=c.raw_bound 11 (by norm_num) (by norm_num)
  have h:=F17.zZ47 (Z:=c.raw 4) (Z₅:=c.raw 13) c.abs_X hU hU2 c.Y_square_le
  norm_num [fifthCode,zZ3o,zZ3n,eval_square,eval_x,eval_var,
    eval_const,eval_scale,c.raw_K,c.raw_Y]
  nlinarith
noncomputable def zZf : Fin 4 → Fin 13 := ![6,10,11,12]
noncomputable def massCode (j : Fin 4) : Code := integral (zZb0 (zZf j))
noncomputable def secondCode (j : Fin 4) : Code := integral
  (pointMul (zZb0 (zZf j)) (zZb0 (zZf j)))
noncomputable def zZbb (j : Fin 4) : Code := integral
  (pointMul (pointMul (zZb0 (zZf j)) (zZb0 (zZf j)))
    (zZb0 (zZf j)))
noncomputable def zZd (j : Fin 4) : Code := subCode (square (massCode j)) (secondCode j)
noncomputable def newtonCode (j : Fin 4) : Code := sumCode [mul (square (massCode j)) (massCode j),
  scale (-3) (mul (massCode j) (secondCode j)),scale 2 (zZbb j)]
def zZg (j : Fin 4) :
    (∀ a ∈ zZb0 (zZf j),a.2.degree ≤ 8) ∧
    (∀ a ∈ pointMul (zZb0 (zZf j)) (zZb0 (zZf j)),
      a.2.degree ≤ 8) ∧
    (∀ a ∈ pointMul (pointMul (zZb0 (zZf j))
      (zZb0 (zZf j))) (zZb0 (zZf j)),a.2.degree ≤ 8) := by
  fin_cases j <;> decide
def eval_mass {n : ℕ} (c : Data n) (j : Fin 4) :
    eval c.raw (massCode j)=∑ i,pointValue c i (zZb0 (zZf j)) :=
  eval_integral c _ (zZg j).1
def eval_second {n : ℕ} (c : Data n) (j : Fin 4) :
    eval c.raw (secondCode j)=∑ i,(pointValue c i (zZb0 (zZf j)))^2 := by
  rw [secondCode,eval_integral c _ (zZg j).2.1]
  simp only [zZ7f,pow_two]
def zZ3p {n : ℕ} (c : Data n) (j : Fin 4) :
    eval c.raw (zZbb j)=∑ i,(pointValue c i (zZb0 (zZf j)))^3 := by
  rw [zZbb,eval_integral c _ (zZg j).2.2]
  simp only [zZ7f,pow_succ,pow_zero,one_mul]
def zZ60 {n : ℕ} (c : Data n) (j : Fin 4) : 0 ≤ eval c.raw (massCode j) := by
  rw [eval_mass]
  exact Finset.sum_nonneg (fun i _ => zZb1 c _ i)
def zZe {n : ℕ} (c : Data n) (j : Fin 4) :
    0 ≤ eval c.raw (zZd j) := by
  rw [zZd,zZ3n,eval_square,eval_mass,eval_second]
  exact sub_nonneg.mpr (F1.zZ6j _
    (fun i => zZb1 c _ i))
def zZ6h {n : ℕ} (c : Data n) (j : Fin 4) :
    0 ≤ eval c.raw (newtonCode j) := by
  have h:=F1.zZbc n
    (fun i => pointValue c i (zZb0 (zZf j)))
    (fun i => zZb1 c _ i)
  norm_num [newtonCode,zZ3o,eval_mul,eval_square,eval_scale,eval_mass,
    eval_second,zZ3p]
  nlinarith
inductive Atom where
  | linear (j : Fin 20)
  | rawBound (j : Fin 28) (negative : Bool)
  | boundedProduct (j : Fin 28) (imaginary negative : Bool)
  | oddCube (j : Fin 7)
  | oddSign (j : Fin 3)
  | first | l1 | knownLeading | refinedLeading | minorImag | third | fifth
  | mass (j : Fin 4)
  | atomicSquare (j : Fin 4)
  | newton (j : Fin 4)
  | nonpositiveEnergy | zero
deriving DecidableEq,Repr
noncomputable def Atom.polynomial (κ : ℚ) (energy : Code) : Atom → Code
  | .linear j => linearCode κ j
  | .rawBound j s => zZ8p j s
  | .boundedProduct j b s => zZo j b s
  | .oddCube j => oddCubeCode j
  | .oddSign j => oddSignCode j
  | .first => firstCode
  | .l1 => l1Code
  | .knownLeading => subCode leadingCode (scale (1/64) (varCode 0))
  | .refinedLeading => refinedCode
  | .minorImag => subCode (varCode 0) (square (varCode 2))
  | .third => thirdCode
  | .fifth => fifthCode
  | .mass j => massCode j
  | .atomicSquare j => zZd j
  | .newton j => newtonCode j
  | .nonpositiveEnergy => scale (-1) energy
  | .zero => []
def Atom.sound {n : ℕ} (c : Data n) (κ : ℚ) (energy : Code)
    (hκ : c.K ≤ (κ:ℝ)) (hE : eval c.raw energy ≤ 0) (a : Atom) :
    0 ≤ eval c.raw (a.polynomial κ energy) := by
  cases a with
  | linear j => exact zZ5r c κ hκ j
  | rawBound j s => exact zZ8r c j s
  | boundedProduct j b s => exact zZt c j b s
  | oddCube j => exact zZ6n c j
  | oddSign j => exact zZ6o c j
  | first => exact zZ49 c
  | l1 => exact zZ5k c
  | knownLeading =>
    have h:=c.zZ5n
    rw [Atom.polynomial,zZ3n,zZ39,eval_scale,eval_var,c.raw_K]
    norm_num
    linarith
  | refinedLeading =>
    have h:=c.zZ5o
    norm_num [Atom.polynomial,refinedCode,zZ3n,zZ39,zZ3o,
      eval_scale,eval_square,eval_var,c.raw_K,c.raw_Y]
    linarith
  | minorImag =>
    simpa only [Atom.polynomial,zZ3n,eval_var,eval_square,c.raw_K,c.raw_Y]
      using sub_nonneg.mpr c.Y_square_le
  | third => exact zZbd c
  | fifth => exact zZ46 c
  | mass j => exact zZ60 c j
  | atomicSquare j => exact zZe c j
  | newton j => exact zZ6h c j
  | nonpositiveEnergy => simpa only [Atom.polynomial,eval_scale,Rat.cast_neg,
      Rat.cast_one,neg_one_mul] using neg_nonneg.mpr hE
  | zero => simp only [Atom.polynomial,eval_nil,le_refl]
def zZ43 {n : ℕ} (c : Data n) (κ : ℚ) (energy : Code)
    (hκ : c.K ≤ (κ:ℝ)) (hE : eval c.raw energy ≤ 0)
    (e : F7.Nonnegative Atom) :
    0 ≤ eval c.raw (e.polynomial (Atom.polynomial κ energy)) :=
  e.sound c.raw _ (Atom.sound c κ energy hκ hE)
end F38
namespace F34
open F31
noncomputable def oddVariable : ℕ → Bool
  | 2 | 4 | 8 | 9 | 10 | 13 | 14 | 15 | 17 | 19 | 21 | 23 | 25 | 27 => true
  | _ => false
noncomputable def reflected (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  if oddVariable i then -v i else v i
noncomputable def zZap : List ℕ → ℚ
  | [] => 1
  | i::m => (if oddVariable i then -1 else 1)*zZap m
noncomputable def reflectCode (p : Code) : Code := p.map fun a => (a.1,a.2*zZap a.1)
noncomputable def evenCode (p : Code) : Code :=
  zZj [scale (1/2) p,scale (1/2) (reflectCode p)]
def zZ91 (v : ℕ → ℝ) (m : List ℕ) :
    ((m.map (reflected v)).prod)=(zZap m:ℝ)*(m.map v).prod := by
  induction m with
  | nil => simp [zZap]
  | cons i m ih =>
    simp only [List.map_cons,List.prod_cons,zZap,Rat.cast_mul]
    rw [ih]
    cases hi : oddVariable i <;> simp only [reflected,hi,Bool.false_eq_true,
      if_false,if_true,Rat.cast_one,Rat.cast_neg,one_mul,neg_mul] <;> ring
def zZ3j (v : ℕ → ℝ) (p : Code) :
    eval v (reflectCode p)=eval (reflected v) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [reflectCode,List.map_cons,eval_cons] at ih ⊢
    rw [ih,zZ91]
    push_cast
    ring
def eval_even (v : ℕ → ℝ) (p : Code) :
    eval v (evenCode p)=(eval v p+eval (reflected v) p)/2 := by
  rw [evenCode,zZ2x]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    eval_scale,zZ3j]
  norm_num
  ring
end F34
namespace F26
open scoped BigOperators
variable {n : ℕ}
noncomputable def Data.reflection (c : Data n) : Data n := {
  x := c.x
  y := fun i => -c.y i
  sigma := c.sigma
  circle := fun i => by simpa only [neg_sq] using c.circle i
  signs := c.signs
  alignment := c.alignment
  population := c.population
  centered := by simp only [mul_neg,Finset.sum_neg_distrib,c.centered,neg_zero]
  odd := c.odd
  first := by simpa only [Finset.sum_neg_distrib,neg_sq] using c.first
  minor := by simpa only [neg_sq] using c.minor }
def zZ92 (c : Data n) : c.reflection.K=c.K := by simp only [K,Data.reflection,neg_sq]
def moment_reflection (c : Data n) (a b d : ℕ) :
    c.reflection.moment a b d=(-1:ℝ)^b*c.moment a b d := by
  change (∑ i,(c.x i)^a*(-c.y i)^b*(c.u i)^d)=
    (-1:ℝ)^b*(∑ i,(c.x i)^a*(c.y i)^b*(c.u i)^d)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show (-c.y i)^b=(-1:ℝ)^b*(c.y i)^b from neg_pow _ _]
  ring
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ8s (c : Data n) (i : ℕ) :
    c.reflection.raw i=F34.reflected c.raw i := by
  by_cases hi : i<30
  · interval_cases i <;>
      norm_num [raw,moment_reflection,F34.reflected,
        F34.oddVariable]
  · obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le (by omega : 30 ≤ i)
    have hieq : i=j+30 := by omega
    rw [hieq]
    rfl
def zZ35 (c : Data n) (p : F31.Code) :
    F31.eval c.raw (F34.evenCode p)=
      (F31.eval c.raw p+F31.eval c.reflection.raw p)/2 := by
  rw [F34.eval_even]
  have he : F34.reflected c.raw=c.reflection.raw :=
    funext (fun i => (zZ8s c i).symm)
  rw [he]
end F26
namespace F21
open scoped BigOperators
noncomputable def Positive {κ : Type*} [Fintype κ] (M : κ → κ → ℝ) : Prop :=
  ∀ a : κ → ℝ,0 ≤ ∑ i,∑ j,a i*a j*M i j
def zZ7r {κ : Type*} [Fintype κ] {M N : κ → κ → ℝ}
    (hM : Positive M) (h : ∀ i j,M i j=N i j) : Positive N := by
  intro a
  simpa only [h] using hM a
def zZ7x {κ : Type*} [Fintype κ] {M : κ → κ → ℝ} (hM : Positive M)
    {c : ℝ} (hc : 0 ≤ c) : Positive (fun i j => c*M i j) := by
  intro a
  have he : (∑ i,∑ j,a i*a j*(c*M i j))=c*(∑ i,∑ j,a i*a j*M i j) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [he]
  exact mul_nonneg hc (hM a)
def zZ7v {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (f : κ → ι → ℝ) (hw : ∀ i,0 ≤ w i) :
    Positive (fun a b => ∑ i,w i*f a i*f b i) := by
  intro a
  rw [F30.zZ8x]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
def zZ5q {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (f : κ → ι → ℝ) (a : κ → ℝ) :
    (∑ j,a j*(∑ i,w i*f j i))=∑ i,w i*(∑ j,a j*f j i) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
def zZ7s {n : ℕ} {κ : Type*} [Fintype κ]
    (w : Fin n → ℝ) (f : κ → Fin n → ℝ) (hw : ∀ i,0 ≤ w i) :
    Positive (fun a b => (∑ i,w i)*(∑ i,w i*f a i*f b i)-
      (∑ i,w i*f a i)*(∑ i,w i*f b i)) := by
  intro a
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  have hfirst : (∑ i,∑ j,a i*a j*((∑ k,w k)*(∑ k,w k*f i k*f j k)))=
      (∑ k,w k)*(∑ i,∑ j,a i*a j*(∑ k,w k*f i k*f j k)) := by
    calc
      _ = ∑ i,∑ j,(∑ k,w k)*(a i*a j*(∑ k,w k*f i k*f j k)) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
      _ = _ := by simp_rw [←Finset.mul_sum]
  have hsecond : (∑ i,∑ j,a i*a j*((∑ k,w k*f i k)*(∑ k,w k*f j k)))=
      (∑ i,a i*(∑ k,w k*f i k))^2 := by
    rw [pow_two,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [hfirst,hsecond,F30.zZ8x,zZ5q]
  have h:=F39.zZd1 w (fun k => ∑ i,a i*f i k) hw
  linarith
def zZ3z {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (∑ i,∑ j,if j=i then 0 else A i j)=(∑ i,∑ j,A i j)-∑ i,A i i := by
  have he (i : Fin n) : (∑ j,if j=i then 0 else A i j)=(∑ j,A i j)-A i i := by
    have hpoint (j : Fin n) : A i j=(if j=i then 0 else A i j)+(if j=i then A i j else 0) := by
      by_cases h : j=i <;> simp [h]
    have hs:=Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hpoint j)
    rw [Finset.sum_add_distrib] at hs
    have hd : (∑ j,if j=i then A i j else 0)=A i i := by simp
    rw [hd] at hs
    linarith
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
def zZ7o {n : ℕ} {κ : Type*} [Fintype κ]
    (w : Fin n → ℝ) (f g : κ → Fin n → ℝ) (hw : ∀ i,0 ≤ w i) :
    Positive (fun a b =>
      (∑ i,w i*f a i*f b i)*(∑ i,w i*g a i*g b i)-
      ∑ i,(w i)^2*f a i*g a i*f b i*g b i) := by
  have h:=zZ7v
    (fun ij : Fin n × Fin n => if ij.2=ij.1 then 0 else w ij.1*w ij.2)
    (fun a ij => f a ij.1*g a ij.2)
    (fun ij => by split_ifs <;> first | exact le_rfl | exact mul_nonneg (hw _) (hw _))
  apply zZ7r h
  intro a b
  simp only [Fintype.sum_prod_type]
  have he : (∑ i,∑ j,
      (if j=i then 0 else w i*w j)*(f a i*g a j)*(f b i*g b j))=
      ∑ i,∑ j,if j=i then 0 else (w i*f a i*f b i)*(w j*g a j*g b j) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hji : j=i <;> simp only [hji,if_true,if_false,zero_mul] <;> ring
  rw [he,zZ3z,←Finset.sum_mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)
end F21
namespace F21
open scoped BigOperators
def zZ1m {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ) :
    (∑ i,∑ j,∑ k,if j=i then A i j k else 0)=∑ i,∑ k,A i i k := by
  apply Finset.sum_congr rfl
  intro i hi
  have he (j : Fin n) : (∑ k,if j=i then A i j k else 0)=
      if j=i then (∑ k,A i j k) else 0 := by
    by_cases h : j=i <;> simp [h]
  simp_rw [he]
  simp
def zZ1l {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ) :
    (∑ i,∑ j,∑ k,if k=i then A i j k else 0)=∑ i,∑ j,A i j i := by simp
def zZ1n {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ) :
    (∑ i,∑ j,∑ k,if k=j then A i j k else 0)=∑ i,∑ j,A i j j := by simp
def zZ1k {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ) :
    (∑ i,∑ j,∑ k,if j=i ∧ k=i then A i j k else 0)=∑ i,A i i i := by
  apply Finset.sum_congr rfl
  intro i hi
  have he (j : Fin n) : (∑ k,if j=i ∧ k=i then A i j k else 0)=
      if j=i then A i j i else 0 := by
    by_cases h : j=i <;> simp [h]
  simp_rw [he]
  simp
def zZbs {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ) :
    (∑ i,∑ j,∑ k,A i j k)-
      (∑ i,∑ k,A i i k)-(∑ i,∑ j,A i j i)-
      (∑ i,∑ j,A i j j)+2*(∑ i,A i i i)=
      ∑ i,∑ j,∑ k,if i ≠ j ∧ i ≠ k ∧ j ≠ k then A i j k else 0 := by
  classical
  have hp (i j k : Fin n) :
      A i j k-(if j=i then A i j k else 0)-(if k=i then A i j k else 0)-
        (if k=j then A i j k else 0)+2*(if j=i ∧ k=i then A i j k else 0)=
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then A i j k else 0 := by
    by_cases h1 : j=i
    · subst j
      by_cases h2 : k=i
      · subst k; simp <;> ring
      · simp [h2,Ne.symm h2] <;> ring
    · by_cases h2 : k=i
      · subst k; simp [h1,Ne.symm h1] <;> ring
      · by_cases h3 : k=j
        · subst k; simp [h1,Ne.symm h1] <;> ring
        · simp [h1,h2,h3,Ne.symm h1,Ne.symm h2,Ne.symm h3]
  have hs : (∑ i,∑ j,∑ k,
      (A i j k-(if j=i then A i j k else 0)-(if k=i then A i j k else 0)-
        (if k=j then A i j k else 0)+2*(if j=i ∧ k=i then A i j k else 0)))=
        ∑ i,∑ j,∑ k,if i ≠ j ∧ i ≠ k ∧ j ≠ k then A i j k else 0 := by
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
      (fun j _ => Finset.sum_congr rfl (fun k _ => hp i j k)))
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at hs
  rw [zZ1m,zZ1l,zZ1n,zZ1k] at hs
  exact hs
def zZ8a {n : ℕ} (f g h : Fin n → ℝ) :
    (∑ i,∑ j,∑ k,f i*g j*h k)=(∑ i,f i)*(∑ j,g j)*(∑ k,h k) := by
  calc
    _ = ∑ i,∑ j,(f i*g j)*(∑ k,h k) := by simp_rw [Finset.mul_sum]
    _ = (∑ i,∑ j,f i*g j)*(∑ k,h k) := by simp_rw [Finset.sum_mul]
    _ = _ := by rw [←Finset.sum_mul_sum]
def zZ7p {n : ℕ} {κ : Type*} [Fintype κ]
    (w : Fin n → ℝ) (f g h : κ → Fin n → ℝ) (hw : ∀ i,0 ≤ w i) :
    Positive (fun a b =>
      (∑ i,w i*f a i*f b i)*(∑ i,w i*g a i*g b i)*(∑ i,w i*h a i*h b i)-
      (∑ i,(w i)^2*f a i*f b i*g a i*g b i)*(∑ i,w i*h a i*h b i)-
      (∑ i,(w i)^2*f a i*f b i*h a i*h b i)*(∑ i,w i*g a i*g b i)-
      (∑ i,(w i)^2*g a i*g b i*h a i*h b i)*(∑ i,w i*f a i*f b i)+
      2*(∑ i,(w i)^3*f a i*f b i*g a i*g b i*h a i*h b i)) := by
  classical
  have hpsd:=zZ7v
    (fun ijk : Fin n × Fin n × Fin n =>
      if ijk.1 ≠ ijk.2.1 ∧ ijk.1 ≠ ijk.2.2 ∧ ijk.2.1 ≠ ijk.2.2
      then w ijk.1*w ijk.2.1*w ijk.2.2 else 0)
    (fun a ijk => f a ijk.1*g a ijk.2.1*h a ijk.2.2)
    (fun ijk => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _)
      · exact le_rfl)
  apply zZ7r hpsd
  intro a b
  simp only [Fintype.sum_prod_type]
  let A : Fin n → Fin n → Fin n → ℝ := fun i j k =>
    w i*w j*w k*(f a i*g a j*h a k)*(f b i*g b j*h b k)
  have he : (∑ i,∑ j,∑ k,
      (if i ≠ j ∧ i ≠ k ∧ j ≠ k then w i*w j*w k else 0)*
        (f a i*g a j*h a k)*(f b i*g b j*h b k))=
      ∑ i,∑ j,∑ k,if i ≠ j ∧ i ≠ k ∧ j ≠ k then A i j k else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    split_ifs <;> simp only [A,zero_mul]
  rw [he,←zZbs]
  have hall : (∑ i,∑ j,∑ k,A i j k)=
      (∑ i,w i*f a i*f b i)*(∑ i,w i*g a i*g b i)*(∑ i,w i*h a i*h b i) := by
    rw [←zZ8a]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
      (fun j _ => Finset.sum_congr rfl (fun k _ => by dsimp [A];ring)))
  have h12 : (∑ i,∑ k,A i i k)=
      (∑ i,(w i)^2*f a i*f b i*g a i*g b i)*(∑ i,w i*h a i*h b i) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => by dsimp [A];ring))
  have h13 : (∑ i,∑ j,A i j i)=
      (∑ i,(w i)^2*f a i*f b i*h a i*h b i)*(∑ i,w i*g a i*g b i) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by dsimp [A];ring))
  have h23 : (∑ i,∑ j,A i j j)=
      (∑ i,w i*f a i*f b i)*(∑ i,(w i)^2*g a i*g b i*h a i*h b i) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by dsimp [A];ring))
  have h123 : (∑ i,A i i i)=∑ i,(w i)^3*f a i*f b i*g a i*g b i*h a i*h b i :=
    Finset.sum_congr rfl (fun i _ => by dsimp [A];ring)
  rw [hall,h12,h13,h23,h123]
  ring
end F21
namespace F22
open scoped BigOperators
open F31 F30 F26
inductive Weight where
  | standard (j : Fin 13)
  | mul (a b : Weight)
  | scale (numerator denominator : ℕ) (a : Weight)
deriving DecidableEq,Repr
noncomputable def Weight.polynomial : Weight → PointCode
  | .standard j => zZb0 j
  | .mul a b => pointMul a.polynomial b.polynomial
  | .scale a b w => pointScale ((a:ℚ)/(b:ℚ)) w.polynomial
def Weight.sound {n : ℕ} (c : Data n) (w : Weight) (i : Fin n) :
    0 ≤ pointValue c i w.polynomial := by
  induction w with
  | standard j => exact zZb1 c j i
  | mul a b ha hb =>
    rw [Weight.polynomial,zZ7f]
    exact mul_nonneg ha hb
  | scale a b w hw =>
    rw [Weight.polynomial,zZ7g]
    exact mul_nonneg (by positivity) hw
abbrev Degrees (w : PointCode) : Prop := ∀ a ∈ w,a.2.degree ≤ 8
noncomputable def zZal (w : PointCode) (e : Exponent) : Code := integral (shift w e)
def zZ3m {n : ℕ} (c : Data n) (w : PointCode) (e : Exponent)
    (h : Degrees (shift w e)) :
    eval c.raw (zZal w e)=∑ i,pointValue c i w*e.value c i :=
  zZ38 c w e h
noncomputable def pointMatrix {r : ℕ} (w : Weight) (f : Fin r → Exponent) : Fin r → Fin r → Code :=
  fun i j => zZal w.polynomial ((f i).add (f j))
def zZ7j {n r : ℕ} (c : Data n) (w : Weight) (f : Fin r → Exponent)
    (h : ∀ i j,Degrees (shift w.polynomial ((f i).add (f j)))) :
    F21.Positive (fun i j => eval c.raw (pointMatrix w f i j)) :=
  zZ4p c w.polynomial f (fun i => w.sound c i) h
noncomputable def zZ1s {r : ℕ} (w : Weight) (f : Fin r → Exponent) : Fin r → Fin r → Code :=
  fun i j => subCode (mul (integral w.polynomial) (pointMatrix w f i j))
    (mul (zZal w.polynomial (f i)) (zZal w.polynomial (f j)))
def zZ1t {n r : ℕ} (c : Data n) (w : Weight) (f : Fin r → Exponent)
    (hm : Degrees w.polynomial)
    (hf : ∀ i,Degrees (shift w.polynomial (f i)))
    (hff : ∀ i j,Degrees (shift w.polynomial ((f i).add (f j)))) :
    F21.Positive (fun i j => eval c.raw (zZ1s w f i j)) := by
  have hp:=F21.zZ7s (fun i => pointValue c i w.polynomial)
    (fun a i => (f a).value c i) (fun i => w.sound c i)
  apply F21.zZ7r hp
  intro i j
  rw [zZ1s,zZ3n,eval_mul,eval_mul,
    eval_integral c _ hm,zZ3m c _ _ (hf i),zZ3m c _ _ (hf j),
    pointMatrix,zZ3m c _ _ (hff i j)]
  have he : (∑ k,pointValue c k w.polynomial*((f i).add (f j)).value c k)=
      ∑ k,pointValue c k w.polynomial*(f i).value c k*(f j).value c k := by
    exact Finset.sum_congr rfl (fun k _ => by rw [Exponent.value_add];ring)
  rw [he]
noncomputable def pairMatrix {r : ℕ} (w : Weight) (f g : Fin r → Exponent) : Fin r → Fin r → Code :=
  fun i j => subCode (mul (pointMatrix w f i j) (pointMatrix w g i j))
    (zZal (pointMul w.polynomial w.polynomial)
      (((f i).add (g i)).add ((f j).add (g j))))
def zZ6y {n r : ℕ} (c : Data n) (w : Weight) (f g : Fin r → Exponent)
    (hf : ∀ i j,Degrees (shift w.polynomial ((f i).add (f j))))
    (hg : ∀ i j,Degrees (shift w.polynomial ((g i).add (g j))))
    (hdiag : ∀ i j,Degrees (shift (pointMul w.polynomial w.polynomial)
      (((f i).add (g i)).add ((f j).add (g j))))) :
    F21.Positive (fun i j => eval c.raw (pairMatrix w f g i j)) := by
  have hp:=F21.zZ7o (fun i => pointValue c i w.polynomial)
    (fun a i => (f a).value c i) (fun a i => (g a).value c i) (fun i => w.sound c i)
  apply F21.zZ7r hp
  intro i j
  rw [pairMatrix,zZ3n,eval_mul,pointMatrix,pointMatrix,
    zZ3m c _ _ (hf i j),zZ3m c _ _ (hg i j),
    zZ3m c _ _ (hdiag i j)]
  simp only [Exponent.value_add,zZ7f]
  congr 1
  · congr 1 <;> apply Finset.sum_congr rfl <;> intro k hk <;> ring
  · exact Finset.sum_congr rfl (fun k _ => by ring)
noncomputable def zZ57 (w : Weight) (f g h : Exponent) : Code :=
  zZal (w.polynomial)
    ((f.add g).add h)
noncomputable def zZ56 (w : Weight) (f g : Exponent) : Code :=
  zZal (w.polynomial) (f.add g)
noncomputable def zZ58 {r : ℕ} (w : Weight) (f g h : Fin r → Exponent) : Fin r → Fin r → Code :=
  fun i j => F38.sumCode [
    mul (mul (pointMatrix w f i j) (pointMatrix w g i j)) (pointMatrix w h i j),
    scale (-1) (mul (zZ56 w ((f i).add (f j)) ((g i).add (g j)))
      (pointMatrix w h i j)),
    scale (-1) (mul (zZ56 w ((f i).add (f j)) ((h i).add (h j)))
      (pointMatrix w g i j)),
    scale (-1) (mul (zZ56 w ((g i).add (g j)) ((h i).add (h j)))
      (pointMatrix w f i j)),
    scale 2 (zZ57 w ((f i).add (f j)) ((g i).add (g j)) ((h i).add (h j)))]
def zZ59 {n r : ℕ} (c : Data n) (w : Weight) (f g h : Fin r → Exponent)
    (hidem : ∀ i,pointValue c i w.polynomial=0 ∨ pointValue c i w.polynomial=1)
    (hpoint : ∀ v ∈ [f,g,h],∀ i j,Degrees (shift w.polynomial ((v i).add (v j))))
    (hpair : ∀ v ∈ [f,g,h],∀ z ∈ [f,g,h],∀ i j,
      Degrees (shift (w.polynomial) (((v i).add (v j)).add ((z i).add (z j)))))
    (htriple : ∀ i j,Degrees (shift
      (w.polynomial)
      ((((f i).add (f j)).add ((g i).add (g j))).add ((h i).add (h j))))) :
    F21.Positive (fun i j => eval c.raw (zZ58 w f g h i j)) := by
  have hp:=F21.zZ7p (fun i => pointValue c i w.polynomial)
    (fun a i => (f a).value c i) (fun a i => (g a).value c i)
    (fun a i => (h a).value c i) (fun i => w.sound c i)
  have h2 (i : Fin n) : (pointValue c i w.polynomial)^2=pointValue c i w.polynomial := by
    rcases hidem i with hi | hi <;> norm_num [hi]
  have h3 (i : Fin n) : (pointValue c i w.polynomial)^3=pointValue c i w.polynomial := by
    rcases hidem i with hi | hi <;> norm_num [hi]
  simp_rw [h2,h3] at hp
  apply F21.zZ7r hp
  intro i j
  have hf:=hpoint f (by simp) i j
  have hg:=hpoint g (by simp) i j
  have hh:=hpoint h (by simp) i j
  have hfg:=hpair f (by simp) g (by simp) i j
  have hfh:=hpair f (by simp) h (by simp) i j
  have hgh:=hpair g (by simp) h (by simp) i j
  have hone (v : Fin r → Exponent)
      (hv : Degrees (shift w.polynomial ((v i).add (v j)))) :
      eval c.raw (pointMatrix w v i j)=
        ∑ k,pointValue c k w.polynomial*(v i).value c k*(v j).value c k := by
    rw [pointMatrix,zZ3m c _ _ hv]
    exact Finset.sum_congr rfl (fun k _ => by rw [Exponent.value_add];ring)
  have htwo (v z : Fin r → Exponent)
      (hvz : Degrees (shift (w.polynomial)
        (((v i).add (v j)).add ((z i).add (z j))))) :
      eval c.raw (zZ56 w ((v i).add (v j)) ((z i).add (z j)))=
        ∑ k,pointValue c k w.polynomial*(v i).value c k*(v j).value c k*
          (z i).value c k*(z j).value c k := by
    rw [zZ56,zZ3m c _ _ hvz]
    exact Finset.sum_congr rfl (fun k _ => by
      simp only [Exponent.value_add,zZ7f]
      ring)
  have hthree : eval c.raw (zZ57 w ((f i).add (f j))
      ((g i).add (g j)) ((h i).add (h j)))=
        ∑ k,pointValue c k w.polynomial*(f i).value c k*(f j).value c k*
          (g i).value c k*(g j).value c k*(h i).value c k*(h j).value c k := by
    rw [zZ57,zZ3m c _ _ (htriple i j)]
    exact Finset.sum_congr rfl (fun k _ => by
      simp only [Exponent.value_add,zZ7f]
      ring)
  simp only [zZ58,F38.zZ3o,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,eval_mul,eval_scale,Rat.cast_neg,Rat.cast_one,
    Rat.cast_ofNat]
  rw [hone f hf,hone g hg,hone h hh,htwo f g hfg,htwo f h hfh,htwo g h hgh,hthree]
  ring
noncomputable def outerMatrix {r : ℕ} (p : Code) (f : Fin r → Code) : Fin r → Fin r → Code :=
  fun i j => mul p (mul (f i) (f j))
def zZ6x {n r : ℕ} (c : Data n) (p : Code) (f : Fin r → Code)
    (hp : 0 ≤ eval c.raw p) :
    F21.Positive (fun i j => eval c.raw (outerMatrix p f i j)) := by
  have h:=F21.zZ7v (fun _ : Fin 1 => eval c.raw p)
    (fun (i : Fin r) (_ : Fin 1) => eval c.raw (f i)) (fun _ => hp)
  apply F21.zZ7r h
  intro i j
  simp only [Fin.sum_univ_one,outerMatrix,eval_mul]
  ring
noncomputable def localize {r : ℕ} (p : Code) (M : Fin r → Fin r → Code) : Fin r → Fin r → Code :=
  fun i j => mul p (M i j)
def zZ5s {n r : ℕ} (c : Data n) (p : Code) (M : Fin r → Fin r → Code)
    (hp : 0 ≤ eval c.raw p) (hM : F21.Positive (fun i j => eval c.raw (M i j))) :
    F21.Positive (fun i j => eval c.raw (localize p M i j)) := by
  simp only [localize,eval_mul]
  exact F21.zZ7x hM hp
noncomputable def zZ1w {r : ℕ} (f : Fin r → Code) (M : Fin r → Fin r → Code) :
    Fin r → Fin r → Code := fun i j => mul (mul (f i) (f j)) (M i j)
def zZ1x {n r : ℕ} (c : Data n) (f : Fin r → Code)
    (M : Fin r → Fin r → Code)
    (hM : F21.Positive (fun i j => eval c.raw (M i j))) :
    F21.Positive (fun i j => eval c.raw (zZ1w f M i j)) := by
  intro a
  have hp:=hM (fun i => a i*eval c.raw (f i))
  convert hp using 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [zZ1w,eval_mul]
  ring
end F22
namespace F22
open F30 F26
noncomputable def zZ5a : Fin 3 → Weight
  | ⟨0,_⟩ => .standard 0
  | ⟨1,_⟩ => .scale 1 2 (.standard 7)
  | ⟨2,_⟩ => .scale 1 2 (.standard 8)
def zZ5b {n : ℕ} (c : Data n) (j : Fin 3) (i : Fin n) :
    pointValue c i (zZ5a j).polynomial=0 ∨
      pointValue c i (zZ5a j).polynomial=1 := by
  rcases c.signs i with hs | hs <;> fin_cases j <;>
    norm_num [zZ5a,Weight.polynomial,pointScale,zZb0,
      pointValue,Exponent.value,u,hs] <;>
    first | (left;ring1) | (right;ring1)
end F22
namespace F21
open scoped BigOperators
def zZbp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : ι → ι → ℝ) (C : κ → ι → ℝ) (a : κ → ℝ) :
    (∑ i,∑ j,a i*a j*(∑ k,∑ l,C i k*C j l*M k l))=
      ∑ k,∑ l,(∑ i,a i*C i k)*(∑ j,a j*C j l)*M k l := by
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  calc
    _ = ∑ i,∑ k,∑ j,∑ l,a i*a j*(C i k*C j l*M k l) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ k,∑ i,∑ j,∑ l,a i*a j*(C i k*C j l*M k l) := Finset.sum_comm
    _ = ∑ k,∑ l,∑ i,∑ j,a i*a j*(C i k*C j l*M k l) := by
      apply Finset.sum_congr rfl
      intro k hk
      calc
        _ = ∑ i,∑ l,∑ j,a i*a j*(C i k*C j l*M k l) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
def zZ7y {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : ι → ι → ℝ) (hM : Positive M) (C : κ → ι → ℝ) :
    Positive (fun i j => ∑ k,∑ l,C i k*C j l*M k l) := by
  intro a
  rw [zZbp]
  exact hM (fun k => ∑ i,a i*C i k)
def zZ7w {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : ι → ι → ℝ) (hM : Positive M) (f : κ → ι) :
    Positive (fun i j => M (f i) (f j)) := by
  classical
  have h:=zZ7y M hM (fun i k => if k=f i then (1:ℝ) else 0)
  apply zZ7r h
  intro i j
  simp
end F21
namespace F23
open scoped BigOperators
open F31 F26
def zZ42 {n : ℕ} (c : Data n) (κ : ℚ) (energy : Code)
    (hκ : c.K ≤ (κ:ℝ)) (hE : eval c.raw energy ≤ 0)
    (hER : eval c.reflection.raw energy ≤ 0)
    (e : F7.Nonnegative F38.Atom) :
    0 ≤ eval c.raw (F34.evenCode
      (e.polynomial (F38.Atom.polynomial κ energy))) := by
  rw [zZ35]
  have h1:=F38.zZ43 c κ energy hκ hE e
  have hrκ : c.reflection.K ≤ (κ:ℝ) := by rw [zZ92];exact hκ
  have h2:=F38.zZ43 c.reflection κ energy hrκ hER e
  positivity
end F23
namespace F37
open F31 F26
structure Descriptor where
  numerator : ℕ
  denominator : ℕ
  expression : F7.Nonnegative F38.Atom
deriving Repr
noncomputable def Descriptor.polynomial (κ : ℚ) (energy : Code) (d : Descriptor) : Code :=
  scale ((d.numerator:ℚ)/(d.denominator:ℚ))
    (F34.evenCode (d.expression.polynomial (F38.Atom.polynomial κ energy)))
def Descriptor.sound {n : ℕ} (c : Data n) (κ : ℚ) (energy : Code)
    (hκ : c.K ≤ (κ:ℝ)) (hE : eval c.raw energy ≤ 0)
    (hER : eval c.reflection.raw energy ≤ 0) (d : Descriptor) :
    0 ≤ eval c.raw (d.polynomial κ energy) := by
  rw [Descriptor.polynomial,eval_scale]
  exact mul_nonneg (by positivity)
    (F23.zZ42 c κ energy hκ hE hER d.expression)
end F37
namespace F13
open scoped BigOperators
open F31 F30 F22 F26
abbrev NN := F7.Nonnegative F38.Atom
noncomputable def nnCode (κ : ℚ) (e : NN) : Code :=
  e.polynomial (F38.Atom.polynomial κ [])
def zZ6i {n : ℕ} (c : Data n) (κ : ℚ)
    (hκ : c.K ≤ (κ : ℝ)) (e : NN) : 0 ≤ eval c.raw (nnCode κ e) :=
  F38.zZ43 c κ [] hκ (by simp) e
structure Matrix (κ : ℚ) where
  size : ℕ
  code : Fin size → Fin size → Code
  positive : ∀ {n : ℕ} (c : Data n),c.K ≤ (κ : ℝ) →
    F21.Positive (fun i j => eval c.raw (code i j))
noncomputable def Matrix.zero (κ : ℚ) : Matrix κ :=
  ⟨0,fun _ _ => [],by intro n c hκ a; simp⟩
noncomputable def exponentAt (f : Array Exponent) (i : Fin f.size) : Exponent :=
  f.getD i.val ⟨0,0,0⟩
noncomputable def codeAt (f : Array Code) (i : Fin f.size) : Code := f.getD i.val []
noncomputable def Matrix.outer (κ : ℚ) (e : NN) (f : Array Code) : Matrix κ :=
  ⟨f.size,outerMatrix (nnCode κ e) (codeAt f),by
    intro n c hκ
    exact zZ6x c _ _ (zZ6i c κ hκ e)⟩
noncomputable def Matrix.point (κ : ℚ) (w : Weight) (f : Array Exponent) : Matrix κ :=
  if h : ∀ i j : Fin f.size,
      Degrees (shift w.polynomial ((exponentAt f i).add (exponentAt f j))) then
    ⟨f.size,pointMatrix w (exponentAt f),by
      intro n c hκ
      exact zZ7j c w _ h⟩
  else Matrix.zero κ
noncomputable def Matrix.covariance (κ : ℚ) (w : Weight) (f : Array Exponent) : Matrix κ :=
  if h : Degrees w.polynomial ∧
      (∀ i : Fin f.size,Degrees (shift w.polynomial (exponentAt f i))) ∧
      (∀ i j : Fin f.size,
        Degrees (shift w.polynomial ((exponentAt f i).add (exponentAt f j)))) then
    ⟨f.size,zZ1s w (exponentAt f),by
      intro n c hκ
      exact zZ1t c w _ h.1 h.2.1 h.2.2⟩
  else Matrix.zero κ
noncomputable def Matrix.pair (κ : ℚ) (w : Weight) (f g : Array Exponent) : Matrix κ :=
  let r := f.size
  let F : Fin r → Exponent := fun i => f.getD i.val ⟨0,0,0⟩
  let G : Fin r → Exponent := fun i => g.getD i.val ⟨0,0,0⟩
  if h : (∀ i j,Degrees (shift w.polynomial ((F i).add (F j)))) ∧
      (∀ i j,Degrees (shift w.polynomial ((G i).add (G j)))) ∧
      (∀ i j,Degrees (shift (pointMul w.polynomial w.polynomial)
        (((F i).add (G i)).add ((F j).add (G j))))) then
    ⟨r,pairMatrix w F G,by
      intro n c hκ
      exact zZ6y c w F G h.1 h.2.1 h.2.2⟩
  else Matrix.zero κ
noncomputable def Matrix.triple (κ : ℚ) (j : Fin 3) (f g h : Array Exponent) : Matrix κ :=
  let r := f.size
  let F : Fin r → Exponent := fun i => f.getD i.val ⟨0,0,0⟩
  let G : Fin r → Exponent := fun i => g.getD i.val ⟨0,0,0⟩
  let H : Fin r → Exponent := fun i => h.getD i.val ⟨0,0,0⟩
  let w := zZ5a j
  if hc : (∀ v ∈ [F,G,H],∀ i k,
      Degrees (shift w.polynomial ((v i).add (v k)))) ∧
      (∀ v ∈ [F,G,H],∀ z ∈ [F,G,H],∀ i k,
        Degrees (shift w.polynomial (((v i).add (v k)).add ((z i).add (z k))))) ∧
      (∀ i k,Degrees (shift w.polynomial
        ((((F i).add (F k)).add ((G i).add (G k))).add ((H i).add (H k))))) then
    ⟨r,zZ58 w F G H,by
      intro n c hκ
      exact zZ59 c w F G H (zZ5b c j)
        hc.1 hc.2.1 hc.2.2⟩
  else Matrix.zero κ
noncomputable def Matrix.localize (κ : ℚ) (e : NN) (M : Matrix κ) : Matrix κ :=
  ⟨M.size,F22.localize (nnCode κ e) M.code,by
    intro n c hκ
    exact zZ5s c _ _ (zZ6i c κ hκ e) (M.positive c hκ)⟩
noncomputable def Matrix.pullback (κ : ℚ) (M : Matrix κ) (indices : Array ℕ) : Matrix κ :=
  if h : 0 < M.size then
    let f : Fin indices.size → Fin M.size := fun i =>
      ⟨indices.getD i.val 0 % M.size,Nat.mod_lt _ h⟩
    ⟨indices.size,fun i j => M.code (f i) (f j),by
      intro n c hκ
      exact F21.zZ7w _ (M.positive c hκ) f⟩
  else Matrix.zero κ
noncomputable def Matrix.diagonal (κ : ℚ) (M : Matrix κ) (f : Array Code) : Matrix κ :=
  let F : Fin M.size → Code := fun i => f.getD i.val []
  ⟨M.size,zZ1w F M.code,by
    intro n c hκ
    exact zZ1x c F M.code (M.positive c hκ)⟩
noncomputable def Matrix.gram (M : Matrix κ) (r : Array ℤ) : Code :=
  F34.evenCode
    (gramCode (fun (i : Fin M.size) (_ : Fin 1) => r.getD i.val 0) M.code)
def Matrix.zZ4r {n : ℕ} (c : Data n) (κ : ℚ)
    (hκ : c.K ≤ (κ : ℝ)) (M : Matrix κ) (r : Array ℤ) :
    0 ≤ eval c.raw (M.gram r) := by
  rw [Matrix.gram,zZ35]
  have h1 := zZ4o c.raw
    (fun (i : Fin M.size) (_ : Fin 1) => r.getD i.val 0) M.code (M.positive c hκ)
  have hrκ : c.reflection.K ≤ (κ : ℝ) := by rw [zZ92]; exact hκ
  have h2 := zZ4o c.reflection.raw
    (fun (i : Fin M.size) (_ : Fin 1) => r.getD i.val 0) M.code (M.positive c.reflection hrκ)
  positivity
structure Direction where
  family : ℕ
  vector : Array ℤ
inductive Term where
  | scalar (numerator exponent template : ℕ)
  | gram (numerator denominator exponent direction : ℕ)
noncomputable def zZd5 : F37.Descriptor := ⟨0,1,.square []⟩
noncomputable def Term.polynomial (κ : ℚ) (energy : Code) (templates : Array F37.Descriptor)
    (families : Array (Matrix κ)) (directions : Array Direction) : Term → Code
  | .scalar a e t => scale ((a : ℚ)/2^e)
      ((templates.getD t zZd5).polynomial κ energy)
  | .gram a b e g =>
      let d := directions.getD g ⟨0,#[]⟩
      scale ((a : ℚ)/((b : ℚ)*2^e))
        ((families.getD d.family (Matrix.zero κ)).gram d.vector)
def Term.sound {n : ℕ} (c : Data n) (κ : ℚ) (energy : Code)
    (templates : Array F37.Descriptor) (families : Array (Matrix κ))
    (directions : Array Direction) (hκ : c.K ≤ (κ : ℝ))
    (hE : eval c.raw energy ≤ 0) (hER : eval c.reflection.raw energy ≤ 0) (t : Term) :
    0 ≤ eval c.raw (t.polynomial κ energy templates families directions) := by
  cases t with
  | scalar a e t =>
    rw [Term.polynomial,eval_scale]
    exact mul_nonneg (by positivity) ((templates.getD t zZd5).sound c κ energy hκ hE hER)
  | gram a b e g =>
    rw [Term.polynomial,eval_scale]
    exact mul_nonneg (by positivity) (Matrix.zZ4r c κ hκ _ _)
noncomputable def sumTerms (κ : ℚ) (energy : Code) (templates : Array F37.Descriptor)
    (families : Array (Matrix κ)) (directions : Array Direction) (ts : List Term) : Code :=
  zZj (ts.map (Term.polynomial κ energy templates families directions))
def zZb6 {n : ℕ} (c : Data n) (κ : ℚ) (energy : Code)
    (templates : Array F37.Descriptor) (families : Array (Matrix κ))
    (directions : Array Direction) (hκ : c.K ≤ (κ : ℝ))
    (hE : eval c.raw energy ≤ 0) (hER : eval c.reflection.raw energy ≤ 0) (ts : List Term) :
    0 ≤ eval c.raw (sumTerms κ energy templates families directions ts) := by
  rw [sumTerms,zZ2x]
  have hall : ∀ t ∈ ts,0 ≤ eval c.raw (t.polynomial κ energy templates families directions) :=
    fun t _ => t.sound c κ energy templates families directions hκ hE hER
  revert hall
  induction ts with
  | nil => intro hall; simp
  | cons t ts ih =>
    intro hall
    have ht := hall t (by simp)
    have hs := ih (fun q hq => hall q (by simp [hq]))
    simpa only [List.map_cons,List.sum_cons] using add_nonneg ht hs
end F13
namespace F15
open F13 F31 F30
noncomputable def a0 : Array Code := #[[([0],1)],[([1],1)],[([2],1)],[([3],1)],[([4],1)],[([5],1)],[([6],1)],[([7],1)],[([8],1)],[([9],1)],[([10],1)],[([11],1)],[([12],1)],[([13],1)],[([14],1)]]
noncomputable def a1 : Array Code := #[[([],1)],[([0],1)],[([1],1)],[([2],1)],[([3],1)],[([4],1)],[([5],1)],[([6],1)],[([7],1)],[([8],1)],[([9],1)],[([10],1)],[([11],1)],[([12],1)],[([13],1)],[([14],1)]]
noncomputable def a2 : Array Exponent := #[⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨1,2,0⟩,⟨0,3,0⟩,⟨1,3,0⟩,⟨0,4,0⟩]
noncomputable def a3 : Array Exponent := #[⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨1,2,0⟩,⟨0,3,0⟩]
noncomputable def a4 : Array Exponent := #[⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨1,2,0⟩,⟨0,3,0⟩]
noncomputable def a5 : Array Exponent := #[⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩]
noncomputable def a6 : Array Exponent := #[⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨1,2,0⟩,⟨0,3,0⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,1⟩,⟨1,1,1⟩,⟨0,2,1⟩]
noncomputable def a7 : Array Code := #[[([0],1)],[([1],1)],[([2],1)],[([3],1)],[([4],1)],[([5],1)],[([6],1)],[([7],1)],[([8],1)],[([9],1)],[([10],1)],[([11],1)],[([12],1)],[([13],1)],[([14],1)],[([15],1)],[([16],1)],[([17],1)],[([18],1)],[([19],1)],[([20],1)],[([21],1)],[([22],1)],[([23],1)],[([24],1)],[([25],1)],[([26],1)],[([27],1)],[([28],1)]]
noncomputable def a8 : Array Exponent := #[⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨0,2,0⟩,⟨0,2,0⟩,⟨0,2,0⟩,⟨0,2,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨1,0,1⟩,⟨1,0,1⟩,⟨1,0,1⟩,⟨1,0,1⟩]
noncomputable def a9 : Array Exponent := #[⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨0,0,1⟩,⟨1,0,1⟩]
noncomputable def a10 : Array Exponent := #[⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩]
noncomputable def a11 : Array Exponent := #[⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩]
noncomputable def a12 : Array Exponent := #[⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,1⟩]
noncomputable def a13 : Array ℕ := Array.ofFn (fun i : Fin 42 => i.val%6)
noncomputable def a14 : Array Code := #[[([],1)],[([],1)],[([],1)],[([],1)],[([],1)],[([],1)],[([1],1)],[([1],1)],[([1],1)],[([1],1)],[([1],1)],[([1],1)],[([2],1)],[([2],1)],[([2],1)],[([2],1)],[([2],1)],[([2],1)],[([3],1)],[([3],1)],[([3],1)],[([3],1)],[([3],1)],[([3],1)],[([4],1)],[([4],1)],[([4],1)],[([4],1)],[([4],1)],[([4],1)],[([11],1)],[([11],1)],[([11],1)],[([11],1)],[([11],1)],[([11],1)],[([13],1)],[([13],1)],[([13],1)],[([13],1)],[([13],1)],[([13],1)]]
noncomputable def a15 : Array Code := #[[([],1)],[([1],1)],[([2],1)],[([3],1)],[([4],1)],[([11],1)],[([13],1)]]
noncomputable def a16 : Array Exponent := #[⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩]
noncomputable def a17 : Array Exponent := #[⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]
noncomputable def a18 : Array Exponent := #[⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩]
noncomputable def m0 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 19)) a0
noncomputable def m1 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 0)) a1
noncomputable def m2 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 1)) a1
noncomputable def m3 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 18)) a0
noncomputable def m4 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 3)) a1
noncomputable def m5 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 4)) a1
noncomputable def m6 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 5)) a1
noncomputable def m7 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 6)) a1
noncomputable def m8 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 7)) a1
noncomputable def m9 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 8)) a1
noncomputable def m10 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 9)) a1
noncomputable def m11 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 10)) a1
noncomputable def m12 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 11)) a1
noncomputable def m13 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 12)) a0
noncomputable def m14 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 13)) a0
noncomputable def m15 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 2 true)) a1
noncomputable def m16 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 2 false)) a1
noncomputable def m17 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 3 true)) a1
noncomputable def m18 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 3 false)) a1
noncomputable def m19 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 7 true)) a1
noncomputable def m20 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 7 false)) a1
noncomputable def m21 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 8 true)) a1
noncomputable def m22 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 8 false)) a1
noncomputable def m23 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 9 true)) a1
noncomputable def m24 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 9 false)) a1
noncomputable def m25 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 10 true)) a1
noncomputable def m26 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 10 false)) a1
noncomputable def m27 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 11 true)) a1
noncomputable def m28 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 11 false)) a1
noncomputable def m29 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 12 true)) a1
noncomputable def m30 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 12 false)) a1
noncomputable def m31 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 13 true)) a1
noncomputable def m32 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 13 false)) a1
noncomputable def m33 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 19)) (Matrix.point κ (.standard 0) a2)
noncomputable def m34 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 1)) (Matrix.point κ (.standard 0) a2)
noncomputable def m35 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 0)) (Matrix.point κ (.standard 0) a2)
noncomputable def m36 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 18)) (Matrix.point κ (.standard 0) a2)
noncomputable def m37 (κ : ℚ) : Matrix κ := Matrix.localize κ (.square [([0],1)]) (Matrix.point κ (.standard 0) a2)
noncomputable def m38 (κ : ℚ) : Matrix κ := Matrix.localize κ (.square [([1],1)]) (Matrix.point κ (.standard 0) a2)
noncomputable def m39 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.boundedProduct 0 false true)) (Matrix.point κ (.standard 0) a2)
noncomputable def m40 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 19)) (Matrix.point κ (.standard 1) a3)
noncomputable def m41 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 1)) (Matrix.point κ (.standard 1) a3)
noncomputable def m42 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 0)) (Matrix.point κ (.standard 1) a3)
noncomputable def m43 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 18)) (Matrix.point κ (.standard 1) a3)
noncomputable def m44 (κ : ℚ) : Matrix κ := Matrix.localize κ (.square [([0],1)]) (Matrix.point κ (.standard 1) a3)
noncomputable def m45 (κ : ℚ) : Matrix κ := Matrix.localize κ (.square [([1],1)]) (Matrix.point κ (.standard 1) a3)
noncomputable def m46 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.boundedProduct 0 false true)) (Matrix.point κ (.standard 1) a3)
noncomputable def m47 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 19)) (Matrix.point κ (.standard 2) a3)
noncomputable def m48 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 1)) (Matrix.point κ (.standard 2) a3)
noncomputable def m49 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 0)) (Matrix.point κ (.standard 2) a3)
noncomputable def m50 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 18)) (Matrix.point κ (.standard 2) a3)
noncomputable def m51 (κ : ℚ) : Matrix κ := Matrix.localize κ (.square [([0],1)]) (Matrix.point κ (.standard 2) a3)
noncomputable def m52 (κ : ℚ) : Matrix κ := Matrix.localize κ (.square [([1],1)]) (Matrix.point κ (.standard 2) a3)
noncomputable def m53 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.boundedProduct 0 false true)) (Matrix.point κ (.standard 2) a3)
noncomputable def m54 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 19)) (Matrix.point κ (.standard 3) a3)
noncomputable def m55 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 1)) (Matrix.point κ (.standard 3) a3)
noncomputable def m56 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 0)) (Matrix.point κ (.standard 3) a3)
noncomputable def m57 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 18)) (Matrix.point κ (.standard 3) a3)
noncomputable def m58 (κ : ℚ) : Matrix κ := Matrix.localize κ (.square [([0],1)]) (Matrix.point κ (.standard 3) a3)
noncomputable def m59 (κ : ℚ) : Matrix κ := Matrix.localize κ (.square [([1],1)]) (Matrix.point κ (.standard 3) a3)
noncomputable def m60 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.boundedProduct 0 false true)) (Matrix.point κ (.standard 3) a3)
noncomputable def m61 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 19)) (Matrix.point κ (.standard 4) a3)
noncomputable def m62 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 1)) (Matrix.point κ (.standard 4) a3)
noncomputable def m63 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 0)) (Matrix.point κ (.standard 4) a3)
noncomputable def m64 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 18)) (Matrix.point κ (.standard 4) a3)
noncomputable def m65 (κ : ℚ) : Matrix κ := Matrix.localize κ (.square [([0],1)]) (Matrix.point κ (.standard 4) a3)
noncomputable def m66 (κ : ℚ) : Matrix κ := Matrix.localize κ (.square [([1],1)]) (Matrix.point κ (.standard 4) a3)
noncomputable def m67 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.boundedProduct 0 false true)) (Matrix.point κ (.standard 4) a3)
noncomputable def m68 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 19)) (Matrix.point κ (.standard 5) a3)
noncomputable def m69 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 1)) (Matrix.point κ (.standard 5) a3)
noncomputable def m70 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 0)) (Matrix.point κ (.standard 5) a3)
noncomputable def m71 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 18)) (Matrix.point κ (.standard 5) a3)
noncomputable def m72 (κ : ℚ) : Matrix κ := Matrix.localize κ (.square [([0],1)]) (Matrix.point κ (.standard 5) a3)
noncomputable def m73 (κ : ℚ) : Matrix κ := Matrix.localize κ (.square [([1],1)]) (Matrix.point κ (.standard 5) a3)
noncomputable def m74 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.boundedProduct 0 false true)) (Matrix.point κ (.standard 5) a3)
noncomputable def m75 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 19)) (Matrix.point κ (.standard 6) a4)
noncomputable def m76 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 1)) (Matrix.point κ (.standard 6) a4)
noncomputable def m77 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 0)) (Matrix.point κ (.standard 6) a4)
noncomputable def m78 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 18)) (Matrix.point κ (.standard 6) a4)
noncomputable def m79 (κ : ℚ) : Matrix κ := Matrix.localize κ (.square [([0],1)]) (Matrix.point κ (.standard 6) a4)
noncomputable def m80 (κ : ℚ) : Matrix κ := Matrix.localize κ (.square [([1],1)]) (Matrix.point κ (.standard 6) a4)
noncomputable def m81 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.boundedProduct 0 false true)) (Matrix.point κ (.standard 6) a4)
noncomputable def m82 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 19)) (Matrix.covariance κ (.standard 6) a4)
noncomputable def m83 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 1)) (Matrix.covariance κ (.standard 6) a4)
noncomputable def m84 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 0)) (Matrix.covariance κ (.standard 6) a4)
noncomputable def m85 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 19)) (Matrix.covariance κ (.mul (.standard 6) (.standard 6)) a5)
noncomputable def m86 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 1)) (Matrix.covariance κ (.mul (.standard 6) (.standard 6)) a5)
noncomputable def m87 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 0)) (Matrix.covariance κ (.mul (.standard 6) (.standard 6)) a5)
noncomputable def m88 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 19)) (Matrix.covariance κ (.mul (.standard 1) (.standard 6)) a5)
noncomputable def m89 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 1)) (Matrix.covariance κ (.mul (.standard 1) (.standard 6)) a5)
noncomputable def m90 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 0)) (Matrix.covariance κ (.mul (.standard 1) (.standard 6)) a5)
noncomputable def m91 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 19)) (Matrix.covariance κ (.mul (.standard 6) (.standard 2)) a5)
noncomputable def m92 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 1)) (Matrix.covariance κ (.mul (.standard 6) (.standard 2)) a5)
noncomputable def m93 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 0)) (Matrix.covariance κ (.mul (.standard 6) (.standard 2)) a5)
noncomputable def m94 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 19)) (Matrix.covariance κ (.mul (.standard 6) (.standard 3)) a5)
noncomputable def m95 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 1)) (Matrix.covariance κ (.mul (.standard 6) (.standard 3)) a5)
noncomputable def m96 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 0)) (Matrix.covariance κ (.mul (.standard 6) (.standard 3)) a5)
noncomputable def m97 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 19)) (Matrix.covariance κ (.mul (.standard 6) (.standard 4)) a5)
noncomputable def m98 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 1)) (Matrix.covariance κ (.mul (.standard 6) (.standard 4)) a5)
noncomputable def m99 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 0)) (Matrix.covariance κ (.mul (.standard 6) (.standard 4)) a5)
noncomputable def m100 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 19)) (Matrix.covariance κ (.mul (.standard 6) (.standard 5)) a5)
noncomputable def m101 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 1)) (Matrix.covariance κ (.mul (.standard 6) (.standard 5)) a5)
noncomputable def m102 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 0)) (Matrix.covariance κ (.mul (.standard 6) (.standard 5)) a5)
noncomputable def m103 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.l1)) a1
noncomputable def m104 (κ : ℚ) : Matrix κ := Matrix.point κ (.standard 0) a6
noncomputable def m105 (κ : ℚ) : Matrix κ := Matrix.point κ (.standard 7) a6
noncomputable def m106 (κ : ℚ) : Matrix κ := Matrix.covariance κ (.standard 7) a6
noncomputable def m107 (κ : ℚ) : Matrix κ := Matrix.point κ (.standard 8) a6
noncomputable def m108 (κ : ℚ) : Matrix κ := Matrix.covariance κ (.standard 8) a6
noncomputable def m109 (κ : ℚ) : Matrix κ := Matrix.point κ (.standard 9) a6
noncomputable def m110 (κ : ℚ) : Matrix κ := Matrix.point κ (.standard 10) a6
noncomputable def m111 (κ : ℚ) : Matrix κ := Matrix.point κ (.standard 2) a6
noncomputable def m112 (κ : ℚ) : Matrix κ := Matrix.point κ (.standard 3) a6
noncomputable def m113 (κ : ℚ) : Matrix κ := Matrix.point κ (.standard 6) a6
noncomputable def m114 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 19)) a7
noncomputable def m115 (κ : ℚ) : Matrix κ := Matrix.pair κ (.standard 0) a8 a9
noncomputable def m116 (κ : ℚ) : Matrix κ := Matrix.pair κ (.standard 10) a10 a11
noncomputable def m117 (κ : ℚ) : Matrix κ := Matrix.pair κ (.standard 11) a10 a11
noncomputable def m118 (κ : ℚ) : Matrix κ := Matrix.pair κ (.standard 12) a10 a11
noncomputable def m119 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 1)) (m106 κ)
noncomputable def m120 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 0)) (m106 κ)
noncomputable def m121 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 2)) (m106 κ)
noncomputable def m122 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 1)) (m108 κ)
noncomputable def m123 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 0)) (m108 κ)
noncomputable def m124 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 2)) (m108 κ)
noncomputable def m125 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 1)) (m115 κ)
noncomputable def m126 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 0)) (m115 κ)
noncomputable def m127 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 2)) (m115 κ)
noncomputable def m128 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 1)) (m116 κ)
noncomputable def m129 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 0)) (m116 κ)
noncomputable def m130 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 2)) (m116 κ)
noncomputable def m131 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 1)) (m117 κ)
noncomputable def m132 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 0)) (m117 κ)
noncomputable def m133 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 2)) (m117 κ)
noncomputable def m134 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 1)) (m118 κ)
noncomputable def m135 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 0)) (m118 κ)
noncomputable def m136 (κ : ℚ) : Matrix κ := Matrix.localize κ (.leaf (.linear 2)) (m118 κ)
noncomputable def m137 (κ : ℚ) : Matrix κ := F13.Matrix.diagonal κ (Matrix.pullback κ (Matrix.point κ (.standard 0) a12) a13) a14
noncomputable def m138 (κ : ℚ) : Matrix κ := F13.Matrix.diagonal κ (Matrix.pullback κ (Matrix.point κ (.standard 7) a12) a13) a14
noncomputable def m139 (κ : ℚ) : Matrix κ := F13.Matrix.diagonal κ (Matrix.pullback κ (Matrix.point κ (.standard 8) a12) a13) a14
noncomputable def m140 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 19)) a15
noncomputable def m141 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 0)) a15
noncomputable def m142 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 1)) a15
noncomputable def m143 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 2)) a15
noncomputable def m144 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 3)) a15
noncomputable def m145 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 4)) a15
noncomputable def m146 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 5)) a15
noncomputable def m147 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 6)) a15
noncomputable def m148 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 11)) a15
noncomputable def m149 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 17)) a15
noncomputable def m150 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 14)) a15
noncomputable def m151 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 15)) a15
noncomputable def m152 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.linear 16)) a15
noncomputable def m153 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 14 false)) a15
noncomputable def m154 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 14 true)) a15
noncomputable def m155 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 15 false)) a15
noncomputable def m156 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 15 true)) a15
noncomputable def m157 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 16 false)) a15
noncomputable def m158 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 16 true)) a15
noncomputable def m159 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 17 false)) a15
noncomputable def m160 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 17 true)) a15
noncomputable def m161 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 18 false)) a15
noncomputable def m162 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 18 true)) a15
noncomputable def m163 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 19 false)) a15
noncomputable def m164 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 19 true)) a15
noncomputable def m165 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 20 false)) a15
noncomputable def m166 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 20 true)) a15
noncomputable def m167 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 21 false)) a15
noncomputable def m168 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 21 true)) a15
noncomputable def m169 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 22 false)) a15
noncomputable def m170 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 22 true)) a15
noncomputable def m171 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 23 false)) a15
noncomputable def m172 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 23 true)) a15
noncomputable def m173 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 24 false)) a15
noncomputable def m174 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 24 true)) a15
noncomputable def m175 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 25 false)) a15
noncomputable def m176 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 25 true)) a15
noncomputable def m177 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 26 false)) a15
noncomputable def m178 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 26 true)) a15
noncomputable def m179 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 27 false)) a15
noncomputable def m180 (κ : ℚ) : Matrix κ := Matrix.outer κ (.leaf (.rawBound 27 true)) a15
noncomputable def m181 (κ : ℚ) : Matrix κ := Matrix.triple κ 0 a16 a17 a18
noncomputable def m182 (κ : ℚ) : Matrix κ := Matrix.triple κ 1 a16 a17 a18
noncomputable def m183 (κ : ℚ) : Matrix κ := Matrix.triple κ 2 a16 a17 a18
noncomputable def families (κ : ℚ) : Array (Matrix κ) := #[m0 κ,m1 κ,m2 κ,m3 κ,m4 κ,m5 κ,m6 κ,m7 κ,m8 κ,m9 κ,m10 κ,m11 κ,m12 κ,m13 κ,m14 κ,m15 κ,m16 κ,m17 κ,m18 κ,m19 κ,m20 κ,m21 κ,m22 κ,m23 κ,m24 κ,m25 κ,m26 κ,m27 κ,m28 κ,m29 κ,m30 κ,m31 κ,m32 κ,m33 κ,m34 κ,m35 κ,m36 κ,m37 κ,m38 κ,m39 κ,m40 κ,m41 κ,m42 κ,m43 κ,m44 κ,m45 κ,m46 κ,m47 κ,m48 κ,m49 κ,m50 κ,m51 κ,m52 κ,m53 κ,m54 κ,m55 κ,m56 κ,m57 κ,m58 κ,m59 κ,m60 κ,m61 κ,m62 κ,m63 κ,m64 κ,m65 κ,m66 κ,m67 κ,m68 κ,m69 κ,m70 κ,m71 κ,m72 κ,m73 κ,m74 κ,m75 κ,m76 κ,m77 κ,m78 κ,m79 κ,m80 κ,m81 κ,m82 κ,m83 κ,m84 κ,m85 κ,m86 κ,m87 κ,m88 κ,m89 κ,m90 κ,m91 κ,m92 κ,m93 κ,m94 κ,m95 κ,m96 κ,m97 κ,m98 κ,m99 κ,m100 κ,m101 κ,m102 κ,m103 κ,m104 κ,m105 κ,m106 κ,m107 κ,m108 κ,m109 κ,m110 κ,m111 κ,m112 κ,m113 κ,m114 κ,m115 κ,m116 κ,m117 κ,m118 κ,m119 κ,m120 κ,m121 κ,m122 κ,m123 κ,m124 κ,m125 κ,m126 κ,m127 κ,m128 κ,m129 κ,m130 κ,m131 κ,m132 κ,m133 κ,m134 κ,m135 κ,m136 κ,m137 κ,m138 κ,m139 κ,m140 κ,m141 κ,m142 κ,m143 κ,m144 κ,m145 κ,m146 κ,m147 κ,m148 κ,m149 κ,m141 κ,m150 κ,m151 κ,m152 κ,m153 κ,m154 κ,m155 κ,m156 κ,m157 κ,m158 κ,m159 κ,m160 κ,m161 κ,m162 κ,m163 κ,m164 κ,m165 κ,m166 κ,m167 κ,m168 κ,m169 κ,m170 κ,m171 κ,m172 κ,m173 κ,m174 κ,m175 κ,m176 κ,m177 κ,m178 κ,m179 κ,m180 κ,m181 κ,m182 κ,m183 κ]
end F15
namespace F13
noncomputable def wordBytes : ℕ → ℕ → List ℕ
  | 0,_ => []
  | k+1,w => w%256 :: wordBytes k (w/256)
structure VarState where
  values : List ℕ
  value : ℕ
  place : ℕ
noncomputable def varStep (s : VarState) (b : ℕ) : VarState :=
  let v := s.value+(b%128)*s.place
  if b<128 then ⟨v::s.values,0,1⟩ else ⟨s.values,v,128*s.place⟩
noncomputable def decodeWords (ws : Array ℕ) : List ℕ :=
  (((ws.toList.flatMap (wordBytes 128)).foldl varStep ⟨[],0,1⟩).values).reverse
noncomputable def signed (a : ℕ) : ℤ := if a%2=0 then (a/2 : ℕ) else -((a/2 : ℕ) : ℤ)-1
noncomputable def readTerm : List ℕ → Term × List ℕ
  | 0::a::e::t::xs => (.scalar a e t,xs)
  | 1::a::b::e::f::xs => (.gram a b e f,xs)
  | _ => (.scalar 0 0 0,[])
noncomputable def readTerms : ℕ → List ℕ → List Term
  | 0,_ => []
  | n+1,xs => let t := readTerm xs; t.1::readTerms n t.2
noncomputable def decodeTerms (ws : Array ℕ) : List Term :=
  match decodeWords ws with
  | n::xs => readTerms n xs
  | [] => []
noncomputable def zZ8t : List ℕ → Direction × List ℕ
  | f::k::xs => (⟨f,((xs.take k).map signed).toArray⟩,xs.drop k)
  | _ => (⟨0,#[]⟩,[])
noncomputable def zZ8u : ℕ → List ℕ → List Direction
  | 0,_ => []
  | n+1,xs => let d := zZ8t xs; d.1::zZ8u n d.2
noncomputable def zZ1v (ws : Array ℕ) : Array Direction :=
  match decodeWords ws with
  | n::xs => (zZ8u n xs).toArray
  | [] => #[]
end F13
namespace F14
open F13 F37
noncomputable def t0 : NN := (.leaf (.atomicSquare 2))
noncomputable def t1 : NN := (.leaf (.atomicSquare 3))
noncomputable def t2 : NN := (.leaf (.boundedProduct 10 false false))
noncomputable def t3 : NN := (.leaf (.boundedProduct 10 false true))
noncomputable def t4 : NN := (.leaf (.boundedProduct 11 false false))
noncomputable def t5 : NN := (.leaf (.boundedProduct 11 false true))
noncomputable def t6 : NN := (.leaf (.boundedProduct 12 false true))
noncomputable def t7 : NN := (.leaf (.boundedProduct 12 true false))
noncomputable def t8 : NN := (.leaf (.boundedProduct 12 true true))
noncomputable def t9 : NN := (.leaf (.boundedProduct 13 true false))
noncomputable def t10 : NN := (.leaf (.boundedProduct 13 true true))
noncomputable def t11 : NN := (.leaf (.boundedProduct 2 false false))
noncomputable def t12 : NN := (.leaf (.boundedProduct 2 false true))
noncomputable def t13 : NN := (.leaf (.boundedProduct 3 false true))
noncomputable def t14 : NN := (.leaf (.boundedProduct 3 true false))
noncomputable def t15 : NN := (.leaf (.boundedProduct 3 true true))
noncomputable def t16 : NN := (.leaf (.boundedProduct 7 false true))
noncomputable def t17 : NN := (.leaf (.boundedProduct 7 true false))
noncomputable def t18 : NN := (.leaf (.boundedProduct 7 true true))
noncomputable def t19 : NN := (.leaf (.boundedProduct 8 false true))
noncomputable def t20 : NN := (.leaf (.boundedProduct 8 true false))
noncomputable def t21 : NN := (.leaf (.boundedProduct 8 true true))
noncomputable def t22 : NN := (.leaf (.boundedProduct 9 false true))
noncomputable def t23 : NN := (.leaf (.boundedProduct 9 true false))
noncomputable def t24 : NN := (.leaf (.boundedProduct 9 true true))
noncomputable def t25 : NN := (.leaf (.fifth))
noncomputable def t26 : NN := (.leaf (.linear 0))
noncomputable def t27 : NN := (.leaf (.linear 1))
noncomputable def t28 : NN := (.leaf (.linear 10))
noncomputable def t29 : NN := (.leaf (.linear 11))
noncomputable def t30 : NN := (.leaf (.linear 14))
noncomputable def t31 : NN := (.leaf (.linear 15))
noncomputable def t32 : NN := (.leaf (.linear 16))
noncomputable def t33 : NN := (.leaf (.linear 18))
noncomputable def t34 : NN := (.leaf (.linear 2))
noncomputable def t35 : NN := (.leaf (.linear 3))
noncomputable def t36 : NN := (.leaf (.linear 4))
noncomputable def t37 : NN := (.leaf (.linear 5))
noncomputable def t38 : NN := (.leaf (.linear 6))
noncomputable def t39 : NN := (.leaf (.linear 7))
noncomputable def t40 : NN := (.leaf (.linear 8))
noncomputable def t41 : NN := (.leaf (.linear 9))
noncomputable def t42 : NN := (.leaf (.nonpositiveEnergy))
noncomputable def t43 : NN := (.leaf (.oddCube 0))
noncomputable def t44 : NN := (.leaf (.oddCube 1))
noncomputable def t45 : NN := (.leaf (.oddCube 4))
noncomputable def t46 : NN := (.leaf (.oddCube 5))
noncomputable def t47 : NN := (.leaf (.oddSign 0))
noncomputable def t48 : NN := (.leaf (.oddSign 1))
noncomputable def t49 : NN := (.leaf (.oddSign 2))
noncomputable def t50 : NN := (.leaf (.rawBound 10 false))
noncomputable def t51 : NN := (.leaf (.rawBound 10 true))
noncomputable def t52 : NN := (.leaf (.rawBound 11 false))
noncomputable def t53 : NN := (.leaf (.rawBound 11 true))
noncomputable def t54 : NN := (.leaf (.rawBound 13 false))
noncomputable def t55 : NN := (.leaf (.rawBound 13 true))
noncomputable def t56 : NN := (.leaf (.rawBound 14 true))
noncomputable def t57 : NN := (.leaf (.rawBound 15 false))
noncomputable def t58 : NN := (.leaf (.rawBound 15 true))
noncomputable def t59 : NN := (.leaf (.rawBound 16 false))
noncomputable def t60 : NN := (.leaf (.rawBound 17 false))
noncomputable def t61 : NN := (.leaf (.rawBound 17 true))
noncomputable def t62 : NN := (.leaf (.rawBound 19 true))
noncomputable def t63 : NN := (.leaf (.rawBound 2 false))
noncomputable def t64 : NN := (.leaf (.rawBound 2 true))
noncomputable def t65 : NN := (.leaf (.rawBound 21 true))
noncomputable def t66 : NN := (.leaf (.rawBound 23 false))
noncomputable def t67 : NN := (.leaf (.rawBound 23 true))
noncomputable def t68 : NN := (.leaf (.rawBound 24 false))
noncomputable def t69 : NN := (.leaf (.rawBound 25 false))
noncomputable def t70 : NN := (.leaf (.rawBound 25 true))
noncomputable def t71 : NN := (.leaf (.rawBound 27 false))
noncomputable def t72 : NN := (.leaf (.rawBound 27 true))
noncomputable def t73 : NN := (.leaf (.rawBound 9 false))
noncomputable def t74 : NN := (.leaf (.refinedLeading))
noncomputable def t75 : NN := (.leaf (.third))
noncomputable def templates : Array Descriptor := #[⟨1,1,(.mul t35 t37)⟩,⟨1,1,(.mul t36 t37)⟩,⟨1,1,(.mul (.mul t26 t35) t37)⟩,⟨1,1,(.mul (.mul t26 t36) t36)⟩,⟨1,1,(.mul (.mul t27 t35) t29)⟩,⟨1,1,(.mul (.mul t27 t36) t37)⟩,⟨4,1,(.mul (.mul t33 t33) t37)⟩,⟨2,1,(.mul (.mul t33 t35) t37)⟩,⟨2,1,(.mul (.mul t33 t29) t29)⟩,⟨1,1,(.mul (.mul t35 t35) t37)⟩,⟨1,1,(.mul (.mul t35 t35) t38)⟩,⟨1,1,(.mul (.mul t35 t36) t36)⟩,⟨1,1,(.mul (.mul t35 t36) t38)⟩,⟨1,1,(.mul (.mul t36 t37) t38)⟩,⟨4,1,t43⟩,⟨64,1,(.leaf (.oddCube 3))⟩,⟨32,1,(.mul t45 t33)⟩,⟨8,1,(.mul t46 t33)⟩,⟨1,1,(.leaf (.oddCube 6))⟩,⟨64,1,t48⟩,⟨128,1,(.mul t48 t33)⟩,⟨256,1,t49⟩,⟨256,1,(.mul t49 t38)⟩,⟨32,1,(.mul (.leaf (.l1)) t33)⟩,⟨16,1,(.mul (.leaf (.l1)) t35)⟩,⟨5760,1,(.leaf (.knownLeading))⟩,⟨128,1,(.mul t74 t33)⟩,⟨64,1,(.mul t74 t35)⟩,⟨64,1,(.mul t74 t51)⟩,⟨64,1,(.mul t74 t52)⟩,⟨1,1,(.mul t75 t41)⟩,⟨1,1,(.mul t75 t28)⟩,⟨1,1,(.mul t75 t51)⟩,⟨2,1,(.mul t25 t33)⟩,⟨1,1,(.mul t25 t37)⟩,⟨1,1,(.mul t25 t39)⟩,⟨1,1,(.mul t25 t41)⟩,⟨1,1,(.mul t25 t52)⟩,⟨1,1,(.mul t11 t41)⟩,⟨1,1,(.mul t11 t28)⟩,⟨1,1,(.mul t15 t41)⟩,⟨1,1,(.mul t13 (.leaf (.rawBound 8 true)))⟩,⟨1,1,(.mul t13 t73)⟩,⟨1,1,(.mul t14 t28)⟩,⟨1,1,(.mul t18 t26)⟩,⟨2,1,(.mul t18 t33)⟩,⟨1,1,(.mul t18 t40)⟩,⟨1,1,(.mul t18 t41)⟩,⟨1,1,(.mul t18 t63)⟩,⟨1,1,(.mul t18 t50)⟩,⟨1,1,(.mul t18 t52)⟩,⟨1,1,(.mul t17 t28)⟩,⟨1,1,(.mul t21 t40)⟩,⟨1,1,(.mul t21 t41)⟩,⟨1,1,(.mul t21 t64)⟩,⟨1,1,(.mul t19 (.leaf (.rawBound 9 true)))⟩,⟨1,1,(.mul t21 t52)⟩,⟨1,1,(.mul t20 t29)⟩,⟨1,1,(.mul t20 t51)⟩,⟨1,1,(.mul t20 t53)⟩,⟨1,1,(.mul t24 t28)⟩,⟨1,1,(.mul t24 t29)⟩,⟨1,1,(.mul t22 t73)⟩,⟨1,1,(.mul t22 (.leaf (.rawBound 12 false)))⟩,⟨1,1,(.mul t23 t41)⟩,⟨1,1,(.mul t23 t51)⟩,⟨1,1,(.mul t23 t53)⟩,⟨1,1,(.mul t3 t41)⟩,⟨1,1,(.mul t3 t28)⟩,⟨1,1,(.mul t4 t41)⟩,⟨1,1,(.mul t4 t28)⟩,⟨1,1,(.mul t8 t28)⟩,⟨1,1,(.mul t6 t54)⟩,⟨2,1,(.mul t7 t33)⟩,⟨1,1,(.mul t7 t40)⟩,⟨2,1,(.mul t9 t33)⟩,⟨1,1,(.mul t9 t41)⟩,⟨1,1,(.mul t9 t28)⟩,⟨1,1,(.mul t9 t64)⟩,⟨1,1,(.mul t9 t53)⟩,⟨8,1,(.mul t29 t34)⟩,⟨1,1,(.mul t30 t37)⟩,⟨2,1,(.mul t32 t38)⟩,⟨1,1,(.mul t57 t36)⟩,⟨2,1,(.mul t57 t32)⟩,⟨8,1,(.mul t58 t34)⟩,⟨1,1,(.mul t58 t37)⟩,⟨8,1,(.mul t65 t34)⟩,⟨2,1,(.mul t65 t32)⟩,⟨1,1,(.mul t66 t36)⟩,⟨1,1,(.mul t66 t37)⟩,⟨1,1,(.mul t67 t30)⟩,⟨2,1,(.mul t67 t32)⟩,⟨1,1,(.mul t68 t59)⟩,⟨1,1,(.mul t68 (.leaf (.rawBound 22 true)))⟩,⟨1,1,(.mul t71 t29)⟩,⟨8,1,(.mul t72 t34)⟩,⟨8,1,(.mul (.mul t29 t34) t27)⟩,⟨1,1,(.mul (.mul t30 t29) t27)⟩,⟨2,1,(.mul (.mul t31 t30) t27)⟩,⟨2,1,(.mul (.mul t31 t30) t26)⟩,⟨2,1,(.mul (.mul t32 t38) t27)⟩,⟨2,1,(.mul (.mul t32 t38) t26)⟩,⟨2,1,(.mul (.mul t32 t29) t26)⟩,⟨4,1,(.mul (.mul t32 t31) t27)⟩,⟨8,1,(.mul (.mul t57 t34) t27)⟩,⟨8,1,(.mul (.mul t58 t34) t26)⟩,⟨1,1,(.mul (.mul t58 t35) t27)⟩,⟨1,1,(.mul (.mul t58 t35) t26)⟩,⟨1,1,(.mul (.mul t59 t56) t26)⟩,⟨8,1,(.mul (.mul t66 t34) t27)⟩,⟨8,1,(.mul (.mul t66 t34) t26)⟩,⟨1,1,(.mul (.mul t67 t35) t26)⟩,⟨1,1,(.mul (.mul t67 t30) t26)⟩,⟨2,1,(.mul (.mul t67 t32) t27)⟩,⟨4,1,(.mul t1 t27)⟩,⟨4,1,(.mul t1 t26)⟩,⟨1024000000000000000,1,(.mul t42 t37)⟩,⟨1024000000000000000,1,(.mul t42 t38)⟩,⟨1024000000000000000,1,(.mul t42 t57)⟩,⟨1024000000000000000,1,(.mul t42 t58)⟩,⟨1,1,(.mul (.mul t26 t26) t37)⟩,⟨2,1,(.mul (.mul t26 t34) t36)⟩,⟨1,1,(.mul (.mul t35 t36) t37)⟩,⟨1,1,(.mul (.mul t36 t36) t36)⟩,⟨1,1,(.mul (.mul t36 t37) t37)⟩,⟨1,1,(.mul (.mul t36 t37) t29)⟩,⟨1,1,(.mul (.mul t36 t38) t38)⟩,⟨1,1,(.mul (.mul t37 t37) t37)⟩,⟨1,1,(.mul (.mul t37 t29) t29)⟩,⟨1,1,(.mul (.mul t38 t29) t29)⟩,⟨4,1,(.mul t43 t35)⟩,⟨16,1,t44⟩,⟨32,1,(.mul t44 t34)⟩,⟨128,1,(.mul (.leaf (.oddCube 3)) t34)⟩,⟨2,1,(.mul (.leaf (.oddCube 6)) t34)⟩,⟨4,1,(.mul t47 t26)⟩,⟨1,1,(.mul (.leaf (.first)) t28)⟩,⟨64,1,(.mul t74 t37)⟩,⟨1,1,(.mul t75 t52)⟩,⟨1,1,(.mul t25 t28)⟩,⟨1,1,(.mul t12 t36)⟩,⟨1,1,(.mul t12 t37)⟩,⟨1,1,(.mul t14 t53)⟩,⟨1,1,(.mul t18 t28)⟩,⟨1,1,(.mul t16 t54)⟩,⟨1,1,(.mul t21 t28)⟩,⟨1,1,(.mul t24 t50)⟩,⟨1,1,(.mul t24 t53)⟩,⟨1,1,(.mul t23 t40)⟩,⟨1,1,(.mul t3 t37)⟩,⟨1,1,(.mul t5 t36)⟩,⟨1,1,(.mul t5 t37)⟩,⟨1,1,(.mul t7 t28)⟩,⟨1,1,(.mul t10 t37)⟩,⟨1,1,(.mul t10 t29)⟩,⟨1,1,(.mul t10 t64)⟩,⟨1,1,(.mul t9 t40)⟩,⟨1,1,(.mul t9 t51)⟩,⟨2,1,(.mul t31 t37)⟩,⟨2,1,(.mul t32 t36)⟩,⟨4,1,(.mul t32 t31)⟩,⟨1,1,(.mul t61 t37)⟩,⟨2,1,(.mul t61 t31)⟩,⟨1,1,(.mul t61 t60)⟩,⟨1,1,(.mul t67 t36)⟩,⟨1,1,(.mul t67 t61)⟩,⟨1,1,(.mul t68 (.leaf (.rawBound 14 false)))⟩,⟨1,1,(.mul (.leaf (.rawBound 24 true)) t68)⟩,⟨4,1,t1⟩,⟨2,1,(.mul (.mul t31 t38) t26)⟩,⟨2,1,(.mul (.mul t32 t26) t26)⟩,⟨2,1,(.mul (.mul t32 t35) t27)⟩,⟨2,1,(.mul (.mul t32 t35) t26)⟩,⟨2,1,(.mul (.mul t32 t29) t27)⟩,⟨4,1,(.mul (.mul t32 t31) t26)⟩,⟨2,1,(.mul (.mul t57 t32) t26)⟩,⟨2,1,(.mul (.mul t58 t32) t27)⟩,⟨2,1,(.mul (.mul t65 t32) t27)⟩,⟨2,1,(.mul (.mul t67 t32) t26)⟩,⟨1,1,(.mul (.mul t67 t58) t27)⟩,⟨1,1,(.mul (.mul t67 t67) t26)⟩,⟨1,1,(.mul t26 t36)⟩,⟨1,1,(.mul t35 t36)⟩,⟨2,1,(.mul (.mul t26 t26) t34)⟩,⟨2,1,(.mul (.mul t26 t34) t38)⟩,⟨1,1,(.mul (.mul t26 t37) t38)⟩,⟨2,1,(.mul (.mul t27 t34) t37)⟩,⟨1,1,(.mul (.mul t27 t35) t36)⟩,⟨1,1,(.mul (.mul t27 t36) t36)⟩,⟨2,1,(.mul (.mul t34 t35) t37)⟩,⟨2,1,(.mul (.mul t34 t35) t29)⟩,⟨2,1,(.mul (.mul t34 t36) t37)⟩,⟨2,1,(.mul (.mul t34 t37) t29)⟩,⟨1,1,(.mul (.mul t35 t37) t29)⟩,⟨1,1,(.mul (.mul t36 t36) t38)⟩,⟨4,1,(.mul t43 t27)⟩,⟨4,1,(.mul t43 t38)⟩,⟨16,1,(.mul t44 t35)⟩,⟨1,1,(.mul (.leaf (.oddCube 2)) t35)⟩,⟨128,1,(.mul t48 t34)⟩,⟨64,1,(.mul t74 t36)⟩,⟨1,1,(.mul t12 t28)⟩,⟨1,1,(.mul (.leaf (.boundedProduct 2 true true)) t28)⟩,⟨1,1,(.mul t15 t28)⟩,⟨1,1,(.mul t17 t36)⟩,⟨1,1,(.mul t20 t36)⟩,⟨1,1,(.mul t20 t28)⟩,⟨1,1,(.mul t23 t36)⟩,⟨1,1,(.mul t2 t36)⟩,⟨1,1,(.mul t4 t36)⟩,⟨1,1,(.mul t8 t36)⟩,⟨1,1,(.mul t8 t53)⟩,⟨1,1,(.mul t10 t28)⟩,⟨1,1,(.mul t9 t36)⟩,⟨1,1,(.mul t30 t36)⟩,⟨1,1,(.mul t57 t37)⟩,⟨1,1,(.mul t58 t36)⟩,⟨1,1,(.mul t61 t36)⟩,⟨2,1,(.mul t61 t32)⟩,⟨1,1,(.mul t62 t29)⟩,⟨1,1,(.mul t66 t61)⟩,⟨1,1,(.mul t67 t37)⟩,⟨4,1,t0⟩,⟨1,1,(.mul (.mul (.leaf (.linear 17)) t36) t26)⟩,⟨4,1,(.mul (.mul t31 t34) t26)⟩,⟨2,1,(.mul (.mul t57 t32) t27)⟩,⟨1,1,(.mul (.mul t66 t58) t26)⟩,⟨4,1,(.mul t0 t27)⟩,⟨4,1,(.mul t0 t26)⟩,⟨2,1,(.mul t34 t37)⟩,⟨1,1,(.mul (.mul t26 t26) t36)⟩,⟨1,1,(.mul (.mul t26 t26) t38)⟩,⟨1,1,(.mul (.mul t26 t35) t36)⟩,⟨1,1,(.mul (.mul t26 t37) t29)⟩,⟨2,1,(.mul (.mul t27 t34) t36)⟩,⟨2,1,(.mul (.mul t34 t35) t35)⟩,⟨1,1,(.mul (.mul t35 t35) t29)⟩,⟨32,1,(.mul t45 t34)⟩,⟨4,1,t47⟩,⟨4,1,(.mul t47 t27)⟩,⟨64,1,(.mul t74 t53)⟩,⟨1,1,(.mul t75 t53)⟩,⟨1,1,(.mul t25 t53)⟩,⟨1,1,(.mul t15 t36)⟩,⟨1,1,(.mul t18 t53)⟩,⟨1,1,(.mul t21 t36)⟩,⟨1,1,(.mul t24 t35)⟩,⟨1,1,(.mul t24 t36)⟩,⟨1,1,(.mul t24 t63)⟩,⟨1,1,(.mul t2 t28)⟩,⟨2,1,(.mul t32 t35)⟩,⟨1,1,(.mul t61 t29)⟩,⟨1,1,(.mul t61 t30)⟩,⟨1,1,(.mul t61 t58)⟩,⟨1,1,(.mul (.leaf (.rawBound 21 false)) t36)⟩,⟨2,1,(.mul (.mul t65 t32) t26)⟩,⟨1,1,(.mul (.mul t26 t26) t26)⟩,⟨1,1,(.mul (.mul t26 t36) t37)⟩,⟨2,1,(.mul (.mul t34 t29) t29)⟩,⟨16,1,(.mul t45 t35)⟩,⟨8,1,(.mul t46 t34)⟩,⟨4,1,(.mul t46 t35)⟩,⟨4,1,(.mul t47 t35)⟩,⟨64,1,(.mul t48 t38)⟩,⟨64,1,(.mul t74 t28)⟩,⟨64,1,(.mul t74 t29)⟩,⟨64,1,(.mul t74 t63)⟩,⟨1,1,(.mul t75 t26)⟩,⟨1,1,(.mul t75 t37)⟩,⟨2,1,(.mul t25 t34)⟩,⟨1,1,(.mul t15 t52)⟩,⟨1,1,(.mul t16 t73)⟩,⟨1,1,(.mul t16 t55)⟩,⟨1,1,(.mul t19 t54)⟩,⟨1,1,(.mul t24 t52)⟩,⟨1,1,(.mul t3 t36)⟩,⟨1,1,(.mul (.leaf (.boundedProduct 11 true true)) t73)⟩,⟨1,1,(.mul t4 t51)⟩,⟨1,1,(.mul t8 t52)⟩,⟨1,1,(.mul t10 t27)⟩,⟨1,1,(.mul t10 t35)⟩,⟨1,1,(.mul t10 t40)⟩,⟨1,1,(.mul t10 t63)⟩,⟨1,1,(.mul t10 t50)⟩,⟨1,1,(.mul t10 t52)⟩,⟨1,1,(.mul t58 t58)⟩,⟨2,1,(.mul (.mul t32 t26) t27)⟩,⟨2,1,(.mul (.mul t58 t31) t27)⟩,⟨1,1,(.mul (.mul t61 t26) t26)⟩,⟨1,1,(.mul (.mul t66 t30) t27)⟩,⟨2,1,(.mul (.mul t66 t32) t26)⟩,⟨1,1,(.mul (.mul t67 t66) t26)⟩,⟨1,1,(.mul (.mul t69 t26) t26)⟩,⟨1,1,t36⟩,⟨1,1,t37⟩,⟨2,1,(.mul (.mul t26 t34) t37)⟩,⟨1,1,(.mul (.mul t35 t36) t29)⟩,⟨1,1,(.mul (.mul t35 t37) t38)⟩,⟨11520,1,(.mul (.leaf (.knownLeading)) t34)⟩,⟨128,1,(.mul t74 t34)⟩,⟨1,1,(.mul t25 t35)⟩,⟨1,1,(.mul t25 t63)⟩,⟨1,1,(.mul t25 t51)⟩,⟨1,1,(.mul t12 t53)⟩,⟨1,1,(.mul t15 t38)⟩,⟨1,1,(.mul t24 t26)⟩,⟨1,1,(.mul t22 t55)⟩,⟨1,1,t10⟩,⟨1,1,(.mul t10 t41)⟩,⟨1,1,(.mul t10 t51)⟩,⟨1,1,(.mul t10 t53)⟩,⟨1,1,(.mul t61 t35)⟩,⟨4,1,(.mul (.mul t32 t34) t27)⟩,⟨1,1,(.mul (.mul t59 t59) t26)⟩,⟨1,1,(.mul (.mul (.leaf (.rawBound 22 false)) (.leaf (.rawBound 16 true))) t26)⟩,⟨2,1,(.mul (.mul t67 t31) t27)⟩,⟨2,1,(.mul (.mul t34 t35) t36)⟩,⟨2,1,(.mul (.mul t34 t35) t38)⟩,⟨1,1,(.mul (.mul t35 t35) t35)⟩,⟨1,1,(.leaf (.oddCube 2))⟩,⟨64,1,(.mul t74 t50)⟩,⟨1,1,(.mul t75 t39)⟩,⟨1,1,(.mul t75 t50)⟩,⟨1,1,(.mul t25 t40)⟩,⟨1,1,(.mul t15 t37)⟩,⟨1,1,(.mul t18 t36)⟩,⟨1,1,(.mul t18 t37)⟩,⟨1,1,(.mul t20 t37)⟩,⟨1,1,(.mul t24 t40)⟩,⟨1,1,(.mul t22 t54)⟩,⟨1,1,(.mul t23 t37)⟩,⟨1,1,(.mul t7 t37)⟩,⟨1,1,(.mul t10 t26)⟩,⟨2,1,(.mul t10 t34)⟩,⟨2,1,(.mul t32 t29)⟩,⟨2,1,(.mul t58 t32)⟩,⟨2,1,(.mul t60 t32)⟩,⟨1,1,(.mul t68 t56)⟩,⟨2,1,(.mul (.mul t58 t34) t27)⟩,⟨1,1,(.mul (.mul t66 t30) t26)⟩,⟨2,1,(.mul (.mul t67 t31) t26)⟩,⟨2,1,(.mul (.mul t34 t36) t38)⟩,⟨4,1,(.mul t43 t26)⟩,⟨64,1,(.mul t48 t35)⟩,⟨256,1,(.mul t49 t27)⟩,⟨256,1,(.mul t49 t35)⟩,⟨64,1,(.mul t74 t39)⟩,⟨1,1,(.mul t14 t41)⟩,⟨1,1,(.mul t17 t41)⟩,⟨1,1,(.mul t17 t53)⟩,⟨2,1,(.mul t23 t34)⟩,⟨1,1,(.mul t23 t29)⟩,⟨1,1,(.mul t6 t55)⟩,⟨1,1,(.mul t7 t36)⟩,⟨1,1,(.mul (.leaf (.boundedProduct 13 false true)) t54)⟩,⟨1,1,(.mul t9 t37)⟩,⟨2,1,(.mul (.leaf (.rawBound 19 false)) t32)⟩,⟨1,1,(.mul t62 t61)⟩,⟨1,1,(.mul t66 t62)⟩,⟨1,1,(.mul t69 t61)⟩,⟨2,1,(.mul t70 t32)⟩,⟨1,1,(.mul t70 t58)⟩,⟨2,1,(.mul t71 t32)⟩,⟨1,1,(.mul t71 t67)⟩,⟨1,1,(.mul t71 t70)⟩,⟨1,1,(.mul t72 t58)⟩,⟨1,1,(.mul t72 t66)⟩,⟨1,1,(.mul t72 t71)⟩]
noncomputable def selections : Array (ℕ × Array ℕ) := #[(0,#[0,1,3,5,6,7,11,12]),(0,#[2,4,8,9,10,13,14]),(1,#[0,1,2,4,6,7,8,12,13]),(1,#[3,5,9,10,11,14,15]),(2,#[0,1,2,4,6,7,8,12,13]),(2,#[3,5,9,10,11,14,15]),(3,#[0,1,3,5,6,7,11,12]),(3,#[2,4,8,9,10,13,14]),(4,#[0,1,2,4,6,7,8,12,13]),(4,#[3,5,9,10,11,14,15]),(5,#[0,1,2,4,6,7,8,12,13]),(5,#[3,5,9,10,11,14,15]),(6,#[0,1,2,4,6,7,8,12,13]),(6,#[3,5,9,10,11,14,15]),(7,#[0,1,2,4,6,7,8,12,13]),(7,#[3,5,9,10,11,14,15]),(8,#[0,1,2,4,6,7,8,12,13]),(8,#[3,5,9,10,11,14,15]),(9,#[0,1,2,4,6,7,8,12,13]),(9,#[3,5,9,10,11,14,15]),(10,#[0,1,2,4,6,7,8,12,13]),(10,#[3,5,9,10,11,14,15]),(11,#[0,1,2,4,6,7,8,12,13]),(11,#[3,5,9,10,11,14,15]),(12,#[0,1,2,4,6,7,8,12,13]),(12,#[3,5,9,10,11,14,15]),(13,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]),(14,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]),(15,#[0,1,2,4,6,7,8,12,13]),(15,#[3,5,9,10,11,14,15]),(16,#[0,1,2,4,6,7,8,12,13]),(16,#[3,5,9,10,11,14,15]),(17,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(18,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(19,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(20,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(21,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(22,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(23,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(24,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(25,#[0,1,2,4,6,7,8,12,13]),(25,#[3,5,9,10,11,14,15]),(26,#[0,1,2,4,6,7,8,12,13]),(26,#[3,5,9,10,11,14,15]),(27,#[0,1,2,4,6,7,8,12,13]),(27,#[3,5,9,10,11,14,15]),(28,#[0,1,2,4,6,7,8,12,13]),(28,#[3,5,9,10,11,14,15]),(29,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(30,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(31,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(32,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(33,#[0,1,4,5]),(33,#[2,3,6]),(34,#[0,1,4,5]),(34,#[2,3,6]),(35,#[0,1,4,5]),(35,#[2,3,6]),(36,#[0,1,4,5]),(36,#[2,3,6]),(37,#[0,1,4,5]),(37,#[2,3,6]),(38,#[0,1,4,5]),(38,#[2,3,6]),(39,#[0,1,4,5]),(39,#[2,3,6]),(40,#[0,1,4]),(40,#[2,3]),(41,#[0,1,4]),(41,#[2,3]),(42,#[0,1,4]),(42,#[2,3]),(43,#[0,1,4]),(43,#[2,3]),(44,#[0,1,4]),(44,#[2,3]),(45,#[0,1,4]),(45,#[2,3]),(46,#[0,1,4]),(46,#[2,3]),(47,#[0,1,4]),(47,#[2,3]),(48,#[0,1,4]),(48,#[2,3]),(49,#[0,1,4]),(49,#[2,3]),(50,#[0,1,4]),(50,#[2,3]),(51,#[0,1,4]),(51,#[2,3]),(52,#[0,1,4]),(52,#[2,3]),(53,#[0,1,4]),(53,#[2,3]),(54,#[0,1,4]),(54,#[2,3]),(55,#[0,1,4]),(55,#[2,3]),(56,#[0,1,4]),(56,#[2,3]),(57,#[0,1,4]),(57,#[2,3]),(58,#[0,1,4]),(58,#[2,3]),(59,#[0,1,4]),(59,#[2,3]),(60,#[0,1,4]),(60,#[2,3]),(61,#[0,1,2,3,4]),(62,#[0,1,2,3,4]),(63,#[0,1,2,3,4]),(64,#[0,1,2,3,4]),(65,#[0,1,2,3,4]),(66,#[0,1,2,3,4]),(67,#[0,1,2,3,4]),(68,#[0,1,2,3,4]),(69,#[0,1,2,3,4]),(70,#[0,1,2,3,4]),(71,#[0,1,2,3,4]),(72,#[0,1,2,3,4]),(73,#[0,1,2,3,4]),(74,#[0,1,2,3,4]),(75,#[0,1,4,5]),(75,#[2,3,6]),(76,#[0,1,4,5]),(76,#[2,3,6]),(77,#[0,1,4,5]),(77,#[2,3,6]),(78,#[0,1,4,5]),(78,#[2,3,6]),(79,#[0,1,4,5]),(79,#[2,3,6]),(80,#[0,1,4,5]),(80,#[2,3,6]),(81,#[0,1,4,5]),(81,#[2,3,6]),(82,#[1,4,5]),(82,#[2,3,6]),(83,#[1,4,5]),(83,#[2,3,6]),(84,#[1,4,5]),(84,#[2,3,6]),(85,#[1,4]),(85,#[2,3]),(86,#[1,4]),(86,#[2,3]),(87,#[1,4]),(87,#[2,3]),(88,#[1,4]),(88,#[2,3]),(89,#[1,4]),(89,#[2,3]),(90,#[1,4]),(90,#[2,3]),(91,#[1,4]),(91,#[2,3]),(92,#[1,4]),(92,#[2,3]),(93,#[1,4]),(93,#[2,3]),(94,#[1,4]),(94,#[2,3]),(95,#[1,4]),(95,#[2,3]),(96,#[1,4]),(96,#[2,3]),(97,#[1,2,3,4]),(98,#[1,2,3,4]),(99,#[1,2,3,4]),(100,#[1,2,3,4]),(101,#[1,2,3,4]),(102,#[1,2,3,4]),(103,#[0,1,2,4,6,7,8,12,13]),(103,#[3,5,9,10,11,14,15]),(104,#[0,1,4,7,8]),(104,#[2,3,5,6,9]),(105,#[0,1,4,7,8]),(105,#[2,3,5,6,9]),(106,#[0,1,4,7,8]),(106,#[2,3,5,6,9]),(107,#[0,1,4,7,8]),(107,#[2,3,5,6,9]),(108,#[0,1,4,7,8]),(108,#[2,3,5,6,9]),(109,#[0,1,4,7,8]),(109,#[2,3,5,6,9]),(110,#[0,1,4,7,8]),(110,#[2,3,5,6,9]),(111,#[0,1,4,7,8]),(111,#[2,3,5,6,9]),(112,#[0,1,4,7,8]),(112,#[2,3,5,6,9]),(113,#[0,1,4,7,8]),(113,#[2,3,5,6,9]),(114,#[0,1,3,5,6,7,11,12,16,18,20,22,24,26,28]),(114,#[2,4,8,9,10,13,14,15,17,19,21,23,25,27]),(115,#[0,1,5,6,12,13,14,17,18,19,22,23,24]),(115,#[2,3,4,7,8,9,10,11,15,16,20,21]),(116,#[0,1,3,4,5,7,10,12,13,15]),(116,#[2,6,8,9,11,14]),(117,#[0,1,3,4,5,7,10,12,13,15]),(117,#[2,6,8,9,11,14]),(118,#[0,1,3,4,5,7,10,12,13,15]),(118,#[2,6,8,9,11,14]),(119,#[0,1,4,7,8]),(119,#[2,3,5,6,9]),(120,#[0,1,4,7,8]),(120,#[2,3,5,6,9]),(121,#[0,1,4,7,8]),(121,#[2,3,5,6,9]),(122,#[0,1,4,7,8]),(122,#[2,3,5,6,9]),(123,#[0,1,4,7,8]),(123,#[2,3,5,6,9]),(124,#[0,1,4,7,8]),(124,#[2,3,5,6,9]),(125,#[0,1,5,6,12,13,14,17,18,19,22,23,24]),(125,#[2,3,4,7,8,9,10,11,15,16,20,21]),(126,#[0,1,5,6,12,13,14,17,18,19,22,23,24]),(126,#[2,3,4,7,8,9,10,11,15,16,20,21]),(127,#[0,1,5,6,12,13,14,17,18,19,22,23,24]),(127,#[2,3,4,7,8,9,10,11,15,16,20,21]),(128,#[0,1,3,4,5,7,10,12,13,15]),(128,#[2,6,8,9,11,14]),(129,#[0,1,3,4,5,7,10,12,13,15]),(129,#[2,6,8,9,11,14]),(130,#[0,1,3,4,5,7,10,12,13,15]),(130,#[2,6,8,9,11,14]),(131,#[0,1,3,4,5,7,10,12,13,15]),(131,#[2,6,8,9,11,14]),(132,#[0,1,3,4,5,7,10,12,13,15]),(132,#[2,6,8,9,11,14]),(133,#[0,1,3,4,5,7,10,12,13,15]),(133,#[2,6,8,9,11,14]),(134,#[0,1,3,4,5,7,10,12,13,15]),(134,#[2,6,8,9,11,14]),(135,#[0,1,3,4,5,7,10,12,13,15]),(135,#[2,6,8,9,11,14]),(136,#[0,1,3,4,5,7,10,12,13,15]),(136,#[2,6,8,9,11,14]),(137,#[0,1,5,6,7,11,14,15,16,18,19,23,26,27,28,30,31,35,38,39,40]),(137,#[2,3,4,8,9,10,12,13,17,20,21,22,24,25,29,32,33,34,36,37,41]),(138,#[0,1,5,6,7,11,14,15,16,18,19,23,26,27,28,30,31,35,38,39,40]),(138,#[2,3,4,8,9,10,12,13,17,20,21,22,24,25,29,32,33,34,36,37,41]),(139,#[0,1,5,6,7,11,14,15,16,18,19,23,26,27,28,30,31,35,38,39,40]),(139,#[2,3,4,8,9,10,12,13,17,20,21,22,24,25,29,32,33,34,36,37,41]),(140,#[1,3,5]),(140,#[2,4,6]),(141,#[0,1,3,5]),(141,#[2,4,6]),(142,#[0,1,3,5]),(142,#[2,4,6]),(143,#[1,3,5]),(143,#[2,4,6]),(144,#[0,1,3,5]),(144,#[2,4,6]),(145,#[0,1,3,5]),(145,#[2,4,6]),(146,#[0,1,3,5]),(146,#[2,4,6]),(147,#[0,1,3,5]),(147,#[2,4,6]),(148,#[0,1,3,5]),(148,#[2,4,6]),(149,#[1,3,5]),(149,#[2,4,6]),(150,#[0,1,3,5]),(150,#[2,4,6]),(151,#[0,1,3,5]),(151,#[2,4,6]),(152,#[0,1,3,5]),(152,#[2,4,6]),(153,#[0,1,3,5]),(153,#[2,4,6]),(154,#[0,1,2,3,4,5,6]),(155,#[0,1,2,3,4,5,6]),(156,#[0,1,3,5]),(156,#[2,4,6]),(157,#[0,1,3,5]),(157,#[2,4,6]),(158,#[0,1,2,3,4,5,6]),(159,#[0,1,2,3,4,5,6]),(160,#[0,1,3,5]),(160,#[2,4,6]),(161,#[0,1,3,5]),(161,#[2,4,6]),(162,#[0,1,2,3,4,5,6]),(163,#[0,1,2,3,4,5,6]),(164,#[0,1,3,5]),(164,#[2,4,6]),(165,#[0,1,3,5]),(165,#[2,4,6]),(166,#[0,1,2,3,4,5,6]),(167,#[0,1,2,3,4,5,6]),(168,#[0,1,3,5]),(168,#[2,4,6]),(169,#[0,1,3,5]),(169,#[2,4,6]),(170,#[0,1,2,3,4,5,6]),(171,#[0,1,2,3,4,5,6]),(172,#[0,1,3,5]),(172,#[2,4,6]),(173,#[0,1,3,5]),(173,#[2,4,6]),(174,#[0,1,2,3,4,5,6]),(175,#[0,1,2,3,4,5,6]),(176,#[0,1,3,5]),(176,#[2,4,6]),(177,#[0,1,3,5]),(177,#[2,4,6]),(178,#[0,1,2,3,4,5,6]),(179,#[0,1,2,3,4,5,6]),(180,#[0,1,3,5]),(180,#[2,4,6]),(181,#[0,1,3,5]),(181,#[2,4,6]),(182,#[0,3,5,6]),(182,#[1,2,4,7]),(183,#[0,3,5,6]),(183,#[1,2,4,7]),(184,#[0,3,5,6]),(184,#[1,2,4,7])]
noncomputable def zZag (κ : ℚ) : Array (Matrix κ) := F15.families κ
noncomputable def zZc7 (κ : ℚ) : Array (Matrix κ) := selections.map fun s =>
  F13.Matrix.pullback κ ((F15.families κ).getD s.1 (F13.Matrix.zero κ)) s.2
noncomputable def sevenTerms : List Term := decodeTerms #[0x210ca6b900142101dbd900131f03cebd0012191abcda00111d17f4f600101f4b9780000f1f029fcced000e1b0292a3f3000d181c9e000c181489000b181af6000a1805af000918529200081b1bc2dc00071a019cae00061c0bbbc70005180abb000418508d000318238e0002180187d00001180ebda600001802b4a79a0004e9,0x381002d1a0185f9002c1836f1002b1804de002a1809f000291802810028180182002718598a00261852f600252209df0024220eca00232207cb00222203c1002123029fb400201d03ed001f1d4a001e1d1b001d1e06a8001c1e08fc001b1e0e93001a2006eddf0019250385c700181c05cfd400171e14bb880016213ff60015,0x481805f1004718099200461847c200451837bd0044180cd000431808ab00421801ee00411801e40040180296003f1806f1003e18078e003d18089b003c1806003b18018e003a184f00391809a0003818018200371803e40036180400351802df00341803ba003318029400321808bb0031183600301808d6002f1801a0002e18,0x611c0398de00601c17a0005f1802b3005e1802005d1808005c195f97005b1802ccde005a180199005918680058190b8ef700571c15ed960056186900551c0cd9b60054193ca300531805f9005219098ffe0051182500501c02e9f7c0004f1806f9004e1803d7004d1804eb004c1803fa004b1a5e004a18029f00491a1a8100,0x1068da10178540486aa0077540486aa0076542e8f00755415e200741a05abfb00731a11bafa0072191c87007118038700701802b3006f1c2ac0006e1c03c4006d180c006c1802a5006b1811d3006a1c289a00691c01928f00681a04b0a1006719758f006619039f0065190297be00641901bad800631902bceb00621803cfa8,0x210120f80111210136cc0110290108c6010f290105c4010e210106db010d290102b1b4eb010c280101cb8590010b310101bcfdeb010a29011db9d901092101019fddc801082901018bffc6010721012f91d00106290101b4a7ba010521012e85890104310106b3bc010329011cb0ed01022901258bb0010121010ec7ca010030,0x200108aa012621010c990125290172012420016301232101038001222101068e01212901330120290101fb87011f29017af6011e220102b2e9011d31013a9a011c2a0110f8011b290110f3011a210123a701192901038ebd011829010cc70117290115fb011620010bf7e30115200101db84011428010f8c0113210120da0112,0x11283013c210132bf013b290125cf013a290108a70139210107f1013821010ab0013720010286013621010294013520010a013429010c9c0133310109f00132210145880131200120a30130290101e3012f210103ff012e29010dc1012d3101019c012c30013d012b21011f012a290101e0012920011cba012829011ad60127,0xe60152220101cbe10151210101860150280103ec014f290101f0014e210176014d2901039f014c290128014b20010c83014a210104e70149210103d00148210101bd0147290109f6014631017d014528012c90014420011b8601432001118701422901290141210119b5014021010189013f210101a2013e290109ec82013d29,0x13d9b0167280117e601662901068c016521010af1016428011be90163210105bb0162210101a20161290106b80160210101d7015f21010193015e280103e7015d2801018dfb015c29010e9d015b2901068b015a28010984015921011201582101029d0157300126015629011f86015522011ea201542901039d01532901019e,0x106f7017c29011485017b29011cb6017a290168017929015b017828011bb80177280101f20176200116db0175290103a6820174210105f6d40173210101acd70172210134800171200137eb01703001249f016f20011ae6016e210167f2016d300137a7016c210122dc016b29010db3016a210107b8d70169290178e9016829,0x9021017a01018f20016601018e28016bd001018d310149a801018c290131cc01018b210105b601018a2901058301018921017a010188280152c2010187200132dc010186210106a801018529011494010184210114ca01018321017b010182210102ee010181210132e0010180310111017f210129d7017e290101e9ab017d21,0x11dbb0101a2210114a20101a129010efd0101a03101118e01019f210103c901019e31013001019d2801299a01019c28010cad01019b29014101019a2101058801019929017301019828010bbd010197290111bc010196280103d101019520010bf1010194210101a6010193290101da01019229010188010191290109c60101,0xc10101b520010b860101b4210115d10101b3210102930101b2290101d30101b12901130101b0290119fe0101af21010e0101ae290109c70101ad21010bf80101ac31016b0101ab290101950101aa20011c0101a930010cc50101a83001098f0101a73101148bdf0101a628012ec80101a52901068f0101a421011cfd0101a329,0x4e0101c8290101eb0101c72001740101c6200101988d0101c5290103af0101c4290108b10101c3210102880101c22901020101c121014e0101c0290111b20101bf210102b7c30101be29010dae0101bd2a0106a70101bc2101430101bb2101050101ba290101e10101b928015d0101b829010c0101b720010cda0101b6280119,0x280144d8c90101da280129ab0101d9200108bc0101d829015dd80101d7200103e60101d6210102d90101d5210101980101d4210104d60101d3210105be0101d2210101850101d1300104cb0101d0200118a10101cf29012aaf0101ce210119e20101cd290107870101cc28010dee0101cb290105a60101ca2101350101c92901,0xd1ac0101eb290156c9b10101ea280105c8a00101e920010ba3970101e8270111d1e50101e721011292ff0101e6260148fec20101e52001158d0101e4210116b8b50101e3210121c60101e22201198b9e0101e1210108e8840101e0280142ab0101df28010a840101de280102c9be0101dd220125d6830101dc280155c20101db,0x9a80101fb29010189e00101fa280134ed0101f9200136d40101f8270104e28eed0101f719011af4800101f626010186d4ea0101f5200103efd40101f41c0101940101f3270114ad0101f2200102fa0101f1280102c6d0b40101f0270102fed5860101ef1e01029ca70101ee2501019ef4b10101ed290126bab60101ec21012c,0x8d21012fb101028c200105ec01028b29016f01028a1f0104ea0102892a0119ef010288210126b801028721012ffac901028622010ba2c40102852201018485010284280111c101028322013b9e01028221010a86010281260104ad0102801e01418efc0101ff2a010284ef0101fe1c0102989a0101fd220104cbc00101fc1f01,0x108e1e701029d210104a101029c31010198c901029b290121f001029a210103a38b01029921010a800102982a012eb9a601029722014396c0010296210103f19001029524015cdeb60102942e0141f8b20102932d01118be901029226010bbfe40102912e014e8bc60102902b0105bcf801028f30014f01028e290119d00102,0x109bda70102ad300101b5f3f80102ac280127fffa0102ab20010ae4980102aa31011f84af0102a9290175c4ac0102a8210119f5950102a7290102949d0102a629014bbd0102a5290102a7cc0102a431011ee5ab0102a32901059d9e0102a228010fecca0102a12001018dae0102a02901018cc901029f310101e69801029e29,0x22010bbbf00102bd2c0113d7bb0102bc22011898ef0102bb2c0110b7d20102ba220131d4dd0102b9230133f5f40102b8230116f8a80102b72301189df80102b6250105d00102b525010eb9d70102b42b0134cf0102b32301019fba0102b2290102f0df0102b1220103c7930102b0310106c6d40102af29010290e0f70102ae21,0x2b0102db0102cf2301019ff00102ce240156b10102cd230120860102cc240129850102cb220105f90102ca2b0101e9fe0102c92a0122eb0102c825013ca40102c7220102958d0102c6260130bd0102c52b0136af0102c42a013ad20102c3260116d20102c22e01090102c12c0160bf0102c024012cca0102bf2a0102920102be,0xe22201018e8c0102e12401018ba30102e0240103c10102df23012b8e0102de2b0113a20102dd23010efd0102dc2d010295dd0102db2d0126b20102da2a0126f80102d9230118b10102d82b010c930102d72401740102d6220104a90102d5230102920102d42c0101e10102d32c010bcb0102d2230101a10102d127012b0102d0,0x220107be0102f31f013ca70102f22501030102f12c0117b60102f0180115a50102ef2b01238a0102ee240110bb0102ed270108d2810102ec20010192cc0102eb240117800102ea26013bc50102e9290104d5810102e822014f8e0102e72c0127d00102e62b010acd0102e52b0108fe0102e4270102d7e30102e326017ff20102,0xc901038622010fee0103852b0108cd010384220105d60103832a0101ab010382220103e2010381290102a40103802b0108bb0102ff2901028e0102fe230106fd0102fd2901250102fc22011e0102fb2a0104990102fa220105b80102f92a010eaa0102f821010afc0102f72301038f0102f62a0103a60102f521010bb70102f4,0x230104ea010398240101da010397230101f10103962b013b0103952b0105d2010394230103ab0103932c0103d3010392240104860103912b0101f0010390230103d601038f23011001038e2c01059b01038d210130f401038c2a0101999801038b22010bdd01038a2201168e0103892a0127f20103882a010bc9010387220108,0x99d0103ab2b011ea80103aa2a010aa60103a92b0108850103a8240105830103a72c0109930103a6240103f40103a5220109c70103a42a0103d20103a32c0104cc0103a2220107cd0103a12301420103a02401038c01039f2c014701039e230105ad01039d22016c01039c22010ae201039b23010bb401039a2c0104e4010399,0x110ef0103bd1f01019dc50103bc28010cd50103bb1f01110103ba210114ee0103b9210109cb0103b8290102d80103b721010a0103b6210117ad0103b51f0102880103b4290161870103b3210101a1bf0103b228011bc40103b1290131d60103b0290128b00103af2101018bdb0103ae220104ca0103ad23010ab80103ac2b01,0xd020010b850103cf1d0128d60103ce290110f00103cd1f0103890103cc290112b90103cb29010bb10103ca2101550103c9270118a90103c82901398d0103c7290148d90103c6290102c6e80103c51e0104cc0103c429010db20103c321015d0103c222017fb90103c1290102a9820103c024011e8e0103bf210106810103be21,0x15f0103e2280128c00103e12101018bfb0103e029013ff90103df210101abcb0103de28010f9d0103dd1f016eb00103dc290107eb0103db2101580103da1f0106af0103d924016e0103d81d01028a0103d7210104ca0103d620011ff90103d529012a0103d429011cf30103d326010dea0103d221012c9d0103d11f015b0103,0x3ef240102ef0103ee21010ac7d10103ed21010ac7d10103ec28011b820103eb200119c90103ea29014eb90103e9210137ee0103e8280178f70103e71d0102b40103e6290103ff0103e52e0178cd0103e4210107b40103e329]
noncomputable def zZbu : List Term := decodeTerms #[0x8a1e0384dc0001891908afcd0001881b27d0c70001871b1d9c910001862103a6c58b0001851f54cdba0001841d01ffe09b0001831b0fe68a000e1b57969100018219058dd70001811901edb20001801801ad97007f1901a5e8007e1802a7b7007d1801cddd007c1808ae90007b1803eeac007a1a0586f80079180787d00004f7,0x19b1803c100019a1801a50001991850800001981808df00019718358c0001961804ca0001951801ce0001941821000193180b003d1802a0003c18420001921803a100019118510001901804c900018f184f002b186799002a18018100018e1826dd00018d181c85b20025222c00018c2219ee00018b1d03ad001f1d01ac0001,0x1904a2c80001ac191d8dd10001ab1902dcec0001aa1909878a0001a91a7ee9ae0001a81802005e18010001a718030001a61814bf0001a51802bbce0001a418068e0001a319279f0001a218128900561865a20001a11a40f7da0052191295b30001a01906a3f400019f1956a4004f186800019e183d00019d181400019c181000,0x2b5ef0103f6210103970103f5280103990103f4210124ebb90103f3290102d8fb0103f2210117f30103f120010481ccc30103f0280106958401731a4785a00001b51905bd900001b41802cac00001b3190afaa10001b21901e2980001b11907908a0001b01904d5a10001af1a12fe9800681a1f9e930001ae1906badc0001ad,0x872101029601048629010fd58001048529010299e6010484210152bf010483290101ebd901048232012cf1d20104812a0126ffff0104802a0150f5910103ff2101019dfd0103fe2a0158f7850103fd22014a9bda0103fc220102b2800103fb2901049e0103fa210102ade50103f9280120cfca0103f82001798fd40103f72101,0x89010498290101f50104972701018701049628013801049528010c81010494210116b99c01049321010ba2f001049221010499fa010491290107b6010490210103c1d401048f3101039d01048e290105df01048d200108ac01048c290104d5a001048b210105eb9d01048a29011cb7010489280103bfbb010488210161af0104,0xaafc0104a921010e94ef0104a828010b80cd0104a72201039e0104a61e0101a4ad0104a529013adb0104a4200103a80104a3290114eccc0104a2210105e9b90104a121015db30104a029011001049f29010be2c101049e29010196ed01049d21012301049c21010395fd01049b290101acaf01049a300103e2a2010499280115,0x290103c7c90104ba210101c8a60104b9300104bacc0104b8290101ed0104b72901018c0104b6290119ebd70104b52101079cbe0104b4220103d8ca0104b328014ce50104b2210102e80104b1290101b4a50104b0210147c80104af290101cef80104ae210129830104ad280114ac0104ac28016e0104ab30013a0104aa29014c,0x111ee0104cb29013287f60104ca210101dda50104c9280169950104c8310104e30104c721010c870104c629013282930104c52001049a880104c421010ab40104c329010d940104c2280162eff60104c1290114f2eb0104c0210103a7c10104bf29010587a60104be290101950104bd280105fef80104bc2a0103ca810104bb,0x4dd290107930104dc290101dd900104db290101940104da28012685e20104d9200101a2b10104d829011ce6900104d7210101fb840104d6200113fdff0104d5300173a90104d4280101a0f50104d3200103a4e80104d229014cd70104d1210118b10104d03101060104cf30012be30104ce210101ab0104cd2101350104cc29,0x101970104ef2101620104ee20014eb90104ed2901070104ec290102f50104eb29010aeaba0104ea2001018fb10104e92101140104e8210103b90104e720010ca48d0104e6200102e60104e53101640104e4310101880104e329014a0104e22101300104e1310101b90104e0280101e0ee0104df280173cf0104de2101069101,0x582200172010581310104a0e301058021013bbe0104ff28010191b80104fe280101d4fd0104fd200144ae0104fc200113e60104fb210106e80104fa2101028e0104f92801610104f82001580104f7200165d40104f63101039b0104f5290102dc0104f4290106c40104f3310107f60104f2210101960104f12001030104f021,0x10dbafc01059228010ccfc001059121013f8ff7010590260112c9d201058f260116888401058e270120e9e101058d2a0143e0b101058c2b01568de001058b21013af501058a2101109d8d0105892901029ca701058829013eaa870105872a011bbf8d01058630015f8d010585280105ef010584290104c9010583290102e801,0x290104a1ab0105a2210153cd0105a11d0104f2c00105a0210102d1ad01059f21012bf001059e180102e8e101059d29012bdbe801059c1f0101d6b9ad01059b1e014bf69a01059a1c012eba010599180109b59601059829010cc9ba010597260168a1df01059619010f88ca010595210101acc29f010594270103f9cd01059321,0x2c0101c6acfb0105b22401019c860105b1240148e0e50105b0250102ee86e30105af2201019488d50105ae200104a1980105ad290117c7ee0105ac21011ecbb00105ab310101ee850105aa290103f8f80105a92001048a0105a8210108afd10105a72201038a8f0105a629014cf70105a521011ebe870105a421010d8d0105a3,0x102b2b90105c331014b0105c227011085b40105c1210101b3aa0105c031010c0105bf2001020105be28014fa2860105bd20013ce6850105bc290143b6cb0105bb210109a1b70105ba29010d98ad0105b929010395dc0105b8200101f0ba0105b72101158b0105b62a0136e4c40105b522011aa5e40105b4230114bab50105b3,0x1ed8b0105d32b0104abfb0105d224014f95970105d124010daad50105d0230108c1d40105cf2c016dabfe0105ce240125d5ff0105cd2c0102e09b0105cc2b0106d9b20105cb2e0157a4d50105ca2b012bb2fb0105c924011ab5d10105c8230102cbc90105c7290102b09bce0105c6210103bb980105c5290114d4d20105c421,0x23010cd0970105e3220175a10105e2260105badf0105e12b0114e1dc0105e025010b9fc30105df2b0103b99a0105de2b0109aac40105dd240147e9c90105dc2b01228ad40105db2b0108c1e10105da250117b09c0105d92c0115a30105d823010ab0b30105d7250118cecb0105d626010bfabf0105d5240105cecf0105d42901,0xf42b0109a3a10105f3280107b1f30105f2260104e4df0105f12b0109ef920105f0220106b9880105ef240123fca90105ee220109bf860105ed240107a8f80105ec260121ade10105eb2b0105e7a70105ea2401639c0105e9260126bd9f0105e8250107eba40105e723010692e90105e6240143ce9b0105e522010eb19c0105e4,0x940106842a015b94010683290133f4010682220105b4d8010681270106b88f0106802901068cb60105ff1c01048eca0105fe24011bffeb0105fd220123eb8d0105fc230114a0c40105fb2a010195b80105fa2b0105f1890105f92b0109d79c0105f827011e85b20105f7210109bc9a0105f62a0170be0105f520010beca90105,0x2a0144a30106942b0112bbba01069323010791dd0106922a0101999b010691220105edb101069021014f9701068f200102e19201068e2a0102a7b701068d2b0123dd01068c290112deef01068b21010cb8eb01068a230112edd40106892b0106bac9010688210101ef860106872a0124bc01068622010183a90106852b0101c2,0xa62a0123a80106a52c0173e30106a42c011df1930106a32b0106f3ef0106a22a0101c1db0106a1220127b80106a02b0142a601069f2301019cdf01069e23011abd01069d2c017add01069c2b010989ec01069b230119868c01069a2b0109a6c80106992a010793b2010698230119f801069724017df50106962b0117fb010695,0xb6290103c6c9a60106b5290102a2a00106b4260105cbb20106b32a011480910106b22c0127a4bf0106b12c0109ddda0106b02b0101d0850106af2b0101f1a40106ae230101b6e30106ad2b0139e20106ac2a0130e1810106ab230115eaee0106aa2a0104beef0106a92c01018dca0106a82b0104a2b90106a72a0101a8b30106,0x3e2f30106c61f017b9e0106c521013ff4e80106c4290108e6bb0106c32801019a930106c2210102a7f10106c12e010af3de0106c0200102e9900106bf290109d50106be200106858b0106bd1e013baf0106bc200102fb0106bb2101238bb90106ba280101f28b0106b929010391ac0106b8200103fbed0106b730010c960106,0x820106d7210106ba0106d6200107a10106d5280103d80106d4210178d9ae0106d3210102faf30106d2200121fa9b0106d1260107fdb10106d01e010397d80106cf2701448c0106ce1e0109e3e00106cd20010ba9a10106cc26010aaca80106cb260106a99c0106ca200102c0e70106c920015eef0106c8280156800106c72901,0x29012b0106e9290138f30106e82801018daa0106e7210101e5c50106e6280108b10106e5300143f70106e42901330106e328012cb50106e229012d930106e12001018c0106e031015a0106df210151880106de2a0107dc0106dd220141c70106dc2a01318e0106db3101150106da210101ff0106d921010690b90106d8290101,0x106fc2101050106fb2101680106fa290103908a0106f9290101d6dc0106f8300102b20106f72101118b0106f6310109ea0106f52101460106f4200104980106f3210101d70106f2290101a80106f129010295fd0106f029013c860106ef200109f00106ee290118ae0106ed300101c90106ec2101570106eb210104f50106ea,0x4a01078e200108d601078d290151ab01078c210101fc8801078b21010aec01078a20017f0107892901039f01078821010294010787200104d3fd01078621010ea4010785300101010784200101ded2010783270106f301078221010f940107812101148c010780290103840106ff2901048c0106fe21017fa40106fd290101de,0x2b0107a1290104f20107a03101029d01079f20010701079e290104da01079d280111c201079c200108f301079b20015d01079a2901048f01079929010480010798290112c4010797290112c001079621016901079531011a010794290102cbb5010793200101ca01079229010c010791210101a70107902101019e01078f2101,0x107b3280146840107b21f0111d00107b11e0103ee990107b01f0109a6cc0107af28011af0c40107ae290110980107ad23011fc50107ac1f010886e60107ab1e01178ad30107aa210125fc0107a9280107beec0107a820010d0107a7200101900107a6210101880107a52901230107a421011f8e0107a3210177d30107a22101,0x145ab0107c4320107dba80107c327013a92e20107c222010587f10107c12b0138c60107c031010dc49c0107bf290112be0107be3101018a0107bd20013ef20107bc2101040107bb210104e6d40107ba280102949c0107b92a0104c6f80107b8290115a80107b7290102ad0107b6290102830107b529012eaf0107b41f01139c,0x7d5220101daa00107d421010bfbaf0107d3240102c2cd0107d22d0116e5a90107d1270106c1bb0107d024010aa9e20107cf24011786eb0107ce24010ac08c0107cd24010a8bc90107cc250106b7a90107cb2a0104d3850107ca2c0108c38e0107c92b012cb40107c82b0104acc00107c723012cfd0107c62b014c940107c523,0x8c0107e6230122cc0107e52301288a0107e4240103d6dd0107e32c0103abad0107e22b0120c50107e1230103f20107e02a01078ed80107df2a0150e00107de2b0177aa0107dd2b0111f60107dc220101b1870107db22011e960107da22010bf6af0107d921013de60107d82b0101d38e0107d723010188900107d62a0128dc01,0xc98e10107f71f015cb90107f629010ca30107f5280112ce980107f42b01798e0107f322017eb30107f2240121dc0107f12b0114af0107f0240101b4fc0107ef2b010cced30107ee240101dfb50107ed220146d60107ec230101b8f50107eb23013dd00107ea2a011fde0107e92b01028fa50107e82401028fa20107e72c0160,0x108882101028cca010887280104a68d010886290101f7c70108851f01258d010884290103d6db01088329010d990108821f012bb0010881200144dd01088021010296900107ff21011b9c0107fe210101c0ae0107fd20010194960107fc1e0102a5880107fb210101898c0107fa200102f5980107f92701029c8c0107f82101,0x12ad01089b21010801089a21011e010899200103a401089820011c010897210103d0010896280137010895200121010894210101a8010893290101bc01089229010e01089120010801089028010301088f210101a901088e18013a01088d18013a01088c200147dc01088b27010199b201088a280105b0b00108892101019a84,0x89c2301]
noncomputable def zZbw : List Term := decodeTerms #[0x1c21804a4a3000c1804aea0007b182aad00091802effb0001c11a20a7d40001c01a04cdf30001bf1a03b9af0001be1a07dbb80001bd18039b940001bc1806b3890001bb1a1bb5c70001ba1801a297000318079bf50001b91a02db92007a1a2c98a30001b81a41a600011812b88d0001b71826f1c20001b61862dae10004f5,0x1cb1803e3810001ca1803bbfa00018d18109cc800252202cd0024223db50022222f92001e1d26d200018a1e0387ea0001c91e30a700181c01e6ae0001c82176f5af0001881b29e49d0001862106a883920001c71902d6b10001c61d5a9ccd0001c51b02b2fa0001c41b4195fd000e1b37ccd4007e1803c8830001c31868d0,0xd81811830001a11a18f8bc00019f1960f40001d7180ad3980001d61812960001d51806bc0001d4186b00471817940001d31869910046182cb70001d21870f40001d118059d8100441802a6c60001d0180980000194181b003e1805aa003c1804a00001cf18650001ce1815860001cd1806b28300019018018eb10001cc18289d,0xe21906e4cd0001af1a1bd9a400681a11c5830001ad193cd90001ac190ab8d80001ab190693e90001e11b4591b60001e0190bea830001a91a32ace60001df1a13c0860001a81803005d18060001a718010001de182ddd0001dd181f00591826af0001dc1801eecb0001a418030001db19560001da1803c70001d91801f7f50001,0x22012dc8ba0108a4220107eaa50108a3220103c6850103fd2201799bbe0103fb290107d7cc0108a230015db4a70108a1200124a40108a0280112cc01089f200133ef0103f1200102a2b3e901089e290101ca95c701089d2001129f9d01741a08a4bc0001e51a10f3b90001e41a1f898b0001e31802e1880001b0190ba3e10001,0x310101aef10108b12801019f950108b0300118bf0108af310107880108ae290103fd0108ad200116a5010494210106b69001049221010189db0108ac29010183f00108ab2901018ea00108aa200108cc01048c290103e1f00108a9210165bc0108a820014ecf0108a7310105c8010488210101fae00108a6200101b28c0108a5,0x5950108bf29010bee0104b6290108bdb70108be290101c0fd0108bd2a0101b2c10108bc29010193b10108bb2101489c0108ba290143b00108b931010edc0108b8210102a30104ac280102dd0108b7280134930104a5290114f70104a4200103bd0108b629010dce0108b5210143e10108b4280104a90108b3310102b00108b2,0x102acbe0108c8300103d90108c7310164d90108c6200104c6f70104da280101b9c20108c5310101fd8e0104d32001779d0108c4210101b30104cf3001068bb50108c3310103970104cc2901639a0104c7210150c80108c23101299bcf0104c2280112c4ab0108c1200111d4d80104ba21014dd70104b8290103bb0108c02101,0x290108d82101130104f8200103cb0108d7200120fd0108d6210129ac0108d521010adc0108d4290117970108d3310104dc0108d221010ef80108d121017be70108d030010f0104ec290120fd0108cf300103b8e90108ce310124d30108cd2101020108cc310101bf0108cb290101ed0108ca3001580108c92901059b0104df28,0xe5190112ddc801059d290101a48df501059c1f0111cff901059b1e010db1c30108e4210158a50108e3270122fe9f0108e221010baf9a010592280112f2970108e129012be1e40108e0200121bdd90108df280101c8a90108de20010dabbf0108dd300109e30108dc200104840108db29013eab0108da300103fbce0108d92901,0x8ee210102f5cd0108ed210101f4d20105b2240121ac0105b124015de6e50105b0250101a194a70108ec230153e9900108eb280101fd870108ea20010193a10108e9210103cfec0105a8210102d8ee0105a4210108aed80108e81e0101ecd10108e7210174fd0108e623013691fc0105a11d0102c7eb01059f21010296c70108,0x108f22b01099ae90105dd240111a3d70105dc2b010cde910105d32b012185da0108f124011fd7950105cf2c012aafbf0105ce24010a9cb20105cd2c011a818b0105ca2b0151e3990108f03101018889b10105c4210107cba60105c3310101c6f30105c2270109f8b90108ef210101b50105bd20015b8ab90105ba290116bd01,0x105f5200107f0a50108fd2b010d838a0108fc22010680c30108fb250108bfb90108fa230102c0d70105ed240107aaf00108f9250101aa880108f8230103e0b00105ea240105a8a10108f72e010ef0880108f62c011ce9e50105e522010781f20105e423010a828e0108f52c0114b8b70108f423010ba7810108f3230112869c,0x928a0106942b01169fa801098628010f840109853201019e900106892b010bc5fc0109842901229e0106872a01019fdb0109832a0101dd80010681270112f6ab0105ff1c0101cae40105fc230106a8d601098225010d999a0109811f0114c2ff01098022011a87f10105f8270118b58a0108ff200103a2900108fe2b010d9abe,0x9501099123010195a9010990330159d50106aa2a010ce601098f2301018cd201098e230106a901098d2401728d01098c2c013de30106a32b0105e18b01098b2b0101f9f301098a220142f80109892a010194ae01069d2c0101c9fb01069c2b010883ce01098823012add0106992a010a97a5010697240103fccd010987230102,0x578d010999300101f399010998190105cec70106c521012ed1d50106c3280104f4cc01099728010ce8f80106bd1e0179de0106bb210111ceb60109961e0110ed960109951f014bd901099428010386ee0106b6290104cfb89d010993250102d1f00106b32a0110dd8e0106b22c010582ce010992240104d0870106ae230101b6,0x128940109a5280101c39d0109a4200108d99f0106d42101018aac830109a32001119be30109a22001119be30109a1210101d4ea0106cf27016dd70109a0270105a19301099f200103eb850106ce1e0126ed9a01099e26011e96f80106cc26012198c501099d200105f7f001099c210102ab9001099b2c0124a0dd01099a2801,0x6a2fb0109b120015a8e0106e7210116d80109b02001018b0109af290108b60106e03101069c0109ae210166be0109ad21010c93dd0109ac2901019399d00106df21010292ff0106de2a010199ea0109ab290114b8ea0109aa31011bb2e80109a9220101ddf00109a821010aa8f00106d8290138f40109a7200126830109a628,0x290103c7a90109bb210102e0e10109ba2a0105f6850109b9210107aa0109b829010ad20109b721010781bc0106fa290103e4820109b6210101d1b60109b531017b0106f5210106830109b421010188ac0109b3300109fd0106ef200117de0106ee290103a80106ed300106a70106ea29011ceb0106e9290106eaef0109b22101,0x8bf001078530012aba0109ca2901200109c921012cb39d0109c8210150d20109c7280105c8cf0109c6310102e29f0109c531011a970109c431013fa001078221013ae20109c3290105f7960109c2290146840109c121014aac0109c0290110ef0107802901069a0109bf280105f90109be290101ce0109bd290105ee810109bc,0x10380e70109d9300113d80109d8290111ac0109d7200102fdf80109d6280106fd0109d530010ed10109d4200102d10109d3290116dc01078e200104b301078d29010ba8b40109d2290103e4f40109d1210106aa980109d0310102bfb50109cf210103bbbf0109ce290141830109cd280102a50109cc29010a8f0109cb310105,0xa6210101830107a5290102b60109e5290130f80107a4210102b2dc0109e4200101cfa10107a321016f820107a12901080109e32801400109e2210105c80109e1300101fac40109e02101410109df210103a801079b200102ff0109de310105f301079929013a980109dd20014aeb0109dc2901278b0109db21010cc40109da20,0x87ad0109f3260105948b0107af280121bca90109f2210106c5bb0109f1290105d7900107ad230101968b0109f0300144ffeb0109ef1f0101abf48c0109ee250113e5900109ed200120cae60109ec1f0119a9e20109eb220112eeac0109ea21012388ac0109e929015cdd0109e8300105a10109e730010b9e0109e628011e0107,0xcd010a82290166f70107bc210101010a8129010692c60107bb21010389eb010a80200104b8d10109ff2c0102a192de0109fe290135c1990109fd210121890109fc200110f30109fb31010ac00109fa21013086e00109f922010bd9dd0109f8210102fe0109f7210102ddf80109f6290132b10109f5290102a0bd0109f4210107,0xd7bc010a902b010d80d9010a8f230160ae010a8e230109bc8e010a8d260110c5ce010a8c2b0104d08a0107c3270135c589010a8b2a010485fe010a8a2d0121d88d010a8923010782d5010a88230113ddb8010a8724010984e0010a862b0111d7bd010a85300143d2840107c03101178db3010a8421010482a6010a8331010291,0x5d4ff0107d3240106faff010a9d22010497e9010a9c2b0104c1cb010a9b2f0129a9c9010a9a24010cfbaa010a992a0103af9a010a982c013ae695010a972b0140b2010a962c010ab2e7010a952c0107ffd2010a94220109fabc0107ca2c010280fd010a932301029ba70107c92b0101faeb010a922d0109c0c8010a912a0101,0x10aab290104c8d70107df2a0102adc80107dd2b0179e9010aaa2a013dee98010aa92a013690010aa8220101a8f5010aa7320123b90107d5220101c88f010aa6290105e0b9010aa51c0104b2d8010aa4240104edbf010aa3270108b8a7010aa2200139ae010aa124011095ec010aa023014ee6010a9f240103d7b9010a9e2201,0xab733010dce880107ee240102f5c60107ed220124fa010ab62b0101a0ab0107ec230102f8b1010ab5230156d3010ab42c01029cae0107e6230131ca010ab333012bb60107e523016fe9010ab2230101978b010ab12b010d8599010ab023010398c4010aaf2c010b80c1010aae2b01308c010aad2b0101928a010aac23011ac8,0x7c9a0107fa20010ce1010ac4210104c484010ac3210175c00107f8210105bcde010ac22701028be0010ac1290105f7de010ac0290102b3fb010abf20011fd7b7010abe2801438a89010abd29013aa4e1010abc23010982f1010abb2c0109dafd010aba240107bdf2010ab92c010190e60107f0240157a8010ab823011aefc701,0x34d101088e1801018e01088d1801018e010ace1a01038ab3010acd210102cc9c010acc21010183e1010acb29013cc7010aca210105ed8501088b27015783010887280119f5f2010ac921011def010ac821010181c6010881200147cc010ac7270158c4010ac6290103bef40107fc1e0105b8820107fb210103fe82010ac52101,0x682010ae0290114bd010adf31011afc010ade200103c5010add290112fb010adc200102a2010adb3101188c010ada310105e9010ad9210109d2010ad829011d010ad7290173e8010ad6200156b7010ad521010599010ad4210102f1f9010ad321010491e6010ad2200118eec7010ad1290106fc010ad0210113b3010acf2101,0x210102a794010af2290143f5010af1290109f3010af0210130dd010aef2001718f010aee310133b5010aed29011b8f010aec290113ce010aeb28010cd1010aea210128d9010ae920012a92dc010ae830011fee010ae731012cda010ae6310101ee010ae53001048c010ae4290172d5010ae3210137010ae2290150010ae12901,0x17b010b8530012ab0010b842101288c010b83200108c4010b82200179010b81280173bb010b80200101a687010aff29010eed010afe28010487010afd300111010afc310101da010afb21010f010afa200101a8010af92001269a010af830010bf6010af7210119010af6310101a2010af5210101c0010af431013784010af3,0x1aff1010b97310101e1c4010b96200101a3a6010b9520010ddc010b9420011c97010b93200108e6010b9230010182010b9128010af7010b90220102c3010b8f210172010b8e310105ed010b8d31010281010b8c210101ea92010b8b310101e3010b8a21015d8f010b8920010393010b88200102b9010b8730010790010b8620,0x210164cc010ba82b010bd29a010ba7230171eb010ba6230164f4010ba52b01039cd4010ba4230101a384010ba3230103c6f2010ba2290132a8010ba1210103a1ba010ba0290101d6010b9f280108010b9e210106a6010b9d260101ffd2010b9c310114cab4010b9b2101028995010b9a280178010b9928010181eb010b982001,0x200129bd010bb92b014cbf010bb82a0109a1010bb72b0106d49d010bb6230109e49a010bb5220101ce84010bb42b0102fe84010bb3320101a9e8010bb22b0109cd010bb12b010197c4010bb0220107f188010baf22010c89010bae310101f6db010bad230177e7010bac2101488f010bab22010699ee010baa22011e88010ba9,0xbbc310101b2b3010bbb300156ea010bba]
noncomputable def zZbv : List Term := decodeTerms #[0x10bd13d0f01010bd03d0f01010bcf3d0f01010bce3d0f01010bcd3d0f01010bcc3d0f01010bcb3d0f01010bca3d0f01010bc93d0f01010bc83f0301010bc73f0301010bc63f0301010bc53f0301010bc43f0301010bc33f0301010bc23d0f01010bc13d0f01010bc03d0f01010bbf3d0f01010bbe3d0f01010bbd3d0f010130,0x901010be63f0301010be53f0301010be43f0301010be33f0301010be23f0301010be13f0301010be03f0301010bdf3f0301010bde3f0301010bdd3f0301010bdc3f0301010bdb3f0301010bda3c2d01010bd93c2d01010bd83c2d01010bd73c2d01010bd63c2d01010bd53c2d01010bd43d0f01010bd33d0f01010bd23d0f01,0xbec3e0901010beb3e0901010bea3e0901010be93e0901010be83e0901010be73e]
noncomputable def zZby : List Term := decodeTerms #[0x7b1801e7a40001ed1805c100091801eac50001c11a1dd0840001bf1a1292d40001ec1a0782bc0001eb1a0ad5b50001ea1836d70001ba180695e40003181390b10001e9181587960001b91a2addb1007a1a43c5eb0001e8180393eb0001e7180194ec00011810bccb00001803f3c70001e61a11ed840001b6182f9bf90004f3,0x32e80001ca1801859b0001f3220de700242202a8b800222201ae980001f21d5e0001f11e08c70001c91e3df100181c1183e00001c8214ee4b50001881b16a3840001f01b129ef20001ef1b01aeb9810001ee1f04bcc7a800018621019ebc830001c7190dc7ee0001c61d0cf287007c1804beca0001c218078dfd000c18049d8c,0xd71806c6810001d6181ba00001d5180af30001991836f90001d3186ea800461822b30001d21801eba90001fa180ad8cb0044180dfe9d0001941838003e1808f20001f9180ce6003c180ba80001f81807a40001f71801cf0001cf1816d90001f6181dd40001cd1804d8f10001f518088300019018019efa002b1831cd0001f418,0xac19038aa80001ab190ae0c90001e11b25f4a80001df1a14aac90001a81807005d18060001a718020001a5183b960001dd18120001ff1808f4810001dc180291dc0001a418030001fe1802a40001db193f0001fd18100001fc1801e8c80001da1803850001d91801c58d0001a11a0ad6cd0001fb1909e8e500019f197c8e0001,0xab0103fb29010df790010bee310101cd9e0103f5280102c6cd0108a028011e8801089f200105baaf0103f1200102c7c4b3010bed290122c301089e290101b691db0101e51a1db8c40001e41a18b4e00001e318049397000280191090ba0001b0190ba29f0001e2190582d90001af1a40a200681a11a9ae0001ad190195ab0001,0xfbfa010492210159c3010bf5300104e50108ab290103f791010bf4280118010bf3210102b199010bf2280119a60108a921011cf70108a820016bec010488210102fcfa01048721012dfc0108a6200103b6800104812a012bd1e10103ff2101018393010bf129013eb0010bf02a010cf48d0103fd220143e192010bef2a0101f4,0x104b6290108fb94010bff320167960108bc290106e1010bfe31014dae0108ba29010186dc0104b1290102abdf0104ac28010386010bfd28010f9e0108b6290132820108b521017ed6010bfc290102a6c7010bfb210150e1010bfa200174ea010bf9310102e6010bf8200110010bf721010e8e0108ad20012a88010bf6290104,0x104dc290104aac30108c6200108b4ec010c86210173a6010c85300104d9e00104d6200104ce9c0104d3200103d99b0104d2290103900108c42101049a010c84280105b7ba010c8328010280010c82310113e4010c8121016cd20104cb29011280ab010c80290129e90108c2310116b9ef0104bd280105ddf00104ba210139b1,0x108d429010eb0010c8f29010ef80104ee20011bd00108d2210101eaec0108d1210134c40104ed290104e7010c8e21012dfc010c8d20010af4010c8c2901149a0104e7200165ce010c8b280110860104e62001168a010c8a290102be010c89210123dc010c88200104a3010c87200110d50104de21012bbc0104dd290101a8bf,0xe701059b1e0111f2ba0108e327011da3b60108e2210103a6d2010593210104f0dd01059228010ae6de0108e1290130b2ca0108e020011fdc98010c922001039e010585280134ca010c91310133010582200106af0108db29010190be0104ff280101dfc0010c9030014aec0104fa210104d30104f8200103e20108d720016ad3,0x1fca9010c942901090105bd20017c8ea60105b5220131c1df0105b124017483f50105b0250137b4990108ec230118e6860108eb280104c3930105ad290105b4ec010c9321010294a50105a82101029def0105a4210104d7ba0108e81e0153fb0108e6230127fcdd01059f210103adef0108e5190109d6ac01059c1f0101a883,0x101b0e90108f4230102cfec0108f22b0102fab40105dd240106c2a90105dc2b010a80ff0105d92c0104e09e010c9629014f940105d32b0106ddba0105d2240109d8970105ce24010183850105cd2c0117e7dd010c95230164dab10108f031012ce7870105c4210102efce0105c3310101dfc90105c2270104c3ec0105c12101,0x8225010790820105fa2b010aa2be0108ff200141ce010c9a220102c6c50105f520010193920105f3280103cdce0108fd2b010acc9f0108fc220109edfb0105ee220103fff0010c992c0118c2ee0108f9250108bfab0105ea24010582fd010c982e0121a90108f62c0109f2b4010c972a0101f0ff0105e423010487d50108f52c,0xa32b010198f40106a02b01059401069e230101dc9e0109892a0101af87010c9e2c01209e01069c2b0105d7c3010698230101af0106952a0134840106942b0105d2880106922a0101f4fd0106892b0101d1b201068622014fce0106852b012b8c010c9d22011595010c9c2101088d010c9b27010aa8a30105ff1c0101e8db0109,0x106be20014c9e0106bc200179be0106ba280101cdc70106b6290101da9aa6010ca229011d9efd0106b32a0106ddb30106b22c0102b8800106b12c0170f4010ca123016aae0106ae230131af010ca02b0143c8010c9f2b0155880106a82b01079e0106a72a011da901098e230101efbc01098d2401678e01098c2c01348b0106,0xca9a6010ca720011987d30109a220010ca9a60106d01e0104ecb60109a0270104a7a101099f200104c9010ca62e01349e01099e260101b7b201099d200101d0d1010ca5210101fae90106cb260101e8aa010ca4280131bf010ca321010c9ecd010998190101fff70106c5210116feba0106c429010382a80106c3280105dab7,0x31011587b60109ac290148e8ec010cab31010fd5920106de2a010afdd2010caa210104df0106da210105c1010ca92a0112d4df0109ab290129e5a00109aa31010ceae80109a9220101e1e00106d8290101de8f0109a528016be50106d6200101aee20109a420010dd6e60106d42101029785a3010ca820011987d30109a32001,0x6ef20010299fb010cb5210177c8010cb4200102b9010cb3290104f10106eb21010ed1010cb22f01089e010cb131010a9fbc0109b2210106c8f4010cb0290101ade30109b1200103e3a7010caf29011edc0109b02001538a010cae21013cf90109af29010edc010cad200102b10109ae210101c8830109ad21012983ec010cac,0xc3fb0109ba2a0104dce7010cc0200113cc0106fe210156b8010cbf21010de8010cbe21012883010cbd290101e7d10109b7210107d288010cbc21010499a90109b621010189d5010cbb21015cee010cba290125010cb9210102c4b10109b4210104aeaf0106f420010d92010cb831010bff010cb7210103f3010cb62001599901,0xcc529017c9b0109c9210140cee10109c8210101e2d80109c728010f90aa0109c6310101b6df01078327010187ef0109c329010beafc0109c229012683010cc4210101ded3010cc3290101fae4010cc2310174b80107802901088f0109bf280103a60109bd2901028e82010cc121010587cd0109bc29010582f00109bb210104,0x109d829010cbd0109d7200102fdbe010791210106c1010ccb29017a9c010cca210119e0010cc9310117f501078f21012dc301078d29010bbece01078c2101028abe0109d1210108efe70109cf21010792c301078b21011893010cc820010992010cc721010ca9010789290101c5ca0109cb310104f0c6010cc62901018b9001,0xe42001029aca0107a32101039da4010cd3210149010cd2210130cc010cd12001019801079f200101de0109e221012ee9010cd0280101d0d5010ccf30010c8d01079b2001028b01079a290138c2010cce210103e2010799290119d7010ccd30010187d90109dc290104850109db210113c60109da200108c38f010ccc200108e8,0x12dcb80109f12901118aac010cd81f0151b00107ad230101c3c30109f0300159ffbe0109ef1f010191e1e7010cd7220129ef010cd6210114c10109ed20010ee5af0107ab1e0108998c0109eb220119f9b20109ea21010ebeb30109e929010395f80107a7200131aa010cd528012cd3010cd4210105e70109e5290106b0990109,0xcf0109f9220107af800107b62901028e83010cdf280136fb010cde270176cb0109f629010bebf5010cdd22010699da0107b41f010182bb010cdc1e017bf3010cdb230112af0109f52901169b820107b21f013f8c0109f421010dca950109f3260105d8d4010cda210145cfef0107af280158c0b3010cd9210104de0109f22101,0x104f2f0010a85300153ebb5010ce3280125cf980107c0310136eeef010a84210115b8a2010a8331010188fe0107bc210124010a812901059bc60107bb21010ae4f9010a8020010894c2010ce2220116bd92010ce1240102829dc40109fe290150f8f8010ce02101028ed00107b7290111c50109fc200103ac0109fa210124e5,0x106bee6010ce72b0101c0f5010a922d0106f497010a8f2301028fd7010a8e230113c1a5010ce62b0102d6f1010a8d260116a7d0010a8c2b0102f7960107c5230101ef940107c327013480cc010a8b2a0106d7ca010ce5250123ccda010a89230117b08f010a88230129c9e2010a87240110dfb8010a862b010f9e9e010ce42c,0xaa327012ed184010cea230106f992010aa023010fba98010a9f240109ffc7010a9e220102d4b70107d3240108cea0010ce92c0111e4f7010a9c2b016f98010a9b2f0110e2d3010a9a24012a8b0107d0240105d184010a982c0132968d010a962c010eb0c1010a952c0143c1010a9422010bcecc0107ca2c010ecd8c010ce82d,0xcb8a010cf3220101b0a4010cf2230102d2bc010cf1230102a5fd010cf02a012bf1010aaa2a0131f8aa010cef29010cf4a90107d9210101e3930107d82b0104a4a4010cee290107d5ed010ced21010fe5010cec320106c5db010ceb2a0175a70107d5220102a1ae0107d421010dbda8010aa51c0107f2da010aa4240112e7c601,0xcfa2b012d900107e92b010ba4b9010cf9220102d2ac010ab42c0102fa900107e72c0102e3cf010cf82c012eff010ab2230101e4e0010cf723012e9e9f010cf62b010299cc010aaf2c010288dd0107e424010285e4010cf524011eae010aae2b0176e10107e22b0114ad0107e02a0113a5cb010aab290108bf8f010cf4290103,0x378dc3010d802b010b9de4010abb2c0113e4a5010aba240105d0b7010cff230101cac60107f3220101e4e6010cfe2b010181db010ab92c0153b50107f12b0113de0107f02401019e8c010ab823014599ed010cfd2b010ac1c60107ed22010198c1010cfc230101e1bf010ab62b0101c097010cfb2b0134b0010ab5230128b501,0x290105f0ae010ac821014cba010d8731012ec20107fc1e010297a80107fb21010281eb010d86290101c9a0010ac4210102c3a3010ac321016ae70107f82101098194010ac2270105e1c9010d852a010298b3010d84210105f0c4010d83210105a283010d8220010191e6010abf20010186a7010abe280102c1b6d9010d812101,0xc1010d92300129f8010d91210104fe010d90210120d9010d8f210126ad010d8e300160e9010d8d300109ad010d8c280120b4010d8b310101f9d801088e180102c201088d180102c2010ace1a0103bc93010acd210160c7010acb29013986010d8a210101fccf0108872801088c9f010ac9210102c4ca010d89270114e6010d88,0xa42001168b9f010da3210110b4010da228010399da010da1210163cd010da0210105c2010d9f28010195010d9e2101039bad010d9d200102ad010d9c280106f4010d9b28010a84010d9a310112c6010d992001199e010d98290111e7010d972901018999010d9630010ba9010d9528010a9c010d94290101cb8b010d9320010a,0xb6200105ca010db530010292010db420012be1010db3300102b9010db229010a90010db129010af0010db0300105cc010daf21011dec010dae290107b8010dad2101519e010dac310108a5010dab21012898010daa200105ecd9010da92901279c010da8280113a4010da7280103e8010da6200101ae010da52101019dd7010d,0xdc83201059b010dc731010fad010dc628010fd5010dc521013a9d010dc420011d98010dc321010ce1010dc2310104cae8010dc12101189c010dc0280102ab010dbf210108b0f8010dbe210103a7010dbd200131ff010dbc200120010dbb28012498010dba210114ea010db92001019b010db8280139cf010db728013bef010d,0x2cddc010dd923014b9f010dd82a0130f1010dd72a0129cf010dd62a0103b1ec010dd52b0112db010dd42901019fb5010dd322010780010dd22a014c85010dd12b0102eea4010dd0230104c798010dcf230101ad87010dce21010d010dcd280101ae010dcc28010891010dcb28017ef5010dca200102be93010dc929013fb801,0xddd28012596010ddc200105d4a9010ddb300114a9010dda3001]
noncomputable def zZbx : List Term := decodeTerms #[0x10df23d0f01010df13d0f01010df03d0f01010def3d0f01010dee3d0f01010ded3d0f01010dec3d0f01010deb3d0f01010dea3d0f01010de93f0301010de83f0301010de73f0301010de63f0301010de53f0301010de43f0301010de33d0f01010de23d0f01010de13d0f01010de03d0f01010ddf3d0f01010dde3d0f010130,0x901010e873f0301010e863f0301010e853f0301010e843f0301010e833f0301010e823f0301010e813f0301010e803f0301010dff3f0301010dfe3f0301010dfd3f0301010dfc3f0301010dfb3c2d01010dfa3c2d01010df93c2d01010df83c2d01010df73c2d01010df63c2d01010df53d0f01010df43d0f01010df33d0f01,0xe8d3e0901010e8c3e0901010e8b3e0901010e8a3e0901010e893e0901010e883e]
noncomputable def zZc0 : List Term := decodeTerms #[0x5928b0001ee1f05e882ff0001841d199e980001c21804bd85000c1801d6e1007b1802e5cb0002831b09c4b00001c01a0380f50001be1a0692dd0001bb1a1483ce0001eb1a0a879d000282180180a000031802c2e3007a1a1083840001e81807b2a00002811806a2c100011810c9980001e61a0fbbb30001b6181d89b40004fd,0x242201b98400222240d400028e2307a5dc001e1d4d9200028d1d34b200028c1d01f8af0001f11e33b800028b1e09ae9a00028a1f04d7c00002891e03e0b800181c1297f40002881f0480980001c8211982d500131f0384a80002871b01de9b0001881b10f38c0001ef1b01d8b9f50002861b03f5f50002851d1586880002841d,0x1802cb0001d2186dab0002951802ed00441801d0890002941801facc0001d01806b80002931804c4003e180ddf003c1802f30001cf180fec0002921805f60001cd1803fbe1000291182c9e0001f51802870002901818c0000190185db0002b1801d3bc00028f1817002a18158700271804ba9a00018d1805edfe0025220c9800,0x8c0001d91805869900541902a7c20001a11a0a98810001fb190e84bd00019f190187af0001d7180999c200029d18048400029c184900029b187800019b1810830001d5180aa400029a1804dd0002991808a00002981807820001991802ae9b004818278e0002971801c5004718039b8b0001d31802f9b2000296180180af0046,0xb00001b01905ade70001e21902c3f900681a1691d70001ad192ee20001ac1904a7ed0001ab1944f900029f190488c50001df1a1b92e80001a81803005e1801005d18010001a5186be00001dd1804fb0001ff1805f4b40001a4180f0001fe1851d80001db19019e0001fd1801fb0001fc180a94ec0001da1810f000029e1904c9,0x10bf02a0105f4a70103fd22017f8b910103fb290101a781010e8e210108960103f5280102ced20103f1200101b189a0010bed290148c301089e29012986af0101e51a05ed890001e41a0ecdc50002a51801ed0002a41803fc0001e3180481850002a3190ff10002a21802b0d60002801908a7a20002a11804aea90002a01957,0xbde4010bfa200101afcb010498290107ea010bf721010fda010bf6290101d2fd01049321011ea9010e90210111ef010e8f210117a70108ab290103fcf5010bf3210101d9ab010bf2280141960108a9210114c40108a8200102858d0108a7310101dbd701048821014a83010487210112ca0108a620015e910104812a01329a8b,0xb6290103e2930108bd2a0131e80108bc29010285c30104b328012885010e96200120bd0108ba290101b7fe0104b12901479b0104ae210107ec0104ac28010f86010e95200107e90108b728010187f50104a529014883010e9430013eb70108b6290157f6010e93290103d40108b521013697010e92220101859c010e91210102,0x4de210152a90104dd290158940108c620010398eb010c86210108c90104da280103aced0104d620010796a6010e9921010be7010c84280102c6a40104cd210110fc0104cc29015e850104cb290117f2ad0104c928010796ba0104c629012ec5d50104bd280103fedd010e98210108820104bb29017587010e97210109fb0104,0x104fa210102d1010e9d200104890104f8200107b20108d720013b870104f529010583010e9c310102a4010c8f29010fa60108d221013e9a010e9b200103df010e9a290132d6010c8d200174ec010c8c290126f80104e7200103fdf3010c8b280136cc0104e6200107970104e3290103a90108ca30010485010c87200132a501,0x597260145d09c010596190108dbe1010595210101c2a80108e22101049ba601059321010b8301059228010c98bf0108e129011c8d80010ea11e010cb7a20108e0200111bfa0010c92200101e09e0108dd300103ee0108dc20011494010ea0300110ce010e9f290109e00108db29017e8a0104ff28010892d5010e9e29010b99,0xa8010ea830010380b2010ea7290103b20105ad29010b8b9d010c93210101e68b010ea630012aed010ea5290103dafa010ea42101158f010ea3250106c9ea0108e81e01048bf60105a11d0101bae90105a0210104a88901059f2101028caf01059e180101b1d601059c1f010191f1cd010598290101a8a3010ea2210103899701,0x104b2c90105dc2b0105ba980105db2b013196010c96290101dfc00105d124010fe9b30105d023011cf1010eaa24011ae687010c9523014ba1da0105c729014abdba0105c6210109bfb00105c4210105ff8e0105c2270105d28a0105c1210104e1cf010ea93101040105bd20010187af910105b224015dc39f0105b1240152f9,0x10c9a22010182f0010ead2a010194ad0105f3280169f10108fd2b0103ac94010eac2a0104ecf40105f022015e840105ee2201038edf010c992c010fdbfa0108f9250103d4890105eb2b0102fbae0108f82301039ddf0105ea240101f9b20108f62c0124dd0108f52c0152cf010eab2d01168edd0108f3230101dfc60105dd24,0x892a0101a9f7010c9e2c016dfa01069c2b0101a7be010698230101a2e60106952a0110b501068f200128ce010eb02b0163a701068e2a0101cbc901068b210103d5ee010eaf2b0101e0b0010c9d220101ffbe0106842a0163bd010c9c210152bd010c9b270106d0c40105ff1c0101baea010982250106f68f010eae25010bba9e,0x200104bd0106b6290101d3e38d010ca229011af79e01099325011b85010eb4220108b5a80106b22c010187da010eb3230129dd0106ae23014fbb010991230101aec2010eb2230169f50106ac2a010581010eb12201188801098e230101b78001098d2401028cf601098c2c0167d20106a122010194ed01069e230101e6e50109,0x10eb9300105fbeb0109a22001028eba0109a0270103848e010eb8210104fdaa010ca62e011ae2a301099e260107a5ff01099d20013d9e010eb7290166cd01099a2801038893010eb6290140ab010ca3210105ead101099819010293f50106c5210111d1b90106c32801018fb00106c2210105daf0010eb52201048ad00106bc,0xd6e5010ebf29010ad2830106de2a0109ccd30106da21010199e20109ab29010a9985010ebe310102e9e60106d8290134f80109a52801028ec6010ebd290137d70109a4200106b4c20106d4210101a9b085010ebc310116acf5010ca820011fb8d2010ebb260101ffde0109a320010683d3010ca720011fb8d2010eba210108b9,0x32a70106e92901039efd0109b2210101daa1010cb0290176dc0106e8280102f297010caf290170960109b020012fb6010ec229010595010cae210102aa860109af29012680010ec128011bb40106e429013ee30106e120014ad8010ec0290102cd0109ae210101d6d80109ad210125fdcd010cac310121dfa60109ac290101bb,0x870106fb21012d010ec921014fcd0109b7210101e4c3010cbc2101028da6010ec82901019b010ec7290109a1010cba290120bb0106f5210106c2010cb9210101caff010ec6290177a4010ec52101019399010ec4300109b40109b3300132f00106ef200162e0010ec329012ff1010cb42001059c0106eb210137f50106ea2901,0x149deab0109c8210104e88c010ece290103ede8010ecd21016ac1010ecc210121d5ee0109c229013799010cc329012ca5010781210111a80109bf28010bf1010ecb210103ad0109bd290101a1b90109bc290178be0109bb210102bca20109ba2a017d910109b9210139f3010eca29010199df010cbf210167cc0106fc21010b,0x8f21010fc3010ed321014301078d290101ccaa01078c21010f9cf00109d121010a8984010ed2290101a3fb0109cf2101058ece0109ce29014bd80109cd28010d87010cc82001078e01078929016da7010ed1310128e8010787200121d7f10109cb310103a5e601078530010ce8010ed0210101b2a7010ecf290106a4010cc529,0x105cb0109e2210102a984010cd028010191e7010ed9290136d00109df21016f8101079d280101c801079a29013fbb010ed821010488010ed7310102ee9d010ed62801018db401079829017fd9010ed5210103c90109db21012ff90109da200102b3dd010ccc200148ec010ed42101740109d720011cc3010ccb29016bc50107,0xe120010294fe0109ea210116e3aa010ee0310103f3a60107a7200159a6010edf2901018281010cd528011dd9010ede29010abb010edd290102e3010edc21010ec70109e5290108b0d6010edb280121c50109e4200102a8980107a3210101ffbc010cd3210101a0010eda310105960107a1290154df010cd1200101fc01079f20,0x95b80107b21f0115e30107b11e01078fbc0107b01f0105f799010cda210137d9e5010ee32e0166d286010cd9210137910109f2210101b9ad0109f129015ae4010cd81f013bb20107ad23010195e10109ef1f0176edf7010cd7220108a6c8010cd6210109caa40109ed200112af8d010ee226011bf1f70109eb220127e5c8010e,0xa842101149b86010a83310108af010ee62101010107bc21010d010a8129011ceabf0107bb210105aae40107ba28010495d2010a80200103add6010ce2220123978b010ce1240159f5f70109fe29013dd7e10109fa210104efa00109f9220102a890010ee51f010df0d6010ee41d0105e987010cdc1e0101b2b80109f5290116,0xec230103eff7010eeb2a01018fda0107c62b0102cbfe010eea2b0102c1920107c3270121f1a0010a8b2a01018b9e010ee9230102b092010a89230121cf88010a8823012e80f0010ee82b0109fd8e010a8724011e94cb010ee7230109c297010ce42c0103ce80010a8530010182d6010ce328010191b6910107c031012e9b9201,0xd02401109789010a982c011debad0107cf240107dbee010ef024010194d4010a962c010be9970107cc250109e8e1010a952c0105d5860107cb2a0109eeb90107ca2c0107e3e9010eef250108aca2010ce72b0101f69e010eee250108addc010a8f230101cd87010eed2b0114afde010ce62b0103abfb010a8d26010c829c010e,0x10ef4220111e20107d62a0147f00107d5220102afa60107d4210108cab1010ef3220104daa5010aa4240117e8b7010ef22a010289aa010cea230104bdce010aa0230113c7fe010a9f24010bb982010a9e220101ff930107d324010ec7c9010ef1240112abd6010a9c2b0103b39e0107d1270117bedf010a9a24010298b60107,0xadf30107e4240104e78e010aae2b0101a5880107e02a0115e1f8010ef7210103bdf4010ef623010dfbeb010cf4290106959a010cf223010582a0010cf1230101d5dd010cf02a0104dc010aaa2a013696940107d92101148fdc010ef5230103c982010cee29010894fc010cec3201068c9c010aa92a0106ce010ceb2a01018bfa,0x10ab92c0102838b010ab82301399aa2010cfd2b010ac6d9010ef92c0154f20107ed22010788010ab62b0133ba010cfb2b015ad3010cfa2b017fca0107e92b011192d4010cf9220102f0910107e8240103abe10107e72c010287f2010cf82c010aee010ab2230102c5c9010cf723012e97b6010ef8320103b595010cf62b0102,0x2c2d0010d86290102e080010ac4210104add3010ac32101028b8a010f8029010cf5e8010d84210111bd010eff2901019f97010d8220014881010efe29013ff9d7010abe280102c7f8ef010d81210131beb7010abb2c0105b9f1010efd2c0102c9c1010cff230120d7010efc2a0102dafc010efb230101a1a0010efa230108e9,0x14b010acd2101288d010f89310101a8aa010acc210133fc010f88280103fc8f010aca210101a2c9010d8a210101b3a3010f8721014a8a010f86200103afe901088728011c8188010ac9210105cdeb010ac8210101f486010f85280117ff0107ff210120f5010f84200102d2ea010f83280129f8010f8229013c99010f812801,0x132e0010f98200108d2010f972101348d010f96200114f9010f952901069f010f94280103fc010f9322010583010f92210112b9010f91200103c7010f90200106dc010f8f210101a693010f8e310163fa010f8d280126f701088e18013af801088d18013af8010ace1a01029999010f8c21010bb1010f8b2001069c010f8a20,0xab200103b9010faa29013aaa010fa9210159ec010fa8310141f9010fa7200102fb010fa631012ae0010fa5200137010fa42101039c010fa3290103a8010fa221010485010fa129010ed1010fa021010ad9010f9f31010bb5010f9e200110e4010f9d200101cb82010f9c28015ee8010f9b20010bba010f9a21012c8e010f9920,0x11b7010fbd2b0111c3010fbc23012cef010fbb21013de9010fba220159e7010fb922010789010fb8290104010fb71e0155c8010fb629014e010fb531011cf7010fb429011099010fb321011dbd010fb221017b010fb1280114c2010fb0310101f282010faf210154c2010fae200110ff010fad310134e3010fac2101368b010f,0xfc62f0101a2010fc531012fd5010fc42b010ef9010fc32b0111a4010fc22b017495010fc12b015793010fc02a0145aa010fbf2a0104b4010fbe2a01]
noncomputable def zZbz : List Term := decodeTerms #[0x10fdb3d0f01010fda3d0f01010fd93d0f01010fd83d0f01010fd73d0f01010fd63d0f01010fd53d0f01010fd43d0f01010fd33d0f01010fd23f0301010fd13f0301010fd03f0301010fcf3f0301010fce3f0301010fcd3f0301010fcc3d0f01010fcb3d0f01010fca3d0f01010fc93d0f01010fc83d0f01010fc73d0f010130,0x901010ff03f0301010fef3f0301010fee3f0301010fed3f0301010fec3f0301010feb3f0301010fea3f0301010fe93f0301010fe83f0301010fe73f0301010fe63f0301010fe53f0301010fe43c2d01010fe33c2d01010fe23c2d01010fe13c2d01010fe03c2d01010fdf3c2d01010fde3d0f01010fdd3d0f01010fdc3d0f01,0xff63e0901010ff53e0901010ff43e0901010ff33e0901010ff23e0901010ff13e]
noncomputable def zZc2 : List Term := decodeTerms #[0x98b8007b1801c4d4000a1809d10002831b07d2ce0001c01a01ade10001be1a099dd10001bb1a09cecc0001eb1a07c3c20001ba18018187000282180af000031802faba0002a81a02fb81007a1a19ebd100791867b200028118228a00011812d4ea0001e61a0a81e40001b618069ce90002a71803b9aa0002a618058da30004f0,0xa100028d1d59f400028c1d05c8ee0001f11e49b800028b1e07a89e00028a1f10a6b90001c91e28890002ac2001979aed0002ab2713ebd700181c1e9ebd0002881f05b0e60001881b17a4fd0001ef1b24b7990002851d66b9c00001ee1f03b49ab80001841d02a7b6e80001c2180381a10002aa18068a0002a91835d5000c1801,0x3a181ffa0001cf1808a20001ce1801d99800029218048200331809a50002911846d40002901832ec002b1862d200028f1817da002a180ec40002b11802cab90001f41854ef00271803dbda0002b0187cb400018d1825850001f322100002af2215e20002ae2201d6a0002422168f0002ad2202f1f900028e231d90e0001e1d7e,0x2b61816b000029b180dd600019b1820c80001d51805d80002b5181aed00029a1806990002b4185eae00481832c80001d4180cad0047180d890002961857e900461827a50001d2184ff500441801d1ed000294180184b000411810b50001d0181ecd0002b31802b60001941801f4003e1808bd003c180fb30002b21808ac00,0x1df1a18e8ae0001a81811005e1807005d18080001a718030001a51872930001dd1807d60058190297a60001ff180ebbcf0001a4180d0001fe185ac60001fd1802b60001fc18088cba0001da180dd70002b818130001d9180489f100541923910001a11a05feb10001fb190d91e300019f197f8b0002b718019c00029c1814e8,0xcd0002a41820be0002bc191fbf0001e31802b7f90002a31901e9d20002a2183b920002bb18249000028019029bac0002a11804b9e60002ba1819f60002a0190189a50001b0190391ba0001e2190296860001af1a0586e100681a0f90fb0001ad1902afbd0001ac1903e29f0002b91b04cdef0001ab190191dc0001e01925af00,0x12d40108a820010295b8010ffa2901448e01048721010ffb010ff9300171f30104812a012c85cf0103ff210173da010ff82a0106a1010bf02a0106d69a0103fd220156bbd7010bee3101019f9e010ff7290156980108a1200102f8b30103f1200101b0e5d3010bed29012e8701089e29011cc0fd0101e51a758e0001e41a08f2,0x339b0104ac280109ca010e95200102c20104a529011dfc010ffc310115e10104a1210159cb010e922201019e010e91210153f501049a300101d3ce010ffb210115bb01049727010a9f010bf721011382010494210149f2010492210110df010e8f2101019a0108ab290102c8db010bf4280106e5010bf3210130c40108a92101,0x210104a20104cc290107ec0104cb29011794ae010fff200102c50104c9280103fbac0104c6290126b9e50104ba21010182b9010ffe200108d2010e9721010dfd0108c0210106870108bf2901058d0104b629010294a20108bd2a0123e90108bc29010287dc010ffd2901348d0108ba290101fbaa0104b12901538f0104af2901,0x16aa2010c8d20010182990104ea200142b50108ce31010cc80104e720010388f50104e6200121e201108321014e010c89210107ee0104e2210173010c88200107c9010c87200111ed01108229010bd601108121011db90108c620010194d80104da280105d9af0104d620010be5e2010c84280103ed011080200103a00104cd,0xea11e010d87960108e020010b8ede0108dc20010ee701108721010e9f01058220017f0108db29015a820104ff280107a0f7011086280103a20108d7200120a60104f529010ab201108521014891010e9c31014d010c8f2901039b011084210101ce0108d2210143a50108d1210128800108d030015e010c8e210161010e9a29,0x970105b224011df1c20105b124013acb85010ea8300102f5dd010ea729010a8b0105ac210107eca4010c93210101a7ad010ea5290102f3010ea3250102bccb0108e81e0104dce40105a0210101e1b101059e1801098bb901059c1f016bbaad01059726013edfb601059619010181890108e2210104c0c1010592280108c7c001,0x10486cf0108f823010395d30105ea24010299880108f62c0137ed0105e0250115b5a10105dd240175bc0105db2b0138bf010c96290103cfe20105d1240111d2f1011088230104feaa0105cd2c010fe1ac0105ca2b01078488010c95230137869e0105c7290147d1bf0105c4210105e1b20105c2270107bac10105bd20017f8b,0xf0010698230104dcf30106952a0123f20106922a010395fd01068b210103ebd3010c9b27011889b50105ff1c0106e3d00105fc230102aea0010982250107b5af010eae250108ead00108ff20012cf30105f62a0103cae7010ead2a0109d1f80105f328011ece0108fd2b01038ddc010eac2a01540105ee220104c9bd0105eb2b,0x200138eb01099428011682010eb422010c868c010eb323012dae0106ae23013cf80109912301409c010c9f2b0101a5dc010eb12201199e01098e230175bd01098d240101be9501108a24017bf10106a22a011a840106a1220101efa201069e230101f6b50110892a016bf30109892a0162f0010c9e2c017f9f01069c2b0103db,0xca7200104face0109a121017c9d01108b210103abbb0109a02701048df4010eb8210105cc9d010ca62e0123b7fe01099e26010fbb9c0106cc260101aae501099c210160e4010eb7290101b7a501099a280105a3cc010ca321010380c9010998190101f5880106c521010fa9b80106c328010197be0106c2210102c1a60106bc,0xdaaf0109ac290101b6b9fa010ebf290109c9c60106de2a0103c7c00106da210123bd011090220115fba301108f2101078a8e0109aa31010494010ebe310102c2be0106d829012ee101108e200161f70109a528010188fa01108d290102bfab0109a4200107ba830106d421017dbe8d01108c29011bfaa1010ca8200104face01,0x210102f00106ea29010ccc0106e9290103dbf50109b2210101a1b90110942101018da10106e8280102b1c7010caf29015d9a01109330013be8010ec2290101f4ba011092200101c6af0109af290117fb010ec1280107940106e120015fa9010ec029017f011091290104cc0109ae210130b50109ad21011eb4f7010cac31010d,0xa80109b7210101a4c2010cbc210102d18f010ec8290146c5011098200134f8010ec7290101d0010cba290108880106f5210106cf010cb92101019b8a010ec62901019db00110972a0127bb0106f2290105ef010ec5210101c99e010cb620014af8011096200113870106ef200114b8011095210115d5010ec3290145ea0106eb,0xd5b10109c82101038691010ece290106e1c001109b29010196b8010ecc21011487a4010cc421014f8a010cc329015dc701078121011ea90109bf280105860109be290102880109bd290101bea90109bc290101fb9901109a290101f2b60109ba2a01569b0109b92101458b0106fe210101d6f50106fc210105c2011099290114,0x116f401109f290105ff01078d290105e6ea01078c210104fabe0109d1210104f0b4010ed22901039dcc0109cf210146cb0109ce290134d80109cd28011b8301109e290107c8010cc72101019001109d210101d1ef010ed1310104bf010787200122b8f201109c290103d19501078530016ed3010ed021014a85010cc5290155,0xdc010cd12001330109e3280102a70109e221010380940110a4200101f8b20109e0210138b2010ed9290106d70109df210169e60109de310141da010ed7310103f9e5010ed6280101eac00110a321012fa80110a221012a840109db21011cf60110a1280104c8c0010ccc200172e9010ed4210101930109d7200118a60110a021,0xbfd60109ed20010acffe0109ec1f0114bcc7010ee2260125b8f10107aa210126d80109eb220131dc81010ee1200102aaa80109ea210113b0d5010ee0310144980109e9290103d3ec0110a528016bd5010edf29010186d6010cd528015c910107a4210106a7d30107a321012eab0107a22101370107a129011b85010cd221015b,0x1f010e81fe010ee41d010ac7e20110a91f0103fca80107b328013980010cdc1e010196a60109f5290117e9c70107b21f0142f60110a8270104a4ee010cda210154f6b30107af28016d8dfb0109f221010285c90109f1290101ba810110a7230132960107ad230101ba940109ef1f015885a4010cd7220101f0d80110a6290107,0xa8331010289fe0110af30010f0107bc21012c010a812901179caa0107bb210105bbfa0107ba2801078584010ce2220119a2d50109ff2c010182eacf0109fe29012dc7dc0107b829011aec0109fd21012ec20110ae2901150110ad210102e40110ac29010da2ce0109f9220102c7e80110ab200167e70110aa21012af3010ee5,0xf7010eeb2a0116a80107c62b013bc0010eea2b0104a0950107c3270126e684010a8b2a0102fbd1010a8923011df5fe0110b12b010490b7010a8823012ad1fd010ee82b010ad69e010a8724011abccb010ee723010581c80110b02401028cfd010a8530011f85bc010ce328015bb4c10107c031014ac790010a84210119b4eb01,0x6fea5010a982c010f83ea0107cf24010bf491010ef0240114cd95010a962c0105c9e00110b32b0168a00107cc250105ef86010a94220108c6c90107ca2c01069c9a010eef250106bf8a010ce72b0101d3ac010eee250103bdd20110b22b0155d6010eed2b0119d48c010ce62b0104f588010a8d260110eda7010eec230102fd,0xd42101059394010ef3220101aaa5010aa51c0169f0010aa424011fe9be010ef22a0103cada010cea230105c6f3010aa1240105db9e010aa023010cd5f3010a9f24010984dc010a9e22010489bc0107d3240104cbb4010ef1240113c39c0110b5250172e20110b4230108b8800107d127010be4d9010a9a24013a9f0107d02401,0xab290105b994010ef623010580e2010cf429010586e2010cf2230106a3fc010cf1230153cd0110b622011fe1010cf02a0151ec010aaa2a012287f80107d9210114cf86010ef52301028e93010cee29010adfca010cec320105faf1010aa92a0139d2010ceb2a0163ba010ef4220156bd0107d72301668f0107d522016cfd0107,0xfc23011895010ab62b013dae0107ec23014c91010cfa2b0161f70107e92b010f9890010cf9220102849f0107e8240101e9bb0107e72c0101ddf7010cf82c014fe4010ab2230103878e010cf7230121f6d9010ef8320102fcf8010cf62b0102c6e2010aae2b0179b30110b7230149fd010aac230127b40107e02a0115ebe2010a,0xc1010d842101028be4010d8321010ab0b3010d82200135f5010efe2901018affa00110b92101049df2010abe28010380a2dd010d8121012dd39b010abb2c0109c1aa010cfe2b0101a7d4010efa23010ab70107f224016988010ab82301298192010cfd2b0101e5f30110b8230105f0fa010ef92c010de00107ed220174e6010c,0x1088021016ed90107ff210161cd0110c12101028296010f84200106c4f3010f83280103e8fe010f81280106c7b80107fb21013bdd010d862901298f0110c02101269e010ac4210101aed90110bf2901019f88010f8029010ac3c70110be1f0133960110bd220102d9e10110bc2201139c970110bb29010286ff0110ba280121,0x110c521011d0110c42101519f0110c3200116af01088e18013f8c01088d18013f8c010ace1a0101c59c010acd210102cea5010f89310102aae3010f882801068bda010aca210101cab9010d8a210102b7e20110c21e0173ec010f872101019df701088728011dcd8e010ac9210106b3a80108821f0159b4010ac8210101b2a7,0x280115980110d72901059c0110d62101010110d52101550110d4210109f50110d3290104b30110d229017d0110d1290104f60110d02801640110cf290153e10110ce20010385d80110cd290104dcb90110cc310115ee0110cb280113f60110ca280101d40110c929012ea30110c8290119c90110c72101048a0110c6210120e3,0x9da0110ea23010daf0110e9210126dd0110e8290112a10110e7290109f20110e6310107b30110e5290102b40110e421014af40110e32101700110e22001059a0110e1210103e10110e028013b0110df210127df0110de200121ff0110dd2101130110dc200103f50110db300111990110da210134a30110d921010cea0110d8,0x10ef2a0101d2a00110ee23017ecb0110ed230175f20110ec230102d40110eb2b01]
noncomputable def zZc1 : List Term := decodeTerms #[0x111843d0f010111833d0f010111823d0f010111813d0f010111803d0f010110ff3d0f010110fe3d0f010110fd3d0f010110fc3d0f010110fb3f03010110fa3f03010110f93f03010110f83f03010110f73f03010110f63f03010110f53d0f010110f43d0f010110f33d0f010110f23d0f010110f13d0f010110f03d0f010130,0x9010111993f03010111983f03010111973f03010111963f03010111953f03010111943f03010111933f03010111923f03010111913f03010111903f030101118f3f030101118e3f030101118d3c2d0101118c3c2d0101118b3c2d0101118a3c2d010111893c2d010111883c2d010111873d0f010111863d0f010111853d0f01,0x119f3e090101119e3e090101119d3e090101119c3e090101119b3e090101119a3e]
noncomputable def zZc4 : List Term := decodeTerms #[0xea0001841d02ea86a80001c218048eef0002aa1829b10001ed180184b70002bf1850980002be1a0391b30001be1a06d7b70002bd1a0292d40001eb1a06a1d60002821863b900031802a19c0002a81a39a5007a1a0eada40079186cef00011810c3a800001815fddd0001e61a04d4ae0002a71804fea90002a61801c6a30004fa,0x1801bb900001f32202f40002ae2201c6880002c4221abb00028e2329b0960001f21d5a0002c31d71ba0002c21d5fc500028d1d7f8600028c1d6cff0001f11e7bd60002c11e188000028a1f088ebf0002ac2001e68de200181c1dfd960002871b018e970001881b13f2ff0002851d01dbf1a80001ee1f01b0c4ed0002c01931f3,0x411820f10002cb1808850001d01805b50002ca1803b80001941804b60001931801f2003e1805eb0002c9181ac70002b21811b10002c81803ae0001ce1801a1c60002921870f2000291187882000290181ac40002c7182c940002c61828f300028f1814850002b1182ad10002c51871b40001f41855a60002b018478300018e,0x1a11a07a5d70002cf190896e50001fb1904f0fc00019f1970e50001d7180dccb7004d1802e60002b71802f500029c182bc300019c1801bf0002b5181aec00029a1808a00002ce1a58980002cd1806d40002b4185fd80002cc184ae000471821c30002961854d100461812b90001d21834de004418018ca60002941801c69b,0x1af1a07b1c600681a0abbd40001ad1901eb950001ac1903bfbe0002b91b0a969f0001e0190484890001df1a0cf1970001a81811005e181b005d18070002d2180b0001a51875860001dd18048f005a1802da0001a4181e0001a3191c0001fc1802dbec0001a218450002d119330002d01912d50001d9180291dc0001d81809,0x111a0210160f7010ff7290176f80108a12001019f810108a0280108bf0103f12001499dcb010bed29012f9201089e290111a2d10101b4181d940002d5194cf30002bc191b8a0001e31802d8c80002a3190be00002d41801cbd80002bb1867e00002a11879ff0002ba1802f80002d31a019ded0001b01903c79c0001e2191daa,0x11a3280101b0fe010e90210109f9010e8f2101109c0111a2210103cd0108ab290101cfb10108aa200111bb010bf3210101808501048d200120df01048b2101019aff010489280102a691010487210120ec0104812a0124b8d90103ff210104d3b80111a12101259a010ff82a0101cfed010bf02a0109989c0103fd220139d187,0x290127e50108ba2901019db00104b129011b800111a6300118eb0104ac280106b00104a52901388f010e94300106c80104a4200112940104a3290101aeb70104a1210101f9010e9329012fd60111a5300101bd010bfa200101a7e5010498290109d4010bf7210107b5010494210101df94010493210112f60111a421010fc901,0x4d620010a879b010e99210115f6010c84280102e3eb0104cc29014dcf0104cb290109e9d7010c80290118bd010fff20010ad00104c928010185a80111a8210119820104c629011bcc920111a7210110e80104ba21016ff6010ffe2001018ce8010e97210102d40104b6290101c4b40108bc29012fe2010e9620016c82010ffd,0xd50104f22101380104ef210105e60104ee200110df0108d22101128b0108d0300102a5010c8e210119d20111ac28014de30104e7200103c486010c8b280107c40104e5310107010c892101018a0111ab280109a40104de210176fe0111aa2001199701108121010da80111a9290107e3010c8621010d960104da280101ed9001,0xfce801059c1f0160e78201059726014283aa0108e2210103ca9c010592280102b793010ea11e010e86da0108e0200107999b0111ad2001028df80108dd300113a40108dc20012ebb01108721010b85010582200109e201058021014cb70104ff2801088fb10104f9280106810104f8200109910104f529010ea501108521012b,0xce0108f0310135bab80105c4210104cabd0105c2270103a0fa0111b021013a0111af2001040105bd200173a4fe0105bc290102f1c40105b2240113d6c00105b124013699dc010ea8300102bcd20105ac210101d1b3010c93210101e6820108e9210120820111ae2801430108e81e0102d0f60105a0210101bcac01059e180103,0x280161c50108fd2b0103d2b10105ee220102c4b20108f9250101f8e90105eb2b0104fbce0108f823010298840105ea24017ad70105e0250117cc920105dc2b015dca0105da250103dab90105d92c0165c30105d8230101ffc90105d2240102a6bf0105d1240113afd9011088230112a9b00105cd2c0108e7ba010c9523013ee8,0x2b0132a001069e23010281d20110892a0135b80109892a014d96010c9e2c010f920106982301049fec010691220106bb0111b2220101a0bb010686220119940111b1210120c30105ff1c01028cd40105fc2301038996010982250106b3ec010eae25010dac930108ff200103d3010c9a220103a9c3010ead2a0109eee80105f3,0x6c3280101e0850106bd1e0117b60106b9290103ed8f010994280107e7010eb422010186bb0111b424010293c70106b12c0115d2010eb323013fba010991230136bf0106ac2a01059d820106a82b0103cf0106a72a011cca0111b32b01438101098d240101aae701098c2c013bbf0106a42c0111af0106a22a0102f7960106a0,0x10ca7200110cffc0106d01e0101acad01108b210103a3b30109a0270104bee8010eb8210105d9b4010ca62e011de6e701099e26010187ff0106cd20010bfede0106cc260108fa0111b5290101a6fe010eb7290103d3a101099a280102e1b9010eb6290102a3b1010ca3210103e788010998190101a89d0106c5210106be8201,0x189c0e40106df21010a8ccc0106de2a0102f69d0111b6220107c5010ca92a0129a4b701108f210109fccf0109aa310103a6a5010ebe310101f1ef0106d829012fa501108e200134ed0109a5280117fb010ebd290107be01108d2901039d900109a4200106edbc0106d42101018eb9ee01108c29011eb7c2010ca8200110cffc,0x200103a40106ec210103880106eb21010eb10106e9290103d3990109b2210101aede010cb0290101a6b00109b1200160e20109b0200123a001109220010190bd0109af290112940106e429010e870106e2290102b4960111b821011f94011091290102ce0109ad210113af810111b7210101c6010cac31012fc3c60109ac2901,0x10297cb0109b6210172c1010ec829010ee80111bc280107a201109820010af1010cba290102820111bb290109b9010cb9210131fa0109b4210126a00106f420010df20110972a0178da0111ba290149b9010ec5210101d8ae010ec4300102ca920109b330011fdc0111b928017bb80110952101238d010ec3290135f5010cb4,0xcc21010bfbee0109c229010190ab010cc421012efe010cc329015ed6010780290101e90109be290111fa0109bd290102e2db0109bc290102d7a30109bb21010280a80109ba2a0101a1c70109b921011bab0106fe210102a6eb0111bd31016c900109b82901440106fb21011cf7010cbd290154c10109b721010285db010cbc21,0x2d4bf0109cf210101efe701078b2101018df90109cd280122ac010cc8200101fb010789290102d5ba0111c02101069101078720012bb69101109c290103fe890111bf200101bfe0010cc6290101bbf1010cc5290160ddc10111be28012bc10107842001229c0109c8210101d4c5010ece290107d78501109b290102e0eb010e,0x9dd200101e29e0110a3210140ca0110a2210158840109da200105adeb010ccc200101b1e0010ed4210105b80111c428010aa00109d4200101aa010ccb29010ca50111c3290106e4010cca210108ce0111c2280109890111c12001398f01078f210108fe010ed3210111a501078c21010d94900109d121010b98d6010ed22901,0x1e40109e5290105ac950107a42101029fa50109e4200163e50107a3210160c6010eda310107ad0111c929010a920107a1290101dda90111c8290114c70109e2210103e48c010cd0280101f6d90109e0210103a80109df210133ce0111c72801118a01079a29010183d00111c621017a0111c5290101cb010ed7310104e29e01,0x9fed70109ed20010adac50111cb210103f4bc0109ec1f0114c083010ee226012d8bf50107aa210152970109eb22013384f0010ee120010387b90109ea21011995e20109e9290104fbfb0107a8200132aa0110a5280134ad010edf29010690010cd528015b850109e6280104f6010edd290108b0010edc210104960111ca2901,0xdf280117c00111ce21010184e1010ee51f010eecb60111cd1a0105b298010ee41d0103ddb40111cc290111ccfa0109f529011e84f70107b21f0136c80107b11e01019986010cda21016efaf10107af280162acca0109f2210102e5e30109f1290102b8cb0107ad230128db0109ef1f015bc79e010cd722010291860110a62901,0x280101bfee890107c0310158d7c5010a8421011ed5a1010a83310103eb840111d129010c8a0111d028010f0107bc210108010a8129010b8bb40107bb21010696fb0107ba280105cfb6010ce2220117baaa0109ff2c0179b8da0109fe290120e1f70109fd21016ecc0111cf21010dd20110ac29011de1c90107b6290115b2010c,0x10a912a0120e3010a8f23017cb4010eed2b0119c390010ce62b010389ae010a8d26010e9fbd010eec230102dbcf010eea2b0107edf60107c3270124d4bd010a8b2a0104e8c9010a8923011bc3bc010a88230129d2fd010ee82b010595f2010a8724010efccc010ee723010392eb0110b0240101dfe2010a85300122cf010ce3,0xdc97010ef124010e99e6010a9c2b01089bbd0107d127011a9dc1010a9a24010383b60107d0240103e7a10107cf24011cef84010ef0240114fefe010a962c0106a1d80111d22b0151b30107cc250103d6aa010a952c0102f0d3010a94220108aec70107ca2c01049180010eef25010781b6010a93230151bc010eee2501029ee7,0x10995ca010aa92a015990010ceb2a0101daf50111d42a0105d90107d723010386bc0107d5220101c0ab0107d42101059095010ef3220105d0c2010aa51c010482ab0111d32c011bbdef010aa4240101b59a010ef22a010390e5010cea230106deae010aa1240106e7dd010aa0230105b897010a9f240106f389010a9e220108,0x2982010aad2b01438a0107e22b0112b70107e02a011eca85010ef7210106d7d3010ef623010985ea010cf4290104d69c010cf3220101e0df010cf223010582a3010cf123016fd40110b6220162920111d5220168f5010aaa2a012ebfe90107d921010dd1b2010ef5230102fca8010cee29010ab087010ced210166c5010cec32,0xab823011ed1d2010cfd2b017d9f0110b8230105a9a6010ef92c01029fd50107ed220163e0010cfc230101b3c10111d82301018087010cfa2b0101e60107e92b0109d6ac010cf922010282e80107e824010181a50111d7240136f3010ab2230102a6bd010cf7230124b3f90111d6220103a1fe010cf62b0103c499010aae2b01,0xa3c50110ba280101948a010d8421010596a1010eff290113daca010d82200101c991010efe290101c08dfd0110b921010f8690010abe280102e0be8f010d81210138b8ff010d802b0108cc8c010abb2c0106bef1010efd2c0101a5fd010efc2a015cb3010cfe2b011ac3010efa230107a50107f2240175e20111d9230116d601,0x10c1210101fef3010f84200105feb1010f83280108b793010f8128010bb1b70107fb210164d2010d8629010bef0111dd300152eb0110c02101019a82010ac4210102d4f60110bf290166800111dc21010ec8f7010f80290108d1e80111db290168fc0111da290105fda80110bd220103baea0110bc22010eaec10110bb290102,0x102cda8010acd210101a59901088c200172ef010acc210125c7010f88280105c092010aca210103d7fd010d8a210101cbee01088b27010691840110c21e011aed010f87210105b3870111de28010381da01088728011dfbfc010ac9210105fce50108821f0101a99a010ac8210101d0d3010f85280138ee0107ff21015b9e01,0x111ee210104a50111ed20010f0111ec290104b80111eb200103990111ea290102810111e921011dde0111e827010ff90111e7210137dc0111e6200101a78c0111e521013cc00111e420010a990111e329011dd90111e2290103ee0111e12901019b0111e0280137830111df300105bf01088e18015e01088d18015e010ace1a,0x240123850112802a013cbc0111ff230126c60111fe3101130111fd1f0115fd0111fc29012fb00111fb290101e30111fa290105a30111f921010af00111f8290101d90111f7200110ba0111f6210102da0111f52001150111f4200102fe0111f3310107910111f220010d930111f13101049f0111f0210109b10111ef210107ea,0x128223010e89011281]
noncomputable def zZc3 : List Term := decodeTerms #[0x112973d0f010112963d0f010112953d0f010112943d0f010112933d0f010112923d0f010112913d0f010112903d0f0101128f3d0f0101128e3f030101128d3f030101128c3f030101128b3f030101128a3f03010112893f03010112883d0f010112873d0f010112863d0f010112853d0f010112843d0f010112833d0f010130,0x9010112ac3f03010112ab3f03010112aa3f03010112a93f03010112a83f03010112a73f03010112a63f03010112a53f03010112a43f03010112a33f03010112a23f03010112a13f03010112a03c2d0101129f3c2d0101129e3c2d0101129d3c2d0101129c3c2d0101129b3c2d0101129a3d0f010112993d0f010112983d0f01,0x12b23e09010112b13e09010112b03e09010112af3e09010112ae3e09010112ad3e]
noncomputable def zZc6 : List Term := decodeTerms #[0x3d4ca0002851d01d5d3c30001ee1f03b7b4870002c01910f0bb0001841d0381aead0002d71b1dd8f00001c41b05d3ea0001811904c3f50002aa18419a007b182fa90002bf18019acd0002831b06d2b40002d61a058ba30002be1a03e98e000518019b9600028218638a0002a81a0296db0001180c8ce5000018268f9e00059c,0xc81810900001ce180182dd0002921864b20002de1807a00002dd1816a1000291184cf60002c71803f40002c6187edf0002dc1874e500028f1815c20002c5187ec20001f4185fd10025220acd00018c22188000028e23249ee700028d1d32d60001f11e2e930002db1e0fa000181c1ff9840002da21460002d9210cd30002d81f,0x950002b71805f500029c1802bf00029b180fc700019b1801d10002b51805be00029a1815ea0002ce1a01c6860002b41804a10002e21874de0002e1185aac004618048a0001981814c60001961850e20002941802c7b500411817e70002e01806800002cb1810fb0001d01826ba0002df1a33fa0001941803a5003e1804e50002,0x1a81803005e181b0001a718310001a518618d0002e718030001dd1805ac005a183b0002e618010002e519030001a4180e0001db1901cc0001fd1801bc0001a218010001da180dce0002d01902a39f0001d91841dd0001d8182a0001a11a0b869d0002cf1906b1b80001a0190bfbcb00019f196c850002e418109d0002e31815,0x1e31869800002a319020002d4180293a6006d1810f80002a0190b8f0002d31a03bbda0001af1a06ed8e00681a08fadb0001ac1902e1ca0002b91b06a5c500641924c10001a91a0ae9e20001df1a0acdb80002f018010002ef18010002ee18010002ed18010002ec18010002eb19010002ea18010002e919020002e8180100,0x106dd0112b520011afb010486290105fc8d010485290101c4cb0108a522010abdb50103ff210103a696010ff82a0101c4a10108a32201079cd80103fd220114e5c70103fb290103859f0103f7210101a1ba0112b431010ad00108a1200121ec0112b3200134a701089e290104bdfa01731a05c9f00002a518010001b41809bc,0x940112ba2001169a0104a5290125ce0104a420010ec90104a3290102cb8f0104a12101039101049d210107f5010bfa2001049a010ffb210108a60112b921010cf1010bf820011392010bf721013db8010494210102ada90108ac29012dd10111a3280152f00112b820011d9f01048b210101a8d50112b728010184a70112b621,0x4c928014bfc0112be290130f90111a821011ce00104c629010e8ce30112bd290102cb8b0111a721011dd40104ba21013d9e010ffe2001019ebb0104b82901088d0108c0210123e30104b6290102a3cc010e96200140a5010ffd290125cb0108ba290112d40108b9310123ac0104ac280109db0112bc20010cd20112bb210142,0x21010f930104e7200101d99d010c8b280114ed011083210103b60104e3290104d20104e221010de40108c9290102ce0104e02801588c0104de210169f80108c620014d8c0112c1280169990112c0210115b80104da280101b49e0112bf300106e4b30104d3200150f1010e99210101f6010c82310154d00104cb29010efee601,0x12c81f01179784010585280163f7010584290138c001058329013fb10112c7210102a20112c628011d800112c520015e850112c430015d830104f8200105a00104f6310104990104f5290113e2011085210102930112c3210103d20112c22801300104f0210108ca0108d33101058c0104ee200107fb010c8e21014be60104e9,0x105b224010ca70105b1240113fab60112ce30013cf6010c9321010182bc0105aa2901129f0108e921010ed70105a722014c9d0112cd210101c6fd010ea4210101c3f30112cc2301148ac00112cb250106db0112ca20012ef00105a021015a8801059c1f0161dbdc0112c92a014cff010597260157ab88010ea11e0103b8f501,0x92ef0108f52c010493810108f4230120e20105e0250111a6be0105dc2b0178890105da2501078ade0112d4240104bcf60105d124011084c10112d32b0118b6c8010c95230136d3c40108f031010ca9cc0112d231015af90105c421017dbb0105bd20016be5be0112d131010fa30105ba29010ec90112d02801090112cf300102,0x210149fe010680290101b8f8010c9b27010798e80105fe240101a4fc0105fc230102b0940105fa2b0106dda20108fe2b014aba010c9a220102abf10105f5200104eede0108fd2b0104d5c50105ee220104baff0112d6240109b40108f9250101d8f80105eb2b0102f0c90112d52b010391ce0105e926010283910108f62c0102,0xd30106ac2a0142d40106a82b0107ae0106a72a01069c01098e23014b9501098d2401369301098c2c012ef40112d924011fb301069f230131f601069e230101bfac0110892a0112ba0109892a01438a010988230101c0b0010698230103b28001098628011fe60112d8290103c3d501068b210103afa30112d72201309e0111b1,0x193f60112df2101779c010ca428010cf901099a28012cbd0112de28015ec40112dd290102cde1010ca32101128401099819010299b10112dc25014eb70112db290104f6e90106c328010287dd0112da28010fde0106bd1e010df70106b9290149ef0106b8200101b8960106b32a0104c5bc0111b4240101b9f30106ae23014f,0x112e93001020112e82801010112e71e0102010ca820010188e0010ebb260101950109a32001028e010ca720010188e0010eba210106010eb9300103a80112e620010498a70112e5210101f3e0010ca62e012fb2ee01099e2601188ab80112e42001010112e33001010112e22101020112e12101020112e031010201099d2001,0x11b622017ad8010ca92a0140f1a10109ab29011387990109aa31010699e4010ebe310154de0106d7210130e20112ef300107e30112ee30015dd601108e200146880109a528010387d30112ed21015be001108d290106eaf00109a420010190d10112ec31017a96930112eb29010bbfd201108c290120ad860112ea2901079feb,0x8d0109b2210102ade7010cb0290145ac011094210140f00109b120010183bb0109b020011d88010ec22901128f010cad200109fe0112f3210115dc0112f22801158d0106e2290101a4fb0112f1310105c50109ae210101cb0109ad21010de3e0010cac31016dc0b2010cab31011ca2930106de2a0107eea00112f02901539c01,0xf6200167920106f521010af8010cb9210101adce010ec629010193a70112f5300102fa0110972a012ec70112f4210153ed0106f3210103e00106f2290102dd010ec5210101f7f7010ec430010c870111b9280102baed0106ef20016e9601109521014ed3010cb3290122ff0106eb21010d900106ea290109ae0106e9290103d7,0xb30109c121010bf0010781210131010780290102df0112f9200106cc0109be290127cd0109bd290103dff80109bc290102becc0109bb210101afb60109ba2a0102aa9b010cc020010fca0106fe210102e6f50111bd310119fa010cbd29010295ce0112f8290101d297010cbc2101208f0109b6210153fe0112f7310114ba0112,0xfc20013ac6010789290102c0860109cc290126fa0111c021012fa401078720012583b701109c290101d3d7010785300101a2de010ed02101019f9c0112fb210102e5010cc5290167a5f00111be280101b9c80112fa30012ba4cf0109c631010ba3dc0109c5310101c2c8010783270119ba010ecc210105a1f20109c229010498,0x48a0111c3290113bd010cca21011b9a010790210101c3011381210120b8011380210150bb0112ff300159dd0112fe290101e90112fd280103bb01109f2901028201078c210112b2890109d1210110d0f7010ed2290103ee8d0109cf210101b2c70109ce290101fb9501078b210101c50109cd280147f101109e29010ad10112,0x10a4200145b201079e290161d7010ccf30014d8301079a29017aeb0111c6210108b9010cce210101b9010799290105aeea010ed6280101f9e00109dc29012bd3011385210108dd01138431017cca0109da200109e382010ccc200101cec101079621010fc701138329010291010794290103f5a1011382300103ca0107912101,0xa820010293f40109e8300101ae9301138c2101019acf010cd5280102a7d701138b20013bb6010edc21010e8d01138a310115c60109e5290106a6f30113893001028fdd0107a3210101c3e30111c92901029c011388200104ed0107a1290101e5890111c8290116b2011387280105a5011386310104b099010cd0280101ba9e01,0x8080a40109f221016db50109f1290168ef010cd81f017e8a0109ef1f015fa5c10109ee25014bb1010cd7220107a19e010cd6210106ac810109ed20010585840111cb210102a7e90109ec1f0127eef80107ab1e0136faae0109eb220143d6ac010ee1200102d28001138d21011eb30109ea21010f8bb1010ee0310104dfa20107,0xe0210104b9d50107b7290101e7e80109fc200110dd0111cf210101f10110ad2101118f0110ac290114cdc20110aa21014d9a010cde2701019dbe010ee51f0111c08b0111cd1a0106a5f80111cc290127979a0109f5290103a8f501138e2101229aa80109f3260105afe60107b11e017aaf010cda210101a09e82010ee32e0101,0xbe31010586bb01139731013fd30111d1290149e6011396210123de0110af30010201139520011de2a0010a8129011798f501139421015ac1011393290103f2fa0113922901029ae90107bb210103f98901139130011cd30107ba280105b0c8011390290101010ce2220115cff8010ce124010180ad8101138f2101148786010c,0x105b091010a8c2b0104c190010eea2b010badda0107c3270115a1ee0107c2220104e5d5010a89230115cba5010a8823012ed19f010ee82b0107a9d1010a87240112a1db010ee7230102d69a010ce42c0104f8fc010a8530015683b3010ce3280101ac91860107c0310101e7ec950107bf290138e090010a8331010d80970107,0x10a9a240106dfc00107cf2401188b99010ef024011accd6010a972b0102a6980107ce240109ce860107cc25010a91e4010a952c010184e60107cb2a0106cfe80107ca2c0114dd010a93230101b7df011398230103b9a9010a922d01069cd4010a912a0160a0010a902b012ec20110b22b0137bc010eed2b01198aa0010ce62b,0x850107d5220102f3fc0107d4210105e5fe010ef322010287a1010aa51c0105bf80010aa424011dcf90010ef22a010697eb010cea23010792ef010aa1240108c2bd010aa023010da497010a9f240101d1e9010a9e22010282a1010a9d22014acb010ef1240117a6e00110b5250102fdea0110b4230109bdff0107d127010fcfa9,0xcf429010498ea0107df2a0112b1010cf3220102e3c2010cf223010493aa0107de2b0125db010cf1230101b5ca01139a2a0170f60111d522010382f0010cf02a015cd2010aaa2a011cd1ab0107d921010bedc7010ef523010382bd010ced21010acfed0113992a0103ecff010ceb2a013f97010ef42201188d0107d7230101ea,0x13a0240102dade01139f2b0152fb01139e2b012bf4010ab223011086010ab12b010fedb8010cf723011e96b301139d2a017cea0111d6220101eb8c010cf62b01059ef20107e32c0101bd95010aae2b0112d301139c23015689010aad2b0156b80107e22b0111ad0107e02a011c9acc010aab290106c29f01139b2b010cc2f901,0xba240103f6e8010cff230101a3d10113a223017ad7010efc2a0114b9010cfe2b0117900107f22401469e0107f12b0111dc0107ef2b0131b5980110b823010be9a8010ef92c0103a0a10107ed22015ec60113a12b0102a4e30111d8230101f5bb010cfb2b0133d60107e92b0109b6c4010cf92201038dbb0107e824010382ae01,0x2101269df90113a726010189f40110ba280101e9f3010ac1290104af8a010eff290114a6e6010d8220015fba0113a6210102da93010efe290103b8dbea0113a521011fb1a50110b9210116e0c10113a421010bd6dd010abe2801029b8ecf0113a3200108adf2010d8121014aa1bf010d802b010bda92010abb2c0105d3b7010a,0x107ff210172870110c1210103c2a50113ac290168da010f84200102d8aa010f83280108c7b7010f8229015ed3010f8128010789c50111dd300101d5f50110c0210102df88010ac4210101c38f0113ab290117c3a3010f8029010afed80113aa29010191e00113a9210111c5d10110bd220107f9cb0110bc220108bbb50113a8,0x10acd210102a58f01088c200101849d0113b021015cfa010f882801058c8601088b270105fbd70110c21e0102c8d80113af29012ca7010f87210105c08f010f86200111bcae010888210153f701088728011fe6f6010884290104abc70113ae200102010d89270119dd010881200150be01088021010186cb0113ad31012ccd,0xbf0113bf29010dac0113be21012e0113bd290117f40113bc300102cc0113bb200127e50113ba21010ac90113b9310111c40113b8210106dd0113b72101018c0113b6210102990113b520010a8701088e180101f401088d180101f4010ace1a01639b0113b42101020113b32901020113b22901010113b12f0107010f8b200104,0x13cd2001010113cc28012ce30113cb290107d50113ca2101039d0113c929010feb0113c8280101a10113c73101059c0113c6200102d30113c52901038f0113c4210104bb0113c33101029e0113c2200101f00113c1280105c80113c0210104]
noncomputable def zZc5 : List Term := decodeTerms #[0x113e23d0f010113e13d0f010113e03d0f010113df3d0f010113de3d0f010113dd3d0f010113dc3d0f010113db3d0f010113da3d0f010113d93f03010113d83f03010113d73f03010113d63f03010113d53f03010113d43f03010113d33d0f010113d23d0f010113d13d0f010113d03d0f010113cf3d0f010113ce3d0f010130,0x9010113f73f03010113f63f03010113f53f03010113f43f03010113f33f03010113f23f03010113f13f03010113f03f03010113ef3f03010113ee3f03010113ed3f03010113ec3f03010113eb3c2d010113ea3c2d010113e93c2d010113e83c2d010113e73c2d010113e63c2d010113e53d0f010113e43d0f010113e33d0f01,0x13fd3e09010113fc3e09010113fb3e09010113fa3e09010113f93e09010113f83e]
noncomputable def directions : Array Direction := zZ1v #[0x504802500018f0002f301d80d000405000000002001000900170e0d003fff1c9600002d02f10591000000308200088a00000f0003ff01e200000117290000000380004000000f0003ff3400000003166f0002b4007f4e0d001f0400000000020500140007040d000bb606d40000271beb3fff00000002e4000800000f0013fe,0x2d900048000000f000d4a000010048001dd0000005d0001e600000f000cd03ffb0000370ab102860000002b9600408000000f005b04800000000202f1440003990002d902b00d00052000000000170400190015140d0001a603ff0000000203a7010001be0002b302ac0d000a1f000000001900000c0013120d003a6d000000,0xd20000000070400000011001a000000100108130000000603000000040020000000100115200000000003000009000302000e0103ff03bf0000002502976d0003ed00028602bb029a0e01018e019c0000001b39520001ea0001af03db04800e01021000000c161f0000000c000200000010013302c0000007029b0186000000,0x376e0d030c06000000121f0f000900070c0d0302ba03ff0000001217060001c0000b120d0302c80197000002940c190000000480001800000f0302890480000001bc7e0000000001da001600000f03010000000002000005001f08100d02101f000000000001000e000000000e023e4a00000001d63b03ff001c001227620e02,0x2f102a903f100000001900030000000100411000000247b048000000014000200000f03394100000003ff01f90294007b0001fd02d40d03010300000020141c000d00190e0d0308c707d60000673fff109500000008f4006a00000f03601c000000019b038c03ff002f00029b028a0d0303ff01eb000000706101930001b400,0x2b24040000000200048000000010040e000010030100000020000c0000000f041f06000000011a08000c000f04020e0403ff7d00006703fc038a00000001a4002600000010040e0c00001f02080000000c0002000000100407050000001f1e00000000000000000010040a0c00000001181f0013000506020e0403ff01a10000,0x2b21b09000000048000019a00000010053fff178f000011d93dc6349000000013f6004000000010051d861a9800003fff03960bc80000001ad80003e8000000100501020000031a1f000000020000000000100516019000000004800399150002aa0001b602816a0e050201000000100f000005001f08100e0401ba039b0000,0xe0002000000100603b903dd0000002c03ff02830003b30002d665540e0607c60f0000029630b1408000000002ce003e000000100601000000141a0b0009001711200d05040000000005051f000e00070a000e05028d0480000033012400000003a30003e400000010051a1f000000010008000e000005040e053902920000,0x4040e0602fe03ff0000000124029d000282002b2c020e0601da02db000001ca3a0d000000048000039e00000010060e1500000c040000000020001a0000001006041f000015070500000011000400000010061f0100000b090300000010000200000010060e0a0000041f190000000400000000001006100e00001f06040000,0xd0701bf03c200000f0f1200000002e700048000000010070c1700000200000000000a002000000010071b08000004010200000020000600000010071e1c000000010408002000050b0e0e070d0f00000003ff1e010019002b1f02a80e06029202ca0000001502fd530002fa0003ee03ff520e06020b000000021b20000c000f,0x1008081f0000000100030014000302020e081d080000020302000000200006000000100803e603b40000000f340188000480004f01c501f20e0823b61ac00000318611a1408000000012e80001b200000010080f0f000000048001e170000200750b1c0e08200d0600000007000209080100000000000c000b001f0610,0x1804d0000000400048000000010097e7700004403ff02b20000000192006800000010091f0a00000200000000001e000a000000100903ff01840000003101d6090002c00001eb5c180e0901b601aa000002e8039004800000000188000a000000100903010000000508080009001f06100e080c1b00000200000000000c0020,0x2ec000000100a01bc01ea0000003300029c0002be00029c048003cc0e0a060e000000030a1f0010000619180e0a03ff01e30000002303c4038c0001cc004101d901de0e0a031100000004800c4300210001994901b40e090103000000131b070005001705200e090920000000090600000019001200000010096001c1000005,0x9e5d00110035662c0e0a0a1000000d02a603ff000000020000000000100a018002fe000002a201e2018a00000004800001be000000100a028003ff00000000043f0001ca002e0e0a0e0a031f00000503010000001c0008000000100a070900000520120000000d0014000000100a408016950000138e04ae02c00000000e8300,0xa00360066290a0e0b0a14000018140c000000160020000000100b0b1100000b0d07000000040020000000100b01cb03ca00005f040800000003ff0001c6000000100b1a0a00000e1f11000000030002000000100b2015000001100a0000001b000a000000100b03ff71000000025604001c005a3f0e0e0b0406000000048001,0x280000005b000190000000100c200201000000000420090b4b7900000003dd01e701cb0002850003ed01e904800e0b018e6c0000007904800191007c007e03936c0e0b140c0000000c2004800001c3000201b7340e0b080100000902ae03ff00000001000c000000100b11200000000000000000000b0b018c03ff0000000201,0x40f0d2001000001030509010f0001060d0d3fff15a401d002a90ca709b710922f110518b601b914833d500f0d030600000b00040000001f0002000000100c0a12000000020006001f000c09020e0c04d50cae000009846301fd00000003e6004080000000100c201d0000000000000003000805020e0c02be03ff00006328,0x2ac003e000000100f3c2a000000070d03ff0014005651018a0e0f670f000000048001de1d000c005731100e0f04000000000e1f000000000102000e0f011379020307110a5c3a0e4d1003ff02e00f0d0107000000010006040003001f160e0d021f00020006030003011e010502000f0d01020716000000021f04010704,0x720000001010050000000c201a000500000d040d10433f0000006b1f2c001b0003ff4303e60e0f0d200000010000000000170018000000100f018e028700000c000000000044000480000000100f02ce03ff0000001c340e0042001c27100e0f03935c00006204806d00000003d00060000000100f02a92400002a03ff6a00,0x1f0c0a0d1007160000000100000000110020000000101001d003db0000121a0f00000001de00048000000010100b200000000000040013000100020e10170a00000600040000002000060000001010161a0000000304060020000b09060e10090300000001050f000100001d200e1032b419f4000034e8369140800000000cfa,0xa9019f379a393fff018d02c704b81011018e02c1131e160c0d050502019c130480090b161011190c0e03060100000101200906080502101102c202980a1603ff424828184a01f6322201e802c602c810110f0b020217100f05051f09070002010a10110c51000000061402006d0003ff01ca01a40e1005000000000200000500,0x875e101302ba0e03ff01c76e03ca01a66601f402cc028f01ac396f01a93e101302a802820f0703ff2e5212102201e80020019601c001cc101303011a1a050c0602060c01200007070610130a0a00000a0f0f200b0e060000020f0a10131f3c0d2d2805160f0e033e710603ff7e01fc101118b23fab0702038801ce02e501a902,0x3ff1d380316144c1015114a02230c351113001707570603ff018a01f0101301be03c70200121e1701020a02f41d03ff3b03321013040401fc03ff12040004061d1e01d80a0200021013101f020000000001020e000000000e131b0a020308140c060c10201106020704101301c05f03b21f4b78301e5a018a02dd03ff393c01,0x3110610170fdc0cc059059001d423af3fff12b21cac2afd3955018102a80b9709ee1017152a092b0a10000f1009005d0003ff018601f21015030001fc03ff050501060a190501d807020004101503897c6c064c1d22051d07048065602c1f10101502000d05000704010308000000061f1c101506215c663d03bd7c01b346,0x2000020102020004061d071a05050a10171f7c0f02ca1010200a018a01a84302ff03ff4473461017051604190302000107070b161f070204101710048002e33e03052401a60194019001c1247a0191220f1722a82ad50c860d9d0ac502dc05b4019903a50ed33fff0fc90799078009ee06a6101720060500060a0000060e020e,0x600000000001019098001bc0000003fff11bd03a800090009cc0394018a0e1909ca029800000013963fff02840001a1004104ba02b00e192814010b408002a01601060001eb11255f20f623881017036d0237018705250f322a5e01850703ff3a01bc1017019f04800c2c292a2c0d405003d3018f039869670192101709,0x1a751d0000001d3502a10014001303d704800e1a0406000000191f000000060002000000101a0b5b00000001a8048002ea0071000b01d1460e1a0d20000001000000000017001c0000001019139025ad000001e401804f0000000c8e004080000000101903917e00004e34010000000480005e0000001019100e000010021f00,0x1b04000000001f09040000000402000e1b3e0c00000001b403ff1a00100009260c0e1b070000000002000003001f0c0a0d1a091a0000000102000000130020000000101a0d200000000000020011000302020e1a028601e4000003ff286000000001d4001e000000101a02940192000002ac03ff03ea00000062000800000010,0x3810003d0000000101b03ce1800000024303c0003ff006657200e1b19080000040102000000200006000000101b101000001520010000000e0002000000101b028b6d0000002a3101c800310002e003ff02a00e1b1a18000000292703ff000300564f018c0e1b029601ee000002a401a103ff0000000190000e00000010,0x101c01ca03bb000014180900000001c8000480000000101c121f000000000001000e000000000e1c028401e2000003ff266400000001d2001e000000101c10080000121b20000000040000000000101c0b6f000000028603d20480007b002f01f1640e1c01050000000300020005001f011c0e1b01dd048000000f0f1000,0x105203070408165103ff15563b16101d04021f1b00070a010503001b000a0000101d541e271a2e01a913531748376e094803ff03d6101d0d346d730d02d003ff0e0102b80a4f02003908101d02020202040202061f02000200000200101d03030000000000010003001f0e0a0e1c019702f800000b110e00000002bd00048000,0xf409fa0da63fff0cf201b302842101b902ee64101f050c00030400020100000207021f0810101d019c039f030d280e0d000a0a03ac3503ff01830e58101d0a1900000200000000001a031f070006101d019202d10306220e0b00060801c629048033032c101d1c2501fc03ff0f060a040c192301de0415080a101d01be3c03da,0x5070101900a0480181b0e101f01101f000000000001010e000000000f1f1a0d05020502000002021f0403030200101f02001f1b010f0a0303020119000c0b0a101f0100010005101107091f03030004030a101f0102050503121f02021c000300010502101f0503020000201c110408010100020706101f353d03c27a03d803,0x1216052d1f00001610052b1f0000180a052803ff00006703ae0000072703ff0000018d03ae0000072603ff00004103ae000007251f0500001b1c062403ff00004d03a00000072303ff000031038e000007220a050d2f1e0512110e07406d0203ff018201f8101f030200020100000405001f08100d1f7202ad00050c060f,0x45755028000000456200a0000045603ff0e00000455028000000e00055501100000000006537f00000600055203ff00004902ee000007521f000003160000075277692003ff02c8054003ff7d2a260380053f1f07020218053f01ff32195b01ee053e1f0c051120053d1700007f4a05391f0a000004331f0000031a05311f,0x1a00056102180020000561018d000004800005602000000600055f20060000045f350000028000055f0800000200055e4104800000045e0100000800055e1f00000600055b0f020000045a03ff0a00000459048000002e0005592000000200055901ff0600000458020000000458028000000e00055820000002000558080200,0x3fff03c301f5001500068c028d03a80e675a32000002ea1843000000048000260000001067181f0000000403010004000201020e670e1f0000050202000000040008000000106703934f0000410292048000000001b20032000000106710000200000563019404804902a6000562050f0a2000056220050402000561071f0e,0x6197203ff07000003eb000001a6038c09711f090012080000076f140a00001f00000b14096e2000001f1e001b0800000a6d02a103ff000001de00001603ea096c02b701c8000003ff000003dd0296096c200a00001600001d14096c03d529000003ff000002fe02d2096a03ff38000003c7000001fe02b6096904d802d10000,0x40c00060006101972060007e300000000003fff0002b62bb618ee00005007b210f800000011800001a600001a723d000000000003ff001402dc01c60000043c01880000000188000a000018720300000000001f0002160c0000000408000000080000000018722000040000000000150000000f0b000000030014000d0008,0xd1f0000000800020000187213000700000000000600000003ff3c000000031a650002c20001814a1972050007950000000000198500308a3fff04d900001a10dc28ca00000011fc0003d200001a7239000000000001c700038003ff25000002018602c40000000190001e0000187219000b00000000001f0000000404000000,0x410000000504803300018700029b018a197204c100000000000ff0003c91239b3ce200000c01de01ee00000040800009a4000018722300000000007e0003e1029903e60000000e0e0000000480004a000018727a000000000001b50001e4795200000701e903ff000000018c0012000018720800000000000b000e0706000000,0x1a720300000000000600397403c50000034b1800000002ee0004800000187203081b00000003020000001600200000107203003000000000001c00000059048000000002039b3c0003cb0003d70380197205000a00000000001200000001a003ff000000020291070001ba0002b5028c197203002600000000000e00000024,0x140000001108000000170020000010723e00000000006f0001ec028908be000001f440801cb50000000c93001bd80000187204000000000007000e0f44000010048001e3000000610001de000018720104000000200d00000005000e00000f7201004900000000005800079d0eba38e900002f09b702fe0000002de400408000,0x90419730501ff00000600018c00000280018b00000000000000550000005600187302010000001c08000000200f011b1f00000207100000167302001d00000000007300048007f726fc00007d22fb0fe60000002e9700408000001a720100000000000700203f02b800000702977e00000002f1000480000018720203,0x80000001f0b000000110c081f110000080b0c00001673200100001f001500000216000000000000001d0000001e001873020718000007051f0000181f18000000000017080000000808197303ff028000000001e53c00000001bc37048001e601bb000001ff3b38000016730b070d000007040200000d020400000000001f09,0xff00038a750003890000007600000f750100000c00200000000002040c00041810740e00000e0003ff560003ff0000005600000f74030000000000010e0000000e1a000000000004060000000620197302000000040a0000000a2000040a0000020a2000001573040b0000000b200000000109030c0200000c1f0a0000167308,0x1e7000001ff0196097a104d00005e0000310180097a0e0a00001800001620097903ff58000003a7000001ae0286097801f905000001ff000001b401ae09771f00002000011d00020000001e00000f765c00018e01e90003ff0000018e002201ad01e90001ad039810760a00000a00061000060000001000000f750480000003,0x7d1f04000000000a000000060320000500000309040000167d01dc0480000001db0012000003ff110000000000000001a900000001aa00187d7401d100007300028d000001d2028e0000000000000003ff000000048000187d0e00000a07001f1200000a7c070000040100020600000a7c160900002000001520097c7d6a0000,0x1f115000000038d019f03ff01f2038e000003cb1601a00000167e020600000000080000000a2002000a00000608200000167d020a1800000a1f11000018110e00000000000e13000000131c197d10080000001f0b0000001108101f110000080b080000167d1f0a00002000030000090400000000000000090000000a0018,0x7e2601bc0480000001bc018e03a70000048003a702d8000000000037029c000000029c018c197e0480754700007501ed37000047372b000000000001fc01c000000001c026197e071d00000009170000001f0f080a2000001e18100000167e0d200900002013060000090617000000000001180000001808197e048003cc0000,0x101000000010a16000000161c000000000008080000000820197e01a35b00000002ed04800000005f4101a402ee6000005c03ff420000167e20130000001c05000000150a201c15000013050a0000167e090a00000007020000001f0409071f00000a02040000167e2019000000080c00000008031f070700001a0b04000016,0x14000100000c02000000000000001f0000002000187f048003f0000003ff0002e9000003ef02ea0000000000000003cd00000003ce00187f02a002b203c9000002b201f80283000003c9028301e50000000000048001c000000001c00180197f22018600000001cb0500000003ff01bb2101cc0480000001850601bc0000167f,0xa0a000000000900000f090010000e01800206080000061014000008140e0000000000080a0000000a20197f130600000002200000001f0c13021f000006200c0000167f011400000200200000131f00000000000000050000000600187f5103ff00000001f36f0000000c018b5201f40b0000048070018c0000167f130b0000,0xce000280000e018206000005001007000f0000000800000f018248004701ec0004800000470001d83201ec003202ce10018151000051000280520002800000005200000f01817a000079000480510003ff0000005200000f018120000910001a0000090002021000021c1001801d00010f002000000100100a0f000a14100180,0x1ca000001ca003602800036000000028000000f01842000001f00160900150000000a00000f018420000020001e0000000005052000051a1001830800000700060100050000000200000f01831900001a00051f00060000002000000f01821f00001f000e20000e0000002000000f018201e401cd0000000001e3000001ff01,0x601000000060c290189010102000000000000000200010100000002000000000000201805000000000000000200000000000029018901000002000e0f000d0000001000000f018812000d01002000000d0012030100030810018703ff000004800001f502890001f6000000028a00000f0186020100010000000200000a0186,0x151d0b000013000000200e00190f0200000300000008020003171400000004000a00002a0189700000004101b30003ff02b502e200007600000001f115002e0601d400001a0000004b0a0002df01d501c1000000533a01d600002a01890a010a0000150000001f06000203020000170000001d040000000000001700000000,0xc00020101000007000000060a070000000a10290189048000000002d201ab002b2501930000038c00000001ce77001d71028f000036000000100d002a028301e6000000330383019e00002a0189010c0100000800000003170009020400000400000004110002020000000b00000001190500000020122901891d000000101e,0x6010600002a01890d0000001b0e0002100600002000000018050005050000001e00000005050001090f00000004000800002a01897c4f01f20000038a00000001c26100048001ea540000290000006501a000300b2c000001c300000002d745240000002f6e29018920000b00000c000000040e0000170700001000000004,0x1cc5d03c900003c00000048040020430480000001d30000003764001d01a101ff000000543c5000002a018904010100001f0000001615000300060000180000000f160000000200000100000007010000000002022901897c0000004f5700646b46000001cb000000019a3e00532c4700005a00000003ff40000d10160000,0x6000000060a00030b05000000010c0a00002a01892c5d01a80000020000001106007b3c01eb00002e000000051d00782b0480000020000000050617000000020c2901890b000000103900048003b901ba000052000000572e0002a701c0019b00004a00000002880700254f01b50000005c227200002a018901e60000006710,0x744e2901890a09010000050000000804000b0c01000009000000080300141f0d00000300000007010800000002002901891700000026018d0001b4582c000001d1000000232200028203ff01b500006e0000005601a6003f01bf610000002101b401a600002a0189010000000207000c060200000d000000010200101f0b0000,0xc00000e00000008110005000200001d0000001518140000000502290189030000000402000404050000010000000603000806030000000000000200001f08020000000a050200002a01894e01d82b0000039d000000039e028200019402b903ff000003e900000002c8350001e702e832000061000000039902b903cc000000,0x2901894d00000001e43d00234f16000059000000029e01db003b6f5000000b0000002c210044048003810000000385019f02a000002a018902cd02b501d600007200000014018d0001fb03ff01ce000001e0000000018e028f004f0d12000003ef00000002d1038802b00000006d1029018913130e0000080000000207000f1f,0x3a29001901874e000039000000520e00081704000035000000028e02dd2900000003ff03ae2901890107060000010000000401000107040000030000000600000001000000030000001015010000001f1a29018903050800000500000006060001070e00000b00000008000001000200001000000011061f0000000608,0x201000000030000000c0607000000100829018a03d701ea01ed000036000000029301df0002f501fe77000001b10000007837002b200b000002d70000003f0397730000000480038c29018a010000000b0a000401020000030000000d1000060504000000000000010200020404000000001f0e00002a0189137556000023,0x2a018a6c610c0000029c00000002a5070004802103de0000018700000002ac01a40062026400002e00000002ef02c301be0000000101bc29018a03000000201c0002080a0000050000001e1a0004060a000000000000040400040f0b00000012050c00002a018a12070a0000130000000b1f00120b060000130000000b1f,0x200000003000009000900001a0000001f050005040000000000000000002a018a03865702ae00007e0000000195170001f319028d000001cb000000029c4e0003ff5003af000066000000019d39080000000a1229018a06000000150f00040e120000170000002008001f041b0000070000000c0400151005000000040004,0x10004000000010429018a02891201f7000002d00000002f02a000029009028600000f00000002fb038b0003ff6e039100004900000001944c2c0000001d0e29018a018c0000007d0e00048003f10e00003b0000003e02004301a45e0000090000000e060042611f00000010010e00002a018a0b0000000c00000a000a00,0x9018429018a1f0000000c1300001111000004000000080a000a03060000000000000a0a00150e0700000003080400002a018a100000001b0b00110113000011000000200e0016031400001a00000019010004030000000001020000002a018a0c0506000020000000051a000d010f000013000000071b0016031200000200,0x6000800000a000000060e00080d05000015000000091f0006070100000003060200002a018a0c020e000009000000020700141f0b00000a000000081200060701000000050a04000023018a02e203ff019d0000650000002e3700028703b401ae000002a800000002dd35007702aa01b200003b000000019301cd018e0000,0x2f7020000018c00000015750003ff03e11d000001c6000000695b05000000020429018b010100000300000001050000070700000300000006020000000000001b000000120720000000170828018a0505000011000000200e000204040000130000000c0700000305000001000000070702000000020428018a07000000030b,0x3080b00000300000000040001000100000002000000002a018b08010a00001f000000160a0005000500001a000000130500000403000000000000010201000000000229018b01001e20010000000000000100001616010000000000000000001a1c01000000161006000025018b03ca03de1300000192000000751b0002f5,0x2100000001ef0292002527020000400000003c7d00029d01e203ff000001be000000018c02c9005c600300000023553200002a018b01b8029d03d800007000000002d701e80001af028003af00000f00000002ae029b0001f1028e03ff000020000000042335000000142229018b04000000080b00100f200000010000000306,0x1800048002a401dc0000250000007851003c1e1e00004e00000001bd70470000000e3a29018b1d0000001a020001020300001f000000160a0001060900000300000004000008091400000002000200002a018b05000000050c00010001000008000000060b0003060900000f0000000f200004020200000000010200002a018b,0x2e1d00004800000003b803ff51000000401229018b6f0000006e000024542f00006900000001d0650014341f000003000000120d0003df2003ff00000001da7702d200002a018b08030c00001a0000000f09000a000a00001e00000017070000000200001f0000001a0602000000070629018b03ac0296019400001f00000008,0x52001f01c301a40000750000002b01a20008111c0000230000002a0503ff00000001d802a829018b35000000019c650043019b5800002f00000001c60195006f01f5018400000300000018130002c0048001bf00000001c901e31a00002a018b0184029c019900002b0000004370003202c0028d00005300000001e502ba0010,0x3a2000007018d03ff0002e6004f2e06018d20001e0004000007018c0504000003000000080300020306000001000000080500000000000008000000080f060000001f1a28018b01000000050800090b02000001000000090c000d11040000000000000002000a0406000000200a1600002a018b227d01a200001f00000031,0x93010003000f0c0601927a0001c5000480000007019210000f00020006019220001e0005080601921f001e0018000007019103cf0003ff0026540601911f001c000b060601901d001f00040606019010000e00020000070190048000420000000007018f0300200006000007018f01ae0001ff000480000007018d03ff0003ea,0x1ff0001f06606019903d8000480003e000007019902a500018d0003ff02dc0601991d00330003ff039e0601980400050010000007019801990003ff000384460601970e0019002000000701971e001f000400000701953c00610003ff038406019428003d00018000000701931f0020001a00000701930d0003001f180601,0x793e07019e4a006f0003ff02e406019d480075000280000007019d1d00200018000007019d10000e0002000007019d0a000d0020000007019c0700080006000007019c01aa0003870003ff038806019c0f000a00070606019c03ae0004800001c54206019c51300198019f01e203ff02d407019a1a081f0d190b0c07019a01ab,0xf031f180701aa03ff1603fe4503905f4a0701aa02000b001f180601a901a40001fd00048000000701a8040009000f0c0601a803fd0004800003a200000701a81f001600150e0601a105000f0c0401a026003b00018000000701a0070008000600000701a01f00180005040601a00a000f0020020007019e03d51204801d039e,0xfa1303ff2f240701ae090010011f03020701ae675a50029501a003ff03820701ae20021f051709080701ae019a0001ef00048000000701ad070008000600000701ad03ff000394004d2c0601ad09ca000f9100208000000701ac16001f001d180601ac03ff0001f600039f02a00601ac019e0601f70504800d0a0701aa040603,0x80d230480060501000000012006051e001a021f08060320160904081a0407031e018f19280480510607030f011f040b1b100a0802050f03ff018703d702d801081c0902050b1f1a081b000a02090202000102052006015c1603ff2211656607000e003f32000501b604000d001f180601b104000d001f180601b001a10201,0xec7504090808022019161508000808036c018703ff02a103840f5518090801bf0401963f951584408006070b000a03f901a80480060711001303b801ef0480060711001f08120006070101952e195201c903ff03d60806090201060b1f1e07061517021f1e0506070601048002ad1401a5496d4608062011020903050407061f,0x58408f60cc220ac04a4070b2c03ff025e02a001ca2c070b07080220040004070b0601cb3d02d14602cd03ff03fc2c090a0b031504131f2002080a03ff04750f02f201e4039d02e7029a090a150025550204800609100002201b0606091410060414200407092f0191028b5d02f503ed04805e08080401832d03ff03ac02d902,0x2123fff15d81590070d12430003ff3c783a070d20018a048052018002ce36070d02801301c3546a01ce6a070d01b103ff4268601e01d8070d0701da1c115001f10480070d0b1f02180b130a0a080c05061d1f15151c04080c081f091303120f08080c02d101a41204805f03b302a402d258090c0900041f1210060b40801ba0,0x713060d00082002000713356f0185018d01f902bf01c90480081208002010110d08000812110014110c20061103ff028401c6205a02e8280711019303c501b7018203af039b6b048008100301d003ff02a802db019e6c5702091020140c02041802070f13161f0e0b1b1206080e01039e028503ff01bf4e231128090e0201f9,0x190620061501480036048003bb03e40715040004201b1e0615500003ff00123e061501b801a403ff1e446a0007153fff168a06eb058613a01e9003900715036920019d204f03ff01b503a80914110818101f020614166002806d01c45749020814150004051c2003200a091406000104071006130203ff0202bc02c903920480,0xa03e304805a06170200001d200606171604aa0202da1b0bdf4080071706039703ff01c21f1110071703ff028602b901e50184741007170201840480018c03cf6201824c5009160811010e1f060407160b201f16190e040008160b048026290180572b6f0a09160907010313170d1f04091609620052039d6a04800715060006,0xef01c80972091c380007000820120703040703ff29240e1a3a0002d900074a0a0e01b1552e5a03ff03c80e1a1b0003001a1f0000031c020305040e1a060302ea00050603ff3802ed0301ba0f492a0e1a028e0e0e0d01eb038b03ff1b0d1201c719230d1c0f1a023f00242d03048007196e68019801cd1503ff02c42208181600,0x1602040c2004071f060303151f0e04071f1b018810048002f50744071f712501b70701df03ff02d474081e1f041902080a0504081e270008031d0480061d5e16ba01f63fff2fee159b028c071d0c001f180902061d37080b0b01b303ff01f801a6081c0a021f0504010102081c201b0a0f02030200081c2d4f03ff01d7048003,0x3503080007331a03ff2c2a555601b7604a1020030000000003021f020205060b06040f200902e31102b70102c154048002d0028c029a029d6202e701a246102001001f0018020c0501020a000c07040f202fd722ec40805f17fe01a1019001e05e01871fc202a5049e0eb717d302fe10201103f605068105840be34080071f12,0x1a36410221c0012000d048010171f01c5580b01b1537c0f200200020000200201010b06000b05080f2027020187000c337b4e03ff019e01e065029b02b41c0f2001000700000307041f0a0e051114020f200200020002030404031f0100020d201106db370182037906c503983fff05ce05a60ae90adc16fb0c8c0998102001,0xc800bde018103be2c01de10260b01040030133f03ff4503006601c970500f2422004200091221510b200503ff1d10080f2407020803000101000a18040e001f000a10246c02db1d01b65103ff3748152e01f4731a2b1e0410243101040028273f03ff53080102b401e50182560f2202f00d04801f5738701b127f3901830031,0x8518ac40800c9616a507a8018703a605ec058b1ee614be03d005860dc622be102630c30cc63fff08f906df300baa480ea201f116bc049f02de17d504901ca6102667280f394e02db03ff36018503b601e601dd0801a443061026011f061200011813000e101300010004102604b008f902c3178302eb15dc21813fff098c0cf5,0x72d1f041006011602072d0516041f130902072d0100051f0502090404092c03ff018a01b4592f02bc10072b1f02802002af02b801f50480072b01019b3903ff730302eb01fc5c092a010000000120062916180002062004072905160420190902072903030d000f1f0c0e08280401000016010100060203020004200c10262c,0x2000072f018204805a73018e01a838072f0507031f050c02072f0101031f03000d0806092e19853fff1cbc0dfb10fe0afe21d4029c03a6092e03ef018703c502bc03e102fc1f04803a092e03d403ff7f01a0028301aa02e902a746092e0be602d83dd71b870ef102b2408025df20092e04130e1f180a02072d0d011f07060600,0x2cc118a3fff22da11b61030100000000d14071d0b1102081f12080f3050001e004158151e01130003ff1702040f300401c9030c0001ca01fb4303ff2b01e61e018714042210300b0000000c0f031f010e02070200020f3004001f0006040e05060300010403040f30011001000205090f051a051f0208000810300900081215,0xe903a02a127003ea043fff587f041032048001a70518020d01a2077603018e10011403cc5010327602bd1201db492f2402b0038503bc02a8710e048001fd10103201d703ff1f02b6253601e901fb021001b1523901d201905610320102060003050f04000b061f000408001032551eae0f01ad051c9f289a11873bb718e5228f,0x5e02019002800202018f0201018f200202018e01ad7d028003018d15152003018b048001c501c803018a1101200301895a0280480301890280751c0301881e7e028003018803d101c77c038f0480056f01e703ff03ae03641d20024b0e1f10034802e60480024703ff01c901b90390043a3e03ff03c01c043a1704a6001a0501,0x901ac0103ff01b50a01820c01fe01db780901ac1f00040108020208040901ac120b1f100401a8071f12120401a802d8039403ff020401a716150d200401a61f1e0201a00196028002019b1f1e02019902080201981d20020197201e020197020002019603ff460201950f020201951002020194080202019302000201920480,0xa0d01c204807c03cf02f102d80501c020081b17160501c01b0e0b20020501bd02d603ff03bc038f080501b915201b1a000501b90a1d1f0c120501b91d200217060501b8010a0b1f160501b40500031f08100601ad03734f2a3401bb03ff0603b80901ac070302040b1f001c0801ac2d3ebc3fff2af12e8a23d717a021bd0fd4,0x8e0d01c2020000000006021f020309080c01c2504a000f0200351702a40c01f503ff039c0d01c2060400000000030112000f1f1a0d01c203a00287000203ff0003f70373029f7601bc02a80d01c203f531000d01b80001d7511d03af048001e77c0d01c2030700010f00200d040f0104080d01c2170900030d00002002060708,0x402001f00191d1e080c01c3053fff000009c018c90125c1000cd01bf42dc40abc0d01c301ff0000266100019500327001b62a0c01c31f0000040b001100060e16060c01c3089203ee000015d13fff05d831b0048b08b513f91dee03b40d01c31f0400000103040001020202000d01c3081400030a005a1603ff2e31019d01,0x3ce03ff01a76501ac1c03ce01a701ac03ff651c0c01c5370428040502862802860480023030039e0d01c4010a060a1f050605030609090e0d01c4072008000c1f0b00001516000c01c41c00000404003900048002bd1c500c01c30200000000000300201302040c01c302f800004a240003ff00039f03d303e6760c01c31800,0x1b01ad1b01c80a01ca0c0612200601041204140a01c80505200a200a0601c71a19051f06200601c70e018a01b830048003c80e01b80480018a3003c80c01c516191f090a1f1520091a0a200c01c502b83603ee03a703ff038c02b803ee03ff3603a7038c0c01c503ff039f029a7901a401bf0480029901a303a07a01c00c01c5,0x205141f08050802140c01d901cc04807b0901ba01da01cc7b01ba04800901da0c01d9151f0a0000051609002000060c01d9030b0f0b050d0f0d1f030000040d01d8111412141f0d120d09050202020d01d8191f1a0008200700000708000c01d801ad27642701e64a644a3f03ff707001dc0d01d81101be01ad048001be01a3,0x1da110f0e0f1f100e100a1900001a0d01da02b64b374b03cb3537357a048002b702b7019e0d01da029e019201d901924901d101d901d104800383464601c80d01da16022007190e16201902070e0c01d901e90c03ff1e03a201ab01ea048003a10b1d01ac0c01d9048002a9496d3e02e903ff4a3d02aa6e02ea0c01d91f0808,0xdc161f15001f202000000000000c01dc010207020b04070401162020140d01dc060120000d1c06200d01001c0c01db03041d04081f041e070303200c01db0101011420140101200114140c01db1e0804041f0d1d032007030e0c01db13131d190720131d071319200c01db0201824c018202d902db4c02db03ff01af2a2a380d,0x1df1817151f16200601df02080c071e20020c1e0807200c01dd080d0209041f0701030e0a200c01dd04090b1f0d0a040b0d091f0a0c01dd18071f20091e181f0907201e0c01dd018d048002b301eb019f01e5018e02b401a003ff01ec01e60c01dd1f0d1b121605201c150e11060c01dd0b1108110911081120040202020d01,0x802a02802a0601e702f502f603ff01890480018a0601e7200d12040d080512050c0a01e60605050f06100601e301a301a40480028103ff02820601e30f03001000050406000901e201dc029c018f0480029c03c802a5018f02a5740a01e2525101cd01ff01ce02800601e15d5e7a7f7901800601e101ff028001c72d01c82e06,0x1df155204806f01bb446701852001c501db48572301985d57061501f006061f1a1f1a0601ed200f0f090f08080f08080a01ec167e019101a27e01f002ed019102ed04800a01ec0102000200010102000901ea201f0619051a0601e90808050205020601e90a0a162016200601e901a201a25e02805e02800601e701d501d502,0x1301f0020928120192193f522b0c0b0003b003ff23030f03040f081501f00c110e1418060512170a03011f0b060609040000001501f003ea0a4b0480039b5203c907192b2806028e01b2103201a304393c241501f06b2302d801cb4f2701af01e06303853903874c780d028507048003df4701aa1501f02e02dc,0xbf521501f1200214113b14290201b3231f4c071013000280029b1503ff03b61501f002000201030201000b010104000001001011011f1c1501f0010101010402040412090a010303021c0d131f04081501f04d5a614e01b90185584901a3048003c730261b2202f202ba02a8038140041501f001010601000001000000060420,0x40501081f020a000501051211030b0c1501f103071e061606080d1f08080d09090a0504170601121501f10e0101070803090a02040502031f020203000303021501f101a2612c048001b01701c354377f080a02e0145f140120231b0a1501f103d3028a028012018f01bc02bb048001e901bc038603a407080e01bc6b780701,0x1c0c1501f21602aa02c002b501c903ff4e01cf01833e407e230d310001b901b92166441501f20f400b14727f264e029a5202f62f04140503ff02b301ab038d30361501f10409030807050a1408140503000408150e01161f021501f12f1f284f01ab505d197c03ff2201a60853136b02a202ab3d01c101ba1501f10101020509,0x1b46e36018601bc03ff03cc3323280201b301f103a70192533e1501f25037181102114b196514070c0d048003f22029090a040c1501f20e050813180211080906050220130c0607010200001501f21e071620130c1906130202020d010d080f070106021501f2018d7a1502f2038b194c3714776c09048001cf02b03d06390f,0x1a0706010801041501f3020204201b040500050f0e010a150d030a060605021501f301fd01b24d028f02a0102901b8018e03ff029e01e12700275c5601b202ba02b5041501f32422480e27177f7701f73811280f0b1d038f02ee23048002f1018e1501f202020400010107070f0401020100011916012017081501f250173647,0x2f703ff01b3426f3357018b03da01cb028e01b502bc01861501f30191019a0a4f381501e801975001a001811e029b01e303ff4b0645462f161501f3090a000304010e09040a0702110d1f0300030401021501f303bb02f24950272803a003ff5f383d0502da3c03947966137e2f501501f31b18030601021a1f050403001604,0x2a9028a2001e1029e03ff01dd01de004b24281501f47201de6b5703a7048001f167018701935c384a38141e492e01d70194441501f403ff03a955074c4302f302955f23274c01303101925d3301b70180381501f42d74445948115e0d5002e703aa420e332302e1019d03ff02eb02f80c1501f31c018a01a63101b801860187,0x20051110041501f41d70018d521f3101f6028904806101b04d1c180401d05e02ad01cb0186461501f403b001fc01b402e50480019902b101af018101da0199416e02c303b402c201b3018f02b501c4721501f47f19650e56650f4a5903ff03867a50038103d2029501de3a091f2c1501f401d601805601fd02e26301cf019b33,0x8102c001bd02a801d704802a734a13210e635016431b2905231e1501f50414170108090b0a02140b200402050e04080401061501f5048001bf02bf080e03029802f9621a1c011323382e16187101df6e1501f504030a062f2c37386f003d3c030c0f018001ae02ad0703f704801501f401020108030101000112110000010219,0x494006131a0c646f1941280a08116501ee02d302ce01b104801501f52005195601842d7301901b02dc02a63413321d03ff02e3019b01cd01f1241501f501f37e7609323b048002af01cf03a802c860327f4e2e295802a801f2361501f5028202b73402ce0802c64303ca03837e2e4e750389048001c63501fc221c061501f501,0xdb02ea04029003ff019216180402901c031f0a04028c01d302d52080030287200d0302040284048003da2a0302830203200302830f0500040402821f0604020402801120020302800a4704800301ff02c904804e0301ff1f0206020401fe03e13fff03c805e00401fe0f3104800301fd04806d060301fd01ff2c0e120401f80a,0x1672595001b530090201002011000606011f0b020f0e191a0700020202000402bc2e3f12000402bc01100202af2301b501ff01860402ae0203100302a90101200302a70917028003029d0917028003029b01012003029b1f04030604029a152f048003029703f403fd04800302910e100203029106181f04040290019103ff02,0x102200609408029ed0e8220c325cf23950407090302041f0a0406071002d33503ff7402dc6c070715031f08160606071c03cb54048001d001e240070706d807fa3fff0ae601c20cac02a807071f0c020404100207071f07120910010407060d03f2019d601a03ff039a0705200906021f1a060501020603032006031104806c,0x70d03ff01a002a05401b602860196070d014303ff4a03fe01c9039d33038e090c0501a51c048001d71f018b5626090c1f010b0114030202080c03ff260300012a0d160c090c03d51be9140df91ef31c9a4080070b02ca02a76701be04805b01dc070b4603ff01813b4e01ae077340090a1001b10e0288252c048007090b0010,0x4192005010e0607131f0200000202020006091204031f1c0108061101af02cd038d029902ff048001a207110104406c03d7038703ff1e03c809100303e711019b03ff02b627397a090e010700021f0c0e070d5401bc3c02d01203ab0480070d0b871b903fff06ec07d012e20ab4070d201e1002021a02070d0e1f0310161410,0x18c01c902b40480028a09160900041d201c06153202d7191e04802703e00715101d1719171f0207150c140c1c0d1f1a07150408029001db03ff02be018f01ba5009141902f004804a4a01db0a7d5009143fff19c710fe02ec0ac001820d9210e403a209141b1a11010a1e1f1d0e091402bb03ee04e13fff33e001dd0de60713,0x21f060003060902000f2001350702ac01c71b0480071f0420030d091f06071f030002030d1f100c081e012000020611020302091e018b03a104be01a6028908854080071d0501200502020302081c0d2334028001e30001cc07190f0419040c2006190205042002071207173f01a80480019301e502ed50071701ef02d13a7a,0x100030209071f00201d1410261a00200b090a06020a17130c03090a0f240706000d120000000309051f00100b061022010600010102041f000203020001000210220b420334023502f6145e0a6f018f02fd03ff58028610200400040003180206000707171f06100f200209061f010011040201000104000e2003030a070e00,0x2ad01cc0480092c02ad01a25f212301c94a03ff02a2092c3003e9643404804d216501c8092c1a200a04041c04072923cf34e53cf02dc2408033f412a00729020722254f02a303ff0903d009280303040106040502200505050407080c102603e8039e02ac5003ca4001ac0a2b4e03c801963801d2048002b210260c0e060700,0x405040f3016091806200a1402020000080402000a103007010002d40283430480072f12ea01fa03973fff219c17bf38c4072f2009010e101002072f01ed018f786a4301cb03ff038602b0092e0801bf019f2204804d1b271e092e020520010802020502092e070a0520042d030a048002cb3b01ca062d03da02ac047a0502f9,0x8e0310020301891f191e1202057203ff5a02551f13000000000b000000160109031210103305030105000e0b050904000b051f060c1032141f09040f0600000106180118020c02103201ea4d73038e6002bb03ff740001bb1501d4416101ef02b81032060001000406010c050309191f0c0e0f30030000011f14010904080109,0x560d01c203ff42029d019801f20501c023019d010e03ff01e002bc0701ad029e5e4e01806103ff02940701ad01ce03ff135002a9038f018e019f3c0901ac7f03fd1d02b501a004806e0183580901ac0f0a0201a201b9048002019f100a0201991002020196011002019604801202019403ed04800201923a4002019101100201,0x1c501ea000043140504f543408023df01b80aaa0c01c31d000002410703d90301815d048001b80c01c30614a4000020a83fff5018fa440bbd17a908c6160d01c30a0000101f000c00050b04000c01c3090f0000140e19061f070d02000d01c3110e00001f000900011907061a0d01c2048015000201b7000183000c5a01eb3a,0x5a028501c30289048001c3028502895a01c304800c01db0d010e0020021f00001516000c01da019d6370631701d97001d902b903ff64644c0d01d807200800051f0600000d0e000c01d82ad22ad1408015ad3fff15ae0601cb2929401640160601c9060e161f0e170916090c0a01c804807a4e586301f503ff4d64795701f60c,0x204180203200c01dd02011f1704130120030218140c01dd0f0220150619101f0501161a0c01dd020816080c061606011f0606200d01dc019501d92840048002a4019528048001d94002a40c01db048003c303be6901fd02cc048003be01fd03c36902cc0c01db04802102c401c84702cf03ff02c3482201c702d00c01db01c3,0x2000d080102090a1501f001f73201c4038203e8048002de1803814902df01e901d102b37501ee01d559390192381501f0060520191f1a0601ef020a090b0a0c150915200a01ee1c161406161f1614161c0a01e202a602a60404800404800601e10e1315201310061506100a01de08200007000d1f0e000901de020204031820,0x204040e1501f1061103191f14010e000810000203060907010408001501f1020001010502000007010b08010201020a1f081d201501f00100020000000000030205050004020e1e101f09041501f03e624e01887901bd2d7702e102e0039f03e93b01c40b03ff02aa0288038801805c1501f01f060d01060c160510041c1b1a,0x4a1501f1130457373c018f4001c901b502b67201a401d603ff01f6126a03616101b01501f1048002c90d19147301ae187502e9311a019c018701dd01b603d502ea0603f901981501f101f9029a01bd018903e702cd1401db270d019f03ff2568019801f659019c03903f02fe1501f1011f1318040c070205040203050808140c,0x60405010102001501f201cf567703d403ff2b2c4b1f4a01cb0181039c02e338018c7f0c4501bc761501f202bb38028301f70401f303b77002c703ff029401eb53401364273c21039e02fe1501f2031b1f0c010a07180e040102010a080308060803021501f210042f032e0b1301a5612407334b7101c301ac03851f01cf0480,0x28b048001f41501f306070100020205090f1f1c031a0b0e1f0e111200121501f303ec03ff1301f44d01a603f37802f9380f2878235202fa6f028a3f01a0601501f30809010a07020104040b08031f100f0704030803041501f3140c200b07130b09151e110c050a040f000f14070c1501f3140b080f12021310050403022019,0x21501f407020906030310091a0906060e11200e050711060c1501f40d05071520090e000e000b0c040c070504020001021501f402201d000403171700130e0805000511021001090a1501f438723b02ba01c603ff1322355220716d6c01d902c201c57b01913a581501f41c19043136043a5b2115253b4b5901a523038d03b1,0xb13111100080303001b1c031f1c1501f56302cd03b25301f802c901f45c02cf01ba7302b003ff02ac01d401880701902c0c201501f50e0411080912020b0a121805170c0c20160a1200121501f503040c493e292c530601a901a6071a1f0186029003951803ff03e81401f4200818191e03190711020908080f180c07030706,0x970405100302951f1a140302950c060d0320000007029201ff01a601ea0302910d1f0d180402900f0e0403028503e70480038203028301ff01de440301fd01e701985202895f01a9019a01a91003ff1903e501a102d401b1606c0b2801281501f5020203060e070302020d000f0b13200705010a06041501f51e0b1104010620,0xbe0e10070f1f0f0c0702b0028001b957400402ae7a01b304800302ad1b051f1a0402ac201c1b170d0b080702aa6201b304800302a703ff03ca02820302a70f0e080302a7048003d502bd01ea0402a603a204802c03029d100d0e03029d1f0a050804029c15102003029b201f070604029a0a2005170707060702980607200302,0xa75555334001ba0180440b0403ff106810260303061f02000e0203080101000a0104102601000306022005120406011d01030a0610225a01d34201d84502f903ff018c0e2a028c01cb3743051e102203ff02a6019a353f02cc2c071d0a0f001f080804071701f428048019112c08071313041f020206000703020102c0020102,0x60007035801b25703ff2c01e718070320050300090702000802205701b401934b03ff039a07001f0405070c00040700061f190b0c00021313041a1e0101030f1a0a0601041501f3031100001f1c010c12030910020d01c312152001180e00072f010002010120062d0209010f1f0e0007291f0220041402062901f615018201,0xf20060d0201dc01d203bb03b203ff01e801cb58090c03018f004803ff02920286070b05061f00040a00070b1f000700180e191512090a010001050020060901a51ed0190582408038fd0cda07091f0000050602020208081f0a2003070100011c0d200607021f021c060e0007070203ff057201dd04bd40800705010802011f,0xfd0480071302950202c2029501b8048006110a0015100b20061101ad1403ff2624060407113fff20ca18e403f00b962cf004fe071106b1408008ca039816e237971cf6070f0f000203ff01ae01a8060d02a408bd083fff07c80ef60798070d048e119e40800aa40ff029da06dc070d03ff01d202872c7002b42e070d0e020106,0x10130d080800071701ff02bb02c002b6048003da620717010b7a02951501d203ff6c4209160601c503fc03ff02d6039701ee4c020916013501a8048001be038d02db029a0c0916150003000402040420091601977d253d02b9038b01db03ff4209162909880206e0408037cb3cb807151a12180414200607150101c8003b7801,0xfc02eb05dc1ec80ebd03a605b503e43a1024020003000000010f0102001f0302020f2202058f1e118f0101c406bb0fb509ee3fff13d61bfa0cd523c726ce03c21020171220000c0000000000100102070b0210200dae08a706c32c8b3fff1caa06d2071f0e06f5018001c701cb16c13fff1ef014de091c03000201002006191f,0x18414b808cf5410262503ff6002aa052902fc02b10801ec028c02c30313063e102601cb304803ea5040800ea10ffe03b118a608f118d3028303b302c908d4102624471301b71501ae028703ff4867605e071c020e10260c9079408006c50c4911553611935e12e14704b1138d058010240dbc2bbf03d316de0a933fff078108,0x972678092e0df32dfc079e3fff26fd15eb039e072d0e20070600070b1202092c040c08092001001104092c0da70b863fff05c409e20d8201ac072b0602dd0201eb3c05cb408007290a992cf007f6408035ed128302cc07290405070305040219001f000404040e260cfb058c01ef079b09d42bcf3fff06ea10e936e01cea1bd5,0x21c0410320501f200090001e102c2018703db01c5028f14018803ff0296018c10300f0a8c0403ea0308950b8802ed03e21f02bd013fff02ef1848103001a108018c029802db048008072f14051f060a1200072f0b1f0e050806100202092e1d071b141d18012004092e05011e0e08011f1200092e2f5f02e14e04800f01,0x200601ad1f0b000800100d080801ac0a1002019e1f0a02019d122002019b02010196200602019001028002018f150f2003018d02952d0480030189200d0403018803ff56025d0100000000010000000100200000000f32408014ef6d02f41601df149a01850ed43311da01fe2502bc39c209fc10322009000200000a00080008,0x201704040c0d01da4d03ff4e007e04807d0000595a000c01da10100d020d020601c903c60000304c0107a303408027d903c409f60c01c301050000010615041f010304000d01c31a0f00001f001f000711080c120d01c21f0300000c000d05011b200d080d01c20f061d201a0501b861003f03ff018a01fe0601ad0200000e07,0x11000f01111f120b01dd0d2003000f0a0d030f20000a0c01dd130b06041f031405200c03040c01dd01ef01c42b01c403ff03c92b03c903e503a5232302d80d01dc5a2904800901e503be5a048001e5290903be0c01db0480296101d1723c048061722901d13c0c01db080408151504151f0b0202040c01da120a0d0a030d0d0d,0x3ff01bc45028701a5019b01fc1114300182535201db51093a241501f009180c1f1813040c04100a01e80605010702080601e70a0a061006100601e706061f0605000600060901e401c201c101c303ff01c404800601e302ba02ba048003ee048003ee0601e10202011f0207000100080a01e01f20170518060601df12102002,0x1f2070801181701040302070600200d120300030002001501f201e21d137f723301a701a6203e5d264103ff202e370839351c1501f114940c9d05c840801682038f18c90abe078b0ff17201942c8e02b80bf302b82503fa04cd03b301ae1501f1030421175829090b1d0f0104624804800501030a0b041501f002ce01c601be,0x1de575801dd018603e901d602941501f4181c34048003cd324f0b5b01fd01d825019202e301d14701a45a7057181501f30104020f0f1f0100010204040605000400040002021501f3019e01d93b25274d1f6101815b018501e1000c0c5701ef02c703d82804801501f3040104030c0604080c1f1c030102000b0f190a050415,0xf5078009b202af37e507b53f9c17c4408028bb139d7c12a21eae13820bac1bca06cc15801501f50605000204010100021f15090605000504021201f40e020a2009150b03070506000608000403000302021501f41f19050004031711050101040004030a05030b08041501f45703532d018e5d02f804800187019d2f01ce0186,0x3029d4d01bd108003029b4a3903ff018804029a01d83fff0dc90dba05b30aea09b4070292020102030291675a048003028501100201ff0910020301ff03ff26601e0401fe7f760c0301f90f080800040320110d1a14060407040201061210041501f50518110502070a1017110e1f0800070c0d1a0115141501f502ea038c05,0xda14ef1fe6059707f808061f0e0400091607040806040206031f09040408060d0600070a20060533331b01ab0480286e07050317186a4d4304800703012006020805040b0209021f0602040402b41f0602040402b216151f020000060702b04b01f901ff01ae0402ac1f0804020402ac0b1502800302a701032003029d112002,0x9708f709870fed6407130302201d0b090510081266088408a63fff03f107850fd2070f200f050f1d0c0c070c0902200d01070602080c1f0200000002000200090c018a02a6048001d902f501e8060b03200611061d180709010101050b1f14080808012200081e79048007070401b95f03ff050186153a080601aa3fff0e9b23,0x4501a301d928071701b4048056423a029e01820717041a048001fc02fb3301f149038209165103f3391401fd03ff1602f80816020b2004030c110408160a6802ac02ad048003af74038701ee09160f150408080b142010091601f603d5038b03a7038b03ff1807151f0e090b0800061401182004040d0007040914408029c725,0xff21200e1a01a313f12209a10ff04080349b1903cf5d0ee605a64331720f1a02c13fff02943c0e9906951d8217ca0af60bb93ed8099106c813e311e40f1a03b508ef0cf8408038fd02338007191f3c1b657d03ff01b001fa0818350183051203ff02a601ae07170900130e02200617185138048030018b0292071704800901bd,0xc080f2004071101ae5d0480120a02ac3b211602124d02102002473301a2018f01f0031403ff600b4770019f280c10203603fe4501dd019503ff60071f058f408001f202d80cd624e903dc07af02f6091e4301f201e302b2048001a710071d050101010d170920081c041f0003180a040302091c1a000002010c000d01380703,0x1f010c02020001000001000404060f26537c1b029901b301ac0480019875019175019002fc31014a1022150402160153048000103b59018a03e23201a9018c10200100000200052000000305081e04090810205008dd01bb0af101a107c12bef01ac1fc008814525a34080348f19f410d8102003000500031500100300112019,0xf03b01ab006704803101bf01f0092c04190020191416072b010202050d1f100c082a018207ec09fb1ae007cd1099408007290d4e3903ff03d84b01e807290504200300020504082802060201b2020a15062a204a018103ff310612102608b30985068802bd0d8008e60d9f04d640800aa10c950cc108d610eb10f018b8102601,0x385a2301cc613901a103ab03ff01be01da1030040004000402001f040701060b08020f30048001971901d201fa01f81c072f201400080019131304092e079305dd7a408005e301a20da808b501e8092e0d090806030b1f1814092e051601020a200d0712092e0c390194408029b307c319a6072d0404001f0600020202092c01,0x890d1f1403641f0f0f1a043a03ff02b5000d0e0d01b909020502e41901a14102a0028610330d9307ef02af0dbd621ae617c10a9112a906923c17bb0b9b3fff0dc217ec103209b301d964049f6a05a801b6019c408013df0c0789128a0ea704d307f2103201c8332913018d13422101d06001881303ff124e2010320450021901,0x31ee18f21bb71dc606a640800701ad0301010a071f031e0801ac120f1518131e1f0c0801ac200408010405020701ac0c1f010611190809040901ac03fe01cb038704800401a60195048002019a0d200201970280220201961d20020192048003ee0201923fff6e02018f100202018e0d018002018e0f0d0e03018a0f050c0301,0x13fff000016b81ffd0a01b10f1d8431cc05f603a20d01c303ff000001b401ff000b0001e8038c301a0c01c30e3c000401920001f20002aa1701ed03ff029c0d01c2200100000b00070000060d04060d01c20297048002cd0398400501b902e31701ab03b104800501b912060408051f120701ad0b0602200002000701ad33c3,0x9f02d2019f01b20a01c80199019904800282048002820601c70909132013200601c70207060c2016020620070c160c01c520130e090906200e091309060c01c5018101f601d103cb03ff01ab018201d2048001f503cc01ac0c01c50301ae000017460306ee08078104ac11ad40800d01c30100000003001d000705200c0c01c3,0x1d9033f0000240d01da01b75001e0502e01ce01e001ce5f03ff01a601a66c0d01da05048006005303ff540000018f0190000c01da200000051f060000090a000b01da17030d0a2002170d20030a020c01d92013140e1a0c20141a130e0c0c01d904807c10222a019303ff0f297b2101940c01d96a01e802d203ff01e8038701,0x1ff6e000901de2430443302fe0480244402fe303304800c01dd01aa741703d82003ff01a9181f7303d704800c01dd282103ff03894602c72704804522038a02c80c01dd0280048001ff00018503ff018600007d7e000c01dc090d020420120902200d04120c01db130010001f05140f200000060c01db03ff2c6b2c0d01d96b,0x4080b030b100901ea0910061f1011010601020a01e60909100610060601e50910061f1011010601040a01e4050501200503040104020a01e20610050c10200d050d1c0a01e26c018a1303ff018a038d141314580a01e001de02af02eb048002af01f86a02eb6a01f00a01de180c13150c1f0313031e0a01de4802800047006d,0xd0d1e1f0a091c0a1b0807011b0303030708061501f007a618fb21f43fff08ea14c8019417e207e60284730fb911871fa10220e505c601f506fd02f302d21501f014019401a501c1019401c602d901a502d904800a01ee0102000200010102000901ec01100d201009070d07140a01ec200d11000d080811080a0a01ec04030e,0x2b01a67a1501f213040f0f000f1b08131f120d050401060104011a181501f21229362f160c4c521c2d4d6d290701ab632203ff018b018903ae1501f1100115155f100f03018f2501b17e0f122f1601ae03fd7c03df04801501f001ca051c02ea03ff145d1103ae072303a573029501dd4d019101cf02df01c801e21501f0090a,0x2c41501f20602080100000709110e1b0b021e200106040008081501f202b501be75028602a31d02ca01f3544b3a1103ff03946b2f5c2c1c13081501f2048001c702b8028401db28019301fc6801bf01b502f502bb0b02c701cb48018301cd0282341501f24b6701b302971a01ff1d22040480039b6402bb51038f02a002851a,0x2b0030305f01a3028103f503c035039e01b301ea03ff01ec029302a607029e1501f30cc62bcf1f8b118b2ef33fff01db2eb82cde1ad20ffe2ad011f639a327ad0fc701e00de509e407d102941501f3060b0301201e0008080c1b11021915090205140d061501f3040102103b2b29214b1e1d000d1f2d029b01c103dd048001bb,0xc81501f5030401020500090a000201081219021f1e1101f402800599079806f871068503f504ae08a31cb20795159b01e001ec0b2eed23fc0af23fff1bca24b61501f401a61c018a0183030188018201a902ac36124703ff029301eb3a132543083a1501f4130909020807021a170d020c171f080302020102001501f45e018b,0x3f04800301f703ff03d8260301f703040201020104030005060204030f101f140b201401f52d35646e01a839018b7c0e01c2048002bd6101902d01d901ab2d02e703cd661501f50d0e000d0901010306010f0e030f141014031d1f021501f503e401b702ab40276803fe01b502c502a1029d03018237490f03c703b83703ff03,0xc1f1a0702b0141217072005040702b003ae03ff03a3039801ab03100702b01f1e020302af201d130e0402a6191f1003029c01b4028001dd7c04029a7802b109533b03ff02f4070298130d1f1c0402941f141e0302911c200603029101b70e01ff01d404028e2303c703ff03da04028202dd01f604800301ff0f0e040301fd15,0x20004060a1012090c03a6028a04800b01d101fa26070b1904800801ae02c602f53802954c090a0b0402030510050d20090a1f1e190209200607090a1f0104040e020707051a000b1f11020705060207030d1f0c0c08043702a66e03ff2802c901d407031f1800040a160207031f14030202140207010102000302bd09150605,0x40f1a5e02ad0c0284048002f201fc071703ef048003920d0c039601b407170303bc0001f703ce03fb04800715019e36ab0e1dbd40802de614da07151f0f02000415048002b003018e592b1d2408121f0000000000000102091214bd0dd12ac510953fff16fb1aae10c730b2091008a932f903ed11c2408023d4209e070d1f00,0xa601ed02aa1020042700026c250480071f021f0101111e04071f030002030d1f1008081e250bf20e0bb010d714a34080071d622281153fff1d801dc022ce071d3fff218a08f80d921bd21fb008ae071d13a6088902f81ade408016a306bc071d0201c50181048001857502ca02d10180091c1409010a020100080a200b180009,0x3b018501f303ff03aa2e02fe5d356b05018410240116021f0000010301031300020102001022020001200000000000050d020a0d204d18a601b536ce030bbd04f309d03fff0c9018ab10e9018d018b088b03cc10200301c20b03b4005b274e03ff6001c1018507073f1c102002b701e03901c51e240321019e04803803eb1201,0xccf269d0eaf01ae06f50ca82fb80acb04940ae721ba4080028311ed03a1228c102605200a0d020a0a0106081d120009030c10260e06931908a0050a9401d101a40f8107bb071cff28d03fff18b418d01024030004000600000703000d141f0c0c0f244d03a00a01d503019103ff30203102a926143d300410240202a90303e5,0x1ea03ff0e0c5b01862b06092c3fff19ea0cb0028c07b81d9003ae072b05c928c6690ebb3fff1fc309a2072b1a182002001a040729200000000201000400092806020000020703000d021f0c0c0d2602e302b303fc03bf408022018a0199058204867709ce031a9c3de40ca6102615101f060000010003010607020a010e1026,0x4000120062f07060201072004072f01e00196463fff10ac0a07a6072f05050308200800072f03bc0ef62e03d108ad1f813fff17a214d6092e0d0904020e11081120092e050001031f10010710092e020a030d1f0b02072d247e297e5501fd03ff01b401fe092c01031f0401050202082c02048002904f243954510e092c1a,0xe61da508d906b401b02dac02dc13d61583408002e313e7068929ea103202d321eb08e922960d9d0cf913b51cc101ab278f2492408005b80beb5616f8103206000100021f010503010f0d1b0e060f3040800707d101be0ab801d302e576630595250aef01aa21ec1bc02f9010300101021f000002150200060400000402103001,0x3204000a0002010420050103000502040f322007000100200e0102020804080c1c06103225f917e504049a57408016e206b83d520a8806a912e60edd328b09cc10323101fe0c7106744603ff1e4901cb3e0d1f0f2a103220051e0406030d0105110911000e1d2010320b1c17020f0003020100180f04160420103201c025e612,0xc30e03ff000003eb02b14b03e001154702de320d01c301fe2d00007601a403ff2e57071138080d01c3091f020e0401a8642a01ff6a0401a72c9026853fff14d00401a61f0202019f01f5048002019d03ff1e0201910d200203018d3fff058e026901000000040800000006001f0001040f3202000000000b03000d021f0e0c0d,0xaa03ff01c502a501b20c01db200d040507001f03080e06000c01db0820050d0208080502200d080c01db742d03c52d02b601b203c501b203ff01b91b1b7e0d01da200701090f091f0210080a0a0c01d9020c0b1f0618020b060c1f180c01d901ca000003ff03be041f005a01ae36040c01c30c00001f1c000100060a04000c01,0x201101030d030d06140f0d070604021501f1080703080c2005040404080c0303000300010201021501f102010006030908020203041e1f010100000101021401f0150412000307120505050a032016070301050102001501f00918071100120411030a2003050d06010c000a05021501f003a001c503aa02a503ff01b203a003,0x1c001873801e62901bc02de03f30195018803ff02f740019d5d7f01b6361501f205020801050400120e0d0f0302020804201d0c1b021501f10b07010007000a09091f1e0c040c070d12060703081501f106d80f93690b810e8c03ab03af03d0049f04b204fd04d626d340800ae4189a3c0b0eaf4004c81501f1191402040410,0x8050d130a07020518121501f301ba029f654e247202d548028b085d5502d401ac048001b601ad08180284029c1501f325ce22cd03820fda109d43178313be03c77907bc06c01cea3fff239512df09fc08e313920e9f04f01501f34703b703ff01a0594802fa1b02de03b22a03dc04303433018b01bf757e0a1501f301957223,0x8a03d702a07f039e03a559048003906202ac01da2501b3019801d2371806121501f501b4713f01d302ac03ff77502801b63301ea07483f7c3646221d401501f528663d591c3e15533e02d7290382003c3b45182c03ff029e01e21501f405010702030001070910030a0000001010201411021501f3030005030602061f190710,0xd41191a87df1ae0501b305ddff2391f81592f313dd840dff860501b301d7dffeff4393f7980194cc87e50cefc4f65083bc8e0501b203caa475da9679a4ba0fea9e0185c4b60501b209fbb012f2a908f6f726e5a013f2f60501b228d231cf3fff2ef804029a09be05bc11ed0a9f40800b8708880702981f0c010404029602cc01,0x1dcaca5ddfee9739eaf4d60501b719a4a507a5c11fe1c9689c18bc880501b70181c5d9d703faf7fc0185c0d1d365a1daa361a6e2aa0501b6558f8fcb6a9bf1eb158ce2a05ba3a7fc0ef8c9f00501b60b9a840ecbab19e5ae11e5b320b0e00501b643ac85f321bfadaf2f89ad8050f685c60dc9ffd20501b36ce0861589da68e7,0xe879beee14e0fc018eb7d60501cd1da3e55192dc2a8dd344a8ee2785880501cd56aae8a911f8ade168a3968b6c8ba2e25a92f5800501cc4783d8fc3186a29115fdb6e83caea9c20ba887b00501cc0388dc77afea7ab8c616a1aa018dd1940501cc609bcbbf7599b3fc4ff4f8be3af7908225a4bbbe0501b723f4f9c43a88bfa0,0x8c0501cf63ae9612c8ec5fc2fe0eddd4728bea0501cf0ad4c536eef220839921c09e16ebd80501cf019285b09901c993b20190bc9ce770ec94e672b5a8980501ce11adf44ce7985e958c1fe8b86ccfd00501ce29d1d428e3b76e9c308eee07abb60501ce29a7beaf228bb2bb24d8d8e82bf4e4de02cda6ac0501cd79d6da14f8,0x11ecf8fe589bc38218cdb29a0501d109cdd27dfcb0688ea10ca0be15ee8e0501d11ecff80bbcd4198ace05f7ac24c7a40501d13ebdd8ef1886b2b426b7a6bb01dbd7f116aadac20501d00daea0198d8e26bbae37dbe850e8f60501d004829c1fc4fd1bc2e11fe9f024f20501d03eff9def23a3ef872ef8c0944ad3eefc0bd4d1,0xc425d5b1ae0f93b8f37584fee534e8eaa40501d35fedf501afe58c67a29e17ab8a48c2ec0501d324e78f08c4812dd0c125af258cc00501d377a2eff905d7adb27cfa9dab39c4fd9133edcfe00501d21898c5c523ecd58b0bd48fc81c98c9d807d48bb40501d211bae0199fa52ada8639949152b3b80501d23fce90e706e0b99c,0x2998e38805fbb5c45bc5a099239dadc60501d508f1c99d11c3c4a40dbf87dc04ed8cd60484bcc80501d5269dc703f8c629a7d50782d12da09a0501d57d86a0931b9dcc8c0198a3ec9f2da781f31289b5e80501d416f296db1faeed8d08bcd6b214a38f9c0b8bddf40501d403dda807b29d0b8fc62392ef2ac58e0501d4409c94,0x89adafeb018cfaa0a40501d73dedb4eb3ac9bce74eb9ac8b29fdc5c813efefa40501d73baaafe137a6e3b41e93b6b0229782e01993ad840501d71acbd0f93087d7dc4ad3a8d551afdcbb21a884e20501d63a94a5ac0bddb4d22eb6f0da2a99a4eb1ebbf09a0501d662d2bd0188d2c926808c13b7d1019c8a9c0501d638a7f2d4,0xff09dc01da03fb0bb316ec0cb309e2090c535403ff053e01940c070b021f0006120c02070b018d7a2e048042053c070b03ff6c01a44246019e1407072c03ff1a03b06e01e80c07070402e903812003ff03d45d7008062d4080573de711b02dc50290070501e504800382018502a7029a20070103ccf0b73cd7f6e850a2a9bb01,0xb03fff2ae233811de009c41c09162df13906cb01c408f604a809a809c0408009165b01e404018703ff17020713330480441a01b603b901e8070f1a0f1f0b04010102080e1f0a0a030d4080058330f914fe1ab233b01acc070d0b1f040606020e070d1f0e0f02081402070d0101b903ff2e02fe01b502bd019801a0090c029f3f,0x2003000000000007000900010902102401200401000d0520010311080207020010220203be0002a20201ed4080028e0383048318e50b8001bb16950ab70fc610200120002f285d0480071f712203ff161e2e06071f03c71180028a40802eed018908ba071f01080220170004071f0203ff3c0395187a01985b3a091e6c18df3f,0xa010306f02f03a03ff02b701ad1a072d01100213140f20072b1f0200010808020800092a5102e840048003ad018f14072948270f0c02de131f10681e39140546048001be102603836403ff4735045a04720f01b4211601bd2001e210260601000403162003081b0d0e0009040010260200200708010c030b010101040d260600,0x2d01a853020280012e0c01d90300020000100210200004041a0d01c44c018c000002a202ca048002ac02816e01be0392320d01c3201f1518110c0f080801ac1f06025d1bd521b740802da5099727fa0e9f049515ea108e2dba0dac01e5308d06d214d410323819952f01be0c19981fc908cf3fff05b51cd403e0118d02c83004,0x4021501f001150e02051f060c030608010c0e030602090606001501f02009150009040815080e0a01ea090a200f1f100601e344019501cb03ff01d101a44401cb01d1019503ff01a40c01dd3103ff03e303ff02826403e3645703b72b2b038e0d01dc314e03d340018a03ff3203d401894d3f04800c01db01a701ff540201,0x6502fa02936528018f019401f4038702a501da03ff7a10018901ba01e303a02502ed02c81501f516182f384c1303bd3b03fa01bc048002c3019908019201f201985a01dc3401a81501f50193029a01886b620903ed01a802c552028501b3271a0f03e504801a2301be019c1501f3140c0c1f0c030f0909100102020805060d05,0x9c10019003da0fa94080070701a709ab02d8079e3fff14ba098a070704041f0600060207070825400e3801e303ff03d208060103200302b50103200302b303d0089520800302a91f08120804029c03ff32317004029a1c081f0000000207029203ff01b8260301fc060301191f060106030a06020104010001040202001501f5,0x1102020a050720060f0200001f060014070d050e1f04040a06070d048003e001f2181803901c070d1fff0a841282059e0bb410ac09aa070d2508b33fff099c3fea199d33d506b531ec090c0405048001fe03ca02a84003a301ba090c0303ff2501bf2502d04d2e2c090c061a05000920110208090c060e1f06070306070b2304,0x5f811c322a6071702201017030f031808161f040101000a01070209160415010220011e0715011c031f040012071501451d02b82301ed03ff0298720914120d1f14070c0607140f0a13071f1f0809040914048002cb02a947477d06071301031f0d0b130212081201ed069208a73fff369e02f910ee07110913171117200a07,0x140d0610246e04b82c07e30bf13fff2f8e04a82fe408ed07b60c9324eb168d24119c10220f0e05000d01050204080e20020b080410200e05081704080d030504000c03031920102019591703ff02f27622071d51132d1f01d50385019b0480081c030700021f120a07170a01930c02b301e02c0480071702f40a91078e4080,0xe1f07090404061220080b10061030160f0320042f08200a03050c00072f392d0804802d0a6a430e092e01af15540ee7128e0ab14080072d02030a151f0104072d09b6069401813fff0b8001db05fc03d403e2092c04030e0307200629050902037c04800383027c47717f02fe028d60018810240702000f0e0000000509021f,0x110a100501c01120131a040501b9010900001f0e140701ad048067038b01b20401a801ff7000220401a7191f09060401a6051002019f1f1a02019e1f020201951e200201930f0e0201911f131a03018c1f051803018b4b0d0621062a0c0a0480019d003701907125401032030002200310180f07170601050103081032180412,0x200601e71f1f04800e04800e0601e103db0803c00480029d5a03db03c0029d0804805a0c01db02bb0b028c0403ff6d02bc028b04800c036e0c01db351003ff2b03947f36048003930f2c01800c01d90909201020100601c703a42c03a30002e52b02e6000003ff0480000c01c40a000001040036003722018904800c01c31f04,0x3b4836018b41425204800f7f7d018d54581501f002020106030003040407030406200007070706061401f00fbe02be08c304d20dd20ae919c9088e09a106b20dcb01a640803ab12405ae05fe068605ea20018c1501f0019901aa01df01e903e803ff019e019303c201a203b978790f03b13b4947018372681501f01615091f0a,0xa0e1f1002060005050c1501f10702001f02060509010008081f0609141210190d061501f10f120b071d13020d0100091f01060a10050a1a03181501f16502a638039c048002b31801e90177028d07134a65019c7e2c4b7d021501f1130d280d04050e013126634f003e1001ea03da028c03ff019b321501f00e22261f583105,0x2d4028b481501f30301010103020100000101110b1d200b141101f264187c17080f018d018f029f01ec03b501cb2c03d40480295c320178761501f20b06071e1f01020301040b071a1504080700030c081501f23f671130281f01b4028301ef019a02ac08355203ff02a101845e02c810281501f1010005030407040b0b1408,0xc081401f401d951018702ef0480018f01e80401e20e01c301b83001ba0189634024000f121501f41c048003e30b46390381038b0a02cd01d8765f0b53028f2001f013019301a81501f40702050302010a1f15040a0e091119080a120404081501f3019c2201bc01a301bf02e301aa01832403b34b03ff4c019b4d03ce039934,0x37096f66183047028701f803fd02c001bf04801501f5131a0305080d201f00160e080809020b07030804041501f502be01d16b03e51a03ff5d4e106a01b44901f201af4101a4019a0c48014a1501f510293a38072f1f224101e43901a90e0e0002f502a05803ff01dc02a41501f4090a0b010e0006051f160a02140f0c050513,0xff01c05d1e1801cc1a07033fff21dc09b9039204b426f405fc070112200d040402ae028001e301da03029d1003a903ff028a04029c0f90269d01a50acd07cf3fff2ec807029801c8039741029b4303ff02fe07029203ff03d61e030289011b1f1e04028201131f1c0402800c200f060402801f1e020301f70f3948140f26154c,0x93088001c73fff1db6058f08dc071103ff01a20a0b3f01c61607110902ec02ce018f0402a3039e03ff01ce09101f0e0202040f05a505d602df3fff07e602ba1ccc070d14162003071204070b1f080003011e0d1f16090a1f1c0802011a040709068407be0cb20fbf3fff0b8706ba0709018101e302b33fff2805e20cc8070303,0x31606061d03ff01ae04200c01c418071d0120071a0803090400091c0504010401000001010304200000040f1a03ff01c2240943641e071903ff0101952c40100007173fff118c03de14ea19d612cf07fe36e00bbc091620060100000a03010209142c02e403e7018903ff03a97e53019209140f04800101f97103db7a071301,0x3c01801701e20a102003ff01da015f5920142d091a01c801cb384a110192102001ad4a7101fa01842b79333e01ae018e0480003b018a4a10200904071008010703040a0820000308041020031a020d1f170c071f030002030f1f1008081e1f16040c06000000081e0950050f01e9018f0480071d0219002001140a071d13011f,0x1f0a0c0f2403dc0199434a07190b293d6d01bd0392114d028f04801024020006001c1f000e0307051e0607040f2203f2069501af08fe02d03ff93fff0590580c90049f28ad13ad3087128f229e10220114021f01010000020e0d060407020410220200000200020106051f0d04060d200202ff01018d03311b2501d203ff03e2,0x10b011f020810260bbe14a1408015b901880db6199a048b1c0cef099e17aa0183038f04c308bc102603ff02ec5e01a25c090301b702145d02f809456f01ca1026191c077a11048001d11e4f029f1c390c28000a10260fc711d01e159b390bc105da408003c018d904c903b4018b07d835301026010006001405040c05000f03,0xe092c010406062010070204092c0e0a1f06050a02072b61018c347303ff630a072b041f00070b1a00072b1f080201010a0207292e61093003ff4a2a0729180a0903ff2b114807290100000100010120050003000103020f260bf810d2019e038421e05e01f80608862c11d0583d05b640801a98102601010002000006040301,0x5eb6609c45e02f7019f08a0103223040211715825163b019f0903ff42085f24103005010604020f0806200107081b010a0f3006001f0c0306062f041f020f171e06072f0f8436e46e19d009d72ee13fff04dc13f2092e081c000c03171f020a092e03ff642e032d018e18072d0614000c05111f0a14092c2002030008031204,0x40a1f0404010304000d01c37001aa04800a1201be180701ad03ff090003180334543a0901ac01e00b03ff01e20401a71d1b20035a04806502280002ca4e346301a2013e3e039a01940a103216ff3d8e07a2059a33bb12cb328f06a406e218d64c12d50ee527dc408028e6103201fc01c501da2ebb36048d02e340800583,0x8002be01942e3d5303841501f10404030208030d0605040504201b000200060201021501f002bb01ce03ff37039a038d019839029e018c03fd01c46d018a02e77c01fb3c5f4601881501f002cf02e402d00003ff02e304800000393a000c01d806120f1f0614060f06121f140c01c513170c0e0b1f140b0c180d200c01c51c07,0x8202c66c019201fe1501f301c701fe365d322b3c01b37735376d01e704800298461d280d54461501f31e001e271e0901a874029a018b44473601c001f44203ff03bd01f701fa021501f202d102e00e01c401bd0802af7d03ad0299048001e601ac2c01d8018e01870614263a1501f2334b4f79403f753502a34414237e02cb04,0xc06093ce67dc9020a3820180b6d00501b222ff902ad6bb07d7ab3ef9ce14a3920501b203ff01cd4d01920402ae080f1f0e04029a3fff0ccd058d0cd604029a19c140801cd2098f1911a302a20702980c07030600060710050c010e041f1c0409100a030e1501f5751101871d1e025603ff03a936019401ca7d01dd02db01c401,0xbb7db3c4f51084c548cadce834e8e88e0501b633c8e48224d2d581589bb98202aec8ef27819df00501b629edb08b06bbc79914bd8bc637eef4b60e81c4aa0501b361af860cbfc860c4ae0bd4f06d83f60501b302aefc27b2f0198bc10bf8b20ea7b00501b301e4c295e922d0b2f201c1f1e2f757c0f09e7a91a3900501b207c8,0xfa24d8eee40b99b9ca0501cc449375d9e27595ce1bb08a019189ec0501cc5cfed0d50185e0b7ca5fa0f5d836bf8ee426bfc1f20501b73eaceb8e2e83ce8e21f7dd984ab8dc830c8bf0f60501b70ddee1b104f2cca817b2d9810ec6c3f71ca5a5aa0501b73a9de7cf0dafdc8047cdc3d101f9daf1b501ecab95b60501b67dc3c9,0x4ae19058a0f2219eca6bffda0501ce1db5a81efbbd01c693269cce07a1920501ce0ba8fafb06c8c0db08cfe0880db09aa802879fac0501cd74caac1ce98c6d87ea15a6c80189f0f40501cd16fdeb5fc9d83ae9a53bde9e24e0b40501cd01a0e5bfa533badc01a0b284c96beed8e06ca293ba0501cc1ce6939419bfb59903a6dd,0xbb82c60501d0109ede4e9f885ebde406b38454d28a0501d013fbe81ebddb0ac1f33df1d21fb3f60501d021bfa1f71dd0dd971e81d4ae21f0998c30f7960501cf53f7e60a9f9c579fb60dc6ec61bed20501cf0fe5a12987c013c19525abcc15c6aa0501cf01a7a0d1a107a4988a019ffcb9976ac3a4c871e7bcd20501ce0dbfe2,0xd1ed9e0501d253e3f3a417d3a5883c90ce9a3bbe878f23eae2880501d20bc6e1e522bcb4eb16f5d38608daecec19e1c8800501d22ffaa5bd07b3cead10cfeade3996c1ee099c9cb00501d14ccce402b2bf62d9f813dad460a7b80501d10c87cc65e4ce3987a120d5de2cddaa0501d132e5a69313a9fce61fbba9ad079185e01a,0xd0a48b2c8ae9bf05bac5b418ead8ba13a091840501d40cbdf20887df14c5d21993eb219bca0501d42da3d98714e6d0982e9fe5b315e2dcc34386b5ce0501d326fda0d40be4d1cb10acdfe12bc5aee904c88e960501d30592ffcc1e96c8c217cc97ac0bddb0df06cab1940501d36385d68d14a4949277a9ea9f01a4f681af0190,0x13a0b9e22cfae7fe0501d62cecfbcf0af6cf8121f6accd04a58bb606d1c3ce0501d608dfa1a839a6e6fe2f81d2cc1384b5d90aa594b20501d50795cb82038eeaee1ac2af9724e6e5871dd19a860501d50ac0aea103e6ccc8028febdf04c9f5fa05f6b8a80501d575f7a1ed2fb0959c01a5a7b78974f3efe345c3daca0501d426,0x11040a040502111320090c1f080e05011202070507ebd78032b3b4dc54fc9bc9018f9ba7a50187afd0a60501d755edf49144d9d9c361ebe2af38dbeba81d9288ea0501d73ca7d98540e6e6d021cacef21d8bc1aa1f9c97dc0501d70ad2c0881ca1b6cc11cef6c301a0a0fbf50183ffc5aa0501d60df4bec1409ba1df32a6e3a0,0x2b04048002996a018f0f01c37400092a150113001306201410121106150a040f201512160104200407191a200b02020006171f0102070602060008161f0c03020a100207150bbb1cca3010fb3fff03831a07130201a00002cf028201cd048007110b000e041f050f1a0a0910032004020c1b0e070f1e04040202080c1020090c,0x2019006100403018904ff03a40d9c01a108eb0bd71e8f0780028017dd0aa23fff6707a00f9c01a610322d1d2b01e41c0480029c01d00d018201a902af095b08381032029b3001b71401d402e601c001984803e95a03ff0d01b402c816103008200607080a04072f06b029c71b8a3fff2fec13fa02d6072d05061f0204060007,0xee01f2019c03ab0f0f03980d01da14041e191f18141e1f0419180c01c509b611bc000024aa299c408025ba209d0dd417de32a806aa0d01c3030c930707f53fff11981fe60701ad02a14c03ff0212620c0701ad3fff1f069a02970fa603b405f00ffc07820901ac02ac01cd03ff028e0401a80e20000c0401a67f760201a00520,0xe000302021501f402ce0185463f01a4028f01f101c64f7575018603bf048001e2703d0101ad576c1501f1192f1b23301e304802a20193019c1343492a03ca01dd02b503ff40741501f01919200620060601e703ff01870004800001c5018801c6000901e2222e2d03ff2e7b0e2d0e700a01e002ad01ef01ee01ef03ff01f201,0xbf804b0089a0402b204050219001f120702aa03c304801e03029b03ff02aa060302970409400302830304000102000607010302000001050e15140b201401f507140b120d200207040101000504020301010001021501f50202010404011b03200c201309000a100a060e040a1501f50e08060f16050d09031110020d121f0d,0x80070f1c0d0503ff600d02c2070d56039c6b0401a90480029f3072090c5401dc03ff56754b62070b03ff02ce6f028402ae029a0007090949163a03ff01a44807073fff1bae07a07813f52ab011a706cc08061903b70183420c04802a07031f40800af724f404c733c335e92af0080001ff2e16220402b401151f1a0402b23fff,0x3a1011b05762a0303080f1a010306201b001a071901040105071f0c1008180c200604041208071701a9023403e9048003b80615030114010d1f12080814028701a602bd018103ff03ff7401a94e0914131e2503ff039e0d6e0713013718048003e701c3019b5b01fa091204061d171f021c07104702e4049212fc0cd10f9f40,0x19c04080092c4c320703ff580d301e1e092c141b07011d13200102092c11191e16201a0a0729031b011e0b1e1605011320170705030a102204450b57093b02df0a01fc3f0302a90480039f01d001861020099609cd108314a7408009cd2386071f0105011f180802071d03a803d801c43038048052071d09019f024901800480,0x9d01bf6702ab01b803ff1402ec01bd01ee10320e03071806131f08000b010e03050d1410320648023802461a0803ff3a6f1f5401b501841e10302a8a15b92fa40df0408014bc27bc05a803f601d1760f8006fe05d001ca14ec103003c90480442701b0038b0298165a092e07112006080600072d3b9625be380f925f2fa725d7,0x1f0e0a0c1614040d01c310050b100401a601040201a12080018a0201944502801a0301891f0602553fff26d10401e901ec01e7179301a922552cb603931499089723f220d41033554500490703ff02a0353b0c3e772201af2d7e103202c003ff0193340289520405235202fc27038a2a01be2010325601ce01e002a901f32502,0x1a2048014038701cf04803701a2140c01d92008000202091f000107010a0c01d9018f252502d001bd03ff01902601be2602cf04800c01d9018104800182005d03ff5e000001eb01ec000c01d81010020602060601c7160003ff2102c2028315048002c1002202840c01c507100d1b1f09080e200f1c0a0c01c5151400000700,0x408070b01071516191d030c001f12101808061501f0040b101f040a000c04020007070f000f02000301021501f001011d201d200601ed5a5a03a6048003a604800601e70101200020000601e10202071f0d0802070d021f080c01dd1d001c2011061d1c110020060c01db1f020502000d050d00030000020d01da03873701cf,0x807c038403ad03e03303ab7f02ab2001a701887a0289038401ba0187317b5c201501f401f501e01505be06955719e70f8928f108dc0df5059b05eb1d8322ef0efd4080318220ec1fcf019e1501f202010403020004060201030501000905021f07071a1501f10100040a0c09030a08161e1f010e0c0f110e1709061501f10406,0x3ba040280227304800301fd01dd01e00301d301ad252b356227028101da4701fd02c401fa02b43903d703ff281501f51a1e355801d07939201a01e30c01ef01af02cf04807d631b019854441501f5140d051d021f050402060c031009030a0a000400041501f50720170104070720170201040308030203080600061501f504,0x396807030b0d1f1e0402b4200f03020402b40d1f00080402b21b8e1fca0fa320e93fff20cb17bc0702b01b4904800302af201d0d0a0402ac05000c001f01020702aa03ff01ae637404029c0b0110001f020007029862018d048003029702d95b03ff0392040296018601cb048003029501e503ff01ef038c0402902b02c503ff,0x1f080204060802071703160408201e0712140916020b04200e060007154603fd0a03d302fc048020071501b9018a03ff140d01ac22071310151109150e2009040912121b0f0d070d101f14090e0e0a2001010800070d0e082000000802070b0f0c0200002007160a090a11ec3fff06ae1ff60f8e1ae405d00707014a1b03ff50,0x101c9332d3401c2211003c53265530a3610241f0a20030d00000a00080e0904040006102005ae1a9f04fc408038c112aa0cfe071f1f0c0b02000e04071f021f04020e06010706091e074c001d01e501a10480071d1f080401020802071d1d0e05001f040202000016000204080f1a010601200004020c0601050d0005020f1a,0x121a000c01191f1414092c21e23caa08a904d728cf408025a41cdc01e6092c1f080200000c02072b6c34df05b6408004e226fc02dc07290f06200102040007290a1f121600181e060801101604010002102603ac028503ff01b11902ab01ce3741061d7c08646102ce1026051c051205021c1302171f12050504061026290480,0x320543019e572e23180480313820721c018532161032088938ba0901fb5407f80c9c01de02f626892bc505e4408021cd2ba602801030120608000800000101080205011c1a20103006011f080308062f04843fff04fa0ba316da33b40ec2072f1f06060615010f101c092e1f020702061004072d01c203ff30516203b462072d,0x84160d01c30d0d10035a02a414020f1402b402883e048001a72c1702ed317802b6103212a203956305e604ec408004b606da18f12bae0ed17610801a821edd0fee103203ff01d00542205e019610019c2401f901ab1103b302fd5410320616000200001f0604060b030b0004021032081700180009110202020a1d100b012010,0x3cf02d002bb141901bc01a21501f20e0e0b0e0220190603070d0a09000506000200001401f2010103070405020b150a08080c1f180a08060107161501f1190b041f1d070304031304001e12070d01020912101501f006170120020d0601090900010e1201120101060a041501f004804d0000018201a203f501a003a7173301,0xe1501f301a901da305934230f01b701c53569019d01bb048002c46c3d2e784c01c41501f3029d03029f01da02a604801501a2018c02837502f901018d018d500c5a01d20101d01501f323061d3c370401a5710297705b163501d7028d5f048003a0028601dd281501f201db1f01fb02f301e4018f300836048003f70802df6f,0x2c028303c10d03b57f02ff04801a01f1028c02a41f02c61501f52c028402ad01e0029f04800f01f702880199018e02a701f601955f5c1644467701c01501f54403b103f401f10701fa4c014e03ab0480532c764b02a61802bd02f50282741501f401c701e01a01c501943160610101c401bf060480029701e801880183041e0f,0xfebf06cee9a1094a67cda8a0501b305d5922babc41da5b508b0fc0e868e0501b301e5fbfaf31fa8b99c01c6d3c1d76398ebea0182c1a5840501b209a2d671a4d47ac7aa23bb860194dfda0501b2298e962f9ae3068ccd4592a415f7be0501b203ae208002ff168e0402b436d22dfd3fff2af204029a651c48018f5601e501d8,0xb2f801b4abc80501b706cbdd8b05bad7920d86fff50bf5f9f912c1d7880501b734b684d30cea858041a089d3028ba3dcc101feb9d7c20501b67f90ddd70180d8eed101c890fc4896f1e438c1fcee0501b633e1a7c822e59fb756c6c7800b90f222da8ec60501b61fcbf7e90aa8950bdec6b02ba096840bd49e9a0501b36cc5e4,0xa9b3960501cd0bd9ab389fd234b7fb0fc18003e7d40501cd01a6e6a0c103cbc9ca01a39ad6f76ebebafa728a84c40501cc0ba6e49c0aaed8ef788bac0ec186ee0492adfe0501cc04bca4768f807acba41ec2f80194d1fa0501cc59b0bbd70188c0cb8e65dac8ae36cab8fa22e682e00501b74bc0dec12cf4e3ab2ea98ef34a8c,0x97db06fcec9005b6d0fc0501cf59bac60196f659c1c8019df85ad8be0501cf01abe0aba30a81819e01a1dfaa8569f9e7bc73fae8da0501ce73e96accfc69d9920fe9ea7ab6e60501ce22c9861ea28f04a6f62f89c610e7b60501ce0eb6d2ef01f2abe107c3ffc41488a6d205d1d3e40501cd018bc98c56c7c452ebd21dea8801,0xad88b007bf9791079393f205edf19e0501d12ab3cc028c9e36f1ca0eca9a38fde80501d13980f7f913ccc8da25b4af9f03ffe4c217ccad9c0501d00cd18c31a79c3df8a820f1da5298f60501d009aaa819e7c910bda125ab820bc3b80501d015c8ded30f98ebad12a4b29418d4a5ba038bc6e60501cf01c69b9309cce8d80496,0xa79abe0501d304c7909c0fe088ae058ca1b20f9af7970ad3e6fa0501d35fd8f68f12d0dec272a9d4d101b4cf8fa301a1feb0e20501d25dd6ce9c1ce6acba40f0a1e43beedbf51f88afbc0501d2088ab89b1d91c3f115878bd807b692e615dbb18e0501d228c4a4bd10f3eddb12e288ee2ab2bfd001ee9b920501d101a5a2d50d,0xd506dae6ed6fbbbc79b3e104f1f7d201e8ef9e0501d573a9ea9b2ff1c3e801a39bae830184d2838554e0bf9e0501d423b7cfe327a3ba9703ebeab216c9ba9610da80820501d40bf89c08a3d1149bee148df31cb1c60501d42e8ff6dd04d2bda022cbcaa506f1ef98279e87c60501d310f6ccd814abc09518d2dad3159de79504,0xac1e809dbc21acb3ee0501d70cb0f0a018ead1b20cb9e19301aaf6c8ab01928bf6fa0501d6139fac8f4690afbb32f183ac1889b9ca2e86f5f20501d6229294d706e2f0911bafa4c502aabed804b8b1bc0501d60183f58339a3f3f635df9ad202c0e49f03c4d9a20501d503e4bfc908e6b5b20bc8ab9d10caa18314aee0ce0501,0x80071102082006081404070d0901f40128048003c7660709083fff1d018e0acd0c8c03ca03f605a409080286039a67018201e404804007070503f000039e1803ff0182070304d699ec2ec2b4ce5bb7c9bb018ed097f30189f9fe8a0501d75af8dae749d6b7cb64e582a13fea90921b8ecad60501d73facd1a944b9819a238ccd,0xf0a151104092e0c1303051f1600072d17061f030300060008000c01020b020e1026732801843b0c15150601a603804e01de0503ff09019a10240615010c051f03040102100702010200102407021f02020200071f1f0001020a06020600091e020002000520061702ef03330c48224a4c048009160b22e312289e22db178e40,0x2df03ff7c02bc09020104805702a823039b03ad02d8080003151f100402ae05000501080518200709030c080e05060d081d0e121501f4173c24028f01ef03ff1d021b1234485e57044e07480720181501f304000c200000040c04120a01c60714010e04020113181b1108001f100010326d774503ff5901ca14072f1e1f070a,0x1f0b0802060006080209145c02f64701d004804102e3018b02d8091204041f010308060f060c0414021920070d20101c1204190c070c3fff04d435041305aa01d502e401b4090c010d00050f0e20070b25029f029602f5048001b66e0709010400040d1f1e07060b051f000801040706030301092002060705022a2802c6018d,0xf06080c247f600201ef02a40d10054501a15d03ff0b028001cf541022028301d0530e01e7276328347e01e004802001b1784a10200300120b0120061f27048010166602a51e3b18091e1303ff1204713101e801bc585b03f64934019d018e0f1a041c01c30480464b01c2029134091601be02c601c203b001eb03ff03960715,0x2501ac018503ff4703ec0801ac2005170c0401a8091f09160401a70f020201a02102800201963f3a02019103ff6502f603018b693f136b0601d601bb510191320401bb5903ff6c01be10320402001f0200050400092e0e0309000520030b10092c050817060020062b2d12165501dd03ff028001c4082a082017000803070718,0xa01e01d018f1e0003ff0190048000006768000c01dc01e11301e20004801403ff000002e102e2000c01da0c0001ba048000164201ba4202c80a01c61a02190015011600001f20000c01c4408003ee000005b80798189d0aa202fa02d604be0b9e01ea0d01c303ff02df02e53d130393160701ad19180c0d0e04200701ad3d27,0x3028d1f1e020302891f160003028803ff03c678030285019c01ed04800302831f10020301fc01040400030102030e03090000001712061f0e121401f403050b11020f010200201906130517120f02010a081501f202100b0a031802030f0819140d0c0c1f0d120501181501f11f201d151e160601e10608011f081702010206,0x9182b2203ff0409171c071703ff01c23e018a038202dc7f01cc01c80916019603ff0302da03e002cc1007151f0704040e06041c02090a1611040d1f030407090b011f06020400070713200701011e0607030d0a1f02040c0207010405100302ad08130005031f180702980f1e101f04090607029203b20480700302910e1002,0x1a02d203ff01c420071f03ff018a3b2101a102d82c071d287504805101eb3701cc7754091c42770801cb240480038c1301b40292000b22038d01e60f1a02090120000002010600080b0005020f1a6504801101da1601d81c22063303a16f0c03040f1a1aa23fff15ce1dc830a42e94038c071901c304803a01b75e6b147901ae,0x70b031f140d0407290480322f0a111b384a400928516604018e3501e402af019e2502cb03ff01eb7d02c47c461026131b1f0a0a1c1706050b201806100f0e10260f0e1412031e2013060702080206030610260a05041f02140a050708060810060306102203cf035c01ae08150502074c029e0480018e301501bc10221301c9,0x6020b0d17002011140410302016110a0005051e02181a0304121e14103004011f04050c062f2009070509180a090e092e03ff024f070201e42e072d132002030d06020f14092c100e05040a20060c00092c0e1f070e101a06072b010c0304200906072b07e94080059418810cbe1fbb6114a714dc092a041f000a121c060729,0xf2071a110806060c1f040900190613030b06041201f003ff363c01d27e01dd02ba0701ad01a344051b1503a35043048003d901ac4902ad02ed02a678103203ef02a205bd408002a406d71983038c10a409da22fb2fb1019713ad20990a88103203ff03a2150186495801d801f1018b018b161b6e01ba2d421032071e00020204,0xc13200013140f0613180d09020306000f101501f5020f120d000e0204011f1c04060c0710030b19100a1501f40c0d010c07020304000d0a031f120d0908010200021501f301a50b01b102b901c6732a1b0e048003db2402dd6d03c9038e02e52801018c018a1501f20b180c0711191720080602080506000504000102001501,0xa9acc3f98ca0501b31682843bc8aa19a8b30c9df2229ff60501b301e6e9fa911fa3c59c01c7c6b4f566f6e79201869aacb00501b26fe3c60197998d27b5c701b592dc1df9ce0501b20df2e630c89a3ebb822099b250e1cc0501b2192a0f01018e01913c427d02a30802ad018702f704804f01b16201cc2401a81501f50e0e1b,0x1b703ccfbf103b7adc207a1f3d1078ca5a10ad9a1940501b732d9a1cd0cda818a3fb3a2d70290b48ca70283da8b9e0501b67fb8c0f7018286f2b502ceb1c04899d68e39ed9caa0501b632e6deae219f87a35485e5d249e8ec20d59eb80501b618c88ee10180fe8606a6e9ca1feff6b007a7e7d00501b334fdfe15eed95587a4,0x4c82961be2e241fef611dfc25de1d80501cd01a8a09fb10582d7c201a39dc7f16efa8b8a73fce2cc0501cc04bfb4f803e3ba9f5bfad605eec69a028b8bfa0501cc038ec76797e264899a0ed3fe75ebe00501cc58d88db70188ed938467c6efb037b1e9e421a6a3d40501b74ff4cef52ddcab8d31efe6c14be193c20493bbb405,0xf20501cf5581c6098c8d5ca5a001e8b35399920501cf01acffe4f50addc88a01a2a29ceb6af3d9ec75d1a1f60501ce0194d8d87bd3a31985b401cbacd04fd9ae0501ce03888d4cd6ea49cedc0780b453d79e0501ce0beeccb1059ab6ef07fdbba20ed1d0e402e384b20501cd2ab0a701bfa09a018894ab61bc96378bee0501cd,0xc3da0501d102d8bbf635e5c6039ffaee7da4be03d5e0b60501d13be0d7cf128eb79229d2a0bd08c3f4a21ad2abb40501d019bea2079be4e007b5a38208a6850793beda0501d00fd89014e5f5058de52f88cc1aa2d60501d0109eff830d84c2c30dc5effe10e0acbe41adbc0501cf70f7c104fbf1d601d09ae3049cceb403abd6,0xec02a4eea406a1f6af059988c80501d35fb395bf1197acbc70cac1fd01b7d5becd01a6be92920501d261a7cafa1ed4bfd642d38ba23d81edd11eadadfc0501d204f6c7b112f8a4f90e81ddc804f4e2ee0e83c28e0501d2239af1fe1acf9ed018dbe1d721a7b58501f3bcf80501d105e2bbf90ef3e89e08a8a4c30cadffd406cb,0xdd09878ae00501d571ff87f7308eccf801a28dd4ef0188b9869558aab99e0501d420dacebb22a5bbfd01caedc215caa0ec0cdb9b920501d4368ff033f8b16a88a25ed2ef0192cba20501d422e9e2b50483cef013c3ab950ba2e8ae17c6fa880501d30894d1c00be992f911f1ec970e9daadf0688d99e0501d30188ede607bdf6,0x8e18b5b0c80bf7a6b701aed2cacb01969d9a840501d615cce4934981919d33b4ad8a19c78a9e2fba87800501d619ccd5a504d28ff714fac5ad01cad7c00387b8b80501d6069688cb3a9f9dd635c1c4de01b8afd604ddd8f80501d50ddcfccf01afded003e1d5f108cbc88e0591b4c20501d527bb81048696c40580f49b08dfcf,0x4607110e0e1b1c1f0e0b06080c1103ff4e0e1f5b01b6634e090c150a0220051b121606090c09011f02000000070720001d081502060502a9aaea2bc992d45fbdc4c3018db08281018b86d7980501d75fb0e0cb4b8abbb56596b0e945a4eb981a8bf5b40501d7408da8f34797c8d024ecdac01de2bae422aaee900501d70cbe8a,0x380901ac20030a034c0480290314797b2d6f08092a0b04041e0404807101801b01c24701c50f1b13461026030500090202200c030a000d0002020410240f02d23e300c01e803ff03e3019853018d5c190189220c102220180304081e04071d200c090404160207190f0a8a0d3fff0702a407e4071515e502bc3fff04e204ba6e,0x4011f15090b0f021501f50e0c0266570f1a3a1f0f091a03ff02ed0191525304653c2a1501f40906011f0b020c05040800001501060100010202001501f10502020a0302061108201a1b010504090b0601090c1501f004080000121420120f060c1a040d01c30507000020040f1010030904000d01c303ff0132117a1c300180,0x4805b14244d22081c069e2b8d039303e4408004f73c86071503ff01cb01881654086a01861a09143c03a10480552901d854071322456b4d7403ff03b202f77409122b71012203ff01ce01da070d1f14071012120007090d1a0b051f1203090a09081e1e0e04082006070702ab04802603029d02000106080107080116120401,0x530480072d1f1500031c06062d1c3d019e02e703ff113a072d43473013684669260480516163460185018801c4102603fe04801c2801c0384408101403fc2e5801b601fc028e102420021e1701917c2003ff58100501e92330020f22020002010908021f0602000d0102000f2204030709200312071f010200010320061d6713,0xe6220c01c304801e00002c3a01c1521816245a0e0d01c31f1515030119020701ad1f0e00040401a704020201a103ff360201a0201d0803018a4b042004804101fa02fc0287018103875c2b531b4f7a10324c038002d46101eb0a191a2b01f95403bd01d2019202c7048010300196101903ff028a01bb03c4072f0b0106750190,0x602020e12081f170f10001201f21f0b0806070d1a08051108100208080105020b04041501f13a01c7029003ff4601a40a01be3e10077b018701f90002852c0f3717161501f029028401d90480028401936f01d96f02ca0a01ec01b103ff1f0194038e0b01b220038d048001930c0c01dd02df000003ff571202f20c6b01eb01,0x101b20903ff1b140702aa17890baf1dac06a03fff01e86e0702920a121f0a04029003b604804803028d193b048003028905131c0510131006130c07121f120e08000a0200021501f50a02080700080809120402031f110d0401010300041501f40a020c090b150a07021b031f0409031c1904160f041501f30104000c081403,0x140b1f0a1e1512091c040d03200002040006000a0d0005020f1a081f0213030f0100020418060005040f1a1f070c02060a02071903ff0184460190039803867d01ba01d80916048003c4070e01a602e00a0715048002b473100f02f84a071301f515541b280480018101e4019a090a3fff1fbc02d403a905e412ba048a070363,0x102101a0807290413041f0105020d1b08121002010206102607200415060c1501010611120700060410260d0c0d01040c200c0301060c02000006102603ff01a801af626b5f1b2a081802c0028a743a175e10220808010b200f06071f03d30e03ff3e02be03cc30071f0319041c201c10071d01ff4a2f176301ae12071d0401,0x2150917040505002006050014103204806e028501a910624b490185039d0193039d01af03c61201d21030060c00200008080b0203021007080002103002011f080512062f0e200804040c02072f04010f0d1f0402072d3fff1abc0bef02b0029c30f408ca072d0106200106052b08b23fff05a902fe1fec32b80fec0729041f,0x1201d0d061501f114e240800000398120a30db410b203d41fbc3ca6228005ae0d01c30509020f0a030c0701ad01f7210c5d1102a13a4f048001eb3201a702800391721a103201e301da3103ac019a5c019801c001e903ff02890191447103c3018e1032028302e004801103af225101b1216a203750018c4301ec103203041d,0x2c5b7fc0197cdb60501b2079cab7682c86ee69c03e6f679e9bc0501b20a150c1b0911120e1f060c071a13051602140809121501f50701051c03171d1f020e11040312151e1705110c061501f46c01bf5301aa02d6048002b001dd527b018f028b3e2f0e01b4516001b20189281501f21a0b04020d071c1304191b090c050711,0xb4e5f63aebf0f20501b632b4fb82208b9ea352c099a65884ce1fb399d60501b61197f69953a39e02ffafc614eac8fe03d2d2e40501b35ef4d008ee927b9ede2598a001848cf00501b30b84b0398a9624f891098dd41492840501b301e7cd9ff91f98b39c01c8b4ecdb67f2c2f601878af6940501b201c1e19601adeac713f6ce,0x2dada10195c1b4689492278be16eb5d20501cc589de1ef018990ab8868e3e9de37f1a0c620acc1aa0501b7538f84d52eb1849134a5b59b4d9ad3cc05f4b18a0501b702a6a3e902b087fc04d7d7ad04e1bbbf0787dfaa0501b731e680d90cc0b6f43ea6b7cf0292f8e3c70286b8acd40501b67fb7c6a50183a0d6e703e990c248,0x501ce4cc3be5af9f10eb6b364f4ba09fac80501ce0a86dab405d784d2058de8b709bdbe99499c9a0501cd6ddcc019e5820192fbe63f84a601ace0e60501cd27bd91018486f455b797568cee2ecfdc0501cd01a8e0e3e105c4eeb601a39bf5ab6eede68874b2d4be0501cc01c995ae56fbcd7299e0029688d601bf8d880501cc,0xa00501d001c3cabe01e29e8b1ed3cd048af8fe02a8daf20501d00bcde2fe0ab791a008f3a98f0a89faef01c3e88e0501cf73e89e0d9ecd018ec0ca0db9de0181a1fc0501cf1fa88559a1ea1da4ab5ba5c43bfdbe0501cf01ade8e0ad0baad5f401a2be8abb6b8f948676b9e9fa0501ce2082fa5be2e67be5e03d86840198e8e8,0xbdc90b80c5e50898889e02f3f2d0088cd3960501d21ee7f5be22e7b5e21ebce3b31abda38f04aad2ae0501d1078491c30ae9b29a0586d3930ce6f0cc05e2df880501d1039f8ea640ffc403d3cc8c75bdaa0494cbd00501d13d9b94f510e8ceac2cb2c6c70bbffec61ca8ccf20501d008abed0699a2be0690f6ce24ee9d05f4b4,0xe22bb187479ff40501d4188f81db03868cf609e4c7830ba4ade20cead3fa0501d3038ae8da06edd2d90cb585f308d29bf305c7b39a0501d3178ca404fafa8401b9afec03d8d6bb03c1ca9a0501d35fa9849d10b2b3d26fdbb7ef01b8df89b901a8acd5e80501d263b0f9f21faaa19e4486d8d43debf9f91ec1d8dc0501d202e8,0xe4880501d608cbd8933b9f85d835f6d0a203a3a2de05a8b5b60501d50c9d9eff2a84d702b4aae70a92f8ee028aa6900501d50195d1ff01d19af80299a98302d4f1f903eac3fc0501d571d0db83308ed6a201a1dfb1a50189bbc58159aceee00501d41f9592bd1fc7f9af32e6f21588deac0abf9b840501d417c4f61beeeb33b3,0xecffdb018ccf9abf018bc6bde00501d762c8c18b4bbea8c5659befa548eafaac19ddc6e00501d74097e7a948f981f42686d6e81da5bc9e22f2ab8c0501d70caeb09c1895aa840be6f9e501b0d68ee90198c0e4e80501d617af8cbd4afba08b33cc93cc1abfe8f430bbb7980501d611dbf7ab02fea28b0eddd59f0183be8401fa,0x3ac03ff03093103c6283953460e1a1f050308100a061505020902051f0b1a08141f0002010206020208142001170a0e1a0e070d200e0204061002070b0171040480611601c77a00090a1f010200110b120c0e090a1f040102080c02070940802be415fd08ca0ef632f406c00703060c051f020d0207030188dce029d9be8461,0x1daa0cbd0cf009a90a04a106c607a906801030010515042001090208092e01d31903ff775c680e072d21530c64023301aa0901ec321e683703ff019c5c1022160404000e1f1d0a050706010702000f220501ab0b04e00002e87605f606dd08e207a807a93fff02e301c9028810200601b41003ff02fe01a910071d03b7004700,0x86058c05c207c20f01c21804921101c71af2108140800701ad151920000401a7401a0201a17f2a02019d122002019c088001f60201930f05050c043a0d0f2015031407010a0816060017040a1032271a6a09455d01ef381001bd5203ff053a7a0a10320500010004050201000200200200000f300709e83d3fff01850b8a0898,0xc01dd0c2007000c0e0c070c20000e0c01d9420301c8048003083401c83402aa0a01c6032f8c000009a204c2013fff0433ef3ab53ce20ee20d01c3348c2181001a3fff043f813f0eb523f50ed817bc25820d01c229347d04805d5e5149670b2d01f901e701ae280f01c2079108dd04c4018a07961af707843fff029802a27602,0x302915802f803ff4a040290048001eb411e040284010804050401060006151a0400030115091f1518001501f33f1a622c01a503ff2a3f510b2e481859310c12043e34181501f10501160b05010b0e051703170408000f00201d030a1501f01d08201312001e1f110714000c01dd02b101c1544003ff4102b253048001c23f42,0xcf2401fb01de039b039208003fff07f211e0018c0402ba3503ff1a6e0402ba0f0200020402b8010203002000000702b0091f1f160402ac1f0e0202a21c993fff078c0ff40402a203051f140402a0191f100a0402a0408032fb03fe02d40402a01b200203029b6703ff01d3019a04029603b07c03ff03010a1207029272018010,0x3081f1c170809121411050c20050e070b048001a42a0f2701b443018f70090a04eb248122e02edd408016d60de00709364003ff560c6212070701c71cc90bda4b11e712e64080070506bf06bd03b515cf408004fc0ddc0705011b0704002002070307059d1340802287019c0ace07010703ff007f5903e601b207010603ff01,0x220800040001010006200507020405020f2003100d14200902071d0e03a60207201301b80501e125079001873fff04a703f00f1a20000b03090d02071706040203ff01d601a901af0184020914218d14d427d310a93ffd3fff0ec415a709da091402000401072006133fff02b401df018804a803de048601cd0b9c0912020305,0xf603dc01f104af290005af01af08ec08e20cea10260c0007010304020b1f09040f1504100f240307000900091404050304042005020410240e03fc1403e0038712a90fbc048e3fff0b860282691dad04b905f02010220624023d5f03ff02f82202fe453c6102a501af02018a1022230503ff00240005000a1c0b080d0a342210,0x6e098e2a06fe2c08e8039c743fff079c0e8103fb0ab616d310b203d6103003040204000008060c20000f0e0506001030018c04800198335d01b20e072f408028c0640ef22333ff28f326f309da092e021d0604200301050c092c01ef0ded11bc2ec90ac01c4080072b019201f903ff284402c01607290502c73fff04eb16ca02,0x10b70201d00b921db707a80ae60f01c203ff02c9172b18110192028404051c600c01b802800f01c21501091b200501b9092002019a1d201e033f05030003001f120303000407020b010810320c030101070104010c0608011f020402103209b95003f6408008911fa02fb420f9109d30fb0bce05cb0ac503bf09f90f9c1032,0xf060b200c01db102c8900003fff0b8f02942ea801ce0dc31dcd1ce2049a0d01c31500001f05021800050d0e020c01c3020006001f040309080901c20400000a00100012010d1f120c01c24c21000101920403ff010d4702a4028d01840d01c2028f01e2000203ff02019500130397715603940d01c20200408002d9021216ff,0x10060b0b171300130b04070b10041501f20f0c4c01a401cc018f3d01947e02e203ea03ff1f01de01bc028d029d01d402f301ad561501f12401f401bb01a84503801839028d76039d02ce01e501c201ce03ff01e302a4632902f01501f17c1443266e5501cb4049346b0a048003d3022a30302e02081501f00b060f0b0f200b0f,0x18a1501f41e1f0110030a1f0817040102080106180710030a061501f37c019b1f0192732013443001b5743f03ff028c01f30183443f01843b481501f31c4b3103ff02d801a7019b78235f46176b66051c4c6a3d40021501f30f0e012c310501cd7702c7466f292d01e702977704800388028601fb0a1501f2200b14100d0209,0x7b018150070298019202a803ff019c0402902a02f303ff03ae04028c0103200302890f1f1a0302860e3302800302851510200301ff0207200301fd161f19160401f80103200301f70d0a060f05090a09001f011d09160b0606000200021501f50201a101a401b72501de0b566103ff02e4019c2a02b2028701b85d5902cf01c6,0x40800ace07110116081f0e1914070b1d1202000c2003171c090a0205101b1f0400070302050f1020040207010e191f1c0402ba01e6038d03ff038c0402b873048002b101ba0402b80cad0ec31fff1ef60402b419201a190a00000702b003b15103ff03a20402ac1f1000020402a22cfe408037cd1f8204029a019204805d038b,0x2000000000401000a0c0e1020534803ff7f018301ea24071f1f120203050802071d0286048003cf039702bb03b706071d0e200408200a021508091c45081903d10282038f02cb787e0480322f1c029701dc0f1a3fff059906c702ce07b710ef08f807151f01030203070407151a1a04020220060713378634ce0d8803e602cc,0x3003ff01f40f133502802a072d3fff24b834c515b11b8b37c80986072b0210001f05000c0101000f080d0b040810265e01bb03470903ad02a004802a018c5e01931e45233a10260214001f090804040410110c02040502102402f025ea35ea1ad036ad0b9d02db04b903b511e31cfa259502b52fba16d2408010200a061f0008,0x180d6c801939dd433bbe601b492ae0501b22e9c8237888708ec854baba014a3980501b21f100f0e0402ba03ff2b08055301931c20100901ac5c018101c847048001b001b001dc07018c01ba371b7a019b02d610320109070708041f0418091006041d100f3201b04c72019d0d01b401f379019503fe054003ff01d001eb5810,0x184b1f6ed0596949448d7e3d63bda93980501b632bbda881f96f9b751d2d3c053b4a81ec3c5900501b60184e7a413a4b00188daee1797f8019bff9c0501b312bdcb3dfd9220c3a12ff7bc1db9f00501b31cd88d1593e1179fc01ee3ec028bde0501b301e888db991f8b9cba01c8fdbedd68f3b1be0187fecdfa0501b212c78a,0x7eacb20191e2ae32b0c401b0dcf60501cc4388804484937c9555d6d611d2c20501cc57fdfbd70189a9839869d2869c38a6fedc1fd6fcfa0501b755e1c0c12eefe79336b8d3dd4e98d3f607c8ecca0501b70895dd0989ac10f2ff11e6cd19fcac0501b7319db4a30ca1a69c3dbedabf0294c2e5d50288a1bfba0501b67f9be2d7,0x77b3978e0501ce11c4b26fe6be0181aaf029a7da01998e980501ce25c1c226ea9501a8d532b3ae0bc9980501ce01dfe99461f6c813b6fe6abbcd75adc40501cd7eec2deb8b0199db866af18e6beffa0501cd12ba8341f49623c2a730ebf41eb1f00501cd01a8e4aba905fe80c601a2e6aae36ef8c1dc74f6c2a00501cc13b5fe,0xfbffac02edb8e9b0edbdcf41e9bd7b40501d027dcf20999b91ec3ba608cb056f2f60501d013e1bd5ab89446d6d62df39d2cc4f60501d07cdf8415b29e75a8d80dfbf2018adaf80501cf2ca0a128fdd52cc9f42fecc003cc9e0501cf0fdacf2893a413b8b924b5ba14daea0501cf01aeb2eba70c8197dc01a2b1d3c96bb1ffb2,0xd2d0f10fd5b2ea6fa883db01b98dc29901a9b88fb00501d265929cca1fd69dfe45bbfeca3eead08f1f94b2900501d20db0fd34a69126f5940e89ca269cc80501d21bed8182289cf98c22caad97169ab58d05d2cbf40501d146fcf605e19942e79e09f6f13d86840501d116c6e92ca7f001c98941a5ce2adee60501d13e9b88db,0x1093e20501d571d1e3eb30a1a28201a1f385ed0189d2a28d59b1808c0501d41cf0c8ed1d8fa5811edc9613c7caea09c7da9a0501d40ad4940cf7b917cbce13e8ab20dfe60501d4018abf9051aca249e1b4019289fd07caee0501d32399ec4685d350d2ab2de6c30accd80501d322bdcb21d7be17de8116f7f539b5c20501d35f,0xc0d023ace48a0501d70c9affa21881fcf20be6fdcf01b282db9b019a80deaa0501d618c39cc54cbddbc733fabf821b98eaa631a4f1a20501d65bdfbf0ee6cf4cf8ed05948409d2ce0501d60ae6ae8d3c9fddd836ba8f8e0580dfc405e5ceca0501d530919f05abe414a0a316c59819cc880501d503d0a20887b8088cab13e485,0x23979028a1af9a63cbeeb5018c90b4e1018bed9dd00501d765b5b1f94bade5bd658be7a54bd7b09219de81e80501d74088a4d94ac5ff8027999af81cdb]
end F14
namespace F13
open scoped BigOperators
open F31 F25 F26
noncomputable def fixed (N : ℚ) (p : Code) : Code := bindAt 29 (constCode N) p
noncomputable def difference (p q : Code) : Code := trim (zZj [p,scale (-1) q])
def zZ34 (v : ℕ → ℝ) (p q : Code) :
    eval v (difference p q)=eval v p-eval v q := by
  rw [difference,eval_trim,zZ2x]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,eval_scale,
    Rat.cast_neg,Rat.cast_one,neg_one_mul,add_zero]
  ring
def eval_same (v : ℕ → ℝ) (p q : Code) (h : difference p q=[]) :
    eval v p=eval v q := by
  have he:=zZ34 v p q
  rw [h,eval_nil] at he
  linarith
noncomputable def residual (target : Code) (parts : List Code) : Code :=
  difference target (zZj parts)
def zZ9s (v : ℕ → ℝ) (target : Code) (parts : List Code) :
    eval v target=(parts.map (eval v)).sum+eval v (residual target parts) := by
  rw [residual,zZ34,zZ2x]
  ring
abbrev zZ3 (p : Code) : Prop := ∀ a ∈ p,
  a.1.length ≤ 3 ∧ a.1 ≠ [] ∧ a.1 ≠ [2] ∧ ∀ i ∈ a.1,i<29
abbrev ResidualOK (p : Code) : Prop :=
  zZ3 p ∧ p.length ≤ 1200 ∧
    zZ1h p ≤ (1/3000 : ℚ)
def zZ9q {n : ℕ} (c : Data n) (p : Code) (hp : ResidualOK p) :
    |eval c.raw p| ≤ c.K/1250 := by
  obtain ⟨hs,hl,hc⟩:=hp
  have hY : |c.raw 2| ≤ 1 := by rw [c.raw_Y];exact c.abs_Y
  have hY2 : (c.raw 2)^2 ≤ c.K := by rw [c.raw_Y];exact c.Y_square_le
  have he:=zZ9r c.raw c.zZ2 c.minor hY hY2 p (by
    intro a ha
    obtain ⟨hdegree,hnil,hY,hvars⟩:=hs a ha
    refine ⟨hdegree,hnil,hY,?_⟩
    intro i hi hne
    exact c.raw_bound i (hvars i hi) hne)
  have hmass' : (zZ1h p : ℝ) ≤ ((1/3000:ℚ):ℝ) := Rat.cast_le.mpr hc
  have hmass : (zZ1h p : ℝ) ≤ 1/3000 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hmass'
  have hmul:=mul_le_mul_of_nonneg_right hmass
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 9/4) c.zZ2)
  nlinarith [c.zZ2]
noncomputable def zZ1g (p : Code) : Code := fixed 9 p
noncomputable def classSlope (p : Code) : Code := difference (fixed 10 p) (fixed 9 p)
noncomputable def classLeft (p : Code) : Code := scale 9 (classSlope p)
abbrev AffineOK (p : Code) : Prop :=
  difference p (zZj [zZ1g p,
    mul (subCode (varCode 29) (constCode 9)) (classSlope p)])=[]
def zZ9 {n : ℕ} (c : Data n) (p : Code) (hp : 0 ≤ eval c.raw p)
    (ha : AffineOK p) (z : ℝ) (hz : 0 ≤ z) (hNz : c.raw 29*z=9) :
    0 ≤ z*eval c.raw (zZ1g p)+(1-z)*eval c.raw (classLeft p) := by
  have he:=eval_same c.raw p _ ha
  simp only [zZ2x,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,eval_mul,zZ3n,eval_var,eval_const,add_zero] at he
  norm_num only [Rat.cast_ofNat] at he
  have h:=mul_nonneg hz hp
  rw [he] at h
  rw [classLeft,eval_scale]
  norm_num only [Rat.cast_ofNat]
  nlinarith only [h,congrArg (fun a : ℝ => a*eval c.raw (classSlope p)) hNz]
def zZ4d {n : ℕ} (c : Data n) (p : Code)
    (hp : 0 ≤ eval c.raw p) (hf : difference p (fixed 9 p)=[]) :
    0 ≤ eval c.raw (fixed 9 p) := by
  rw [←eval_same c.raw p (fixed 9 p) hf]
  exact hp
def zZak (c : Data 7) (target positive : Code)
    (hp : 0 ≤ eval c.raw positive)
    (hr : ResidualOK (residual target [fixed 7 positive,scale (1/1000) (varCode 0)])) :
    0 ≤ eval c.raw target := by
  have hfix : eval c.raw (fixed 7 positive)=eval c.raw positive :=
    zZ36 c positive
  have hb:=zZ9q c _ hr
  have he:=zZ9s c.raw target [fixed 7 positive,scale (1/1000) (varCode 0)]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,eval_scale,
    eval_var,add_zero] at he
  rw [hfix,c.raw_K] at he
  norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at he
  nlinarith [c.zZ2,(abs_le.mp hb).1]
end F13
open scoped BigOperators
namespace F4
noncomputable def B6 (i : Fin 7) (u : ℝ) : ℝ :=
  (Nat.choose 6 i.val:ℝ)*u^i.val*(1-u)^(6-i.val)
noncomputable def B5 (i : Fin 6) (u : ℝ) : ℝ :=
  (Nat.choose 5 i.val:ℝ)*u^i.val*(1-u)^(5-i.val)
def zZ1 (i : Fin 7) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ B6 i u := by
  unfold B6
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu _))
    (pow_nonneg (sub_nonneg.mpr hu1) _)
def zZ0 (i : Fin 6) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ B5 i u := by
  unfold B5
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu _))
    (pow_nonneg (sub_nonneg.mpr hu1) _)
def sum_B6 (u : ℝ) : ∑ i : Fin 7,B6 i u=1 := by
  norm_num [Fin.sum_univ_succ,B6,Nat.choose] <;> ring
noncomputable def carried (f : Fin 7 → ℝ) (g h : Fin 6 → ℝ) (i : Fin 7) : ℝ :=
  f i+Fin.cases 0 g i+
    if hi : i.val<6 then ((6-i.val:ℕ):ℝ)/(i.val+1)*h ⟨i.val,hi⟩ else 0
def zZz (f : Fin 7 → ℝ) (g h : Fin 6 → ℝ) (u : ℝ) :
    (∑ i : Fin 7,B6 i u*carried f g h i)=
      (∑ i : Fin 7,B6 i u*f i)+
      ∑ j : Fin 6,((6:ℝ)/(j.val+1))*B5 j u*(u*g j+(1-u)*h j) := by
  have hf : f = ![f 0,f 1,f 2,f 3,f 4,f 5,f 6] := by
    ext i
    fin_cases i <;> rfl
  have hg : g = ![g 0,g 1,g 2,g 3,g 4,g 5] := by
    ext i
    fin_cases i <;> rfl
  have hh : h = ![h 0,h 1,h 2,h 3,h 4,h 5] := by
    ext i
    fin_cases i <;> rfl
  rw [hf,hg,hh]
  norm_num [Fin.sum_univ_succ,carried,B6,B5,Nat.choose] <;> ring
def zZy (f : Fin 7 → ℝ) (g h : Fin 6 → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hf : ∀ i,0 ≤ f i)
    (hgh : ∀ j,0 ≤ u*g j+(1-u)*h j) :
    0 ≤ ∑ i : Fin 7,B6 i u*carried f g h i := by
  rw [zZz]
  apply add_nonneg
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (zZ1 i hu hu1) (hf i))
  · apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg (by positivity) (zZ0 j hu hu1)) (hgh j)
def zZ9t (R : Fin 7 → ℝ) (C : ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hR : ∀ i,-C ≤ R i) :
    -C ≤ ∑ i : Fin 7,B6 i u*R i := by
  calc
    -C=(∑ i : Fin 7,B6 i u)*(-C) := by rw [sum_B6,one_mul]
    _ = ∑ i : Fin 7,B6 i u*(-C) := by rw [Finset.sum_mul]
    _ ≤ ∑ i : Fin 7,B6 i u*R i :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hR i) (zZ1 i hu hu1))
def glue_lower (P f : Fin 7 → ℝ) (g h : Fin 6 → ℝ) (R : Fin 7 → ℝ)
    (C : ℝ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hf : ∀ i,0 ≤ f i) (hgh : ∀ j,0 ≤ u*g j+(1-u)*h j)
    (hR : ∀ i,-C ≤ R i) (hP : ∀ i,P i=carried f g h i+R i) :
    -C ≤ ∑ i : Fin 7,B6 i u*P i := by
  have hc:=zZy f g h hu hu1 hf hgh
  have hr:=zZ9t R C hu hu1 hR
  have heq : (∑ i : Fin 7,B6 i u*P i)=
      (∑ i : Fin 7,B6 i u*carried f g h i)+(∑ i : Fin 7,B6 i u*R i) := by
    simp_rw [hP,mul_add]
    exact Finset.sum_add_distrib
  linarith
end F4
namespace F5
noncomputable def C2 (d : ℝ) := d*(d+1)/2
noncomputable def C3 (d : ℝ) := d*(d+1)*(d+2)/6
noncomputable def C4 (d : ℝ) := d*(d+1)*(d+2)*(d+3)/24
noncomputable def C5 (d : ℝ) := d*(d+1)*(d+2)*(d+3)*(d+4)/120
noncomputable def tail (d : ℝ) := d*(d+1)*(d+2)*(d+3)*(d+4)*(d+5)/120
noncomputable def series (d z : ℝ) : ℝ :=
  1+d*z+C2 d*z^2+C3 d*z^3+C4 d*z^4+C5 d*z^5
noncomputable def seriesDeriv (d z : ℝ) : ℝ :=
  d+2*C2 d*z+3*C3 d*z^2+4*C4 d*z^3+5*C5 d*z^4
noncomputable def lowerKernel (d t : ℝ) : ℝ := t*series d (1-t)
def zZaf (d z : ℝ) :
    d*series d z-(1-z)*seriesDeriv d z=tail d*z^5 := by
  unfold series seriesDeriv C2 C3 C4 C5 tail
  ring
def zZ53 (d t : ℝ) :
    HasDerivAt (fun u : ℝ => series d (1-u)) (-seriesDeriv d (1-t)) t := by
  have h := (hasDerivAt_id t).const_sub 1
  have hsum := (((((h.const_mul d).const_add 1).add
    ((h.pow 2).const_mul (C2 d))).add ((h.pow 3).const_mul (C3 d))).add
    ((h.pow 4).const_mul (C4 d))).add ((h.pow 5).const_mul (C5 d))
  convert hsum using 1 <;> first | rfl | (dsimp [series,seriesDeriv]; first | rfl | ring)
def zZ52 {d t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => u^d*series d (1-u))
      (t^(d-1)*tail d*(1-t)^5) t := by
  have h := (Real.hasDerivAt_rpow_const (x:=t) (p:=d) (Or.inl ht.ne')).mul (zZ53 d t)
  have hsplit : t^d=t^(d-1)*t := by
    calc
      t^d=t^((d-1)+1) := by congr 1; ring
      _=t^(d-1)*t^((1 : ℝ)) := Real.rpow_add ht _ _
      _=t^(d-1)*t := by rw [Real.rpow_one]
  convert h using 1 <;> first
  | rfl
  | rw [hsplit]
    have hid := zZaf d (1-t)
    simp only [sub_sub_cancel] at hid
    nlinarith [congrArg (fun a : ℝ => t^(d-1)*a) hid]
def lower_bound {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    lowerKernel d t ≤ t^(1-d) := by
  rcases ht.eq_or_lt with hz | ht
  · subst t
    unfold lowerKernel
    rw [zero_mul]
    exact Real.rpow_nonneg le_rfl _
  · let f : ℝ → ℝ := fun u => u^d*series d (1-u)
    have hcont : ContinuousOn f (Set.Icc t 1) := by
      intro u hu
      exact (zZ52 (d:=d) (lt_of_lt_of_le ht hu.1)).continuousAt.continuousWithinAt
    have hmono : MonotoneOn f (Set.Icc t 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc t 1) hcont
      · intro u hu
        have hui : u ∈ Set.Icc t 1 := interior_subset hu
        exact (zZ52 (d:=d) (lt_of_lt_of_le ht hui.1)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hui : u ∈ Set.Icc t 1 := interior_subset hu
        have hup : 0 < u := lt_of_lt_of_le ht hui.1
        change 0 ≤ deriv (fun u : ℝ => u^d*series d (1-u)) u
        rw [(zZ52 (d:=d) hup).deriv]
        have hu1 : 0 ≤ 1-u := sub_nonneg.mpr hui.2
        unfold tail
        positivity
    have hle := hmono (show t ∈ Set.Icc t 1 from ⟨le_rfl,ht1⟩)
      (show 1 ∈ Set.Icc t 1 from ⟨ht1,le_rfl⟩) ht1
    have hright : f 1=1 := by simp [f,series]
    rw [hright] at hle
    have hm := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht.le (1-d))
    have hpow : t^(1-d)*t^d=t := by
      rw [←Real.rpow_add ht]
      convert Real.rpow_one t using 1 <;> ring
    calc
      lowerKernel d t=t^(1-d)*(t^d*series d (1-t)) := by
        unfold lowerKernel
        rw [←mul_assoc,hpow]
      _ ≤ t^(1-d)*1 := hm
      _ = t^(1-d) := mul_one _
def frame_bound {N : ℕ} (hN : 1 ≤ N) {p t : ℝ}
    (hp : 0 < p) (hpu : p ≤ 2-4/(3*(N : ℝ)))
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    lowerKernel (2/(3*(N : ℝ))) t ≤ t^(p/2) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd : 0 ≤ (2/(3*(N : ℝ)) : ℝ) := by positivity
  have hpositive : 0 < 1-2/(3*(N : ℝ)) := by
    have hh : (2/(3*(N : ℝ)) : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have h := lower_bound hd ht ht1
  have hcoef : (4/(3*(N : ℝ)) : ℝ) = 2*(2/(3*(N : ℝ))) := by ring
  rw [hcoef] at hpu
  have hexp : p/2 ≤ 1-2/(3*(N : ℝ)) := by linarith
  have hpow : t^(1-2/(3*(N : ℝ))) ≤ t^(p/2) := by
    rcases ht.eq_or_lt with hz | hz
    · subst t
      rw [Real.zero_rpow hpositive.ne',Real.zero_rpow (by linarith)]
    · exact Real.rpow_le_rpow_of_exponent_ge hz ht1 hexp
  exact h.trans hpow
end F5
namespace F2
def zZ2i {K S H J E : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ 7/8)
    (hOdd : 1 ≤ S+K)
    (hH : (1057/1536 : ℝ)*K*(5-K)-(2043/5120 : ℝ)*K ≤ H)
    (hJ : K*(5-K)/4-9*K/32 ≤ J)
    (hE : (S-1)/2+H/5+J/50 ≤ E) :
    (299/102400 : ℝ)*K ≤ E := by
  have hproduct : 0 ≤ K*(7/8-K) := mul_nonneg hK0 (by linarith)
  nlinarith
end F2
namespace F6
noncomputable def C2 (d : ℝ) := d*(d+1)/2
noncomputable def C3 (d : ℝ) := d*(d+1)*(d+2)/6
noncomputable def C4 (d : ℝ) := d*(d+1)*(d+2)*(d+3)/24
noncomputable def C5 (d : ℝ) := d*(d+1)*(d+2)*(d+3)*(d+4)/120
noncomputable def C6 (d : ℝ) := d*(d+1)*(d+2)*(d+3)*(d+4)*(d+5)/720
noncomputable def C7 (d : ℝ) := d*(d+1)*(d+2)*(d+3)*(d+4)*(d+5)*(d+6)/5040
noncomputable def tail (d : ℝ) := d*(d+1)*(d+2)*(d+3)*(d+4)*(d+5)*(d+6)*(d+7)/5040
noncomputable def series (d z : ℝ) : ℝ :=
  1+d*z+C2 d*z^2+C3 d*z^3+C4 d*z^4+C5 d*z^5+C6 d*z^6+C7 d*z^7
noncomputable def seriesDeriv (d z : ℝ) : ℝ :=
  d+2*C2 d*z+3*C3 d*z^2+4*C4 d*z^3+5*C5 d*z^4+6*C6 d*z^5+7*C7 d*z^6
noncomputable def lowerKernel (d t : ℝ) : ℝ := t*series d (1-t)
def zZaf (d z : ℝ) :
    d*series d z-(1-z)*seriesDeriv d z=tail d*z^7 := by
  unfold series seriesDeriv C2 C3 C4 C5 C6 C7 tail
  ring
def zZ53 (d t : ℝ) :
    HasDerivAt (fun u : ℝ => series d (1-u)) (-seriesDeriv d (1-t)) t := by
  have h := (hasDerivAt_id t).const_sub 1
  have hsum := ((((((((h.const_mul d).const_add 1).add ((h.pow 2).const_mul (C2 d))).add ((h.pow 3).const_mul (C3 d))).add ((h.pow 4).const_mul (C4 d))).add ((h.pow 5).const_mul (C5 d))).add ((h.pow 6).const_mul (C6 d))).add ((h.pow 7).const_mul (C7 d)))
  convert hsum using 1 <;> first | rfl | (dsimp [series,seriesDeriv]; first | rfl | ring)
def zZ52 {d t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => u^d*series d (1-u))
      (t^(d-1)*tail d*(1-t)^7) t := by
  have h := (Real.hasDerivAt_rpow_const (x:=t) (p:=d) (Or.inl ht.ne')).mul (zZ53 d t)
  have hsplit : t^d=t^(d-1)*t := by
    calc
      t^d=t^((d-1)+1) := by congr 1; ring
      _=t^(d-1)*t^((1 : ℝ)) := Real.rpow_add ht _ _
      _=t^(d-1)*t := by rw [Real.rpow_one]
  convert h using 1 <;> first
  | rfl
  | rw [hsplit]
    have hid := zZaf d (1-t)
    simp only [sub_sub_cancel] at hid
    nlinarith [congrArg (fun a : ℝ => t^(d-1)*a) hid]
def lower_bound {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    lowerKernel d t ≤ t^(1-d) := by
  rcases ht.eq_or_lt with hz | ht
  · subst t
    unfold lowerKernel
    rw [zero_mul]
    exact Real.rpow_nonneg le_rfl _
  · let f : ℝ → ℝ := fun u => u^d*series d (1-u)
    have hcont : ContinuousOn f (Set.Icc t 1) := by
      intro u hu
      exact (zZ52 (d:=d) (lt_of_lt_of_le ht hu.1)).continuousAt.continuousWithinAt
    have hmono : MonotoneOn f (Set.Icc t 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc t 1) hcont
      · intro u hu
        have hui : u ∈ Set.Icc t 1 := interior_subset hu
        exact (zZ52 (d:=d) (lt_of_lt_of_le ht hui.1)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hui : u ∈ Set.Icc t 1 := interior_subset hu
        have hup : 0 < u := lt_of_lt_of_le ht hui.1
        change 0 ≤ deriv (fun u : ℝ => u^d*series d (1-u)) u
        rw [(zZ52 (d:=d) hup).deriv]
        have hu1 : 0 ≤ 1-u := sub_nonneg.mpr hui.2
        unfold tail
        positivity
    have hle := hmono (show t ∈ Set.Icc t 1 from ⟨le_rfl,ht1⟩)
      (show 1 ∈ Set.Icc t 1 from ⟨ht1,le_rfl⟩) ht1
    have hright : f 1=1 := by simp [f,series]
    rw [hright] at hle
    have hm := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht.le (1-d))
    have hpow : t^(1-d)*t^d=t := by
      rw [←Real.rpow_add ht]
      convert Real.rpow_one t using 1 <;> ring
    calc
      lowerKernel d t=t^(1-d)*(t^d*series d (1-t)) := by
        unfold lowerKernel
        rw [←mul_assoc,hpow]
      _ ≤ t^(1-d)*1 := hm
      _ = t^(1-d) := mul_one _
def frame_bound {N : ℕ} (hN : 1 ≤ N) {p t : ℝ}
    (hp : 0 < p) (hpu : p ≤ 2-4/(3*(N : ℝ)))
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    lowerKernel (2/(3*(N : ℝ))) t ≤ t^(p/2) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd : 0 ≤ (2/(3*(N : ℝ)) : ℝ) := by positivity
  have hpositive : 0 < 1-2/(3*(N : ℝ)) := by
    have hh : (2/(3*(N : ℝ)) : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have h := lower_bound hd ht ht1
  have hcoef : (4/(3*(N : ℝ)) : ℝ) = 2*(2/(3*(N : ℝ))) := by ring
  rw [hcoef] at hpu
  have hexp : p/2 ≤ 1-2/(3*(N : ℝ)) := by linarith
  have hpow : t^(1-2/(3*(N : ℝ))) ≤ t^(p/2) := by
    rcases ht.eq_or_lt with hz | hz
    · subst t
      rw [Real.zero_rpow hpositive.ne',Real.zero_rpow (by linarith)]
    · exact Real.rpow_le_rpow_of_exponent_ge hz ht1 hexp
  exact h.trans hpow
end F6
namespace F6
def zZ4e {p t : ℝ} (hp : 0 < p) (hpu : p ≤ 89/50)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) : lowerKernel (11/100) t ≤ t^(p/2) := by
  have h:=lower_bound (d:=11/100) (by norm_num) ht ht1
  have hpow : t^(1-(11/100:ℝ)) ≤ t^(p/2) := by
    rcases ht.eq_or_lt with hz | hz
    · subst t
      rw [Real.zero_rpow (by norm_num),Real.zero_rpow (by linarith)]
    · exact Real.rpow_le_rpow_of_exponent_ge hz ht1 (by linarith)
  exact h.trans hpow
end F6
namespace F32
noncomputable def logFive (t : ℝ) : ℝ :=
  t*((1-t)+(1-t)^2/2+(1-t)^3/3+(1-t)^4/4+(1-t)^5/5)
def zZ48 {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (1-t)+(1-t)^2/2+(1-t)^3/3+(1-t)^4/4+(1-t)^5/5 ≤ -Real.log t := by
  have hu : |1-t| < 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one hu
  have hsum := sum_le_hasSum (Finset.range 5)
    (fun i _ => div_nonneg (pow_nonneg (show 0 ≤ 1-t by linarith) _) (by positivity)) hs
  norm_num [Finset.sum_range_succ] at hsum
  simpa only [sub_sub_cancel] using hsum
def zZ85 {t d : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hd : 0 ≤ d) (hd2 : d < 2) :
    t+(d/2)*logFive t ≤ t^(1-d/2) := by
  rcases ht.eq_or_lt with h0 | hp
  · subst t
    have hexp : (1-d/2 : ℝ) ≠ 0 := by linarith
    simp [logFive,Real.zero_rpow hexp]
  · have hl := zZ48 hp ht1
    have he := Real.add_one_le_exp (-(d/2)*Real.log t)
    have hmul := mul_le_mul_of_nonneg_left he ht
    have hform : Real.exp (Real.log t*(1-d/2)) =
        t*Real.exp (-(d/2)*Real.log t) := by
      rw [show Real.log t*(1-d/2) = Real.log t+(-(d/2)*Real.log t) by ring,
        Real.exp_add,Real.exp_log hp]
    rw [Real.rpow_def_of_pos hp,hform]
    unfold logFive
    have hmono := mul_le_mul_of_nonneg_left hl (show 0 ≤ (d/2)*t by positivity)
    nlinarith
def frame_bound {N : ℕ} (hN : 1 ≤ N) {p t : ℝ}
    (hp : 0 < p) (hpu : p ≤ 2-4/(3*(N : ℝ)))
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    t+(2/(3*(N : ℝ)))*logFive t ≤ t^(p/2) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd : 0 ≤ 4/(3*(N : ℝ)) := by positivity
  have hd2 : (4/(3*(N : ℝ)) : ℝ) < 2 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have h := zZ85 ht ht1 hd hd2
  have hexp : p/2 ≤ 1-(4/(3*(N : ℝ)))/2 := by linarith
  have hpow : t^(1-(4/(3*(N : ℝ)))/2) ≤ t^(p/2) := by
    rcases ht.eq_or_lt with hz | hz
    · subst t
      rw [Real.zero_rpow (by linarith),Real.zero_rpow (by linarith)]
    · exact Real.rpow_le_rpow_of_exponent_ge hz ht1 hexp
  have hcoef : (4/(3*(N : ℝ)) : ℝ)/2 = 2/(3*(N : ℝ)) := by ring
  rw [hcoef] at h hpow
  exact h.trans hpow
end F32
namespace F32
def zZ8l {t d : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hd : 0 ≤ d) (hd1 : d < 1) :
    t+d*logFive t+(d^2/2)*t*(1-t)^2 ≤ t^(1-d) := by
  rcases ht.eq_or_lt with hzero | htpos
  · subst t
    simp [logFive,Real.zero_rpow (by linarith : (1-d:ℝ) ≠ 0)]
  · let L : ℝ := -Real.log t
    have hL0 : 0 ≤ L := by dsimp [L];linarith [Real.log_nonpos ht ht1]
    have hL : 1-t ≤ L := by
      dsimp [L]
      linarith [Real.log_le_sub_one_of_pos htpos]
    have hsum:=zZ48 htpos ht1
    have hlin:=mul_le_mul_of_nonneg_left hsum hd
    have hquad : d^2*(1-t)^2 ≤ (d*L)^2 := by
      have hsq : (1-t)^2 ≤ L^2 := by nlinarith
      have h:=mul_le_mul_of_nonneg_left hsq (sq_nonneg d)
      nlinarith
    have he:=Real.quadratic_le_exp_of_nonneg (mul_nonneg hd hL0)
    have hlower : 1+d*((1-t)+(1-t)^2/2+(1-t)^3/3+(1-t)^4/4+(1-t)^5/5)+
        (d^2/2)*(1-t)^2 ≤ Real.exp (d*L) := by
      change d*((1-t)+(1-t)^2/2+(1-t)^3/3+(1-t)^4/4+(1-t)^5/5) ≤ d*L at hlin
      nlinarith
    have hm:=mul_le_mul_of_nonneg_left hlower ht
    have hid : t^(1-d)=t*Real.exp (d*L) := by
      rw [Real.rpow_def_of_pos htpos,
        show Real.log t*(1-d)=Real.log t+d*L by dsimp [L];ring,
        Real.exp_add,Real.exp_log htpos]
    rw [hid]
    unfold logFive
    nlinarith
def zZ4c {p t : ℝ} (hp : 0 < p) (hpu : p ≤ 8/5)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    t+logFive t/5+t*(1-t)^2/50 ≤ t^(p/2) := by
  have h:=zZ8l ht ht1 (d:=1/5) (by norm_num) (by norm_num)
  have hpow : t^(1-(1/5:ℝ)) ≤ t^(p/2) := by
    rcases ht.eq_or_lt with hz | hz
    · subst t
      rw [Real.zero_rpow (by norm_num),Real.zero_rpow (by linarith : p/2 ≠ 0)]
    · exact Real.rpow_le_rpow_of_exponent_ge hz ht1 (by linarith)
  have h' : t+logFive t/5+t*(1-t)^2/50 ≤ t^(1-(1/5:ℝ)) := by
    convert h using 1 <;> ring
  exact h'.trans hpow
end F32
namespace F2
def zZ2q {K E : ℝ} (hKmax : K ≤ 5/2) (hE : E ≤ 0)
    (hLower : -1/2+(5477/38400:ℝ)*K*(5-K)-(9/1600:ℝ)*K ≤ E) : K ≤ 7/8 := by
  by_contra h
  have hK : (7/8:ℝ) < K := lt_of_not_ge h
  have hp : 0 ≤ (K-7/8)*(33/8-K) := mul_nonneg (by linarith) (by linarith)
  nlinarith
end F2
namespace F20
open F31 F25
noncomputable def powerCode (p : Code) : ℕ → Code
  | 0 => constCode 1
  | k+1 => mul (powerCode p k) p
def zZ3e (v : ℕ → ℝ) (p : Code) (k : ℕ) :
    eval v (powerCode p k)=(eval v p)^k := by
  induction k with
  | zero => simp [powerCode]
  | succ k ih => rw [powerCode,eval_mul,ih,pow_succ]
noncomputable def risingCode (d : Code) : ℕ → Code
  | 0 => constCode 1
  | k+1 => scale (1/(k+1:ℚ)) (mul (risingCode d k) (add d (constCode k)))
noncomputable def risingValue (d : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => (1/(k+1:ℝ))*(risingValue d k*(d+k))
def zZ3k (v : ℕ → ℝ) (d : Code) (k : ℕ) :
    eval v (risingCode d k)=risingValue (eval v d) k := by
  induction k with
  | zero => simp [risingCode,risingValue]
  | succ k ih =>
    rw [risingCode,eval_scale,eval_mul,eval_add,eval_const,ih,risingValue]
    push_cast
    ring
noncomputable def zZn (d t : Code) (order : ℕ) : Code :=
  mul t (zZj ((List.range (order+1)).map fun (j : ℕ) =>
    mul (risingCode d j) (powerCode (subCode (constCode 1) t) j)))
def zZ2y (v : ℕ → ℝ) (d t : Code) :
    eval v (zZn d t 5)=F5.lowerKernel (eval v d) (eval v t) := by
  simp only [zZn,eval_mul,zZ2x,List.map_map,Function.comp_def,
    zZ3k,zZ3e,zZ3n,eval_const]
  norm_num only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,eval_mul,zZ3k,zZ3e,
    zZ3n,eval_const,risingValue,F5.lowerKernel,F5.series,
    F5.C2,F5.C3,F5.C4,F5.C5]
  all_goals ring
def zZ2z (v : ℕ → ℝ) (d t : Code) :
    eval v (zZn d t 7)=F6.lowerKernel (eval v d) (eval v t) := by
  simp only [zZn,eval_mul,zZ2x,List.map_map,Function.comp_def,
    zZ3k,zZ3e,zZ3n,eval_const]
  norm_num only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,eval_mul,zZ3k,zZ3e,
    zZ3n,eval_const,risingValue,F6.lowerKernel,F6.series,
    F6.C2,F6.C3,F6.C4,F6.C5,
    F6.C6,F6.C7]
  all_goals ring
noncomputable def logFiveCode (t : Code) : Code :=
  mul t (zZj ((List.range 5).map fun (j : ℕ) =>
    scale (1/((j:ℚ)+1)) (powerCode (subCode (constCode 1) t) (j+1))))
def zZ3a (v : ℕ → ℝ) (t : Code) :
    eval v (logFiveCode t)=F32.logFive (eval v t) := by
  simp only [logFiveCode,eval_mul,zZ2x,List.map_map,Function.comp_def,
    eval_scale,zZ3e,zZ3n,eval_const]
  norm_num only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,eval_scale,zZ3e,zZ3n,
    eval_const,F32.logFive]
  all_goals ring
noncomputable def zZ14 {r : ℕ} (i j : Fin r) : Code :=
  scale (1/2) (zZj [constCode 1,
    mul (varCode (31+3*i.val)) (varCode (31+3*j.val)),
    mul (varCode (32+3*i.val)) (varCode (32+3*j.val))])
def zZ31 {n r : ℕ} (c : F26.Data n) (v : ℕ → ℝ)
    (x : Fin r → Fin n) (i j : Fin r) :
    eval (F42.environment c v x) (zZ14 i j)=
      (1+c.x (x i)*c.x (x j)+c.y (x i)*c.y (x j))/2 := by
  simp only [zZ14,eval_scale,zZ2x,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,eval_mul,eval_const,eval_var,
    F42.zZ2u,F42.zZ2v]
  norm_num
  ring
end F20
namespace F43
open F31 F30 F25 F42 F20
noncomputable def qSeven : TensorCode 2 := [([([],(1104996844982809217/2048000000000000000))],![⟨0,0,0⟩,⟨0,0,0⟩]),([([],(492303774337355249/1024000000000000000))],![⟨0,1,0⟩,⟨0,1,0⟩]),([([],(-28817242548569981/1024000000000000000))],![⟨0,2,0⟩,⟨0,2,0⟩]),([([],(13369878569661581/1024000000000000000))],![⟨0,3,0⟩,⟨0,3,0⟩]),([([],(-18166470131029/2048000000000000))],![⟨0,4,0⟩,⟨0,4,0⟩]),([([],(5649772210750019/1024000000000000000))],![⟨0,5,0⟩,⟨0,5,0⟩]),([([],(-2516344551018419/1024000000000000000))],![⟨0,6,0⟩,⟨0,6,0⟩]),([([],(676574882233151/1024000000000000000))],![⟨0,7,0⟩,⟨0,7,0⟩]),([([],(-163200652603417/2048000000000000000))],![⟨0,8,0⟩,⟨0,8,0⟩]),([([],(492303774337355249/1024000000000000000))],![⟨1,0,0⟩,⟨1,0,0⟩]),([([],(-28817242548569981/512000000000000000))],![⟨1,1,0⟩,⟨1,1,0⟩]),([([],(40109635708984743/1024000000000000000))],![⟨1,2,0⟩,⟨1,2,0⟩]),([([],(-18166470131029/512000000000000))],![⟨1,3,0⟩,⟨1,3,0⟩]),([([],(5649772210750019/204800000000000000))],![⟨1,4,0⟩,⟨1,4,0⟩]),([([],(-7549033653055257/512000000000000000))],![⟨1,5,0⟩,⟨1,5,0⟩]),([([],(4736024175632057/1024000000000000000))],![⟨1,6,0⟩,⟨1,6,0⟩]),([([],(-163200652603417/256000000000000000))],![⟨1,7,0⟩,⟨1,7,0⟩]),([([],(-28817242548569981/1024000000000000000))],![⟨2,0,0⟩,⟨2,0,0⟩]),([([],(40109635708984743/1024000000000000000))],![⟨2,1,0⟩,⟨2,1,0⟩]),([([],(-54499410393087/1024000000000000))],![⟨2,2,0⟩,⟨2,2,0⟩]),([([],(5649772210750019/102400000000000000))],![⟨2,3,0⟩,⟨2,3,0⟩]),([([],(-7549033653055257/204800000000000000))],![⟨2,4,0⟩,⟨2,4,0⟩]),([([],(14208072526896171/1024000000000000000))],![⟨2,5,0⟩,⟨2,5,0⟩]),([([],(-1142404568223919/512000000000000000))],![⟨2,6,0⟩,⟨2,6,0⟩]),([([],(13369878569661581/1024000000000000000))],![⟨3,0,0⟩,⟨3,0,0⟩]),([([],(-18166470131029/512000000000000))],![⟨3,1,0⟩,⟨3,1,0⟩]),([([],(5649772210750019/102400000000000000))],![⟨3,2,0⟩,⟨3,2,0⟩]),([([],(-2516344551018419/51200000000000000))],![⟨3,3,0⟩,⟨3,3,0⟩]),([([],(4736024175632057/204800000000000000))],![⟨3,4,0⟩,⟨3,4,0⟩]),([([],(-1142404568223919/256000000000000000))],![⟨3,5,0⟩,⟨3,5,0⟩]),([([],(-18166470131029/2048000000000000))],![⟨4,0,0⟩,⟨4,0,0⟩]),([([],(5649772210750019/204800000000000000))],![⟨4,1,0⟩,⟨4,1,0⟩]),([([],(-7549033653055257/204800000000000000))],![⟨4,2,0⟩,⟨4,2,0⟩]),([([],(4736024175632057/204800000000000000))],![⟨4,3,0⟩,⟨4,3,0⟩]),([([],(-1142404568223919/204800000000000000))],![⟨4,4,0⟩,⟨4,4,0⟩]),([([],(5649772210750019/1024000000000000000))],![⟨5,0,0⟩,⟨5,0,0⟩]),([([],(-7549033653055257/512000000000000000))],![⟨5,1,0⟩,⟨5,1,0⟩]),([([],(14208072526896171/1024000000000000000))],![⟨5,2,0⟩,⟨5,2,0⟩]),([([],(-1142404568223919/256000000000000000))],![⟨5,3,0⟩,⟨5,3,0⟩]),([([],(-2516344551018419/1024000000000000000))],![⟨6,0,0⟩,⟨6,0,0⟩]),([([],(4736024175632057/1024000000000000000))],![⟨6,1,0⟩,⟨6,1,0⟩]),([([],(-1142404568223919/512000000000000000))],![⟨6,2,0⟩,⟨6,2,0⟩]),([([],(676574882233151/1024000000000000000))],![⟨7,0,0⟩,⟨7,0,0⟩]),([([],(-163200652603417/256000000000000000))],![⟨7,1,0⟩,⟨7,1,0⟩]),([([],(-163200652603417/2048000000000000000))],![⟨8,0,0⟩,⟨8,0,0⟩])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ8h : ∀ a ∈ qSeven,∀ j,(a.2 j).degree ≤ 8 := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ8g : ∀ a ∈ qSeven,Bounded 31 a.1 := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ8k : ∀ a ∈ qSeven,∀ j,(a.2 j).d=0 := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ8i : F42.encode qSeven=zZn (constCode (11/100)) (zZ14 (0:Fin 2) 1) 7 := by
  decide +kernel
noncomputable def logFive : TensorCode 2 := [([([],(661/1920))],![⟨0,0,0⟩,⟨0,0,0⟩]),([([],(-269/1920))],![⟨0,1,0⟩,⟨0,1,0⟩]),([([],(-9/32))],![⟨0,2,0⟩,⟨0,2,0⟩]),([([],(23/192))],![⟨0,3,0⟩,⟨0,3,0⟩]),([([],(-23/384))],![⟨0,4,0⟩,⟨0,4,0⟩]),([([],(13/640))],![⟨0,5,0⟩,⟨0,5,0⟩]),([([],(-1/320))],![⟨0,6,0⟩,⟨0,6,0⟩]),([([],(-269/1920))],![⟨1,0,0⟩,⟨1,0,0⟩]),([([],(-9/16))],![⟨1,1,0⟩,⟨1,1,0⟩]),([([],(23/64))],![⟨1,2,0⟩,⟨1,2,0⟩]),([([],(-23/96))],![⟨1,3,0⟩,⟨1,3,0⟩]),([([],(13/128))],![⟨1,4,0⟩,⟨1,4,0⟩]),([([],(-3/160))],![⟨1,5,0⟩,⟨1,5,0⟩]),([([],(-9/32))],![⟨2,0,0⟩,⟨2,0,0⟩]),([([],(23/64))],![⟨2,1,0⟩,⟨2,1,0⟩]),([([],(-23/64))],![⟨2,2,0⟩,⟨2,2,0⟩]),([([],(13/64))],![⟨2,3,0⟩,⟨2,3,0⟩]),([([],(-3/64))],![⟨2,4,0⟩,⟨2,4,0⟩]),([([],(23/192))],![⟨3,0,0⟩,⟨3,0,0⟩]),([([],(-23/96))],![⟨3,1,0⟩,⟨3,1,0⟩]),([([],(13/64))],![⟨3,2,0⟩,⟨3,2,0⟩]),([([],(-1/16))],![⟨3,3,0⟩,⟨3,3,0⟩]),([([],(-23/384))],![⟨4,0,0⟩,⟨4,0,0⟩]),([([],(13/128))],![⟨4,1,0⟩,⟨4,1,0⟩]),([([],(-3/64))],![⟨4,2,0⟩,⟨4,2,0⟩]),([([],(13/640))],![⟨5,0,0⟩,⟨5,0,0⟩]),([([],(-3/160))],![⟨5,1,0⟩,⟨5,1,0⟩]),([([],(-1/320))],![⟨6,0,0⟩,⟨6,0,0⟩])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ5u : ∀ a ∈ logFive,∀ j,(a.2 j).degree ≤ 8 := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ5t : ∀ a ∈ logFive,Bounded 31 a.1 := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ5x : ∀ a ∈ logFive,∀ j,(a.2 j).d=0 := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ5v : F42.encode logFive=logFiveCode (zZ14 (0:Fin 2) 1) := by
  decide +kernel
noncomputable def jTwo : TensorCode 2 := [([([],(1/8))],![⟨0,0,0⟩,⟨0,0,0⟩]),([([],(-1/8))],![⟨0,1,0⟩,⟨0,1,0⟩]),([([],(-1/8))],![⟨0,2,0⟩,⟨0,2,0⟩]),([([],(1/8))],![⟨0,3,0⟩,⟨0,3,0⟩]),([([],(-1/8))],![⟨1,0,0⟩,⟨1,0,0⟩]),([([],(-1/4))],![⟨1,1,0⟩,⟨1,1,0⟩]),([([],(3/8))],![⟨1,2,0⟩,⟨1,2,0⟩]),([([],(-1/8))],![⟨2,0,0⟩,⟨2,0,0⟩]),([([],(3/8))],![⟨2,1,0⟩,⟨2,1,0⟩]),([([],(1/8))],![⟨3,0,0⟩,⟨3,0,0⟩])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def jTwo_degree : ∀ a ∈ jTwo,∀ j,(a.2 j).degree ≤ 8 := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ5g : ∀ a ∈ jTwo,Bounded 31 a.1 := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ5j : ∀ a ∈ jTwo,∀ j,(a.2 j).d=0 := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ5h : F42.encode jTwo=mul (zZ14 (0:Fin 2) 1) (powerCode (subCode (constCode 1) (zZ14 (0:Fin 2) 1)) 2) := by
  decide +kernel
noncomputable def qFive : TensorCode 2 := [([([],(1/2)),([30],(661/2880)),([30,30],(11/216)),([30,30,30],(35/5184)),([30,30,30,30],(1/1944)),([30,30,30,30,30],(1/58320))],![⟨0,0,0⟩,⟨0,0,0⟩]),([([],(1/2)),([30],(-269/2880)),([30,30],(-149/1728)),([30,30,30],(-1/54)),([30,30,30,30],(-7/3888)),([30,30,30,30,30],(-1/14580))],![⟨0,1,0⟩,⟨0,1,0⟩]),([([30],(-3/16)),([30,30],(-1/1728)),([30,30,30],(59/5184)),([30,30,30,30],(7/3888)),([30,30,30,30,30],(1/11664))],![⟨0,2,0⟩,⟨0,2,0⟩]),([([30],(23/288)),([30,30],(59/864)),([30,30,30],(7/648)),([30,30,30,30],(1/1944))],![⟨0,3,0⟩,⟨0,3,0⟩]),([([30],(-23/576)),([30,30],(-41/864)),([30,30,30],(-29/1728)),([30,30,30,30],(-1/486)),([30,30,30,30,30],(-1/11664))],![⟨0,4,0⟩,⟨0,4,0⟩]),([([30],(13/960)),([30,30],(31/1728)),([30,30,30],(5/648)),([30,30,30,30],(5/3888)),([30,30,30,30,30],(1/14580))],![⟨0,5,0⟩,⟨0,5,0⟩]),([([30],(-1/480)),([30,30],(-5/1728)),([30,30,30],(-7/5184)),([30,30,30,30],(-1/3888)),([30,30,30,30,30],(-1/58320))],![⟨0,6,0⟩,⟨0,6,0⟩]),([([],(1/2)),([30],(-269/2880)),([30,30],(-149/1728)),([30,30,30],(-1/54)),([30,30,30,30],(-7/3888)),([30,30,30,30,30],(-1/14580))],![⟨1,0,0⟩,⟨1,0,0⟩]),([([30],(-3/8)),([30,30],(-1/864)),([30,30,30],(59/2592)),([30,30,30,30],(7/1944)),([30,30,30,30,30],(1/5832))],![⟨1,1,0⟩,⟨1,1,0⟩]),([([30],(23/96)),([30,30],(59/288)),([30,30,30],(7/216)),([30,30,30,30],(1/648))],![⟨1,2,0⟩,⟨1,2,0⟩]),([([30],(-23/144)),([30,30],(-41/216)),([30,30,30],(-29/432)),([30,30,30,30],(-2/243)),([30,30,30,30,30],(-1/2916))],![⟨1,3,0⟩,⟨1,3,0⟩]),([([30],(13/192)),([30,30],(155/1728)),([30,30,30],(25/648)),([30,30,30,30],(25/3888)),([30,30,30,30,30],(1/2916))],![⟨1,4,0⟩,⟨1,4,0⟩]),([([30],(-1/80)),([30,30],(-5/288)),([30,30,30],(-7/864)),([30,30,30,30],(-1/648)),([30,30,30,30,30],(-1/9720))],![⟨1,5,0⟩,⟨1,5,0⟩]),([([30],(-3/16)),([30,30],(-1/1728)),([30,30,30],(59/5184)),([30,30,30,30],(7/3888)),([30,30,30,30,30],(1/11664))],![⟨2,0,0⟩,⟨2,0,0⟩]),([([30],(23/96)),([30,30],(59/288)),([30,30,30],(7/216)),([30,30,30,30],(1/648))],![⟨2,1,0⟩,⟨2,1,0⟩]),([([30],(-23/96)),([30,30],(-41/144)),([30,30,30],(-29/288)),([30,30,30,30],(-1/81)),([30,30,30,30,30],(-1/1944))],![⟨2,2,0⟩,⟨2,2,0⟩]),([([30],(13/96)),([30,30],(155/864)),([30,30,30],(25/324)),([30,30,30,30],(25/1944)),([30,30,30,30,30],(1/1458))],![⟨2,3,0⟩,⟨2,3,0⟩]),([([30],(-1/32)),([30,30],(-25/576)),([30,30,30],(-35/1728)),([30,30,30,30],(-5/1296)),([30,30,30,30,30],(-1/3888))],![⟨2,4,0⟩,⟨2,4,0⟩]),([([30],(23/288)),([30,30],(59/864)),([30,30,30],(7/648)),([30,30,30,30],(1/1944))],![⟨3,0,0⟩,⟨3,0,0⟩]),([([30],(-23/144)),([30,30],(-41/216)),([30,30,30],(-29/432)),([30,30,30,30],(-2/243)),([30,30,30,30,30],(-1/2916))],![⟨3,1,0⟩,⟨3,1,0⟩]),([([30],(13/96)),([30,30],(155/864)),([30,30,30],(25/324)),([30,30,30,30],(25/1944)),([30,30,30,30,30],(1/1458))],![⟨3,2,0⟩,⟨3,2,0⟩]),([([30],(-1/24)),([30,30],(-25/432)),([30,30,30],(-35/1296)),([30,30,30,30],(-5/972)),([30,30,30,30,30],(-1/2916))],![⟨3,3,0⟩,⟨3,3,0⟩]),([([30],(-23/576)),([30,30],(-41/864)),([30,30,30],(-29/1728)),([30,30,30,30],(-1/486)),([30,30,30,30,30],(-1/11664))],![⟨4,0,0⟩,⟨4,0,0⟩]),([([30],(13/192)),([30,30],(155/1728)),([30,30,30],(25/648)),([30,30,30,30],(25/3888)),([30,30,30,30,30],(1/2916))],![⟨4,1,0⟩,⟨4,1,0⟩]),([([30],(-1/32)),([30,30],(-25/576)),([30,30,30],(-35/1728)),([30,30,30,30],(-5/1296)),([30,30,30,30,30],(-1/3888))],![⟨4,2,0⟩,⟨4,2,0⟩]),([([30],(13/960)),([30,30],(31/1728)),([30,30,30],(5/648)),([30,30,30,30],(5/3888)),([30,30,30,30,30],(1/14580))],![⟨5,0,0⟩,⟨5,0,0⟩]),([([30],(-1/80)),([30,30],(-5/288)),([30,30,30],(-7/864)),([30,30,30,30],(-1/648)),([30,30,30,30,30],(-1/9720))],![⟨5,1,0⟩,⟨5,1,0⟩]),([([30],(-1/480)),([30,30],(-5/1728)),([30,30,30],(-7/5184)),([30,30,30,30],(-1/3888)),([30,30,30,30,30],(-1/58320))],![⟨6,0,0⟩,⟨6,0,0⟩])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ8c : ∀ a ∈ qFive,∀ j,(a.2 j).degree ≤ 8 := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ8b : ∀ a ∈ qFive,Bounded 31 a.1 := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ8d : F42.encode qFive=zZn (scale (2/3) (varCode 30)) (zZ14 (0:Fin 2) 1) 5 := by
  decide +kernel
noncomputable def wq0 : TensorCode 2 := [([([],(1/8)),([30],(661/11520)),([30,30],(11/864)),([30,30,30],(35/20736)),([30,30,30,30],(1/7776)),([30,30,30,30,30],(1/233280))],![⟨0,0,0⟩,⟨0,0,0⟩]),([([],(-1/8)),([30],(-1591/11520)),([30,30],(-325/6912)),([30,30,30],(-83/10368)),([30,30,30,30],(-11/15552)),([30,30,30,30,30],(-1/38880))],![⟨0,1,0⟩,⟨0,1,0⟩]),([([],(-1/8)),([30],(659/11520)),([30,30],(385/6912)),([30,30,30],(143/10368)),([30,30,30,30],(23/15552)),([30,30,30,30,30],(7/116640))],![⟨0,2,0⟩,⟨0,2,0⟩]),([([],(1/8)),([30],(347/3840)),([30,30],(-29/6912)),([30,30,30],(-79/10368)),([30,30,30,30],(-19/15552)),([30,30,30,30,30],(-7/116640))],![⟨0,3,0⟩,⟨0,3,0⟩]),([([30],(-223/2304)),([30,30],(-319/6912)),([30,30,30],(-35/5184)),([30,30,30,30],(-5/15552))],![⟨0,4,0⟩,⟨0,4,0⟩]),([([30],(499/11520)),([30,30],(313/6912)),([30,30,30],(5/384)),([30,30,30,30],(23/15552)),([30,30,30,30,30],(7/116640))],![⟨0,5,0⟩,⟨0,5,0⟩]),([([30],(-199/11520)),([30,30],(-149/6912)),([30,30,30],(-29/3456)),([30,30,30,30],(-19/15552)),([30,30,30,30,30],(-7/116640))],![⟨0,6,0⟩,⟨0,6,0⟩]),([([30],(17/3840)),([30,30],(41/6912)),([30,30,30],(1/384)),([30,30,30,30],(7/15552)),([30,30,30,30,30],(1/38880))],![⟨0,7,0⟩,⟨0,7,0⟩]),([([30],(-1/1920)),([30,30],(-5/6912)),([30,30,30],(-7/20736)),([30,30,30,30],(-1/15552)),([30,30,30,30,30],(-1/233280))],![⟨0,8,0⟩,⟨0,8,0⟩])]
noncomputable def wq1 : TensorCode 2 := [([([],(-1/8)),([30],(-1591/11520)),([30,30],(-325/6912)),([30,30,30],(-83/10368)),([30,30,30,30],(-11/15552)),([30,30,30,30,30],(-1/38880))],![⟨1,0,0⟩,⟨1,0,0⟩]),([([],(-1/4)),([30],(659/5760)),([30,30],(385/3456)),([30,30,30],(143/5184)),([30,30,30,30],(23/7776)),([30,30,30,30,30],(7/58320))],![⟨1,1,0⟩,⟨1,1,0⟩]),([([],(3/8)),([30],(347/1280)),([30,30],(-29/2304)),([30,30,30],(-79/3456)),([30,30,30,30],(-19/5184)),([30,30,30,30,30],(-7/38880))],![⟨1,2,0⟩,⟨1,2,0⟩]),([([30],(-223/576)),([30,30],(-319/1728)),([30,30,30],(-35/1296)),([30,30,30,30],(-5/3888))],![⟨1,3,0⟩,⟨1,3,0⟩]),([([30],(499/2304)),([30,30],(1565/6912)),([30,30,30],(25/384)),([30,30,30,30],(115/15552)),([30,30,30,30,30],(7/23328))],![⟨1,4,0⟩,⟨1,4,0⟩]),([([30],(-199/1920)),([30,30],(-149/1152)),([30,30,30],(-29/576)),([30,30,30,30],(-19/2592)),([30,30,30,30,30],(-7/19440))],![⟨1,5,0⟩,⟨1,5,0⟩]),([([30],(119/3840)),([30,30],(287/6912)),([30,30,30],(7/384)),([30,30,30,30],(49/15552)),([30,30,30,30,30],(7/38880))],![⟨1,6,0⟩,⟨1,6,0⟩]),([([30],(-1/240)),([30,30],(-5/864)),([30,30,30],(-7/2592)),([30,30,30,30],(-1/1944)),([30,30,30,30,30],(-1/29160))],![⟨1,7,0⟩,⟨1,7,0⟩]),([([],(-1/8)),([30],(659/11520)),([30,30],(385/6912)),([30,30,30],(143/10368)),([30,30,30,30],(23/15552)),([30,30,30,30,30],(7/116640))],![⟨2,0,0⟩,⟨2,0,0⟩])]
noncomputable def wq2 : TensorCode 2 := [([([],(3/8)),([30],(347/1280)),([30,30],(-29/2304)),([30,30,30],(-79/3456)),([30,30,30,30],(-19/5184)),([30,30,30,30,30],(-7/38880))],![⟨2,1,0⟩,⟨2,1,0⟩]),([([30],(-223/384)),([30,30],(-319/1152)),([30,30,30],(-35/864)),([30,30,30,30],(-5/2592))],![⟨2,2,0⟩,⟨2,2,0⟩]),([([30],(499/1152)),([30,30],(1565/3456)),([30,30,30],(25/192)),([30,30,30,30],(115/7776)),([30,30,30,30,30],(7/11664))],![⟨2,3,0⟩,⟨2,3,0⟩]),([([30],(-199/768)),([30,30],(-745/2304)),([30,30,30],(-145/1152)),([30,30,30,30],(-95/5184)),([30,30,30,30,30],(-7/7776))],![⟨2,4,0⟩,⟨2,4,0⟩]),([([30],(119/1280)),([30,30],(287/2304)),([30,30,30],(7/128)),([30,30,30,30],(49/5184)),([30,30,30,30,30],(7/12960))],![⟨2,5,0⟩,⟨2,5,0⟩]),([([30],(-7/480)),([30,30],(-35/1728)),([30,30,30],(-49/5184)),([30,30,30,30],(-7/3888)),([30,30,30,30,30],(-7/58320))],![⟨2,6,0⟩,⟨2,6,0⟩]),([([],(1/8)),([30],(347/3840)),([30,30],(-29/6912)),([30,30,30],(-79/10368)),([30,30,30,30],(-19/15552)),([30,30,30,30,30],(-7/116640))],![⟨3,0,0⟩,⟨3,0,0⟩]),([([30],(-223/576)),([30,30],(-319/1728)),([30,30,30],(-35/1296)),([30,30,30,30],(-5/3888))],![⟨3,1,0⟩,⟨3,1,0⟩]),([([30],(499/1152)),([30,30],(1565/3456)),([30,30,30],(25/192)),([30,30,30,30],(115/7776)),([30,30,30,30,30],(7/11664))],![⟨3,2,0⟩,⟨3,2,0⟩])]
noncomputable def wq3 : TensorCode 2 := [([([30],(-199/576)),([30,30],(-745/1728)),([30,30,30],(-145/864)),([30,30,30,30],(-95/3888)),([30,30,30,30,30],(-7/5832))],![⟨3,3,0⟩,⟨3,3,0⟩]),([([30],(119/768)),([30,30],(1435/6912)),([30,30,30],(35/384)),([30,30,30,30],(245/15552)),([30,30,30,30,30],(7/7776))],![⟨3,4,0⟩,⟨3,4,0⟩]),([([30],(-7/240)),([30,30],(-35/864)),([30,30,30],(-49/2592)),([30,30,30,30],(-7/1944)),([30,30,30,30,30],(-7/29160))],![⟨3,5,0⟩,⟨3,5,0⟩]),([([30],(-223/2304)),([30,30],(-319/6912)),([30,30,30],(-35/5184)),([30,30,30,30],(-5/15552))],![⟨4,0,0⟩,⟨4,0,0⟩]),([([30],(499/2304)),([30,30],(1565/6912)),([30,30,30],(25/384)),([30,30,30,30],(115/15552)),([30,30,30,30,30],(7/23328))],![⟨4,1,0⟩,⟨4,1,0⟩]),([([30],(-199/768)),([30,30],(-745/2304)),([30,30,30],(-145/1152)),([30,30,30,30],(-95/5184)),([30,30,30,30,30],(-7/7776))],![⟨4,2,0⟩,⟨4,2,0⟩]),([([30],(119/768)),([30,30],(1435/6912)),([30,30,30],(35/384)),([30,30,30,30],(245/15552)),([30,30,30,30,30],(7/7776))],![⟨4,3,0⟩,⟨4,3,0⟩]),([([30],(-7/192)),([30,30],(-175/3456)),([30,30,30],(-245/10368)),([30,30,30,30],(-35/7776)),([30,30,30,30,30],(-7/23328))],![⟨4,4,0⟩,⟨4,4,0⟩]),([([30],(499/11520)),([30,30],(313/6912)),([30,30,30],(5/384)),([30,30,30,30],(23/15552)),([30,30,30,30,30],(7/116640))],![⟨5,0,0⟩,⟨5,0,0⟩])]
noncomputable def wq4 : TensorCode 2 := [([([30],(-199/1920)),([30,30],(-149/1152)),([30,30,30],(-29/576)),([30,30,30,30],(-19/2592)),([30,30,30,30,30],(-7/19440))],![⟨5,1,0⟩,⟨5,1,0⟩]),([([30],(119/1280)),([30,30],(287/2304)),([30,30,30],(7/128)),([30,30,30,30],(49/5184)),([30,30,30,30,30],(7/12960))],![⟨5,2,0⟩,⟨5,2,0⟩]),([([30],(-7/240)),([30,30],(-35/864)),([30,30,30],(-49/2592)),([30,30,30,30],(-7/1944)),([30,30,30,30,30],(-7/29160))],![⟨5,3,0⟩,⟨5,3,0⟩]),([([30],(-199/11520)),([30,30],(-149/6912)),([30,30,30],(-29/3456)),([30,30,30,30],(-19/15552)),([30,30,30,30,30],(-7/116640))],![⟨6,0,0⟩,⟨6,0,0⟩]),([([30],(119/3840)),([30,30],(287/6912)),([30,30,30],(7/384)),([30,30,30,30],(49/15552)),([30,30,30,30,30],(7/38880))],![⟨6,1,0⟩,⟨6,1,0⟩]),([([30],(-7/480)),([30,30],(-35/1728)),([30,30,30],(-49/5184)),([30,30,30,30],(-7/3888)),([30,30,30,30,30],(-7/58320))],![⟨6,2,0⟩,⟨6,2,0⟩]),([([30],(17/3840)),([30,30],(41/6912)),([30,30,30],(1/384)),([30,30,30,30],(7/15552)),([30,30,30,30,30],(1/38880))],![⟨7,0,0⟩,⟨7,0,0⟩]),([([30],(-1/240)),([30,30],(-5/864)),([30,30,30],(-7/2592)),([30,30,30,30],(-1/1944)),([30,30,30,30,30],(-1/29160))],![⟨7,1,0⟩,⟨7,1,0⟩]),([([30],(-1/1920)),([30,30],(-5/6912)),([30,30,30],(-7/20736)),([30,30,30,30],(-1/15552)),([30,30,30,30,30],(-1/233280))],![⟨8,0,0⟩,⟨8,0,0⟩])]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
noncomputable def zZcn : TensorCode 2 := wq0 ++ wq1 ++ wq2 ++ wq3 ++ wq4
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZcq : ∀ a ∈ zZcn,∀ j,(a.2 j).degree ≤ 8 := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZcp : ∀ a ∈ zZcn,Bounded 31 a.1 := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZcr : F42.encode zZcn=mul (powerCode (subCode (constCode 1) (zZ14 (0:Fin 2) 1)) 2) (zZn (scale (2/3) (varCode 30)) (zZ14 (0:Fin 2) 1) 5) := by
  decide +kernel
noncomputable def weight : TensorCode 2 := [([([],(1/4))],![⟨0,0,0⟩,⟨0,0,0⟩]),([([],(-1/2))],![⟨0,1,0⟩,⟨0,1,0⟩]),([([],(1/4))],![⟨0,2,0⟩,⟨0,2,0⟩]),([([],(-1/2))],![⟨1,0,0⟩,⟨1,0,0⟩]),([([],(1/2))],![⟨1,1,0⟩,⟨1,1,0⟩]),([([],(1/4))],![⟨2,0,0⟩,⟨2,0,0⟩])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZcj : ∀ a ∈ weight,∀ j,(a.2 j).degree ≤ 8 := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZci : ∀ a ∈ weight,Bounded 31 a.1 := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZck : F42.encode weight=powerCode (subCode (constCode 1) (zZ14 (0:Fin 2) 1)) 2 := by
  decide +kernel
noncomputable def liftTwo (i j : Fin 3) (p : TensorCode 2) : TensorCode 3 :=
  p.map fun a => (a.1,fun k => if k=i then a.2 0 else if k=j then a.2 1 else ⟨0,0,0⟩)
noncomputable def tensorProduct {r : ℕ} (p q : TensorCode r) : TensorCode r :=
  p.flatMap fun a => q.map fun b => (F31.mul a.1 b.1,fun j => (a.2 j).add (b.2 j))
noncomputable def zZcu : TensorCode 3 :=
  tensorProduct (liftTwo 0 1 weight) ((liftTwo 0 2 qFive)++(liftTwo 1 2 qFive))
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZcx : ∀ a ∈ zZcu,∀ j,(a.2 j).degree ≤ 8 := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZcw : ∀ a ∈ zZcu,Bounded 31 a.1 := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZcy : F42.encode zZcu=mul (powerCode (subCode (constCode 1) (zZ14 (0:Fin 3) 1)) 2) (add (zZn (scale (2/3) (varCode 30)) (zZ14 (0:Fin 3) 2) 5) (zZn (scale (2/3) (varCode 30)) (zZ14 (1:Fin 3) 2) 5)) := by
  decide +kernel
end F43
namespace F33
open F31 F25 F42 F20
noncomputable def qSevenRaw : Code := F42.integral F43.qSeven
def zZ8j : F42.integral F43.qSeven=qSevenRaw := by delta qSevenRaw <;> rfl
noncomputable def logFiveRaw : Code := F42.integral F43.logFive
def zZ5w : F42.integral F43.logFive=logFiveRaw := by delta logFiveRaw <;> rfl
noncomputable def jTwoRaw : Code := F42.integral F43.jTwo
def zZ5i : F42.integral F43.jTwo=jTwoRaw := by delta jTwoRaw <;> rfl
noncomputable def qFiveRaw : Code := F42.integral F43.qFive
def zZ8e : F42.integral F43.qFive=qFiveRaw := by delta qFiveRaw <;> rfl
noncomputable def zZco : Code := F42.integral F43.zZcn
def zZcs : F42.integral F43.zZcn=zZco := by delta zZco <;> rfl
noncomputable def weightRaw : Code := F42.integral F43.weight
def zZcl : F42.integral F43.weight=weightRaw := by delta weightRaw <;> rfl
noncomputable def zZd6 : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,k => k%32 :: zZd6 n (k/32)
noncomputable def zZd7 (keys ds : Array ℕ) : ℕ → ℕ → List ℕ → Code
  | 0,_,_ => []
  | n+1,prev,a::b::xs =>
      let q := ((prev:ℤ)+F13.signed a).toNat
      let k := keys.getD (q/6) 0
      (zZd6 (k%4) (k/4) ++ List.replicate (q%6) 30,
        (F13.signed b:ℚ)/((ds.getD (q%6) 1:ℕ):ℚ)) :: zZd7 keys ds n q xs
  | _,_,_ => []
noncomputable def zZd8 : Array ℕ := #[1,21,25,117,130,386,646,654,774,782,1034,1042,1162,1170,1410,1430,1434,1538,1558,1562,1698,1702,1826,1830,3718,3726,3758,3762,3,4227,8451,12419,12675,16643,16899,20483,20615,20747,20871,21003,21123,24579,24711,24843,24967,25099,25219,25347,28675,29315,29443,33031,33163,33287,33795,37127,37259,37383,37891,38019,41987,42115,45187,45443,45703,45831,46091,46219,46467,49283,49539,49799,49927,50187,50315,50563,53507,53763,53899,54027,54279,54407,54915,57603,57859,57995,58123,58375,58503,59011,118787,118919,119051,119175,119183,119307,119315,119427,119447,119555,119575,119579,119683,119703,119707,119843,119971,119975,120099,120103,120199,120207,120239,120327,120335,120367,120459,120467,120503,120587,120595,120631,122499,122519,122523,122527,122615]
noncomputable def zZd9 : Array ℕ := #[4,5760,3456,10368,7776,116640]
noncomputable def zZdd : Code :=
  zZd7 zZd8 zZd9 130 0
    (F13.decodeWords #[0xdd73002bf0c02c00c280c0be70c130c15f40c14df0c0e940c05d00c05d01802df06807c0c05cf09a1170c03fc0c14d43009e00c18af0c068c3009e00c0ecf0c019b2402ff0c06800c12bf3002ff0c03800c300c109f0c170c20d40c21df0c16f40c09d00c09d01814d30680019c0c09cf09b9020398020c0206a40301fc0224,0x30c02bc0c01df0c019c0c300c3018070680140c2f09a11b0c03940c018c300a800c18ff0c06a0300a800c0eff0c019f2403bf0c07800c0fd73003bf0c03c00c380c0d870c1b0c16a00c11df0c0ca00c04a00c04a018018b068001a00c049f09a1130c02f00c02e03007e00c13af0c04ec3007e00c0bcf0c7b2402bf0c05800c,0x30c1c0c043001800c02bf0c503001800c01bf0c0f243f0c01800c01a7303f0c400c080c770c030c01f00c019f0c700c200c2018030680100c1f09a1030c280c083001a00c038f0c643001a00c01ef0c13243f0c01800c01d7303f0c400c080c01a70c])
noncomputable def zZde : Code :=
  zZd7 zZd8 zZd9 127 0
    (F13.decodeWords #[0xc04ff4814bf0c2780780cc80c7c2428b70c05cf48169718058030309c1812e33001fc2401f401d87b1805d00a991724049401fc18cf6c05ff0c03801830301cc00c28af1801e31806800c05ff4819bf0c33d0780fe00c019c243eb70c09cf481bdf1806a43049d0181fcf3022a8240c9f01d8019b1809d007d50305e80302e8,0xe70c2f4803d718683004bc1801a3300c241401d81318300a991b2403b001fc049f6c06ff0c03c01838301ec00c22cf1801f31807800c06ff481aff0c2eb07810a80c01a02425ff0c049f481cf71806bc302dec180ed330542401f401d8019f1804a00a991324038401fc05cf6c04ff0c02c018283017800c1dff1801b7180580,0x3242001fc1f6c7f0c4018083003c00c02ef181b1801800c7f4802ff0c04907801d80c102402df0c1f4803871854300394186b300c240c01d80f18200a9903242c01fc2f6c7f0c4018083004800c03df181f1801800c7f4803bf0c05a07802880c142403])
noncomputable def zZdf : Code :=
  zZd7 zZd8 zZd9 174 0
    (F13.decodeWords #[0xaaf0c05d00c02e73001af01843e2402e7089d0b2401fe180aa9540aaa0c09e03c0c970c03860c0c973c23da0c10ef0c09e03c07a70c4d0c07a73c17c20c04e80c02ff0c03800c03800c13873008a83002ff0c01c00c180c01c00c10b7480c3c16c60c10ef0c09d00c04e7300aa901844e2404e7078d0205ac02180102b8023c,0xc00c03c00c10ab3006e03003bf0c01e00c1c0c01e00c0da3480e3c02c80c08ef0c04a00c028f304501845024028f089d092401b81801af5401b00c07e03c09d70c02b60c09d73c18aa0c0aaf0c07e03c05e70c3d0c05e73c0ed20c02e80c02bf0c02c00c02c00c0e933006883002bf0c01a00c140c01a00c0bfb480a3c048e0c,0x89d012414180354040c01a03c01c70c320c01c73c02ee0c6f0c01a03c770c090c773c01a60c180c3f0c400c400c01e33058303f0c200c040c200c01ab48023c1a0c6f0c300c17300301840a2417089d0d2401ca184554460c0a803c0cbf0c03900c0cbf3c19b00c08ef0c0a803c07bf0c4f0c07bf3c0cf00c02900c03bf0c03,0x1240e180154020c01803c019f0c280c019f3c02980c4f0c01803c5f0c070c5f3c780c100c3f0c400c400c01b33040303f0c200c040c200c7b48023c100c4f0c200c0f3001018408240f])
noncomputable def zZdg : Code :=
  zZd7 zZd8 zZd9 241 0
    (F13.decodeWords #[0xfc180bd818118f540b9f180183300d901805d43c1fef1814d302c2670c02e00c02df02c1170c02f80c0eff1805ff0c06800c07bf0c12cf0c05ff0c03800c300c0abf0c14ef0c540c11a00c04fb0c0bd70c11900c0ba00c02880c0d8f0c0ba70c1ff00c29a808910705e80402c201830c05d40c14d3029d1001f0070c07240400,0x673004c41802e03c031802df02c201830c018c0c018b02c1130c02882404ff0c05800c05bf0c0cff0c04ff0c02c00c280c07ff0c0ebf0c400c0db80c03f30c04a70c08d00c08e80c01d00c04c30c05bf0c040c05c00a99182402f701cc0f803c06800c05ff4807c00c12d06006800c02ff182f300ac00c14f018533c119f1804,0x8c3c01ec18018b02c20f0c080c0702c11b0c02902406ff0c07800c05ff0c0daf0c06ff0c03c00c380c09bf0c0ecf0c4c0c10d80c04f70c300c04a00c0b880c02880c01ec0c02970c01eb0c02980a9914240287028805800c04ff4805c00c0d806005800c02bf18273008800c0ec0183f3c0db71803f41804a81808cf5408e718,0x2f5401a7180f301b18083c1c180702c20b0c040c0302c1030c18247f0c01800c3f0c019f0c7f0c400c080c7f0c019f0c080c01f80c4b0c170c300c01a80c200c1c0c0f0c1b0c100a991c24028f028807800c06ff4806800c0db06007800c03bf18373009c00c0ed0184b3c10d71804f8182f18049f540b871801833001eb1801,0xf028801800c7f5401906001800c3f180730400c7018033c01a718381810181f5477180b301318043c14180318030c10247f0c018018018f0c7f0c400c080c3f0c6f0c040c01a80c370c0f0c200c780c180c140c070c130c080a99042417028801800c7f48400c01a06001800c3f18073001800c01a018073c01f7184c181818,0x424])
noncomputable def zZdh : Code :=
  zZd7 zZd8 zZd9 0 0
    (F13.decodeWords #[])
noncomputable def zZdi : Code :=
  zZd7 zZd8 zZd9 377 0
    (F13.decodeWords #[0xfb0c09e03c07a70c4d0c11873c26920c06840c02ff0c03800c06800c1987301ae83002ff0c01c00c180c04c00c13b73c2f0c10ac3c16de0c31c30c2bb00c1bdb0c09cf0c09cf180aaa0c4d0c06840c09cf604e2406836c09d00ba902300302c40118020c020c020c0205ac0218010c010c0130010c0301e4020c040c02240100,0x603e2403e36c05d00b9d0c0c02950c0ea60c0aaa0c09df0c0c980c03850c15f80c3c890c16fc0c09df0c07a80c4e0c11880c26910c06830c03800c02ff0c05ff0c19880c1ae70c03800c01bf0c230c04bf0c13b80c02c60c10ab0c25830c31c40c2baf0c1bdc0c09d00c09d01814d30c09e03c0c970c03860c15f73c3c8a0c16,0xc0ebc0c01f40c0bf10c08c10c20a40c1aaf0c10fc0c05d00c05d01802df0c07e03c09d70c02b60c11b73c2bda0c0f9b0c07e03c05e70c3d0c0dc73c1aa20c03e40c02bf0c02c00c05800c13933013e03002bf0c01a00c140c03e00c0ebb3c270c0bf23c04a20c20a30c1ab00c10fb0c05cf0c05cf1801b00c3d0c03e40c05cf,0x3003bf0c01e00c1c0c05a00c10e33c370c0d963c02e40c1f8f0c16800c0eaf0c049f0c049f18460c4f0c03b00c049f60502403af6c04a00b9d0a0c01cb0c04a00c01b00c07df0c09d80c02b50c11b80c2bd90c0f9c0c07df0c05e80c3e0c0dc80c1aa10c03e30c02c00c02bf0c04ff0c13940c13df0c02c00c019f0c1d0c03df,0x32af0c0f900c09ff0c07c00c500c11c00c1bef0c03af0c03c00c03bf0c06ff0c17ac0c16b70c03c00c01df0c290c059f0c10e40c029e0c0d950c06bd0c1f900c15ff0c0eb00c04a00c04a018018b0c0a803c0cbf0c03900c16bf3c32b00c0f8f0c0a803c07bf0c4f0c11bf3c1bf00c03b00c03bf0c03c00c07800c17ab3016b8,0x3ac0c028f0c01b40c300c3018070c01a03c01c70c320c02e73c05fe0c01d30c01a03c770c090c02973c03960c2c0c3f0c400c01800c02e33002b0303f0c200c040c600c01eb3c070c01aa3c1e0c03ab0c02900c01b30c2f0c2f18040c090c2c0c2f600a242b6c300b9d0e0c01e50c03da0c460c09ff0c0cc00c038f0c16c00c,0xc3f0c400c01800c02b33001e8303f0c200c040c600c01bb3c070c7a3c140c02bf0c01c00c7f0c1f0c1f18020c070c200c1f6008241f6c200b9d020c170c2c0c040c019f0c01c80c310c02e80c05fd0c01d40c019f0c780c0a0c02980c03950c2b0c400c3f0c7f0c02e40c02af0c400c1f0c050c5f0c01ec0c200c01a90c490c,0x20c110c1e0c020c7f0c01a00c270c02a00c04d70c01a00c7f0c600c080c01e00c02b70c1f0c400c3f0c7f0c02b40c01e70c400c1f0c050c5f0c01bc0c1a0c790c310c02c00c01bf0c01800c200c2018030c01803c019f0c280c029f3c04d80c019f0c01803c5f0c070c01df3c02b80c20])
noncomputable def zZda (j : ℕ) : TensorCode 3 :=
  F43.tensorProduct
    (((F43.liftTwo 0 1 F43.weight).drop j).take 1)
    ((F43.liftTwo 0 2 F43.qFive)++
      (F43.liftTwo 1 2 F43.qFive))
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZdj : integral (zZda 0)=zZdd := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZdk : integral (zZda 1)=zZde := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZdl : integral (zZda 2)=zZdf := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZdm : integral (zZda 3)=zZdg := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZdn : integral (zZda 4)=zZdh := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZdo : integral (zZda 5)=zZdi := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZdb : F43.zZcu=
  zZda 0 ++ zZda 1 ++ zZda 2 ++ zZda 3 ++ zZda 4 ++ zZda 5 := by decide +kernel
def zZdc {r : ℕ} (v : ℕ → ℝ) (a b : TensorCode r) :
    eval v (integral (a++b))=eval v (integral a)+eval v (integral b) := by
  simp only [integral,List.map_append,zZ2x,List.sum_append]
noncomputable def zZcv : Code := zZj [zZdd,zZde,zZdf,zZdg,zZdh,zZdi]
def zZcz (v : ℕ → ℝ) :
    eval v (integral F43.zZcu)=eval v zZcv := by
  rw [zZdb]
  simp only [zZdc,zZdj,zZdk,zZdl,zZdm,zZdn,zZdo]
  rw [zZcv,zZ2x]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
noncomputable def energy7 : Code := [([0],(566977914879664519/1024000000000000000)),([1],-1),([3],(-1668696727366317/32000000000000000)),([5],(201050152050390489/1024000000000000000)),([6],(-38656037418929623/1024000000000000000)),([7],(1142404568223919/1024000000000000000)),([11],(7499508649853/500000000000000)),([12],(-676574882233151/512000000000000000)),([0,0],(-80996844982809217/1024000000000000000)),([1,1],(1/2)),([2,2],(17668696727366317/32000000000000000)),([1,3],(1668696727366317/32000000000000000)),([3,3],(477729911550441/3200000000000000)),([2,4],(-6925964396461319/32000000000000000)),([4,4],(72319254764998923/256000000000000000)),([0,5],(-669886300905459/128000000000000000)),([5,5],(-126093583943949303/1024000000000000000)),([0,6],(669886300905459/64000000000000000)),([5,6],(2842745856225253/32000000000000000)),([6,6],(-300594650882867/3200000000000000)),([5,7],(-163200652603417/32000000000000000)),([6,7],(163200652603417/8000000000000000)),([7,7],(-163200652603417/16000000000000000)),([8,8],(-48457470633886281/256000000000000000)),([8,9],(23884371418025943/128000000000000000)),([9,9],(-273115851226977/2560000000000000)),([8,10],(-163200652603417/12800000000000000)),([9,10],(489601957810251/16000000000000000)),([10,10],(-163200652603417/16000000000000000)),([1,11],(-7499508649853/500000000000000)),([3,11],(-102302585522890929/512000000000000000)),([11,11],(11062371268615227/64000000000000000)),([1,12],(676574882233151/512000000000000000)),([3,12],(2029724646699453/64000000000000000)),([11,12],(-676574882233151/6400000000000000)),([12,12],(676574882233151/16000000000000000)),([2,13],(21228466790323133/256000000000000000)),([4,13],(-202979903552009463/512000000000000000)),([13,13],(15121820562014133/64000000000000000)),([2,14],(-4736024175632057/512000000000000000)),([4,14],(4736024175632057/64000000000000000)),([13,14],(-4736024175632057/32000000000000000)),([14,14],(676574882233151/16000000000000000))]
noncomputable def entropy : Code := [([3],(-77/240)),([11],(13/320)),([0,0],(-661/960)),([2,2],(77/240)),([1,3],(77/240)),([3,3],(733/960)),([2,4],(-9/8)),([4,4],(209/192)),([0,5],(-1/160)),([5,5],(-13/24)),([0,6],(1/80)),([5,6],(1/10)),([6,6],(-1/10)),([8,8],(-37/60)),([8,9],(1/5)),([9,9],(-1/10)),([1,11],(-13/320)),([3,11],(-39/80)),([11,11],(13/40)),([2,13],(13/64)),([4,13],(-13/16)),([13,13],(13/40)),([0,29],(661/960)),([5,29],(127/960)),([6,29],(-1/160))]
noncomputable def j2 : Code := [([3],(-1/4)),([0,0],(-1/4)),([2,2],(1/4)),([1,3],(1/4)),([3,3],(1/2)),([2,4],(-3/4)),([4,4],(1/2)),([0,29],(1/4))]
noncomputable def coef0 : Code := [([0],(79531/144000)),([1],-1),([3],(-1/4)),([5],(559/1920)),([6],(-35/1152)),([7],(1/960)),([1,1],(1/2)),([2,2],(999/1000)),([1,3],(1/4)),([2,4],(-1/4))]
noncomputable def coef1 : Code := [([0],(13019447/23328000)),([1],-1),([3],(-623/2430)),([5],(271201/933120)),([6],(-3151/103680)),([7],(979/933120)),([11],(101/38880)),([12],(-17/103680)),([0,0],(-3187/311040)),([0,1],(-1/108)),([1,1],(1/2)),([2,2],(243557/243000)),([0,3],(1/108)),([1,3],(623/2430)),([3,3],(823/77760)),([2,4],(-5267/19440)),([4,4],(41/1944)),([0,5],(-3067/311040)),([5,5],(-2083/155520)),([0,6],(181/155520)),([5,6],(91/15552)),([6,6],(-1/360)),([0,7],(-1/12960)),([5,7],(-1/3240)),([6,7],(1/1620)),([8,8],(-439/25920)),([8,9],(689/77760)),([9,9],(-1/324)),([8,10],(-1/1620)),([9,10],(1/1620)),([1,11],(-101/38880)),([3,11],(-5249/311040)),([11,11],(247/25920)),([1,12],(17/103680)),([3,12],(13/8640)),([11,12],(-13/6480)),([2,13],(1453/155520)),([4,13],(-1705/62208)),([13,13],(91/8640)),([2,14],(-23/34560)),([4,14],(13/5184)),([13,14],(-13/6480)),([0,1,1],(1/216)),([0,2,2],(-1/72)),([0,1,3],(-1/108)),([0,2,4],(1/108))]
noncomputable def coef2 : Code := [([0],(177530807/314928000)),([1],-1),([3],(-114943/437400)),([5],(2030237/6998400)),([6],(-1913759/62985600)),([7],(13303/12597120)),([11],(27481/5248800)),([12],(-6937/20995200)),([0,0],(-215671/10497600)),([0,1],(-31739/1749600)),([1,1],(1/2)),([2,2],(1099639/1093500)),([0,3],(4133/218700)),([1,3],(114943/437400)),([3,3],(823/38880)),([2,4],(-191579/656100)),([4,4],(440381/10497600)),([0,5],(-46303/2332800)),([1,5],(-181/1749600)),([3,5],(-7/58320)),([5,5],(-557863/20995200)),([0,6],(24487/10497600)),([1,6],(11/583200)),([3,6],(1/9720)),([5,6],(121013/10497600)),([6,6],(-227/43740)),([0,7],(-167/1049760)),([5,7],(-799/1312200)),([6,7],(763/656100)),([7,7],(1/18225)),([2,8],(107/437400)),([4,8],(-187/1749600)),([8,8],(-351487/10497600)),([2,9],(-11/194400)),([4,9],(23/145800)),([8,9],(180287/10497600)),([9,9],(-1511/262440)),([8,10],(-79/65610)),([9,10],(727/656100)),([10,10],(1/18225)),([0,11],(-163/1749600)),([1,11],(-27481/5248800)),([3,11],(-702413/20995200)),([5,11],(-167/874800)),([6,11],(-7/72900)),([11,11],(48769/2624400)),([0,12],(17/1166400)),([1,12],(6937/20995200)),([3,12],(2557/874800)),([5,12],(1/36450)),([6,12],(-1/18225)),([11,12],(-931/262440)),([12,12],(-17/72900)),([2,13],(196051/10497600)),([4,13],(-1133171/20995200)),([8,13],(-149/874800)),([9,13],(-1/14580)),([13,13],(1973/97200)),([2,14],(-9233/6998400)),([4,14],(12479/2624400)),([8,14],(1/18225)),([9,14],(-1/18225)),([13,14],(-4349/1312200)),([14,14],(-17/72900)),([0,1,1],(31739/3499200)),([0,2,2],(-979/34992)),([0,1,3],(-4133/218700)),([0,3,3],(-347/1166400)),([0,2,4],(33797/1749600)),([0,4,4],(-85/139968)),([0,0,5],(161/388800)),([1,1,5],(181/3499200)),([2,2,5],(-253/874800)),([1,3,5],(7/58320)),([2,4,5],(589/874800)),([0,5,5],(263/1749600)),([0,0,6],(-1/291600)),([1,1,6],(-11/1166400)),([2,2,6],(67/1166400)),([1,3,6],(-1/9720)),([2,4,6],(-37/145800)),([0,5,6],(-287/874800)),([0,6,6],(1/18225)),([0,0,7],(1/291600)),([0,5,7],(1/36450)),([0,6,7],(-1/18225)),([1,2,8],(-107/437400)),([2,3,8],(-37/64800)),([1,4,8],(187/1749600)),([0,8,8],(281/874800)),([1,2,9],(11/194400)),([2,3,9],(7/48600)),([1,4,9],(-23/145800)),([0,8,9],(-353/874800)),([0,9,9],(1/12150)),([0,8,10],(1/18225)),([0,9,10],(-1/18225)),([0,1,11],(163/1749600)),([0,3,11],(1973/3499200)),([1,5,11],(167/874800)),([1,6,11],(7/72900)),([2,8,11],(413/874800)),([2,9,11],(-17/72900)),([0,11,11],(-13/58320)),([0,1,12],(-17/1166400)),([0,3,12],(-13/97200)),([1,5,12],(-1/36450)),([1,6,12],(1/18225)),([2,8,12],(-1/18225)),([2,9,12],(1/18225)),([0,11,12],(13/72900)),([0,2,13],(-37/97200)),([0,4,13],(613/699840)),([2,5,13],(-323/874800)),([2,6,13],(19/72900)),([1,8,13],(149/874800)),([1,9,13],(1/14580)),([0,13,13],(-91/291600)),([0,2,14],(23/388800)),([0,4,14],(-13/58320)),([2,5,14],(1/36450)),([2,6,14],(-1/18225)),([1,8,14],(-1/18225)),([1,9,14],(1/18225)),([0,13,14],(13/72900))]
noncomputable def coef3 : Code := [([0],(6452567297/11337408000)),([1],-1),([3],(-12717637/47239200)),([5],(656504819/2267481600)),([6],(-7648793/251942400)),([7],(481717/453496320)),([11],(1494473/188956800)),([12],(-125687/251942400)),([0,0],(-23351611/755827200)),([0,1],(-419443/15746400)),([1,1],(1/2)),([2,2],(238311989/236196000)),([0,3],(3643529/125971200)),([1,3],(12717637/47239200)),([3,3],(1198691/37791360)),([2,4],(-410899/1312200)),([4,4],(7871921/125971200)),([0,5],(-7549387/251942400)),([1,5],(-4997/15746400)),([3,5],(-9217/25194240)),([5,5],(-1243871/31492800)),([0,6],(1323541/377913600)),([1,6],(1847/31492800)),([3,6],(1343/4199040)),([5,6],(2139863/125971200)),([6,6],(-2263/314928)),([0,7],(-1859/7558272)),([5,7],(-42437/47239200)),([6,7],(38399/23619600)),([7,7],(673/3936600)),([2,8],(3947/5248800)),([4,8],(-6847/20995200)),([8,8],(-18733301/377913600)),([2,9],(-1847/10497600)),([4,9],(30883/62985600)),([8,9],(3129937/125971200)),([9,9],(-37583/4723920)),([8,10],(-16571/9447840)),([9,10],(34361/23619600)),([10,10],(673/3936600)),([0,11],(-12061/41990400)),([1,11],(-1494473/188956800)),([3,11],(-37531009/755827200)),([5,11],(-2327/3936600)),([6,11],(-587/1968300)),([11,11],(319799/11809800)),([0,12],(5713/125971200)),([1,12],(125687/251942400)),([3,12],(66743/15746400)),([5,12],(673/7873200)),([6,12],(-673/3936600)),([11,12],(-43111/9447840)),([12,12],(-5713/7873200)),([2,13],(10568903/377913600)),([4,13],(-60099643/755827200)),([8,13],(-4153/7873200)),([9,13],(-67/314928)),([13,13],(12763/437400)),([2,14],(-1479227/755827200)),([4,14],(9893/1476225)),([8,14],(673/3936600)),([9,14],(-673/3936600)),([13,14],(-181277/47239200)),([14,14],(-5713/7873200)),([0,1,1],(419443/31492800)),([0,2,2],(-1064999/25194240)),([0,1,3],(-3643529/125971200)),([0,3,3],(-38531/41990400)),([0,2,4],(3806387/125971200)),([0,4,4],(-3151/1679616)),([0,0,5],(19729/15746400)),([1,1,5],(4997/31492800)),([2,2,5],(-112301/125971200)),([1,3,5],(9217/25194240)),([2,4,5],(262163/125971200)),([0,5,5],(58723/125971200)),([0,0,6],(-673/62985600)),([1,1,6],(-1847/62985600)),([2,2,6],(5627/31492800)),([1,3,6],(-1343/4199040)),([2,4,6],(-49727/62985600)),([0,5,6],(-7123/6998400)),([0,6,6],(673/3936600)),([0,0,7],(673/62985600)),([0,5,7],(673/7873200)),([0,6,7],(-673/3936600)),([1,2,8],(-3947/5248800)),([2,3,8],(-111127/62985600)),([1,4,8],(6847/20995200)),([0,8,8],(62761/62985600)),([1,2,9],(1847/10497600)),([2,3,9],(9407/20995200)),([1,4,9],(-30883/62985600)),([0,8,9],(-78913/62985600)),([0,9,9],(673/2624400)),([0,8,10],(673/3936600)),([0,9,10],(-673/3936600)),([0,1,11],(12061/41990400)),([0,3,11],(219629/125971200)),([1,5,11],(2327/3936600)),([1,6,11],(587/1968300)),([2,8,11],(3847/2624400)),([2,9,11],(-5713/7873200)),([0,11,11],(-4367/6298560)),([0,1,12],(-5713/125971200)),([0,3,12],(-4367/10497600)),([1,5,12],(-673/7873200)),([1,6,12],(673/3936600)),([2,8,12],(-673/3936600)),([2,9,12],(673/3936600)),([0,11,12],(4367/7873200)),([0,2,13],(-148181/125971200)),([0,4,13],(68381/25194240)),([2,5,13],(-3007/2624400)),([2,6,13],(3193/3936600)),([1,8,13],(4153/7873200)),([1,9,13],(67/314928)),([0,13,13],(-30569/31492800)),([0,2,14],(7727/41990400)),([0,4,14],(-4367/6298560)),([2,5,14],(673/7873200)),([2,6,14],(-673/3936600)),([1,8,14],(-673/3936600)),([1,9,14],(673/3936600)),([0,13,14],(4367/7873200))]
noncomputable def coef4 : Code := [([0],(65931816559/114791256000)),([1],-1),([3],(-87899477/318864600)),([5],(442222523/1530550080)),([6],(-77336627/2550916800)),([7],(49025599/45916502400)),([11],(40608779/3826375200)),([12],(-10237163/15305500800)),([0,0],(-158021887/3826375200)),([0,1],(-44312171/1275458400)),([1,1],(1/2)),([2,2],(201745289/199290375)),([0,3],(50180381/1275458400)),([1,3],(87899477/318864600)),([3,3],(10765357/255091680)),([2,4],(-159900511/478296900)),([4,4],(632211739/7652750400)),([0,5],(-205137611/5101833600)),([1,5],(-827509/1275458400)),([3,5],(-189551/255091680)),([5,5],(-797956487/15305500800)),([0,6],(35724473/7652750400)),([1,6],(51679/425152800)),([3,6],(28177/42515280)),([5,6],(169769047/7652750400)),([6,6],(-92603/10628820)),([0,7],(-258637/765275040)),([5,7],(-1123361/956593800)),([6,7],(953537/478296900)),([7,7],(14152/39858075)),([2,8],(491273/318864600)),([4,8],(-281951/425152800)),([8,8],(-498411953/7652750400)),([2,9],(-51679/141717600)),([4,9],(215939/212576400)),([8,9],(243183373/7652750400)),([9,9],(-1840579/191318760)),([8,10],(-216181/95659380)),([9,10],(783713/478296900)),([10,10],(14152/39858075)),([0,11],(-376421/637729200)),([1,11],(-40608779/3826375200)),([3,11],(-1000739287/15305500800)),([5,11],(-86447/70858800)),([6,11],(-98429/159432300)),([11,11],(66830081/1913187600)),([0,12],(8887/94478400)),([1,12],(10237163/15305500800)),([3,12],(3465473/637729200)),([5,12],(7076/39858075)),([6,12],(-14152/39858075)),([11,12],(-954281/191318760)),([12,12],(-8887/5904900)),([2,13],(284532209/7652750400)),([4,13],(-1589387809/15305500800)),([8,13],(-694381/637729200)),([9,13],(-935/2125764)),([13,13],(23627213/637729200)),([2,14],(-1459283/566870400)),([4,14],(15887671/1913187600)),([8,14],(14152/39858075)),([9,14],(-14152/39858075)),([13,14],(-3331711/956593800)),([14,14],(-8887/5904900)),([0,1,1],(44312171/2550916800)),([0,2,2],(-4827599/85030560)),([0,1,3],(-50180381/1275458400)),([0,3,3],(-1604113/850305600)),([0,2,4],(4464329/106288200)),([0,4,4],(-394159/102036672)),([0,0,5],(716369/283435200)),([1,1,5],(827509/2550916800)),([2,2,5],(-2336119/1275458400)),([1,3,5],(189551/255091680)),([2,4,5],(607633/141717600)),([0,5,5],(614491/637729200)),([0,0,6],(-1769/79716150)),([1,1,6],(-51679/850305600)),([2,2,6],(105001/283435200)),([1,3,6],(-28177/42515280)),([2,4,6],(-1044073/637729200)),([0,5,6],(-671099/318864600)),([0,6,6],(14152/39858075)),([0,0,7],(1769/79716150)),([0,5,7],(7076/39858075)),([0,6,7],(-14152/39858075)),([1,2,8],(-491273/318864600)),([2,3,8],(-4634701/1275458400)),([1,4,8],(281951/425152800)),([0,8,8],(656947/318864600)),([1,2,9],(51679/141717600)),([2,3,9],(65831/70858800)),([1,4,9],(-215939/212576400)),([0,8,9],(-826771/318864600)),([0,9,9],(7076/13286025)),([0,8,10],(14152/39858075)),([0,9,10],(-14152/39858075)),([0,1,11],(376421/637729200)),([0,3,11],(9166567/2550916800)),([1,5,11],(86447/70858800)),([1,6,11],(98429/159432300)),([2,8,11],(1934677/637729200)),([2,9,11],(-8887/5904900)),([0,11,11],(-183341/127545840)),([0,1,12],(-8887/94478400)),([0,3,12],(-183341/212576400)),([1,5,12],(-7076/39858075)),([1,6,12],(14152/39858075)),([2,8,12],(-14152/39858075)),([2,9,12],(14152/39858075)),([0,11,12],(183341/159432300)),([0,2,13],(-3090319/1275458400)),([0,4,13],(953341/170061120)),([2,5,13],(-1511387/637729200)),([2,6,13],(268253/159432300)),([1,8,13],(694381/637729200)),([1,9,13],(935/2125764)),([0,13,13],(-1283387/637729200)),([0,2,14],(973313/2550916800)),([0,4,14],(-183341/127545840)),([2,5,14],(7076/39858075)),([2,6,14],(-14152/39858075)),([1,8,14],(-14152/39858075)),([1,9,14],(14152/39858075)),([0,13,14],(183341/159432300))]
noncomputable def coef5 : Code := [([0],(299287203523/516560652000)),([1],-1),([3],(-2914613359/10331213040)),([5],(1191400607/4132485216)),([6],(-1250396617/41324852160)),([7],(44318573/41324852160)),([11],(12251993/918330048)),([12],(-3856123/4591650240)),([0,0],(-2138665063/41324852160)),([0,1],(-292357789/6887475360)),([1,1],(1/2)),([2,2],(262331490649/258280326000)),([0,3],(1382014621/27549901440)),([1,3],(2914613359/10331213040)),([3,3],(1086444521/20662426080)),([2,4],(-3672454189/10331213040)),([4,4],(8448186257/82649704320)),([0,5],(-2090216543/41324852160)),([1,5],(-7611131/6887475360)),([3,5],(-6927389/5509980288)),([5,5],(-133163627/2066242608)),([0,6],(240746279/41324852160)),([1,6],(45179/215233605)),([3,6],(1050787/918330048)),([5,6],(2237415701/82649704320)),([6,6],(-4181159/430467210)),([0,7],(-17989159/41324852160)),([5,7],(-14815297/10331213040)),([6,7],(2328287/1033121304)),([7,7],(528977/860934420)),([2,8],(3018953/1147912560)),([4,8],(-5158613/4591650240)),([8,8],(-1323739673/16529940864)),([2,9],(-45179/71744535)),([4,9],(24153767/13774950720)),([8,9],(3129090011/82649704320)),([9,9],(-1380029/129140163)),([8,10],(-28043663/10331213040)),([9,10],(8467573/5165606520)),([10,10],(528977/860934420)),([0,11],(-9280549/9183300480)),([1,11],(-12251993/918330048)),([3,11],(-2219046647/27549901440)),([5,11],(-7224247/3443737680)),([6,11],(-916751/860934420)),([11,11],(347521175/8264970432)),([0,12],(4478387/27549901440)),([1,12],(3856123/4591650240)),([3,12],(89406949/13774950720)),([5,12],(528977/1721868840)),([6,12],(-528977/860934420)),([11,12],(-24550733/5165606520)),([12,12],(-4478387/1721868840)),([2,13],(159379561/3443737680)),([4,13],(-1746090721/13774950720)),([8,13],(-6448699/3443737680)),([9,13],(-260905/344373768)),([13,13],(40198633/918330048)),([2,14],(-261659273/82649704320)),([4,14],(393294101/41324852160)),([8,14],(528977/860934420)),([9,14],(-528977/860934420)),([13,14],(-2778893/1291401630)),([14,14],(-4478387/1721868840)),([0,1,1],(292357789/13774950720)),([0,2,2],(-393924331/5509980288)),([0,1,3],(-1382014621/27549901440)),([0,3,3],(-29675149/9183300480)),([0,2,4],(1507556083/27549901440)),([0,4,4],(-450815/68024448)),([0,0,5],(58529849/13774950720)),([1,1,5],(7611131/13774950720)),([2,2,5],(-86376169/27549901440)),([1,3,5],(6927389/5509980288)),([2,4,5],(202764247/27549901440)),([0,5,5],(45716747/27549901440)),([0,0,6],(-528977/13774950720)),([1,1,6],(-45179/430467210)),([2,2,6],(8815571/13774950720)),([1,3,6],(-1050787/918330048)),([2,4,6],(-38965123/13774950720)),([0,5,6],(-16649521/4591650240)),([0,6,6],(528977/860934420)),([0,0,7],(528977/13774950720)),([0,5,7],(528977/1721868840)),([0,6,7],(-528977/860934420)),([1,2,8],(-3018953/1147912560)),([2,3,8],(-85893593/13774950720)),([1,4,8],(5158613/4591650240)),([0,8,8],(48890609/13774950720)),([1,2,9],(45179/71744535)),([2,3,9],(7369843/4591650240)),([1,4,9],(-24153767/13774950720)),([0,8,9],(-61586057/13774950720)),([0,9,9],(528977/573956280)),([0,8,10],(528977/860934420)),([0,9,10],(-528977/860934420)),([0,1,11],(9280549/9183300480)),([0,3,11],(170007091/27549901440)),([1,5,11],(7224247/3443737680)),([1,6,11],(916751/860934420)),([2,8,11],(6004841/1147912560)),([2,9,11],(-4478387/1721868840)),([0,11,11],(-3420433/1377495072)),([0,1,12],(-4478387/27549901440)),([0,3,12],(-3420433/2295825120)),([1,5,12],(-528977/1721868840)),([1,6,12],(528977/860934420)),([2,8,12],(-528977/860934420)),([2,9,12],(528977/860934420)),([0,11,12],(3420433/1721868840)),([0,2,13],(-114555409/27549901440)),([0,4,13],(53155843/5509980288)),([2,5,13],(-4688371/1147912560)),([2,6,13],(1251841/430467210)),([1,8,13],(6448699/3443737680)),([1,9,13],(260905/344373768)),([0,13,13],(-23943031/6887475360)),([0,2,14],(24911/37791360)),([0,4,14],(-3420433/1377495072)),([2,5,14],(528977/1721868840)),([2,6,14],(-528977/860934420)),([1,8,14],(-528977/860934420)),([1,9,14],(528977/860934420)),([0,13,14],(3420433/1721868840))]
noncomputable def coef6 : Code := [([0],(226331409511/387420489000)),([1],-1),([3],(-447190759/1549681956)),([5],(445756163/1549681956)),([6],(-31180597/1033121304)),([7],(185339/172186884)),([11],(49867211/3099363912)),([12],(-522319/516560652)),([0,0],(-96481055/1549681956)),([0,1],(-38545825/774840978)),([1,1],(1/2)),([2,2],(394801182511/387420489000)),([0,3],(126855425/2066242608)),([1,3],(447190759/1549681956)),([3,3],(194689963/3099363912)),([2,4],(-583554211/1549681956)),([4,4],(751260457/6198727824)),([0,5],(-94653059/1549681956)),([1,5],(-656125/387420489)),([3,5],(-11862827/6198727824)),([5,5],(-78922415/1033121304)),([0,6],(21601433/3099363912)),([1,6],(84245/258280326)),([3,6],(1836541/1033121304)),([5,6],(21762209/688747536)),([6,6],(-3923584/387420489)),([0,7],(-185339/344373768)),([5,7],(-1297373/774840978)),([6,7],(926695/387420489)),([7,7],(370678/387420489)),([2,8],(1564985/387420489)),([4,8],(-5307493/3099363912)),([8,8],(-194947343/2066242608)),([2,9],(-84245/86093442)),([4,9],(2813783/1033121304)),([8,9],(266421463/6198727824)),([9,9],(-4294262/387420489)),([8,10],(-2409407/774840978)),([9,10],(185339/129140163)),([10,10],(370678/387420489)),([0,11],(-9651055/6198727824)),([1,11],(-49867211/3099363912)),([3,11],(-196377241/2066242608)),([5,11],(-2514967/774840978)),([6,11],(-640262/387420489)),([11,11],(149793439/3099363912)),([0,12],(522319/2066242608)),([1,12],(522319/516560652)),([3,12],(2544199/344373768)),([5,12],(185339/387420489)),([6,12],(-370678/387420489)),([11,12],(-488621/129140163)),([12,12],(-522319/129140163)),([2,13],(171175951/3099363912)),([4,13],(-57355127/387420489)),([8,13],(-249487/86093442)),([9,13],(-16849/14348907)),([13,13],(152522977/3099363912)),([2,14],(-7699993/2066242608)),([4,14],(10631719/1033121304)),([8,14],(370678/387420489)),([9,14],(-370678/387420489)),([13,14],(33698/129140163)),([14,14],(-522319/129140163)),([0,1,1],(38545825/1549681956)),([0,2,2],(-535760515/6198727824)),([0,1,3],(-126855425/2066242608)),([0,3,3],(-3430439/688747536)),([0,2,4],(424124101/6198727824)),([0,4,4],(-63419375/6198727824)),([0,0,5],(2214067/344373768)),([1,1,5],(656125/774840978)),([2,2,5],(-1108699/229582512)),([1,3,5],(11862827/6198727824)),([2,4,5],(70467709/6198727824)),([0,5,5],(15940169/6198727824)),([0,0,6],(-185339/3099363912)),([1,1,6],(-84245/516560652)),([2,2,6],(1027789/1033121304)),([1,3,6],(-1836541/1033121304)),([2,4,6],(-13630841/3099363912)),([0,5,6],(-5807627/1033121304)),([0,6,6],(370678/387420489)),([0,0,7],(185339/3099363912)),([0,5,7],(185339/387420489)),([0,6,7],(-370678/387420489)),([1,2,8],(-1564985/387420489)),([2,3,8],(-29841667/3099363912)),([1,4,8],(5307493/3099363912)),([0,8,8],(17052203/3099363912)),([1,2,9],(84245/86093442)),([2,3,9],(286433/114791256)),([1,4,9],(-2813783/1033121304)),([0,8,9],(-21500339/3099363912)),([0,9,9],(185339/129140163)),([0,8,10],(370678/387420489)),([0,9,10],(-370678/387420489)),([0,1,11],(9651055/6198727824)),([0,3,11],(2189239/229582512)),([1,5,11],(2514967/774840978)),([1,6,11],(640262/387420489)),([2,8,11],(2096381/258280326)),([2,9,11],(-522319/129140163)),([0,11,11],(-5981395/1549681956)),([0,1,12],(-522319/2066242608)),([0,3,12],(-1196279/516560652)),([1,5,12],(-185339/387420489)),([1,6,12],(370678/387420489)),([2,8,12],(-370678/387420489)),([2,9,12],(370678/387420489)),([0,11,12],(1196279/387420489)),([0,2,13],(-39803921/6198727824)),([0,4,13],(92605265/6198727824)),([2,5,13],(-4907525/774840978)),([2,6,13],(1752296/387420489)),([1,8,13],(249487/86093442)),([1,9,13],(16849/14348907)),([0,13,13],(-8373953/1549681956)),([0,2,14],(6352073/6198727824)),([0,4,14],(-5981395/1549681956)),([2,5,14],(185339/387420489)),([2,6,14],(-370678/387420489)),([1,8,14],(-370678/387420489)),([1,9,14],(370678/387420489)),([0,13,14],(1196279/387420489))]
noncomputable def coefficients : Array Code := #[coef0,coef1,coef2,coef3,coef4,coef5,coef6]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ2c : zZj [subCode (bindAt 29 (constCode 7) qSevenRaw) (constCode 25)]=energy7 := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ2n : logFiveRaw=entropy := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ5e : jTwoRaw=j2 := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ1j : ∀ i : Fin 7,Bounded 29 (coefficients.getD i.val []) := by decide +kernel
noncomputable def zZk : Code :=
  add (zZj ((List.range 7).map fun i =>
    mul (scale (Nat.choose 6 i:ℚ)
      (mul (powerCode (scale 9 (varCode 30)) i)
        (powerCode (subCode (constCode 1) (scale 9 (varCode 30))) (6-i))))
      (coefficients.getD i [])))
    (scale (1/1000) (add (varCode 0) (powerCode (varCode 2) 2)))
noncomputable def bernstein : Code := zZj [zZk]
def zZl : zZj [zZk]=bernstein := by delta bernstein <;> rfl
noncomputable def dualCode : Code :=
  zZj [mul (varCode 30)
    (zZj [zZcv,scale (-1) zZco,
      scale (-1) (mul (varCode 29) weightRaw)]),
    qFiveRaw,scale (-1) (varCode 29),
    scale (-1/2) (powerCode (subCode (varCode 29) (constCode 1)) 2)]
noncomputable def dual : Code := dualCode
def zZ23 : dualCode=dual := by delta dual <;> rfl
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
noncomputable def quotient : Code := [([0],(3187/5760)),([3],(-1/4)),([5],(559/1920)),([6],(-35/1152)),([7],(1/960)),([2,2],(1/2)),([1,3],(1/4)),([2,4],(-1/4)),([0,30],(1097/17280)),([3,30],(-137/360)),([5,30],(-473/17280)),([6,30],(-1/1920)),([7,30],(7/17280)),([11,30],(163/1440)),([12,30],(-17/1920)),([0,0,30],(-661/1920)),([2,2,30],(77/360)),([1,3,30],(137/360)),([3,3,30],(9/16)),([2,4,30],(-407/360)),([4,4,30],(263/288)),([0,5,30],(-3043/5760)),([5,5,30],(-1043/2880)),([0,6,30],(157/2880)),([5,6,30],(359/1440)),([6,6,30],(-1/12)),([0,7,30],(-1/240)),([5,7,30],(-1/60)),([6,7,30],(1/30)),([8,8,30],(-145/288)),([8,9,30],(497/1440)),([9,9,30],(-1/10)),([8,10,30],(-1/30)),([9,10,30],(1/30)),([1,11,30],(-163/1440)),([3,11,30],(-3377/5760)),([11,11,30],(143/480)),([1,12,30],(17/1920)),([3,12,30],(13/160)),([11,12,30],(-13/120)),([2,13,30],(1063/2880)),([4,13,30],(-1081/1152)),([13,13,30],(169/480)),([2,14,30],(-23/640)),([4,14,30],(13/96)),([13,14,30],(-13/120)),([0,29,30],(661/1920)),([5,29,30],(1169/5760)),([6,29,30],(-151/5760)),([7,29,30],(1/960)),([0,30,30],(-19/10368)),([3,30,30],(-5/24)),([5,30,30],(-13/128)),([6,30,30],(335/10368)),([7,30,30],(-1/1296)),([11,30,30],(109/864)),([12,30,30],(-41/3456)),([0,0,30,30],(-11/144)),([2,2,30,30],(5/24)),([1,3,30,30],(5/24)),([3,3,30,30],(83/144)),([2,4,30,30],(-211/216)),([4,4,30,30],(289/288)),([0,5,30,30],(-643/3456)),([5,5,30,30],(-1517/3456)),([0,6,30,30],(13/192)),([5,6,30,30],(181/576)),([6,6,30,30],(-25/216)),([0,7,30,30],(-5/864)),([5,7,30,30],(-5/216)),([6,7,30,30],(5/108)),([8,8,30,30],(-535/864)),([8,9,30,30],(773/1728)),([9,9,30,30],(-5/36)),([8,10,30,30],(-5/108)),([9,10,30,30],(5/108)),([1,11,30,30],(-109/864)),([3,11,30,30],(-2425/3456)),([11,11,30,30],(341/864)),([1,12,30,30],(41/3456)),([3,12,30,30],(31/288)),([11,12,30,30],(-31/216)),([2,13,30,30],(739/1728)),([4,13,30,30],(-4037/3456)),([13,13,30,30],(403/864)),([2,14,30,30],(-55/1152)),([4,14,30,30],(155/864)),([13,14,30,30],(-31/216)),([0,29,30,30],(11/144)),([5,29,30,30],(19/144)),([6,29,30,30],(-7/216)),([7,29,30,30],(5/3456)),([0,30,30,30],(-49/31104)),([3,30,30,30],(-17/324)),([5,30,30,30],(-1199/31104)),([6,30,30,30],(19/1152)),([7,30,30,30],(-17/31104)),([11,30,30,30],(1/24)),([12,30,30,30],(-1/192)),([0,0,30,30,30],(-35/3456)),([2,2,30,30,30],(17/324)),([1,3,30,30,30],(17/324)),([3,3,30,30,30],(71/432)),([2,4,30,30,30],(-22/81)),([4,4,30,30,30],(427/1296)),([0,5,30,30,30],(-29/648)),([5,5,30,30,30],(-1679/10368)),([0,6,30,30,30],(17/648)),([5,6,30,30,30],(649/5184)),([6,6,30,30,30],(-35/648)),([0,7,30,30,30],(-7/2592)),([5,7,30,30,30],(-7/648)),([6,7,30,30,30],(7/324)),([8,8,30,30,30],(-305/1296)),([8,9,30,30,30],(971/5184)),([9,9,30,30,30],(-7/108)),([8,10,30,30,30],(-7/324)),([9,10,30,30,30],(7/324)),([1,11,30,30,30],(-1/24)),([3,11,30,30,30],(-343/1296)),([11,11,30,30,30],(55/324)),([1,12,30,30,30],(1/192)),([3,12,30,30,30],(5/108)),([11,12,30,30,30],(-5/81)),([2,13,30,30,30],(11/72)),([4,13,30,30,30],(-67/144)),([13,13,30,30,30],(65/324)),([2,14,30,30,30],(-107/5184)),([4,14,30,30,30],(25/324)),([13,14,30,30,30],(-5/81)),([0,29,30,30,30],(35/3456)),([5,29,30,30,30],(439/10368)),([6,29,30,30,30],(-43/3456)),([7,29,30,30,30],(7/10368)),([0,30,30,30,30],(-23/116640)),([3,30,30,30,30],(-1/162)),([5,30,30,30,30],(-211/38880)),([6,30,30,30,30],(7/2592)),([7,30,30,30,30],(-7/58320)),([11,30,30,30,30],(11/1944)),([12,30,30,30,30],(-7/7776)),([0,0,30,30,30,30],(-1/1296)),([2,2,30,30,30,30],(1/162)),([1,3,30,30,30,30],(1/162)),([3,3,30,30,30,30],(7/324)),([2,4,30,30,30,30],(-17/486)),([4,4,30,30,30,30],(31/648)),([0,5,30,30,30,30],(-41/7776)),([5,5,30,30,30,30],(-169/7776)),([0,6,30,30,30,30],(5/1296)),([5,6,30,30,30,30],(25/1296)),([6,6,30,30,30,30],(-5/486)),([0,7,30,30,30,30],(-1/1944)),([5,7,30,30,30,30],(-1/486)),([6,7,30,30,30,30],(1/243)),([8,8,30,30,30,30],(-65/1944)),([8,9,30,30,30,30],(121/3888)),([9,9,30,30,30,30],(-1/81)),([8,10,30,30,30,30],(-1/243)),([9,10,30,30,30,30],(1/243)),([1,11,30,30,30,30],(-11/1944)),([3,11,30,30,30,30],(-323/7776)),([11,11,30,30,30,30],(55/1944)),([1,12,30,30,30,30],(7/7776)),([3,12,30,30,30,30],(5/648)),([11,12,30,30,30,30],(-5/486)),([2,13,30,30,30,30],(89/3888)),([4,13,30,30,30,30],(-583/7776)),([13,13,30,30,30,30],(65/1944)),([2,14,30,30,30,30],(-1/288)),([4,14,30,30,30,30],(25/1944)),([13,14,30,30,30,30],(-5/486)),([0,29,30,30,30,30],(1/1296)),([5,29,30,30,30,30],(7/1296)),([6,29,30,30,30,30],(-7/3888)),([7,29,30,30,30,30],(1/7776)),([0,30,30,30,30,30],(-1/116640)),([3,30,30,30,30,30],(-1/3645)),([5,30,30,30,30,30],(-31/116640)),([6,30,30,30,30,30],(17/116640)),([7,30,30,30,30,30],(-1/116640)),([11,30,30,30,30,30],(1/3645)),([12,30,30,30,30,30],(-1/19440)),([0,0,30,30,30,30,30],(-1/38880)),([2,2,30,30,30,30,30],(1/3645)),([1,3,30,30,30,30,30],(1/3645)),([3,3,30,30,30,30,30],(1/972)),([2,4,30,30,30,30,30],(-2/1215)),([4,4,30,30,30,30,30],(7/2916)),([0,5,30,30,30,30,30],(-7/29160)),([5,5,30,30,30,30,30],(-121/116640)),([0,6,30,30,30,30,30],(1/4860)),([5,6,30,30,30,30,30],(7/6480)),([6,6,30,30,30,30,30],(-1/1458)),([0,7,30,30,30,30,30],(-1/29160)),([5,7,30,30,30,30,30],(-1/7290)),([6,7,30,30,30,30,30],(1/3645)),([8,8,30,30,30,30,30],(-5/2916)),([8,9,30,30,30,30,30],(109/58320)),([9,9,30,30,30,30,30],(-1/1215)),([8,10,30,30,30,30,30],(-1/3645)),([9,10,30,30,30,30,30],(1/3645)),([1,11,30,30,30,30,30],(-1/3645)),([3,11,30,30,30,30,30],(-7/3240)),([11,11,30,30,30,30,30],(11/7290)),([1,12,30,30,30,30,30],(1/19440)),([3,12,30,30,30,30,30],(1/2430)),([11,12,30,30,30,30,30],(-2/3645)),([2,13,30,30,30,30,30],(17/14580)),([4,13,30,30,30,30,30],(-23/5832)),([13,13,30,30,30,30,30],(13/7290)),([2,14,30,30,30,30,30],(-11/58320)),([4,14,30,30,30,30,30],(1/1458)),([13,14,30,30,30,30,30],(-2/3645)),([0,29,30,30,30,30,30],(1/38880)),([5,29,30,30,30,30,30],(29/116640)),([6,29,30,30,30,30,30],(-11/116640)),([7,29,30,30,30,30,30],(1/116640))]
noncomputable def zZax : Code := subCode (mul (varCode 29) (varCode 30)) (constCode 1)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ8m :
    zZj [dual,scale (-1) bernstein,scale (-1) (mul zZax quotient)]=[] := by
  decide +kernel
def eval_dual (v : ℕ → ℝ) (hv : v 29*v 30=1) : eval v dual=eval v bernstein := by
  have he:=zZ2x v [dual,scale (-1) bernstein,scale (-1) (mul zZax quotient)]
  rw [zZ8m] at he
  have hc : eval v zZax=0 := by
    rw [zZax,zZ3n,eval_mul,eval_var,eval_var,eval_const,hv]
    norm_num
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,eval_nil,
    eval_scale,eval_mul,hc,zero_mul,Rat.cast_neg,Rat.cast_one,neg_one_mul,add_zero] at he
  linarith
end F33
namespace F12
open scoped BigOperators
open F31 F25
structure Circle (n : ℕ) where
  x : Fin n → ℝ
  y : Fin n → ℝ
  unit : ∀ i,(x i)^2+(y i)^2=1
  centered : ∑ i,x i*y i=0
namespace Circle
noncomputable def moment {n : ℕ} (c : Circle n) (a b : ℕ) : ℝ :=
  ∑ i,(c.x i)^a*(c.y i)^b
noncomputable def raw {n : ℕ} (c : Circle n) : ℕ → ℝ
  | 0 => c.moment 0 2
  | 1 => 1-c.moment 1 0
  | 2 => c.moment 0 1
  | 3 => c.moment 1 2
  | 4 => c.moment 0 3
  | 5 => c.moment 2 2
  | 6 => c.moment 2 4
  | 7 => c.moment 2 6
  | 8 => c.moment 1 3
  | 9 => c.moment 1 5
  | 10 => c.moment 1 7
  | 11 => c.moment 1 4
  | 12 => c.moment 1 6
  | 13 => c.moment 0 5
  | 14 => c.moment 0 7
  | 29 => n
  | _ => 0
def x_step {n : ℕ} (c : Circle n) (a b : ℕ) :
    c.moment (a+2) b=c.moment a b-c.moment a (b+2) := by
  unfold moment
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = ((c.x i)^2+(c.y i)^2)*(c.x i)^a*(c.y i)^b-(c.x i)^a*(c.y i)^(b+2) := by
      simp only [pow_add,pow_two]
      ring
    _ = _ := by rw [c.unit i];ring
def y_step {n : ℕ} (c : Circle n) (b : ℕ) :
    c.moment 0 (b+2)=c.moment 0 b-c.moment 2 b := by
  have h:=c.x_step 0 b
  norm_num only [zero_add] at h
  linarith
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def eval_base {n : ℕ} (c : Circle n) (a b : ℕ) (ha : a ≤ 1) (ht : a+b ≤ 8) :
    eval c.raw (baseCode a b 0)=c.moment a b := by
  have hzero : c.moment 0 0=(n:ℝ) := by simp [moment]
  have hcenter : c.moment 1 1=0 := by simpa only [moment,pow_one] using c.centered
  have h4 : c.moment 0 4=c.moment 0 2-c.moment 2 2 := c.y_step 2
  have h6 : c.moment 0 6=c.moment 0 2-c.moment 2 2-c.moment 2 4 := by
    have h:=c.y_step 4;rw [h4] at h;exact h
  have h8 : c.moment 0 8=c.moment 0 2-c.moment 2 2-c.moment 2 4-c.moment 2 6 := by
    have h:=c.y_step 6;rw [h6] at h;exact h
  have hb : b ≤ 8 := by omega
  interval_cases a <;> interval_cases b <;>
    first | omega | (simp [baseCode,eval_add,eval_scale,raw,h4,h6,h8,hzero,hcenter] <;> ring)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def eval_reduce {n : ℕ} (c : Circle n) (a b : ℕ) (ht : a+b ≤ 8) :
    eval c.raw (reduceCode a b 0)=c.moment a b := by
  unfold reduceCode
  simp only [show ¬ (2 : ℕ) ≤ 0 by omega,dif_neg,if_false,dite_false]
  by_cases ha : 2 ≤ a
  · simp only [ha,dif_pos,if_true]
    rw [eval_add,eval_scale,eval_reduce c (a-2) b (by omega),
      eval_reduce c (a-2) (b+2) (by omega)]
    have h:=c.x_step (a-2) b
    have h0 : a-2+2=a := by omega
    rw [h0] at h
    norm_num
    linarith
  · simp only [ha,dif_neg,if_false]
    exact eval_base c a b (by omega) ht
termination_by a
decreasing_by all_goals omega
def zZ3h {n : ℕ} (c : Circle n) (v : ℕ → ℝ)
    (hv : ∀ i,i<30 → v i=c.raw i) (a b : ℕ) (ht : a+b ≤ 8) :
    eval v (reduceCode a b 0)=c.moment a b := by
  rw [zZ33 v c.raw 30 _ hv (zZu a b 0 (by omega))]
  exact eval_reduce c a b ht
end Circle
export Circle (moment raw x_step y_step eval_base eval_reduce zZ3h)
end F12
namespace F12.Circle
open scoped BigOperators
variable {n : ℕ} (c : F12.Circle n)
noncomputable def K : ℝ := c.moment 0 2
noncomputable def X : ℝ := c.moment 1 0
noncomputable def Y : ℝ := c.moment 0 1
noncomputable def S : ℝ := c.X^2+c.Y^2
def zZ2 : 0 ≤ c.K := by
  change 0 ≤ ∑ i,(c.x i)^0*(c.y i)^2
  exact Finset.sum_nonneg (fun i _ => by positivity)
def x_bounds (i : Fin n) : -1 ≤ c.x i ∧ c.x i ≤ 1 := by
  constructor <;> nlinarith [c.unit i,sq_nonneg (c.y i),sq_nonneg (c.x i-1),sq_nonneg (c.x i+1)]
def y_bounds (i : Fin n) : -1 ≤ c.y i ∧ c.y i ≤ 1 := by
  constructor <;> nlinarith [c.unit i,sq_nonneg (c.x i),sq_nonneg (c.y i-1),sq_nonneg (c.y i+1)]
def abs_x (i : Fin n) : |c.x i| ≤ 1 := abs_le.mpr (c.x_bounds i)
def abs_y (i : Fin n) : |c.y i| ≤ 1 := abs_le.mpr (c.y_bounds i)
def abs_X (hS : c.S ≤ 1) : |c.X| ≤ 1 := by
  dsimp [S] at hS
  nlinarith [sq_abs c.X,sq_nonneg c.Y,sq_nonneg (|c.X|-1)]
def abs_Y (hS : c.S ≤ 1) : |c.Y| ≤ 1 := by
  dsimp [S] at hS
  nlinarith [sq_abs c.Y,sq_nonneg c.X,sq_nonneg (|c.Y|-1)]
def zZ6r (hn : Odd n) : 1 ≤ c.X^2+c.K := by
  have h:=F27.zZ6q hn c.x c.x_bounds
  have hs : (∑ i,(1-(c.x i)^2))=c.K := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [K,moment,pow_zero,one_mul]
    linarith [c.unit i]
  rw [hs] at h
  simpa only [X,moment,pow_one,pow_zero,mul_one] using h
def zZ6 (hn : Odd n) (hS : c.S ≤ 1) : c.Y^2 ≤ c.K := by
  have h:=c.zZ6r hn
  dsimp [S] at hS
  linarith
def zZ65 (a b : ℕ) (hb : 2 ≤ b) : |c.moment a b| ≤ c.K := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hb
  have ha : |c.x i|^a ≤ 1 := pow_le_one₀ (abs_nonneg _) (c.abs_x i)
  have hd : |c.y i|^d ≤ 1 := pow_le_one₀ (abs_nonneg _) (c.abs_y i)
  change |(c.x i)^a*(c.y i)^(2+d)| ≤ (c.x i)^0*(c.y i)^2
  rw [pow_zero,one_mul,abs_mul,abs_pow,abs_pow,pow_add,sq_abs]
  have h:=mul_le_mul (mul_le_mul_of_nonneg_right ha (sq_nonneg (c.y i))) hd
    (pow_nonneg (abs_nonneg _) _) (by positivity)
  nlinarith
def third_lower (hn : Odd n) (hS : c.S ≤ 1) :
    c.S-9*c.K ≤ (c.X-4*c.raw 3)^2+(3*c.Y-4*c.raw 4)^2 := by
  have hU : |c.raw 3| ≤ c.K := by simpa only [raw] using c.zZ65 1 2 (by norm_num)
  exact F17.zZbe (c.abs_X hS) hU (c.zZ6 hn hS)
def fifth_lower (hn : Odd n) (hS : c.S ≤ 1) :
    c.S-57*c.K ≤ (c.X-12*c.raw 3+16*c.raw 11)^2+
      (5*c.Y-20*c.raw 4+16*c.raw 13)^2 := by
  have hU : |c.raw 3| ≤ c.K := by simpa only [raw] using c.zZ65 1 2 (by norm_num)
  have hU2 : |c.raw 11| ≤ c.K := by simpa only [raw] using c.zZ65 1 4 (by norm_num)
  exact F17.zZ47 (c.abs_X hS) hU hU2 (c.zZ6 hn hS)
end F12.Circle
namespace F19
open scoped BigOperators
def zZ7b {n : ℕ} (a b : Fin n → ℝ)
    (hunit : ∀ i,(a i)^2+(b i)^2=1) :
    (∑ i,a i)^2+(∑ i,b i)^2 ≤ (n:ℝ)^2 := by
  have ha:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) a
  have hb:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) b
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at ha hb
  have hs : (∑ i,(a i)^2)+(∑ i,(b i)^2)=(n:ℝ) := by
    rw [←Finset.sum_add_distrib]
    simp only [hunit,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hm : (n:ℝ)*(∑ i,(a i)^2)+(n:ℝ)*(∑ i,(b i)^2)=(n:ℝ)^2 := by
    rw [←mul_add,hs,pow_two]
  calc
    (∑ i,a i)^2+(∑ i,b i)^2 ≤
        (n:ℝ)*(∑ i,(a i)^2)+(n:ℝ)*(∑ i,(b i)^2) := add_le_add ha hb
    _ = (n:ℝ)^2 := hm
end F19
namespace F12.Circle
open scoped BigOperators
variable {n : ℕ} (c : F12.Circle n)
noncomputable def zZ4w : ℝ :=
  ((n:ℝ)-8*c.raw 5)^2+(-8*c.raw 8)^2
noncomputable def harmonicSix : ℝ :=
  ((n:ℝ)-2*c.K-16*c.raw 5+32*c.raw 6)^2+(-32*c.raw 8+32*c.raw 9)^2
noncomputable def zZ4z : ℝ := (c.X-4*c.raw 3)^2+(3*c.Y-4*c.raw 4)^2
noncomputable def zZ4t : ℝ :=
  (c.X-12*c.raw 3+16*c.raw 11)^2+(5*c.Y-20*c.raw 4+16*c.raw 13)^2
def four_point {x y : ℝ} (hc : x^2+y^2=1) :
    (1-8*x^2*y^2)^2+(4*x*y-8*x*y^3)^2=1 := by
  linear_combination (64*x^2*y^4)*hc
def six_point {x y : ℝ} (hc : x^2+y^2=1) :
    (1-2*y^2-16*x^2*y^2+32*x^2*y^4)^2+(6*x*y-32*x*y^3+32*x*y^5)^2=1 := by
  linear_combination (1024*x^2*y^8-1024*x^2*y^6+256*x^2*y^4+4*y^2)*hc
def zZ4x : c.zZ4w ≤ (n:ℝ)^2 := by
  have h:=F19.zZ7b
    (fun i => 1-8*(c.x i)^2*(c.y i)^2)
    (fun i => 4*c.x i*c.y i-8*c.x i*(c.y i)^3)
    (fun i => four_point (c.unit i))
  have hr : (∑ i,(1-8*(c.x i)^2*(c.y i)^2))=(n:ℝ)-8*c.raw 5 := by
    simp only [raw,moment,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hi : (∑ i,(4*c.x i*c.y i-8*c.x i*(c.y i)^3))=-8*c.raw 8 := by
    simp_rw [mul_assoc]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,c.centered]
    simp only [raw,moment,pow_one,mul_zero,zero_mul,zero_sub,neg_mul]
  rw [hr,hi] at h
  exact h
def zZ4y : c.harmonicSix ≤ (n:ℝ)^2 := by
  have h:=F19.zZ7b
    (fun i => 1-2*(c.y i)^2-16*(c.x i)^2*(c.y i)^2+32*(c.x i)^2*(c.y i)^4)
    (fun i => 6*c.x i*c.y i-32*c.x i*(c.y i)^3+32*c.x i*(c.y i)^5)
    (fun i => six_point (c.unit i))
  have hr : (∑ i,(1-2*(c.y i)^2-16*(c.x i)^2*(c.y i)^2+32*(c.x i)^2*(c.y i)^4))=
      (n:ℝ)-2*c.K-16*c.raw 5+32*c.raw 6 := by
    simp_rw [mul_assoc]
    simp only [raw,moment,K,pow_zero,one_mul,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hi : (∑ i,(6*c.x i*c.y i-32*c.x i*(c.y i)^3+32*c.x i*(c.y i)^5))=
      -32*c.raw 8+32*c.raw 9 := by
    simp_rw [mul_assoc]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
      ←Finset.mul_sum,←Finset.mul_sum,c.centered]
    simp only [raw,moment,pow_one,mul_zero,zero_mul,zero_sub,neg_mul]
  rw [hr,hi] at h
  exact h
def zZ51 : 0 ≤ c.zZ4z := by
  unfold zZ4z
  positivity
def zZ4v : 0 ≤ c.zZ4t := by
  unfold zZ4t
  positivity
def zZ50 (hn : Odd n) (hS : c.S ≤ 1) : c.S-9*c.K ≤ c.zZ4z :=
  c.third_lower hn hS
def zZ4u (hn : Odd n) (hS : c.S ≤ 1) : c.S-57*c.K ≤ c.zZ4t :=
  c.fifth_lower hn hS
end F12.Circle
namespace F17
def zZ9w {N K S B C D F H : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hC : C ≤ N^2) (hF : F ≤ N^2)
    (hH : H=(173/960:ℝ)*N^2-(577/15360:ℝ)*S-
      (1057/6144:ℝ)*(N-2*K)^2+(223/6144:ℝ)*B-
      (31/3840:ℝ)*C+(13/10240:ℝ)*D-(1/10240:ℝ)*F) :
    (1057/1536:ℝ)*K*(N-K)-(577/15360:ℝ)*S ≤ H := by
  rw [hH]
  nlinarith
end F17
namespace F41
open F31 F25 F36 F38
noncomputable def sCode : Code := sumCode [square xCode,square (varCode 2)]
noncomputable def threeCode : Code := sumCode [square (subCode xCode (scale 4 (varCode 3))),
  square (subCode (scale 3 (varCode 2)) (scale 4 (varCode 4)))]
noncomputable def fourCode : Code := sumCode [square (subCode (varCode 29) (scale 8 (varCode 5))),
  square (scale (-8) (varCode 8))]
noncomputable def fiveCode : Code := sumCode [square (sumCode [xCode,scale (-12) (varCode 3),scale 16 (varCode 11)]),
  square (sumCode [scale 5 (varCode 2),scale (-20) (varCode 4),scale 16 (varCode 13)])]
noncomputable def sixCode : Code := sumCode [square (sumCode [varCode 29,scale (-2) (varCode 0),
  scale (-16) (varCode 5),scale 32 (varCode 6)]),
  square (sumCode [scale (-32) (varCode 8),scale 32 (varCode 9)])]
noncomputable def entropyCode : Code := sumCode [scale (173/960) (square (varCode 29)),
  scale (-577/15360) sCode,scale (-1057/6144) (square (subCode (varCode 29) (scale 2 (varCode 0)))),
  scale (223/6144) threeCode,scale (-31/3840) fourCode,
  scale (13/10240) fiveCode,scale (-1/10240) sixCode]
noncomputable def j2Code : Code := sumCode [scale (1/4) (mul (varCode 0) (subCode (varCode 29) (varCode 0))),
  scale (1/32) (subCode threeCode sCode)]
def zZ2n : zZj [entropyCode]=F33.entropy := by
  decide +kernel
def zZ5e : zZj [j2Code]=F33.j2 := by
  decide +kernel
open F12
def zZ3r {n : ℕ} (c : Circle n) : eval c.raw xCode=c.X := by
  simp only [xCode,zZ34,eval_const,eval_var,Circle.raw,Circle.X]
  norm_num
def eval_s {n : ℕ} (c : Circle n) : eval c.raw sCode=c.S := by
  simp only [sCode,zZ3o,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    eval_square,zZ3r,eval_var,Circle.raw,Circle.Y,add_zero,Circle.S]
def eval_three {n : ℕ} (c : Circle n) : eval c.raw threeCode=c.zZ4z := by
  norm_num [threeCode,zZ3o,eval_square,zZ3n,zZ3r,
    eval_scale,eval_var,Circle.zZ4z,Circle.Y,Circle.raw]
def eval_four {n : ℕ} (c : Circle n) : eval c.raw fourCode=c.zZ4w := by
  norm_num [fourCode,zZ3o,eval_square,zZ3n,eval_scale,eval_var,
    Circle.zZ4w,Circle.raw]
def eval_five {n : ℕ} (c : Circle n) : eval c.raw fiveCode=c.zZ4t := by
  norm_num [fiveCode,zZ3o,eval_square,zZ3n,zZ3r,
    eval_scale,eval_var,Circle.zZ4t,Circle.Y,Circle.raw] <;> ring
def eval_six {n : ℕ} (c : Circle n) : eval c.raw sixCode=c.harmonicSix := by
  norm_num [sixCode,zZ3o,eval_square,zZ3n,eval_scale,eval_var,
    Circle.harmonicSix,Circle.K,Circle.raw] <;> ring
def zZ2o {n : ℕ} (c : Circle n) :
    eval c.raw F33.entropy=(173/960:ℝ)*(n:ℝ)^2-(577/15360:ℝ)*c.S-
      (1057/6144:ℝ)*((n:ℝ)-2*c.K)^2+(223/6144:ℝ)*c.zZ4z-
      (31/3840:ℝ)*c.zZ4w+(13/10240:ℝ)*c.zZ4t-(1/10240:ℝ)*c.harmonicSix := by
  rw [←zZ2n,zZ2x]
  norm_num [entropyCode,zZ3o,eval_scale,eval_square,zZ3n,eval_var,
    eval_s,eval_three,eval_four,eval_five,eval_six,Circle.raw,Circle.K]
  ring
def rough_lower {n : ℕ} (c : Circle n) :
    (1057/1536:ℝ)*c.K*((n:ℝ)-c.K)-(577/15360:ℝ)*c.S ≤
      eval c.raw F33.entropy :=
  F17.zZ9w c.zZ51 c.zZ4v
    c.zZ4x c.zZ4y (zZ2o c)
def zZ90 {n : ℕ} (c : Circle n) (hn : Odd n) (hS : c.S ≤ 1) :
    (1057/1536:ℝ)*c.K*((n:ℝ)-c.K)-(2043/5120:ℝ)*c.K ≤
      eval c.raw F33.entropy :=
  F17.zZ45 c.zZ4x c.zZ4y
    (c.zZ50 hn hS) (c.zZ4u hn hS) (zZ2o c)
def j2_identity {n : ℕ} (c : Circle n) :
    eval c.raw F33.j2=c.K*((n:ℝ)-c.K)/4+(c.zZ4z-c.S)/32 := by
  rw [←zZ5e,zZ2x]
  norm_num [j2Code,zZ3o,eval_scale,eval_mul,zZ3n,eval_var,
    eval_three,eval_s,Circle.raw,Circle.K]
  ring
def zZ5f {n : ℕ} (c : Circle n) (hn : Odd n) (hS : c.S ≤ 1) :
    c.K*((n:ℝ)-c.K)/4-9*c.K/32 ≤ eval c.raw F33.j2 :=
  F17.zZac (c.zZ50 hn hS) (j2_identity c)
end F41
namespace F18
open scoped BigOperators
open F31 F25 F30 F42
abbrev PointMap (n : ℕ) := Fin n → Fin 3 → ℝ
noncomputable def pointPower {n : ℕ} (f : PointMap n) (i : Fin n) (e : Exponent) : ℝ :=
  (f i 0)^e.a*(f i 1)^e.b*(f i 2)^e.d
noncomputable def monomial {n r : ℕ} (f : PointMap n) (x : Fin r → Fin n)
    (e : zZ5 r) : ℝ := ∏ j,pointPower f (x j) (e j)
noncomputable def value {n r : ℕ} (v : ℕ → ℝ) (f : PointMap n)
    (x : Fin r → Fin n) (p : TensorCode r) : ℝ :=
  (p.map fun a => eval v a.1*monomial f x a.2).sum
def eval_monomial {n r : ℕ} (v : ℕ → ℝ) (f : PointMap n)
    (e : zZ5 r)
    (he : ∀ j,eval v (reduceCode (e j).a (e j).b (e j).d)=∑ i,pointPower f i (e j)) :
    eval v (zZ6c e)=∑ x : Fin r → Fin n,monomial f x e := by
  simp only [zZ6c,zZ3f,List.map_ofFn,List.prod_ofFn,
    Function.comp_apply,he]
  exact Fintype.prod_sum (fun j i => pointPower f i (e j))
def eval_integral {n r : ℕ} (v : ℕ → ℝ) (f : PointMap n) (p : TensorCode r)
    (hp : ∀ a ∈ p,∀ j,
      eval v (reduceCode (a.2 j).a (a.2 j).b (a.2 j).d)=∑ i,pointPower f i (a.2 j)) :
    eval v (F42.integral p)=∑ x : Fin r → Fin n,value v f x p := by
  rw [F42.integral,zZ2x]
  revert hp
  induction p with
  | nil => intro hp;simp [value]
  | cons a p ih =>
    intro hp
    have ht:=ih (fun b hb => hp b (by simp [hb]))
    simp only [List.map_cons,List.sum_cons,eval_mul]
    rw [eval_monomial v f a.2 (hp a (by simp)),ht]
    simp only [value,List.map_cons,List.sum_cons,Finset.sum_add_distrib,←Finset.mul_sum]
noncomputable def environment {n r : ℕ} (f : PointMap n) (v : ℕ → ℝ)
    (x : Fin r → Fin n) (i : ℕ) : ℝ :=
  if i<31 then v i else
    if hj : (i-31)/3<r then
      f (x ⟨(i-31)/3,hj⟩) ⟨(i-31)%3,Nat.mod_lt _ (by norm_num)⟩
    else 0
def zZ2t {n r : ℕ} (f : PointMap n) (v : ℕ → ℝ)
    (x : Fin r → Fin n) (i : ℕ) (hi : i<31) : environment f v x i=v i := by
  simp only [environment,if_pos hi]
def zZ2s {n r : ℕ} (f : PointMap n) (v : ℕ → ℝ)
    (x : Fin r → Fin n) (j : Fin r) (k : Fin 3) :
    environment f v x (31+3*j.val+k.val)=f (x j) k := by
  have hn : ¬31+3*j.val+k.val<31 := by omega
  have hd : (31+3*j.val+k.val-31)/3=j.val := by omega
  have hm : (31+3*j.val+k.val-31)%3=k.val := by omega
  simp only [environment,if_neg hn,hd,hm,dif_pos j.isLt]
def zZ2u {n r : ℕ} (f : PointMap n) (v : ℕ → ℝ)
    (x : Fin r → Fin n) (j : Fin r) : environment f v x (31+3*j.val)=f (x j) 0 := by
  simpa only [Fin.val_zero,Nat.add_zero] using zZ2s f v x j (0:Fin 3)
def zZ2v {n r : ℕ} (f : PointMap n) (v : ℕ → ℝ)
    (x : Fin r → Fin n) (j : Fin r) : environment f v x (32+3*j.val)=f (x j) 1 := by
  have h:=zZ2s f v x j (1:Fin 3)
  rw [show 31+3*j.val+(1:Fin 3).val=32+3*j.val by omega] at h
  exact h
def environment_u {n r : ℕ} (f : PointMap n) (v : ℕ → ℝ)
    (x : Fin r → Fin n) (j : Fin r) : environment f v x (33+3*j.val)=f (x j) 2 := by
  have h:=zZ2s f v x j (2:Fin 3)
  rw [show 31+3*j.val+(2:Fin 3).val=33+3*j.val by omega] at h
  exact h
def zZ28 {n r : ℕ} (f : PointMap n) (v : ℕ → ℝ)
    (x : Fin r → Fin n) (j : Fin r) (e : Exponent) :
    ((zZ26 j.val e).map (environment f v x)).prod=pointPower f (x j) e := by
  simp only [zZ26,List.map_append,List.prod_append,List.map_replicate,
    List.prod_replicate,zZ2u,zZ2v,environment_u,pointPower]
def zZ2a {n r : ℕ} (f : PointMap n) (v : ℕ → ℝ)
    (x : Fin r → Fin n) (e : zZ5 r) :
    ((zZ27 e).map (environment f v x)).prod=monomial f x e := by
  simp only [zZ27,List.map_flatten,List.prod_flatten,List.map_map,
    List.map_ofFn,List.prod_ofFn,Function.comp_apply,zZ28,monomial]
def eval_encode {n r : ℕ} (v : ℕ → ℝ) (f : PointMap n) (x : Fin r → Fin n)
    (p : TensorCode r) (hp : ∀ a ∈ p,Bounded 31 a.1) :
    eval (environment f v x) (F42.encode p)=value v f x p := by
  rw [F42.encode,zZ2x]
  simp only [List.map_map,Function.comp_apply]
  unfold value
  congr 1
  apply List.map_congr_left
  intro a ha
  change eval (environment f v x) (mul a.1 [(zZ27 a.2,1)])=
    eval v a.1*monomial f x a.2
  have hc : eval (environment f v x) a.1=eval v a.1 :=
    zZ33 _ _ 31 _ (fun i hi => zZ2t f v x i hi) (hp a ha)
  rw [eval_mul,hc]
  simp only [eval_cons,eval_nil,Rat.cast_one,one_mul,add_zero,zZ2a]
def zZ5c {n r : ℕ} (v : ℕ → ℝ) (f : PointMap n)
    (p : TensorCode r) (q : Code)
    (hreduce : ∀ a ∈ p,∀ j,
      eval v (reduceCode (a.2 j).a (a.2 j).b (a.2 j).d)=∑ i,pointPower f i (a.2 j))
    (hcoefficients : ∀ a ∈ p,Bounded 31 a.1) (hcheck : F42.encode p=q) :
    eval v (F42.integral p)=
      ∑ x : Fin r → Fin n,eval (environment f v x) q := by
  rw [eval_integral v f p hreduce]
  apply Finset.sum_congr rfl
  intro x hx
  rw [←hcheck,eval_encode v f x p hcoefficients]
end F18
namespace F12
open scoped BigOperators
open F31 F30 F42
noncomputable def Circle.pointMap {n : ℕ} (c : Circle n) : F18.PointMap n :=
  fun i => ![c.x i,c.y i,0]
def zZ5c {n r : ℕ} (c : Circle n) (v : ℕ → ℝ)
    (hv : ∀ i,i<30 → v i=c.raw i) (p : TensorCode r) (q : Code)
    (hdegree : ∀ a ∈ p,∀ j,(a.2 j).degree ≤ 8)
    (hxy : ∀ a ∈ p,∀ j,(a.2 j).d=0)
    (hcoefficients : ∀ a ∈ p,Bounded 31 a.1) (hcheck : F42.encode p=q) :
    eval v (F42.integral p)=
      ∑ x : Fin r → Fin n,eval (F18.environment c.pointMap v x) q := by
  apply F18.zZ5c v c.pointMap p q ?_ hcoefficients hcheck
  intro a ha j
  have hd:=hxy a ha j
  have hdeg:=hdegree a ha j
  have hm:=zZ3h c v hv (a.2 j).a (a.2 j).b (by
    unfold Exponent.degree at hdeg
    omega)
  rw [hd]
  simpa [F18.pointPower,Circle.pointMap,hd,moment] using hm
end F12
namespace F45
open scoped BigOperators
noncomputable def pairEquiv (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun f := (f 0,f 1)
  invFun a := ![a.1,a.2]
  left_inv f := by funext i;fin_cases i <;> rfl
  right_inv a := by cases a;rfl
noncomputable def tripleEquiv (α : Type*) : (Fin 3 → α) ≃ α × α × α where
  toFun f := (f 0,f 1,f 2)
  invFun a := ![a.1,a.2.1,a.2.2]
  left_inv f := by funext i;fin_cases i <;> rfl
  right_inv a := by cases a with | mk a bc => cases bc;rfl
def sum_pair {α : Type*} [Fintype α] (f : (Fin 2 → α) → ℝ) :
    (∑ x,f x)=∑ a : α,∑ b : α,f ![a,b] := by
  have h:=((pairEquiv α).symm.sum_comp f).symm
  change (∑ x,f x)=∑ ab : α × α,f ![ab.1,ab.2] at h
  simpa only [Fintype.sum_prod_type] using h
def sum_triple {α : Type*} [Fintype α] (f : (Fin 3 → α) → ℝ) :
    (∑ x,f x)=∑ a : α,∑ b : α,∑ c : α,f ![a,b,c] := by
  have h:=((tripleEquiv α).symm.sum_comp f).symm
  change (∑ x,f x)=∑ abc : α × α × α,f ![abc.1,abc.2.1,abc.2.2] at h
  simpa only [Fintype.sum_prod_type] using h
end F45
namespace F11
open scoped BigOperators
open F12 F31 F30 F25 F20
noncomputable def affinity {n : ℕ} (c : Circle n) (i j : Fin n) : ℝ :=
  (1+c.x i*c.x j+c.y i*c.y j)/2
noncomputable def powerSum {n : ℕ} (c : Circle n) (p : ℝ) : ℝ :=
  ∑ i,∑ j,(affinity c i j)^(p/2)
noncomputable def excess {n : ℕ} (c : Circle n) (p : ℝ) : ℝ :=
  powerSum c p-((n:ℝ)^2+1)/2
def zZa {n : ℕ} (c : Circle n) (i j : Fin n) :
    0 ≤ affinity c i j ∧ affinity c i j ≤ 1 := by
  have h:=abs_le.mp (F29.zZ1z (c.unit i) (c.unit j))
  unfold affinity
  constructor <;> linarith
def zZc {n : ℕ} (c : Circle n) (i : Fin n) : affinity c i i=1 := by
  unfold affinity
  nlinarith [c.unit i]
def zZb {n : ℕ} (c : Circle n) (i j : Fin n) : affinity c i j=affinity c j i := by
  unfold affinity
  ring
def zZb7 {n : ℕ} (c : Circle n) :
    (∑ i,∑ j,affinity c i j)=((n:ℝ)^2+c.S)/2 := by
  have hx : (∑ i,∑ j,c.x i*c.x j)=c.X^2 := by
    rw [←Finset.sum_mul_sum]
    simp only [Circle.X,Circle.moment,pow_one,pow_zero,mul_one,pow_two]
  have hy : (∑ i,∑ j,c.y i*c.y j)=c.Y^2 := by
    rw [←Finset.sum_mul_sum]
    simp only [Circle.Y,Circle.moment,pow_one,pow_zero,one_mul,pow_two]
  simp only [affinity,←Finset.sum_div,Finset.sum_add_distrib]
  rw [hx,hy]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Circle.S]
  ring
def zZ84 {p t : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) : t ≤ t^(p/2) := by
  rcases ht.eq_or_lt with hz | ht
  · subst t
    rw [Real.zero_rpow (by linarith : p/2 ≠ 0)]
  · calc
      t=t^(1:ℝ) := (Real.rpow_one t).symm
      _ ≤ t^(p/2) := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
def first_bound {n : ℕ} (c : Circle n) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    (hE : excess c p ≤ 0) : c.S ≤ 1 := by
  have hs : (∑ i,∑ j,affinity c i j) ≤ powerSum c p := by
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      zZ84 hp hp2 (zZa c i j).1 (zZa c i j).2))
  rw [zZb7] at hs
  unfold excess at hE
  linarith
def zZ2w {n r : ℕ} (c : Circle n) (v : ℕ → ℝ) (x : Fin r → Fin n)
    (i j : Fin r) :
    eval (F18.environment c.pointMap v x) (zZ14 i j)=affinity c (x i) (x j) := by
  simp only [zZ14,eval_scale,zZ2x,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,eval_mul,eval_const,eval_var,
    F18.zZ2u,F18.zZ2v]
  norm_num [Circle.pointMap,affinity]
  ring
def entropy_sum {n : ℕ} (c : Circle n) :
    eval c.raw F33.entropy=∑ i,∑ j,F32.logFive (affinity c i j) := by
  have h:=F12.zZ5c c c.raw (fun i hi => rfl)
    F43.logFive _ F43.zZ5u F43.zZ5x
    F43.zZ5t F43.zZ5v
  rw [F33.zZ5w,F33.zZ2n,F45.sum_pair] at h
  simpa only [zZ3a,zZ2w,Matrix.cons_val_zero,Matrix.cons_val_one] using h
def j2_sum {n : ℕ} (c : Circle n) :
    eval c.raw F33.j2=∑ i,∑ j,affinity c i j*(1-affinity c i j)^2 := by
  have h:=F12.zZ5c c c.raw (fun i hi => rfl)
    F43.jTwo _ F43.jTwo_degree F43.zZ5j
    F43.zZ5g F43.zZ5h
  rw [F33.zZ5i,F33.zZ5e,F45.sum_pair] at h
  simpa only [eval_mul,zZ3e,zZ3n,eval_const,zZ2w,
    Rat.cast_one,Matrix.cons_val_zero,Matrix.cons_val_one] using h
def qSeven_sum {n : ℕ} (c : Circle n) :
    eval c.raw F33.qSevenRaw=∑ i,∑ j,
      F6.lowerKernel (11/100) (affinity c i j) := by
  have h:=F12.zZ5c c c.raw (fun i hi => rfl)
    F43.qSeven _ F43.zZ8h F43.zZ8k
    F43.zZ8g F43.zZ8i
  rw [F33.zZ8j,F45.sum_pair] at h
  simpa only [zZ2z,eval_const,zZ2w,Rat.cast_div,Rat.cast_ofNat,
    Matrix.cons_val_zero,Matrix.cons_val_one] using h
def zZ2r {n : ℕ} (c : Circle n) {p d : ℝ}
    (hp : 0 < p) (hd : 0 ≤ d) (hd1 : d < 1) (hpd : p/2 ≤ 1-d) :
    (c.S-1)/2+d*eval c.raw F33.entropy ≤ excess c p := by
  have hpw (i j : Fin n) :
      affinity c i j+d*F32.logFive (affinity c i j) ≤ (affinity c i j)^(p/2) := by
    have h:=F32.zZ85
      (zZa c i j).1 (zZa c i j).2
      (d:=2*d) (by linarith) (by linarith)
    have hpow : (affinity c i j)^(1-d) ≤ (affinity c i j)^(p/2) := by
      rcases (zZa c i j).1.eq_or_lt with hz | ht
      · rw [←hz,Real.zero_rpow (by linarith : 1-d ≠ 0),Real.zero_rpow (by linarith : p/2 ≠ 0)]
      · exact Real.rpow_le_rpow_of_exponent_ge ht (zZa c i j).2 hpd
    have h' : affinity c i j+d*F32.logFive (affinity c i j) ≤
        (affinity c i j)^(1-d) := by convert h using 1 <;> ring
    exact h'.trans hpow
  have hs:=Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpw i j))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hs
  rw [zZb7,←entropy_sum] at hs
  unfold excess powerSum
  linarith
def zZ4b (c : Circle 5) {p : ℝ} (hp : 0 < p) (hpu : p ≤ 8/5) :
    (c.S-1)/2+eval c.raw F33.entropy/5+eval c.raw F33.j2/50 ≤ excess c p := by
  have hs:=Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
      F32.zZ4c hp hpu
        (zZa c i j).1 (zZa c i j).2))
  simp only [Finset.sum_add_distrib,←Finset.sum_div] at hs
  rw [zZb7,←entropy_sum,←j2_sum] at hs
  unfold excess powerSum
  norm_num at hs ⊢
  linarith
end F11
namespace F24
def zZ63 {N K s D : ℝ} (hN : 7 ≤ N)
    (hK0 : 0 ≤ K) (hKhalf : K ≤ N/2) (hs : 0 ≤ s)
    (hD : (1057/6144 : ℝ)*(N^2-(N-2*K)^2)-(577/15360 : ℝ)*s ≤ D)
    (henergy : s+4/(3*N)*D ≤ 1) : K ≤ 3/2 := by
  have hn : 0 < N := by linarith
  have hmul := mul_le_mul_of_nonneg_left henergy (show 0 ≤ 3*N by positivity)
  have hform : 3*N*(s+4/(3*N)*D)=3*N*s+4*D := by field_simp [hn.ne'] <;> ring
  rw [hform] at hmul
  have hcoef : 0 ≤ (11520*N-577)*s := mul_nonneg (by linarith) hs
  have hquad : 1057*K*(N-K) ≤ 1152*N := by nlinarith
  by_contra h
  have hk : 3/2 < K := lt_of_not_ge h
  have hp : 0 < (K-3/2)*(N-K-3/2) := mul_pos (by linarith) (by linarith)
  nlinarith
end F24
namespace F10
open scoped BigOperators
open F12 F11 F31
def zZ4 {n : ℕ} (c : Circle n) : 0 ≤ c.S := by unfold Circle.S;positivity
def five (c : Circle 5) (hKhalf : c.K ≤ 5/2) {p : ℝ}
    (hp : 0 < p) (hpu : p ≤ 8/5) : 0 ≤ excess c p := by
  by_contra hbad
  have hE : excess c p ≤ 0 := le_of_lt (lt_of_not_ge hbad)
  have hS:=first_bound c hp (by linarith) hE
  have hH:=F41.rough_lower c
  have hJ:=F41.zZ5f c (by decide) hS
  have hP:=zZ4b c hp hpu
  have hS0:=zZ4 c
  have hK0:=c.zZ2
  have hminorLower : -1/2+(5477/38400:ℝ)*c.K*(5-c.K)-(9/1600:ℝ)*c.K ≤ excess c p := by
    norm_num at hH hJ
    nlinarith
  have hminor:=F2.zZ2q hKhalf hE hminorLower
  have hHref:=F41.zZ90 c (by decide) hS
  have hOdd : 1 ≤ c.S+c.K := by
    have h:=c.zZ6r (by decide)
    unfold Circle.S
    nlinarith [sq_nonneg c.Y]
  have hmargin:=F2.zZ2i hK0 hminor hOdd hHref hJ hP
  nlinarith
def seven_minor (c : Circle 7) (hKhalf : c.K ≤ 7/2) {p : ℝ}
    (hp : 0 < p) (hpu : p ≤ 89/50) (hE : excess c p ≤ 0) : c.K ≤ 9/8 := by
  have hP:=zZ2r c hp (d:=11/100) (by norm_num) (by norm_num) (by linarith)
  have hH:=F41.rough_lower c
  have hS0:=zZ4 c
  have hLower : -1/2+(11627/153600:ℝ)*c.K*(7-c.K) ≤ excess c p := by
    norm_num at hH
    nlinarith
  exact F3.zZ61 hKhalf hE hLower
def zZc8 {n : ℕ} (c : Circle n) (hn : 7 ≤ n)
    (hKhalf : c.K ≤ (n:ℝ)/2) {p : ℝ}
    (hp : 0 < p) (hpu : p ≤ 2-4/(3*(n:ℝ))) (hE : excess c p ≤ 0) : c.K ≤ 3/2 := by
  have hnr : (7:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hd : 0 ≤ (2/(3*(n:ℝ)):ℝ) := by positivity
  have hd1 : (2/(3*(n:ℝ)):ℝ) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    linarith
  have hr : (4/(3*(n:ℝ)):ℝ)=2*(2/(3*(n:ℝ))) := by ring
  have hP:=zZ2r c hp hd hd1 (by rw [hr] at hpu;linarith : p/2 ≤ 1-2/(3*(n:ℝ)))
  have hH:=F41.rough_lower c
  have hD : (1057/6144:ℝ)*((n:ℝ)^2-((n:ℝ)-2*c.K)^2)-(577/15360:ℝ)*c.S ≤
      eval c.raw F33.entropy := by nlinarith
  have henergy : c.S+4/(3*(n:ℝ))*eval c.raw F33.entropy ≤ 1 := by
    rw [hr]
    nlinarith only [hP,hE]
  exact F24.zZ63 hnr c.zZ2 hKhalf (zZ4 c) hD henergy
def zZ3x {n : ℕ} (c : Circle n) (hn : Odd n) (hn7 : 7 ≤ n)
    (hKhalf : c.K ≤ (n:ℝ)/2) {p : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (hsize : 1 ≤ (1-p/2)*((n:ℝ)-2)) : 0 ≤ excess c p := by
  by_contra hbad
  have hE : excess c p ≤ 0 := le_of_lt (lt_of_not_ge hbad)
  let d : ℝ := 1-p/2
  have hd : 0 < d := by dsimp [d];linarith
  have hd1 : d < 1 := by dsimp [d];linarith
  have hnr : (7:ℝ) ≤ n := by exact_mod_cast hn7
  have hn0 : (0:ℝ) < n := by linarith
  have hdN : (2/(3*(n:ℝ)):ℝ) ≤ d := by
    apply (div_le_iff₀ (by positivity)).mpr
    change 1 ≤ d*((n:ℝ)-2) at hsize
    nlinarith
  have hpu : p ≤ 2-4/(3*(n:ℝ)) := by
    rw [show (4/(3*(n:ℝ)):ℝ)=2*(2/(3*(n:ℝ))) by ring]
    dsimp [d] at hdN
    linarith
  have hS:=first_bound c hp (by linarith) hE
  have hminor:=zZc8 c hn7 hKhalf hp hpu hE
  have hP:=zZ2r c hp hd.le hd1 (by dsimp [d];linarith)
  have hH:=F41.zZ90 c hn hS
  have hOdd : 1 ≤ c.S+c.K := by
    have h:=c.zZ6r hn
    unfold Circle.S
    nlinarith [sq_nonneg c.Y]
  have hLow:=F17.zZ3v hd.le c.zZ2 hminor hOdd hH hP
  have hcoef : 0 ≤ -1/2+d*((1057/1536:ℝ)*((n:ℝ)-3/2)-(2043/5120:ℝ)) := by
    change 1 ≤ d*((n:ℝ)-2) at hsize
    nlinarith
  have hnon:=mul_nonneg c.zZ2 hcoef
  nlinarith
end F10
namespace F0
open scoped BigOperators
abbrev Configuration (n : ℕ) := Fin n → Fin 2 → ℝ
noncomputable def unit {n : ℕ} (X : Configuration n) : Prop :=
  ∀ i,∑ c : Fin 2,X i c^2=1
noncomputable def dot {n : ℕ} (X : Configuration n) (i j : Fin n) : ℝ :=
  ∑ c : Fin 2,X i c*X j c
noncomputable def potential {n : ℕ} (p : ℝ) (X : Configuration n) : ℝ :=
  ∑ i,∑ j ∈ Finset.univ.erase i,|dot X i j|^p
def unit_two {n : ℕ} {X : Configuration n} (hX : unit X) (i : Fin n) :
    X i 0^2+X i 1^2=1 := by
  simpa only [Fin.sum_univ_two] using hX i
def dot_two {n : ℕ} (X : Configuration n) (i j : Fin n) :
    dot X i j=X i 0*X j 0+X i 1*X j 1 := by
  simp only [dot,Fin.sum_univ_two]
def dot_self {n : ℕ} {X : Configuration n} (hX : unit X) (i : Fin n) :
    dot X i i=1 := by
  simpa only [dot,←pow_two] using hX i
def dot_bound {n : ℕ} {X : Configuration n} (hX : unit X) (i j : Fin n) :
    |dot X i j| ≤ 1 := by
  rw [dot_two]
  exact F29.zZ1z (unit_two hX i) (unit_two hX j)
def offdiag_sum {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ i,∑ j ∈ Finset.univ.erase i,f i j)=
      (∑ i,∑ j,f i j)-∑ i,f i i := by
  have he (i : Fin n) : (∑ j ∈ Finset.univ.erase i,f i j)=
      (∑ j,f i j)-f i i := by
    have h:=Finset.sum_erase_add Finset.univ (f i) (Finset.mem_univ i)
    linarith
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
def zZ83 {n : ℕ} {X : Configuration n} (hX : unit X) (p : ℝ) :
    potential p X=(∑ i,∑ j,(dot X i j^2)^(p/2))-(n:ℝ) := by
  simp_rw [potential,←F29.zZa3]
  rw [offdiag_sum]
  simp only [dot_self hX,one_pow,Real.one_rpow,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]
def zZ81 {n : ℕ} {X : Configuration n} (hX : unit X)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) : potential q X ≤ potential p X := by
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  have hd:=dot_bound hX i j
  by_cases hz : dot X i j=0
  · simp only [hz,abs_zero,Real.zero_rpow (by linarith : q ≠ 0),Real.zero_rpow hp.ne',le_refl]
  · exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hz) hd hpq
def zZ12 {n : ℕ} {X : Configuration n} (hX : unit X) :
    ∃ x y : Fin n → ℝ,
      (∀ i,(x i)^2+(y i)^2=1) ∧
      (∑ i,x i*y i)=0 ∧ (∑ i,(y i)^2) ≤ (n:ℝ)/2 ∧
      ∀ i j,(dot X i j)^2=(1+x i*x j+y i*y j)/2 := by
  let z : Fin n → ℂ := fun i =>
    ((X i 0^2-X i 1^2:ℝ):ℂ)+Complex.I*((2*X i 0*X i 1:ℝ):ℂ)
  have hz (i : Fin n) : ‖z i‖=1 := by
    have hc:=F29.zZ22 (unit_two hX i)
    have hs:=Complex.sq_norm (z i)
    have hnorm : Complex.normSq (z i)=1 := by
      simpa only [z,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.I_mul_re,
        Complex.I_mul_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add,pow_two] using hc
    have hsq : ‖z i‖^2=1 := by
      exact hs.trans hnorm
    nlinarith [norm_nonneg (z i),sq_nonneg (‖z i‖-1)]
  obtain ⟨w,hw,hc,hm,hK⟩:=F29.zZ10 z hz
  refine ⟨fun i => (w*z i).re,fun i => (w*z i).im,hc,hm,hK,?_⟩
  intro i j
  have hr:=F29.zZ9v w (z i) (z j) hw
  have hd:=F29.doubled_dot (unit_two hX i) (unit_two hX j)
  have hre (i : Fin n) : (z i).re=X i 0^2-X i 1^2 := by
    simp only [z,Complex.add_re,Complex.I_mul_re,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero]
  have him (i : Fin n) : (z i).im=2*X i 0*X i 1 := by
    simp only [z,Complex.add_im,Complex.I_mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_add]
  rw [hre,him,hre,him] at hr
  rw [dot_two]
  nlinarith
end F0
namespace F0
open scoped BigOperators
abbrev Point := Fin 2 → ℝ
noncomputable def pointUnit (u : Point) : Prop := ∑ c,u c^2=1
noncomputable def pointKernel (p : ℝ) (u v : Point) : ℝ := |∑ c,u c*v c|^p
noncomputable def clusters (k : ℕ) (u v w : Point) : Configuration (k+k+1) :=
  Fin.cons u (Fin.append (fun _ : Fin k => v) (fun _ : Fin k => w))
def zZb8 (k : ℕ) (u v w : Point) (f : Point → ℝ) :
    (∑ i,f (clusters k u v w i))=f u+(k:ℝ)*f v+(k:ℝ)*f w := by
  simp only [clusters,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring
def zZc9 (k : ℕ) (u v w : Point) (hu : pointUnit u)
    (hv : pointUnit v) (hw : pointUnit w) : unit (clusters k u v w) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [clusters,Fin.cons_zero,pointUnit] using hu
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [clusters,Fin.cons_succ,Fin.append_left,pointUnit] using hv
    · simpa only [clusters,Fin.cons_succ,Fin.append_right,pointUnit] using hw
def zZ7d (p : ℝ) (u v : Point) : pointKernel p u v=pointKernel p v u := by
  simp only [pointKernel,mul_comm]
def zZ7e (p : ℝ) (u : Point) (hu : pointUnit u) : pointKernel p u u=1 := by
  have hself : (∑ c,u c*u c)=1 := by simpa only [←pow_two,pointUnit] using hu
  simp only [pointKernel,hself,abs_one,Real.one_rpow]
def zZ80 {n : ℕ} {X : Configuration n} (hX : unit X) (p : ℝ) :
    potential p X=(∑ i,∑ j,pointKernel p (X i) (X j))-(n:ℝ) := by
  unfold potential
  rw [offdiag_sum]
  have hself : (∑ i,|dot X i i|^p)=(n:ℝ) := by
    simp only [dot_self hX,abs_one,Real.one_rpow,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [hself]
  rfl
def zZ82 (k : ℕ) (u v w : Point) (hu : pointUnit u)
    (hv : pointUnit v) (hw : pointUnit w) (p : ℝ) :
    potential p (clusters k u v w)=2*(k:ℝ)*(k-1)+
      2*(k:ℝ)*(pointKernel p u v+pointKernel p u w)+
      2*(k:ℝ)^2*pointKernel p v w := by
  rw [zZ80 (zZc9 k u v w hu hv hw)]
  rw [zZb8 k u v w (fun a => ∑ j,pointKernel p a (clusters k u v w j))]
  simp_rw [zZb8]
  rw [zZ7e p u hu,zZ7e p v hv,zZ7e p w hw,
    zZ7d p v u,zZ7d p w u,zZ7d p w v]
  push_cast
  ring
noncomputable def axis0 : Point := ![1,0]
noncomputable def axis1 : Point := ![0,1]
noncomputable def plusPoint (a b : ℝ) : Point := ![a,b]
noncomputable def minusPoint (a b : ℝ) : Point := ![a,-b]
def axis0_unit : pointUnit axis0 := by norm_num [pointUnit,axis0,Fin.sum_univ_two]
def axis1_unit : pointUnit axis1 := by norm_num [pointUnit,axis1,Fin.sum_univ_two]
def zZ7c {a b : ℝ} (h : a^2+b^2=1) : pointUnit (plusPoint a b) := by
  simpa [pointUnit,plusPoint,Fin.sum_univ_two] using h
def zZ64 {a b : ℝ} (h : a^2+b^2=1) : pointUnit (minusPoint a b) := by
  simpa [pointUnit,minusPoint,Fin.sum_univ_two] using h
def zZi (k : ℕ) {p : ℝ} (hp : 0 < p) :
    potential p (clusters k axis0 axis0 axis1)=2*(k:ℝ)^2 := by
  rw [zZ82 k axis0 axis0 axis1 axis0_unit axis0_unit axis1_unit]
  norm_num [pointKernel,axis0,axis1,Fin.sum_univ_two,Real.zero_rpow hp.ne']
  ring
def zZb9 (k : ℕ) {a b : ℝ} (h : a^2+b^2=1) (p : ℝ) :
    potential p (clusters k axis0 (plusPoint a b) (minusPoint a b))=
      2*(k:ℝ)*(k-1)+4*(k:ℝ)*|a|^p+2*(k:ℝ)^2*|a^2-b^2|^p := by
  rw [zZ82 k axis0 (plusPoint a b) (minusPoint a b) axis0_unit
    (zZ7c h) (zZ64 h)]
  have h1 : pointKernel p axis0 (plusPoint a b)=|a|^p := by
    simp [pointKernel,axis0,plusPoint,Fin.sum_univ_two]
  have h2 : pointKernel p axis0 (minusPoint a b)=|a|^p := by
    simp [pointKernel,axis0,minusPoint,Fin.sum_univ_two]
  have h3 : pointKernel p (plusPoint a b) (minusPoint a b)=|a^2-b^2|^p := by
    have he : (∑ c,plusPoint a b c*minusPoint a b c)=a^2-b^2 := by
      norm_num [plusPoint,minusPoint,Fin.sum_univ_two]
      ring
    simp only [pointKernel,he]
  rw [h1,h2,h3]
  ring
def zZbo (k : ℕ) (hk : 1 ≤ k) :
    ∃ X : Configuration (k+k+1),unit X ∧ potential 2 X < 2*(k:ℝ)^2 := by
  have hkp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkn : (k:ℝ) ≠ 0 := hkp.ne'
  let a : ℝ := Real.sqrt ((2*(k:ℝ)-1)/(4*(k:ℝ)))
  let b : ℝ := Real.sqrt ((2*(k:ℝ)+1)/(4*(k:ℝ)))
  have ha : a^2=(2*(k:ℝ)-1)/(4*(k:ℝ)) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
  have hb : b^2=(2*(k:ℝ)+1)/(4*(k:ℝ)) := Real.sq_sqrt (by positivity)
  have hc : a^2+b^2=1 := by rw [ha,hb];field_simp [hkn] <;> ring
  refine ⟨clusters k axis0 (plusPoint a b) (minusPoint a b),
    zZc9 k _ _ _ axis0_unit (zZ7c hc) (zZ64 hc),?_⟩
  have he:=zZb9 k hc (2:ℝ)
  have hr (r : ℝ) : |r|^(2:ℝ)=r^2 := by
    simpa only [Real.rpow_two,sq_abs] using (Real.rpow_two |r|)
  rw [hr,hr,ha,hb] at he
  have hid : 2*(k:ℝ)*(k-1)+4*(k:ℝ)*((2*(k:ℝ)-1)/(4*(k:ℝ)))+
      2*(k:ℝ)^2*((2*(k:ℝ)-1)/(4*(k:ℝ))-(2*(k:ℝ)+1)/(4*(k:ℝ)))^2=
      2*(k:ℝ)^2-1/2 := by field_simp [hkn] <;> ring
  rw [hid] at he
  linarith
end F0
namespace F47
open Real
def zZ40 (x : ℝ) (hx : x < 1) :
    exp x ≤ (1-x)⁻¹ := by
  have hp : 0 < 1-x := by linarith
  apply (le_log_iff_exp_le (inv_pos.mpr hp)).mp
  rw [log_inv]
  linarith [log_le_sub_one_of_pos hp]
def zZ5z : log 2 ≤ (7/10 : ℝ) := by
  linarith [log_two_lt_d9]
def zZ5l {m : ℝ} (hm : 256 ≤ m) :
    log m/m ≤ (7/320 : ℝ) := by
  have he : exp 1 ≤ (256 : ℝ) := by linarith [exp_one_lt_three]
  have hmono : log m/m ≤ log (256:ℝ)/256 :=
    log_div_self_antitoneOn he (he.trans hm) hm
  have h256 : log (256 : ℝ) = 8*log 2 := by
    rw [show (256 : ℝ) = 2^8 by norm_num,log_pow]
    norm_num
  rw [h256] at hmono
  nlinarith [zZ5z]
def zZ4a {m : ℝ} (hm : 256 ≤ m) :
    m^(4/(3*m)) ≤ (240/233 : ℝ) := by
  have hp : 0 < m := by linarith
  have hlog : log m*(4/(3*m)) ≤ (7/240 : ℝ) := by
    calc
      log m*(4/(3*m)) = (4/3 : ℝ)*(log m/m) := by field_simp <;> ring
      _ ≤ (4/3 : ℝ)*(7/320) := mul_le_mul_of_nonneg_left (zZ5l hm) (by norm_num)
      _ = 7/240 := by norm_num
  rw [rpow_def_of_pos hp]
  calc
    exp (log m*(4/(3*m))) ≤ exp (7/240) := exp_le_exp.mpr hlog
    _ ≤ (1-(7/240 : ℝ))⁻¹ := zZ40 _ (by norm_num)
    _ = 240/233 := by norm_num
def zZ8y {m : ℝ} (hm : 256 ≤ m) :
    0 < 1/m ∧ 1/m ≤ (1/256 : ℝ) := by
  have hp : 0 < m := by linarith
  exact ⟨one_div_pos.mpr hp,one_div_le_one_div_of_le (by norm_num) hm⟩
def zZad {m : ℝ} (hm : 256 ≤ m) :
    log (2*m/(m-1)) ≤ (359/510 : ℝ) := by
  have hp : 0 < m-1 := by linarith
  have hi : 1/(m-1) ≤ (1/255 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hid : 2*m/(m-1) = 2*(1+1/(m-1)) := by field_simp <;> ring
  rw [hid,log_mul (by norm_num) (by positivity)]
  have hl := log_le_sub_one_of_pos (show 0 < 1+1/(m-1) by positivity)
  linarith [zZ5z]
def zZae {m : ℝ} (hm : 256 ≤ m) :
    (2*m/(m-1))^(2/(3*m)) ≤ 1+(471/1000 : ℝ)*(1/m) := by
  have hp : 0 < m := by linarith
  have hp1 : 0 < m-1 := by linarith
  obtain ⟨hx0,hx⟩ := zZ8y hm
  have hlog : log (2*m/(m-1))*(2/(3*m)) ≤ (359/765 : ℝ)*(1/m) := by
    calc
      log (2*m/(m-1))*(2/(3*m)) ≤ (359/510 : ℝ)*(2/(3*m)) :=
        mul_le_mul_of_nonneg_right (zZad hm) (by positivity)
      _ = (359/765 : ℝ)*(1/m) := by ring
  have hsmall : (359/765 : ℝ)*(1/m) < 1 := by nlinarith
  have hpoly : 0 ≤ (1/m)*((471/1000 : ℝ)-359/765-(359/765)*(471/1000)*(1/m)) := by
    apply mul_nonneg hx0.le
    nlinarith
  have hden : 0 < 1-(359/765 : ℝ)*(1/m) := by linarith
  have hinv : (1-(359/765 : ℝ)*(1/m))⁻¹ ≤ 1+(471/1000 : ℝ)*(1/m) := by
    rw [←one_div]
    apply (div_le_iff₀ hden).mpr
    nlinarith [hpoly]
  rw [rpow_def_of_pos (by positivity)]
  exact (exp_le_exp.mpr hlog).trans ((zZ40 _ hsmall).trans hinv)
def zZ41 {m : ℝ} (hm : 256 ≤ m) :
    (m-3)/(2*m^2)*m^(4/(3*m)) +
      (1-1/m)*(2*m/(m-1))^(2/(3*m)) < 1 := by
  have hp : 0 < m := by linarith
  obtain ⟨hx0,hx⟩ := zZ8y hm
  have hcoef : 0 ≤ (m-3)/(2*m^2) := div_nonneg (by linarith) (by positivity)
  have hcoef2 : (m-3)/(2*m^2) ≤ (1/m)/2 := by
    calc
      (m-3)/(2*m^2) ≤ m/(2*m^2) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = (1/m)/2 := by field_simp <;> ring
  have hfirst : (m-3)/(2*m^2)*m^(4/(3*m)) ≤ (120/233 : ℝ)*(1/m) := by
    calc
      (m-3)/(2*m^2)*m^(4/(3*m)) ≤ (m-3)/(2*m^2)*(240/233 : ℝ) :=
        mul_le_mul_of_nonneg_left (zZ4a hm) hcoef
      _ ≤ ((1/m)/2)*(240/233 : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef2 (by norm_num)
      _ = (120/233 : ℝ)*(1/m) := by ring
  have hsecond : (1-1/m)*(2*m/(m-1))^(2/(3*m)) ≤
      1-(529/1000 : ℝ)*(1/m) := by
    calc
      (1-1/m)*(2*m/(m-1))^(2/(3*m)) ≤
          (1-1/m)*(1+(471/1000 : ℝ)*(1/m)) :=
        mul_le_mul_of_nonneg_left (zZae hm) (by linarith)
      _ ≤ 1-(529/1000 : ℝ)*(1/m) := by nlinarith [sq_nonneg (1/m)]
  nlinarith
end F47
namespace F48
open Real
def zZ8n {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (m n : ℕ) (hn : 0 < n) (h : x^m ≤ y^n) :
    x^((m:ℝ)/(n:ℝ)) ≤ y := by
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hx _) hy (by exact_mod_cast hn : 0 < (n:ℝ))).mp
  rw [←Real.rpow_mul hx,div_mul_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt hn) : (n:ℝ) ≠ 0)]
  simpa only [Real.rpow_natCast] using h
def zZ8o {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (m n : ℕ) (hn : 0 < n) (h : x^m < y^n) :
    x^((m:ℝ)/(n:ℝ)) < y := by
  apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg hx _) hy (by exact_mod_cast hn : 0 < (n:ℝ))).mp
  rw [←Real.rpow_mul hx,div_mul_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt hn) : (n:ℝ) ≠ 0)]
  simpa only [Real.rpow_natCast] using h
def zZ75 : (1/5:ℝ)^((89:ℝ)/50) < 57/1000 := by
  apply zZ8o (by norm_num) (by norm_num) 89 50 (by norm_num)
  norm_num
def zZ76 : (2/5:ℝ)^((89:ℝ)/100) < 177/400 := by
  apply zZ8o (by norm_num) (by norm_num) 89 100 (by norm_num)
  norm_num
def zZ74 : 4+8*(1/5:ℝ)^((89:ℝ)/50)+8*(2/5:ℝ)^((89:ℝ)/100) < 8 := by
  linarith [zZ75,zZ76]
end F48
namespace F46
abbrev certificate (m u v : ℕ) : Prop :=
  m^4 * 1000000^(3*m) ≤ u^(3*m) ∧
  (2*m)^2 * 1000000^(3*m) ≤ (m-1)^2 * v^(3*m) ∧
  (m-3)*u+2*m*(m-1)*v < 2*m*m*1000000
def cert_5 : certificate 5 1536003 1129949 := by
  decide +kernel
def cert_7 : certificate 7 1448676 1084041 := by
  decide +kernel
def cert_9 : certificate 9 1384744 1061910 := by
  decide +kernel
def cert_11 : certificate 11 1337302 1048946 := by
  decide +kernel
def cert_13 : certificate 13 1300921 1040448 := by
  decide +kernel
def cert_15 : certificate 15 1272160 1034454 := by
  decide +kernel
def cert_17 : certificate 17 1248838 1030001 := by
  decide +kernel
def cert_19 : certificate 19 1229525 1026565 := by
  decide +kernel
def cert_21 : certificate 21 1213251 1023834 := by
  decide +kernel
def cert_23 : certificate 23 1199336 1021610 := by
  decide +kernel
def cert_25 : certificate 25 1187290 1019766 := by
  decide +kernel
def cert_27 : certificate 27 1176752 1018211 := by
  decide +kernel
def cert_29 : certificate 29 1167446 1016883 := by
  decide +kernel
def cert_31 : certificate 31 1159164 1015735 := by
  decide +kernel
def cert_33 : certificate 33 1151740 1014733 := by
  decide +kernel
def cert_35 : certificate 35 1145043 1013850 := by
  decide +kernel
def cert_37 : certificate 37 1138969 1013068 := by
  decide +kernel
def cert_39 : certificate 39 1133432 1012369 := by
  decide +kernel
def cert_41 : certificate 41 1128362 1011741 := by
  decide +kernel
def cert_43 : certificate 43 1123700 1011174 := by
  decide +kernel
def cert_45 : certificate 45 1119397 1010659 := by
  decide +kernel
def cert_47 : certificate 47 1115413 1010189 := by
  decide +kernel
def cert_49 : certificate 49 1111711 1009759 := by
  decide +kernel
def cert_51 : certificate 51 1108262 1009364 := by
  decide +kernel
def cert_53 : certificate 53 1105041 1008999 := by
  decide +kernel
def cert_55 : certificate 55 1102023 1008662 := by
  decide +kernel
def cert_57 : certificate 57 1099191 1008349 := by
  decide +kernel
def cert_59 : certificate 59 1096527 1008058 := by
  decide +kernel
def cert_61 : certificate 61 1094016 1007787 := by
  decide +kernel
def cert_63 : certificate 63 1091645 1007533 := by
  decide +kernel
def cert_65 : certificate 65 1089402 1007295 := by
  decide +kernel
def cert_67 : certificate 67 1087276 1007072 := by
  decide +kernel
def cert_69 : certificate 69 1085259 1006862 := by
  decide +kernel
def cert_71 : certificate 71 1083342 1006664 := by
  decide +kernel
def cert_73 : certificate 73 1081517 1006477 := by
  decide +kernel
def cert_75 : certificate 75 1079778 1006301 := by
  decide +kernel
def cert_77 : certificate 77 1078119 1006134 := by
  decide +kernel
def cert_79 : certificate 79 1076534 1005975 := by
  decide +kernel
def cert_81 : certificate 81 1075018 1005825 := by
  decide +kernel
def cert_83 : certificate 83 1073566 1005681 := by
  decide +kernel
def cert_85 : certificate 85 1072175 1005545 := by
  decide +kernel
def cert_87 : certificate 87 1070840 1005415 := by
  decide +kernel
def cert_89 : certificate 89 1069559 1005291 := by
  decide +kernel
def cert_91 : certificate 91 1068327 1005173 := by
  decide +kernel
def cert_93 : certificate 93 1067142 1005060 := by
  decide +kernel
def cert_95 : certificate 95 1066001 1004951 := by
  decide +kernel
def cert_97 : certificate 97 1064902 1004847 := by
  decide +kernel
def cert_99 : certificate 99 1063843 1004748 := by
  decide +kernel
def cert_101 : certificate 101 1062820 1004652 := by
  decide +kernel
def cert_103 : certificate 103 1061833 1004560 := by
  decide +kernel
def cert_105 : certificate 105 1060880 1004472 := by
  decide +kernel
def cert_107 : certificate 107 1059958 1004387 := by
  decide +kernel
def cert_109 : certificate 109 1059066 1004306 := by
  decide +kernel
def cert_111 : certificate 111 1058202 1004227 := by
  decide +kernel
def cert_113 : certificate 113 1057366 1004151 := by
  decide +kernel
def cert_115 : certificate 115 1056556 1004078 := by
  decide +kernel
def cert_117 : certificate 117 1055770 1004007 := by
  decide +kernel
def cert_119 : certificate 119 1055008 1003939 := by
  decide +kernel
def cert_121 : certificate 121 1054268 1003873 := by
  decide +kernel
def cert_123 : certificate 123 1053550 1003809 := by
  decide +kernel
def cert_125 : certificate 125 1052852 1003747 := by
  decide +kernel
def cert_127 : certificate 127 1052174 1003687 := by
  decide +kernel
def cert_129 : certificate 129 1051514 1003629 := by
  decide +kernel
def cert_131 : certificate 131 1050873 1003573 := by
  decide +kernel
def cert_133 : certificate 133 1050248 1003519 := by
  decide +kernel
def cert_135 : certificate 135 1049640 1003466 := by
  decide +kernel
def cert_137 : certificate 137 1049048 1003415 := by
  decide +kernel
def cert_139 : certificate 139 1048472 1003365 := by
  decide +kernel
def cert_141 : certificate 141 1047910 1003317 := by
  decide +kernel
def cert_143 : certificate 143 1047361 1003270 := by
  decide +kernel
def cert_145 : certificate 145 1046827 1003224 := by
  decide +kernel
def cert_147 : certificate 147 1046305 1003180 := by
  decide +kernel
def cert_149 : certificate 149 1045796 1003137 := by
  decide +kernel
def cert_151 : certificate 151 1045299 1003095 := by
  decide +kernel
def cert_153 : certificate 153 1044814 1003054 := by
  decide +kernel
def cert_155 : certificate 155 1044340 1003014 := by
  decide +kernel
def cert_157 : certificate 157 1043876 1002975 := by
  decide +kernel
def cert_159 : certificate 159 1043423 1002938 := by
  decide +kernel
def cert_161 : certificate 161 1042981 1002901 := by
  decide +kernel
def cert_163 : certificate 163 1042547 1002865 := by
  decide +kernel
def cert_165 : certificate 165 1042124 1002830 := by
  decide +kernel
def cert_167 : certificate 167 1041709 1002795 := by
  decide +kernel
def cert_169 : certificate 169 1041303 1002762 := by
  decide +kernel
def cert_171 : certificate 171 1040906 1002729 := by
  decide +kernel
def cert_173 : certificate 173 1040517 1002698 := by
  decide +kernel
def cert_175 : certificate 175 1040136 1002666 := by
  decide +kernel
def cert_177 : certificate 177 1039762 1002636 := by
  decide +kernel
def cert_179 : certificate 179 1039396 1002606 := by
  decide +kernel
def cert_181 : certificate 181 1039038 1002577 := by
  decide +kernel
def cert_183 : certificate 183 1038686 1002549 := by
  decide +kernel
def cert_185 : certificate 185 1038341 1002521 := by
  decide +kernel
def cert_187 : certificate 187 1038003 1002494 := by
  decide +kernel
def cert_189 : certificate 189 1037672 1002467 := by
  decide +kernel
def cert_191 : certificate 191 1037346 1002441 := by
  decide +kernel
def cert_193 : certificate 193 1037027 1002416 := by
  decide +kernel
def cert_195 : certificate 195 1036713 1002391 := by
  decide +kernel
def cert_197 : certificate 197 1036405 1002366 := by
  decide +kernel
def cert_199 : certificate 199 1036103 1002342 := by
  decide +kernel
def cert_201 : certificate 201 1035806 1002319 := by
  decide +kernel
def cert_203 : certificate 203 1035514 1002296 := by
  decide +kernel
def cert_205 : certificate 205 1035228 1002273 := by
  decide +kernel
def cert_207 : certificate 207 1034946 1002251 := by
  decide +kernel
def cert_209 : certificate 209 1034670 1002229 := by
  decide +kernel
def cert_211 : certificate 211 1034398 1002208 := by
  decide +kernel
def cert_213 : certificate 213 1034131 1002187 := by
  decide +kernel
def cert_215 : certificate 215 1033868 1002167 := by
  decide +kernel
def cert_217 : certificate 217 1033609 1002146 := by
  decide +kernel
def cert_219 : certificate 219 1033355 1002127 := by
  decide +kernel
def cert_221 : certificate 221 1033105 1002107 := by
  decide +kernel
def cert_223 : certificate 223 1032859 1002088 := by
  decide +kernel
def cert_225 : certificate 225 1032617 1002070 := by
  decide +kernel
def cert_227 : certificate 227 1032378 1002051 := by
  decide +kernel
def cert_229 : certificate 229 1032144 1002033 := by
  decide +kernel
def cert_231 : certificate 231 1031913 1002015 := by
  decide +kernel
def cert_233 : certificate 233 1031685 1001998 := by
  decide +kernel
def cert_235 : certificate 235 1031462 1001981 := by
  decide +kernel
def cert_237 : certificate 237 1031241 1001964 := by
  decide +kernel
def cert_239 : certificate 239 1031024 1001948 := by
  decide +kernel
def cert_241 : certificate 241 1030810 1001931 := by
  decide +kernel
def cert_243 : certificate 243 1030600 1001915 := by
  decide +kernel
def cert_245 : certificate 245 1030392 1001900 := by
  decide +kernel
def cert_247 : certificate 247 1030187 1001884 := by
  decide +kernel
def cert_249 : certificate 249 1029986 1001869 := by
  decide +kernel
def cert_251 : certificate 251 1029787 1001854 := by
  decide +kernel
def cert_253 : certificate 253 1029591 1001839 := by
  decide +kernel
def cert_255 : certificate 255 1029398 1001825 := by
  decide +kernel
end F46
namespace F46
def zZca (m u v : ℕ) (hm : 5 ≤ m) (hc : certificate m u v) :
    ((m:ℝ)-3)/(2*(m:ℝ)^2)*(m:ℝ)^(4/(3*(m:ℝ)))+
      (1-1/(m:ℝ))*(2*(m:ℝ)/((m:ℝ)-1))^(2/(3*(m:ℝ))) < 1 := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmr : (5:ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0:ℝ) < (m:ℝ)-1 := by linarith
  have hm3 : (0:ℝ) ≤ (m:ℝ)-3 := by linarith
  have hn : 0 < 3*m := by omega
  have hfirstInt : (m:ℝ)^4*(1000000:ℝ)^(3*m) ≤ (u:ℝ)^(3*m) := by
    exact_mod_cast hc.1
  have hfirstPower : (m:ℝ)^4 ≤ ((u:ℝ)/1000000)^(3*m) := by
    rw [div_pow]
    exact (le_div_iff₀ (by positivity)).mpr hfirstInt
  have hfirst := F48.zZ8n hm0.le (by positivity)
    4 (3*m) hn hfirstPower
  have hfirst' : (m:ℝ)^(4/(3*(m:ℝ))) ≤ (u:ℝ)/1000000 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hfirst
  have hsub1 : ((m-1:ℕ):ℝ)=(m:ℝ)-1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub (R:=ℝ) (show (1:ℕ) ≤ m by omega))
  have hsub3 : ((m-3:ℕ):ℝ)=(m:ℝ)-3 := by
    simpa only [Nat.cast_ofNat] using (Nat.cast_sub (R:=ℝ) (show (3:ℕ) ≤ m by omega))
  have hsecondInt : (2*(m:ℝ))^2*(1000000:ℝ)^(3*m) ≤
      ((m:ℝ)-1)^2*(v:ℝ)^(3*m) := by
    have h : (((2*m)^2*1000000^(3*m):ℕ):ℝ) ≤
        (((m-1)^2*v^(3*m):ℕ):ℝ) := by exact_mod_cast hc.2.1
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hsub1] using h
  have hsecondPower : (2*(m:ℝ)/((m:ℝ)-1))^2 ≤ ((v:ℝ)/1000000)^(3*m) := by
    rw [div_pow,div_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [hsecondInt]
  have hsecond := F48.zZ8n (by positivity) (by positivity)
    2 (3*m) hn hsecondPower
  have hsecond' : (2*(m:ℝ)/((m:ℝ)-1))^(2/(3*(m:ℝ))) ≤ (v:ℝ)/1000000 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hsecond
  have hthird : ((m:ℝ)-3)*(u:ℝ)+2*(m:ℝ)*((m:ℝ)-1)*(v:ℝ)<
      2*(m:ℝ)*(m:ℝ)*1000000 := by
    have h : ((((m-3)*u+2*m*(m-1)*v):ℕ):ℝ)<((2*m*m*1000000:ℕ):ℝ) := by
      exact_mod_cast hc.2.2
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hsub1,hsub3] using h
  have hp1 : ((m:ℝ)-3)/(2*(m:ℝ)^2)*(m:ℝ)^(4/(3*(m:ℝ))) ≤
      ((m:ℝ)-3)/(2*(m:ℝ)^2)*((u:ℝ)/1000000) :=
    mul_le_mul_of_nonneg_left hfirst' (div_nonneg hm3 (by positivity))
  have hp2 := mul_le_mul_of_nonneg_left hsecond' (show 0 ≤ 1-1/(m:ℝ) by
    have hi : 1/(m:ℝ) ≤ 1 := (div_le_one hm0).mpr (by linarith)
    linarith)
  have hrat : ((m:ℝ)-3)/(2*(m:ℝ)^2)*((u:ℝ)/1000000)+
      (1-1/(m:ℝ))*((v:ℝ)/1000000)<1 := by
    apply (mul_lt_mul_iff_of_pos_right (show 0 < 2*(m:ℝ)^2*1000000 by positivity)).mp
    have hid :
        (((m:ℝ)-3)/(2*(m:ℝ)^2)*((u:ℝ)/1000000)+
          (1-1/(m:ℝ))*((v:ℝ)/1000000))*(2*(m:ℝ)^2*1000000)=
        ((m:ℝ)-3)*(u:ℝ)+2*(m:ℝ)*((m:ℝ)-1)*(v:ℝ) := by
      field_simp [hm0.ne'] <;> ring
    rw [hid]
    nlinarith [hthird]
  linarith
end F46
namespace F46
noncomputable def smallData : Fin 126 → ℕ × ℕ := ![(1536003,1129949),(1448676,1084041),(1384744,1061910),(1337302,1048946),(1300921,1040448),(1272160,1034454),(1248838,1030001),(1229525,1026565),(1213251,1023834),(1199336,1021610),(1187290,1019766),(1176752,1018211),(1167446,1016883),(1159164,1015735),(1151740,1014733),(1145043,1013850),(1138969,1013068),(1133432,1012369),(1128362,1011741),(1123700,1011174),(1119397,1010659),(1115413,1010189),(1111711,1009759),(1108262,1009364),(1105041,1008999),(1102023,1008662),(1099191,1008349),(1096527,1008058),(1094016,1007787),(1091645,1007533),(1089402,1007295),(1087276,1007072),(1085259,1006862),(1083342,1006664),(1081517,1006477),(1079778,1006301),(1078119,1006134),(1076534,1005975),(1075018,1005825),(1073566,1005681),(1072175,1005545),(1070840,1005415),(1069559,1005291),(1068327,1005173),(1067142,1005060),(1066001,1004951),(1064902,1004847),(1063843,1004748),(1062820,1004652),(1061833,1004560),(1060880,1004472),(1059958,1004387),(1059066,1004306),(1058202,1004227),(1057366,1004151),(1056556,1004078),(1055770,1004007),(1055008,1003939),(1054268,1003873),(1053550,1003809),(1052852,1003747),(1052174,1003687),(1051514,1003629),(1050873,1003573),(1050248,1003519),(1049640,1003466),(1049048,1003415),(1048472,1003365),(1047910,1003317),(1047361,1003270),(1046827,1003224),(1046305,1003180),(1045796,1003137),(1045299,1003095),(1044814,1003054),(1044340,1003014),(1043876,1002975),(1043423,1002938),(1042981,1002901),(1042547,1002865),(1042124,1002830),(1041709,1002795),(1041303,1002762),(1040906,1002729),(1040517,1002698),(1040136,1002666),(1039762,1002636),(1039396,1002606),(1039038,1002577),(1038686,1002549),(1038341,1002521),(1038003,1002494),(1037672,1002467),(1037346,1002441),(1037027,1002416),(1036713,1002391),(1036405,1002366),(1036103,1002342),(1035806,1002319),(1035514,1002296),(1035228,1002273),(1034946,1002251),(1034670,1002229),(1034398,1002208),(1034131,1002187),(1033868,1002167),(1033609,1002146),(1033355,1002127),(1033105,1002107),(1032859,1002088),(1032617,1002070),(1032378,1002051),(1032144,1002033),(1031913,1002015),(1031685,1001998),(1031462,1001981),(1031241,1001964),(1031024,1001948),(1030810,1001931),(1030600,1001915),(1030392,1001900),(1030187,1001884),(1029986,1001869),(1029787,1001854),(1029591,1001839),(1029398,1001825)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZay (i : Fin 126) : certificate (2*i.val+5) (smallData i).1 (smallData i).2 := by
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
def small_upper (m : ℕ) (hm : 5 ≤ m) (hm256 : m<256) (hOdd : Odd m) :
    ((m:ℝ)-3)/(2*(m:ℝ)^2)*(m:ℝ)^(4/(3*(m:ℝ)))+
      (1-1/(m:ℝ))*(2*(m:ℝ)/((m:ℝ)-1))^(2/(3*(m:ℝ))) < 1 := by
  let i : Fin 126 := ⟨(m-5)/2,by omega⟩
  have he : m=2*i.val+5 := by rcases hOdd with ⟨k,hk⟩;dsimp [i];omega
  have hc:=zZay i
  rw [←he] at hc
  exact zZca m _ _ hm hc
def all_upper (m : ℕ) (hm : 5 ≤ m) (hOdd : Odd m) :
    ((m:ℝ)-3)/(2*(m:ℝ)^2)*(m:ℝ)^(4/(3*(m:ℝ)))+
      (1-1/(m:ℝ))*(2*(m:ℝ)/((m:ℝ)-1))^(2/(3*(m:ℝ))) < 1 := by
  by_cases hsmall : m<256
  · exact small_upper m hm hsmall hOdd
  · exact F47.zZ41 (by exact_mod_cast (by omega : 256 ≤ m))
end F46
namespace F49
open F0
def zZ8z {m : ℝ} (hm : 0 < m) (d : ℝ) :
    (1/m)^(2-d)=m^d/m^2 := by
  calc
    (1/m)^(2-d)=m^(-(2-d)) := by rw [one_div,Real.rpow_neg_eq_inv_rpow]
    _ = m^(d-2) := by congr 1 <;> ring
    _ = m^d/m^2 := by rw [Real.rpow_sub hm];norm_num
def zZ6v {b : ℝ} (hb : 0 < b) (d : ℝ) :
    b^(1-d)=b*(1/b)^d := by
  rw [Real.rpow_sub hb,Real.rpow_one,Real.div_rpow (by norm_num) hb.le,Real.one_rpow]
  ring
def zZ4g (k : ℕ) (hk : 1 ≤ k) :
    ∃ X : Configuration (k+k+1),unit X ∧
      potential (2-4/(3*((2*k+3:ℕ):ℝ))) X < 2*(k:ℝ)^2 := by
  let m : ℕ := 2*k+3
  have hm : 5 ≤ m := by dsimp [m];omega
  have hmOdd : Odd m := by refine ⟨k+1,?_⟩;dsimp [m];omega
  have hmr : (5:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hm1 : (0:ℝ) < (m:ℝ)-1 := by linarith
  have hkp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkm : (m:ℝ)=2*(k:ℝ)+3 := by dsimp [m];push_cast;ring
  let a : ℝ := Real.sqrt (((m:ℝ)-1)/(2*(m:ℝ)))
  let b : ℝ := Real.sqrt (((m:ℝ)+1)/(2*(m:ℝ)))
  have ha : a^2=((m:ℝ)-1)/(2*(m:ℝ)) := Real.sq_sqrt (by positivity)
  have hb : b^2=((m:ℝ)+1)/(2*(m:ℝ)) := Real.sq_sqrt (by positivity)
  have hc : a^2+b^2=1 := by rw [ha,hb];field_simp [hm0.ne'] <;> ring
  have hdiff : a^2-b^2=-(1/(m:ℝ)) := by rw [ha,hb];field_simp [hm0.ne'] <;> ring
  let p : ℝ := 2-4/(3*(m:ℝ))
  have hap : |a|^p=(((m:ℝ)-1)/(2*(m:ℝ)))*
      (2*(m:ℝ)/((m:ℝ)-1))^(2/(3*(m:ℝ))) := by
    calc
      |a|^p=(a^2)^(p/2) := (F29.zZa3 (a:=a) (p:=p)).symm
      _ = (((m:ℝ)-1)/(2*(m:ℝ)))^(1-2/(3*(m:ℝ))) := by rw [ha];congr 1;dsimp [p];ring
      _ = (((m:ℝ)-1)/(2*(m:ℝ)))*(1/(((m:ℝ)-1)/(2*(m:ℝ))))^(2/(3*(m:ℝ))) :=
        zZ6v (by positivity) _
      _ = _ := by congr 2 <;> field_simp [hm0.ne',hm1.ne'] <;> ring
  have hdp : |a^2-b^2|^p=(m:ℝ)^(4/(3*(m:ℝ)))/(m:ℝ)^2 := by
    rw [hdiff,abs_neg,abs_of_pos (one_div_pos.mpr hm0)]
    exact zZ8z hm0 _
  let X := clusters k axis0 (plusPoint a b) (minusPoint a b)
  have hX : unit X := zZc9 k _ _ _ axis0_unit (zZ7c hc) (zZ64 hc)
  have he : potential p X=2*(k:ℝ)^2+2*(k:ℝ)*
      ((((m:ℝ)-3)/(2*(m:ℝ)^2)*(m:ℝ)^(4/(3*(m:ℝ)))+
        (1-1/(m:ℝ))*(2*(m:ℝ)/((m:ℝ)-1))^(2/(3*(m:ℝ))))-1) := by
    rw [show potential p X=potential p (clusters k axis0 (plusPoint a b) (minusPoint a b)) by rfl,
      zZb9 k hc p,hap,hdp,hkm]
    field_simp [show 2*(k:ℝ)+3 ≠ 0 by linarith]
    ring
  have hu:=F46.all_upper m hm hmOdd
  refine ⟨X,hX,?_⟩
  change potential p X < 2*(k:ℝ)^2
  rw [he]
  nlinarith
def zZ79 : (1/2:ℝ)^((8:ℝ)/5)<1/3 := by
  apply F48.zZ8o (by norm_num) (by norm_num) 8 5 (by norm_num)
  norm_num
def zZ7a : ∃ X : Configuration 3,unit X ∧ potential (8/5) X<2 := by
  let a : ℝ := 1/2
  let b : ℝ := Real.sqrt (3/4)
  have ha : a^2=1/4 := by norm_num [a]
  have hb : b^2=3/4 := Real.sq_sqrt (by norm_num)
  have hc : a^2+b^2=1 := by rw [ha,hb];norm_num
  refine ⟨clusters 1 axis0 (plusPoint a b) (minusPoint a b),
    zZc9 _ _ _ _ axis0_unit (zZ7c hc) (zZ64 hc),?_⟩
  rw [zZb9 1 hc (8/5),ha,hb]
  norm_num [a,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith [zZ79]
def zZ77 : ∃ X : Configuration 5,unit X ∧ potential (89/50) X<8 := by
  let a : ℝ := Real.sqrt (2/5)
  let b : ℝ := Real.sqrt (3/5)
  have ha : a^2=2/5 := Real.sq_sqrt (by norm_num)
  have hb : b^2=3/5 := Real.sq_sqrt (by norm_num)
  have hc : a^2+b^2=1 := by rw [ha,hb];norm_num
  refine ⟨clusters 2 axis0 (plusPoint a b) (minusPoint a b),
    zZc9 _ _ _ _ axis0_unit (zZ7c hc) (zZ64 hc),?_⟩
  rw [zZb9 2 hc (89/50),
    ←F29.zZa3 (a:=a) (p:=89/50),ha,hb]
  norm_num
  linarith [F48.zZ74]
end F49
namespace F44
open Filter
open scoped Topology
noncomputable def pfx (good : ℕ → ℝ → Prop) (k : ℕ) : Set ℝ :=
  {q | ∀ p,0 < p → p < q → good k p}
noncomputable def threshold (good : ℕ → ℝ → Prop) (k : ℕ) : ℝ :=
  sSup (pfx good k)
def zZ87 (good : ℕ → ℝ → Prop) (k : ℕ) : (pfx good k).Nonempty := by
  refine ⟨0,?_⟩
  intro p hp hp0
  linarith
def zZ86 (good : ℕ → ℝ → Prop) (k : ℕ) (hbad : ¬good k 2) :
    BddAbove (pfx good k) := by
  refine ⟨2,?_⟩
  intro q hq
  by_contra hq2
  exact hbad (hq 2 (by norm_num) (lt_of_not_ge hq2))
def zZbl (good : ℕ → ℝ → Prop) (k : ℕ) (hbad : ¬good k 2) :
    threshold good k ≤ 2 := by
  apply csSup_le (zZ87 good k)
  intro q hq
  by_contra hq2
  exact hbad (hq 2 (by norm_num) (lt_of_not_ge hq2))
def zZbk (good : ℕ → ℝ → Prop) (k : ℕ)
    (hbad : ¬good (k+1) 2)
    (hstep : ∀ p,0 < p → good k p → good (k+1) p) :
    threshold good k ≤ threshold good (k+1) := by
  apply csSup_le (zZ87 good k)
  intro q hq
  apply le_csSup (zZ86 good (k+1) hbad)
  intro p hp hpq
  exact hstep p hp (hq p hp hpq)
def zZbi (good : ℕ → ℝ → Prop)
    (hbad : ∀ k,1 ≤ k → ¬good k 2)
    (hstep : ∀ k,1 ≤ k → ∀ p,0 < p → good k p → good (k+1) p) :
    MonotoneOn (threshold good) (Set.Ici 1) := by
  intro i hi j hj hij
  change 1 ≤ i at hi
  have hs (k : ℕ) (hk : 1 ≤ k) : threshold good k ≤ threshold good (k+1) :=
    zZbk good k (hbad (k+1) (by omega)) (hstep k hk)
  clear hj
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact ih.trans (hs k (by omega))
def zZbf (good : ℕ → ℝ → Prop) (k : ℕ)
    (hbad : ¬good k 2)
    (hdown : ∀ p q,0 < p → p ≤ q → good k q → good k p)
    {q : ℝ} (hq : good k q) : q ≤ threshold good k := by
  apply le_csSup (zZ86 good k hbad)
  intro p hp hpq
  exact hdown p q hp hpq.le hq
def zZbh (good : ℕ → ℝ → Prop)
    (hbad : ∀ k,1 ≤ k → ¬good k 2)
    (hdown : ∀ k p q,0 < p → p ≤ q → good k q → good k p)
    (heventual : ∀ p : ℝ,0 < p → p < 2 → ∃ K : ℕ,∀ k ≥ K,good k p) :
    Tendsto (threshold good) atTop (nhds 2) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let p : ℝ := 2-min (ε/2) 1
  have hp : 0 < p := by dsimp [p];have h:=min_le_right (ε/2) (1:ℝ);linarith
  have hp2 : p < 2 := by
    have hmin : 0 < min (ε/2) (1:ℝ) := lt_min (by linarith) (by norm_num)
    dsimp [p];linarith
  obtain ⟨K,hK⟩:=heventual p hp hp2
  refine ⟨max K 1,?_⟩
  intro k hk
  have hk1 : 1 ≤ k := (le_max_right K 1).trans hk
  have hkK : K ≤ k := (le_max_left K 1).trans hk
  have hu:=zZbl good k (hbad k hk1)
  have hl:=zZbf good k (hbad k hk1) (hdown k) (hK k hkK)
  rw [Real.dist_eq,abs_of_nonpos (by linarith : threshold good k-2 ≤ 0)]
  have hmin:=min_le_left (ε/2) (1:ℝ)
  dsimp [p] at hl
  linarith
end F44
namespace F0
open scoped BigOperators
noncomputable def Good (k : ℕ) (p : ℝ) : Prop :=
  ∀ X : Configuration (k+k+1),unit X → 2*(k:ℝ)^2 ≤ potential p X
def good_down (k : ℕ) (p q : ℝ) (hp : 0 < p) (hpq : p ≤ q) (hq : Good k q) :
    Good k p := by
  intro X hX
  exact (hq X hX).trans (zZ81 hX hp hpq)
def zZ6k (k : ℕ) (hk : 1 ≤ k) : ¬Good k 2 := by
  intro h
  obtain ⟨X,hX,hE⟩:=zZbo k hk
  exact not_lt_of_ge (h X hX) hE
def zZcb {k : ℕ} {p q : ℝ} (hq : 0 < q)
    (hgood : Good k p)
    (hbad : ∃ X : Configuration (k+k+1),unit X ∧ potential q X<2*(k:ℝ)^2) : p<q := by
  by_contra hnot
  obtain ⟨X,hX,hE⟩:=hbad
  have hpq : q ≤ p := le_of_not_gt hnot
  have hmono:=zZ81 hX hq hpq
  have hg:=hgood X hX
  linarith
def zZ4k {p : ℝ} (h : Good 1 p) : p<8/5 := by
  apply zZcb (by norm_num) h
  simpa only [Nat.cast_one,one_pow,mul_one] using F49.zZ7a
def zZ4n {p : ℝ} (h : Good 2 p) : p<89/50 := by
  apply zZcb (by norm_num) h
  convert F49.zZ77 using 1 <;> norm_num
def zZ4h {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (h : Good k p) :
    p<2-4/(3*((2*k+3:ℕ):ℝ)) := by
  have hnr : (5:ℝ) ≤ ((2*k+3:ℕ):ℝ) := by exact_mod_cast (by omega : 5 ≤ 2*k+3)
  have hp0 : 0 < 2-4/(3*((2*k+3:ℕ):ℝ)) := by
    have hdiv : (4/(3*((2*k+3:ℕ):ℝ)):ℝ) < 2 := by
      apply (div_lt_iff₀ (by positivity)).mpr
      linarith
    linarith
  exact zZcb hp0 h (F49.zZ4g k hk)
def zZ11 {n : ℕ} {X : Configuration n} (hX : unit X) :
    ∃ c : F12.Circle n,c.K ≤ (n:ℝ)/2 ∧
      ∀ i j,(dot X i j)^2=F11.affinity c i j := by
  obtain ⟨x,y,hc,hcenter,hK,hpair⟩:=zZ12 hX
  let c : F12.Circle n := ⟨x,y,hc,hcenter⟩
  refine ⟨c,?_,hpair⟩
  simpa only [F12.Circle.K,F12.Circle.moment,pow_zero,one_mul] using hK
def zZ3y {k : ℕ} {X : Configuration (k+k+1)} (hX : unit X)
    (c : F12.Circle (k+k+1))
    (hpair : ∀ i j,(dot X i j)^2=F11.affinity c i j) (p : ℝ) :
    potential p X-2*(k:ℝ)^2=F11.excess c p := by
  rw [zZ83 hX]
  simp_rw [hpair]
  unfold F11.excess F11.powerSum
  push_cast
  ring
def good_five {p : ℝ} (hp : 0 < p) (hpu : p ≤ 8/5) : Good 2 p := by
  intro X hX
  obtain ⟨c,hK,hpair⟩:=zZ11 hX
  have h:=F10.five c hK hp hpu
  rw [←zZ3y hX c hpair p] at h
  linarith
def zZ3w {p : ℝ} (hp : 0 < p) (hp2 : p<2) :
    ∃ K : ℕ,∀ k≥K,Good k p := by
  have hd : 0 < 1-p/2 := by linarith
  obtain ⟨K,hK⟩:=exists_nat_gt (2+1/(1-p/2))
  refine ⟨max K 3,?_⟩
  intro k hk X hX
  have hkK : K ≤ k := (le_max_left K 3).trans hk
  have hk3 : 3 ≤ k := (le_max_right K 3).trans hk
  have hkKr : (K:ℝ) ≤ k := by exact_mod_cast hkK
  have hkr : (3:ℝ) ≤ k := by exact_mod_cast hk3
  obtain ⟨c,hhalf,hpair⟩:=zZ11 hX
  have hsize : 1 ≤ (1-p/2)*(((k+k+1:ℕ):ℝ)-2) := by
    have hnum : 1/(1-p/2) ≤ ((k+k+1:ℕ):ℝ)-2 := by push_cast;linarith
    have hmul:=mul_le_mul_of_nonneg_left hnum hd.le
    rw [mul_one_div_cancel hd.ne'] at hmul
    exact hmul
  have hnOdd : Odd (k+k+1) := ⟨k,by omega⟩
  have h:=F10.zZ3x c hnOdd (by omega) hhalf hp hp2 hsize
  rw [←zZ3y hX c hpair p] at h
  linarith
def zZbn
    (hstep : ∀ k,1 ≤ k → ∀ p,0 < p → Good k p → Good (k+1) p) :
    MonotoneOn (F44.threshold Good) (Set.Ici 1) ∧
      Filter.Tendsto (F44.threshold Good) Filter.atTop (nhds 2) := by
  exact ⟨F44.zZbi Good zZ6k hstep,
    F44.zZbh Good zZ6k good_down (fun p hp hp2 => zZ3w hp hp2)⟩
end F0
namespace F26
open scoped BigOperators
def zZar (x : ℝ) : 0 ≤ F39.sign x*x := by
  by_cases hx : 0 ≤ x
  · simp only [F39.sign,if_pos hx,one_mul]
    exact hx
  · simp only [F39.sign,if_neg hx,neg_one_mul]
    linarith
def zZ1p {n : ℕ} (hn : Odd n) (x y : Fin n → ℝ)
    (hc : ∀ i,(x i)^2+(y i)^2=1) (hm : ∑ i,x i*y i=0)
    (hS : (∑ i,x i)^2+(∑ i,y i)^2 ≤ 1) (hK : ∑ i,(y i)^2 ≤ 3/2) :
    ∃ c : Data n,c.K=(∑ i,(y i)^2) ∧
      ∀ i j,c.x i*c.x j+c.y i*c.y j=x i*x j+y i*y j := by
  have hX : |∑ i,x i| ≤ 1 := by
    nlinarith [sq_abs (∑ i,x i),sq_nonneg (∑ i,y i),sq_nonneg (|∑ i,x i|-1)]
  rcases F39.zZas hn x y hc hX hK with hpop | hpop
  · let c : Data n := {
      x := fun i => -x i
      y := fun i => -y i
      sigma := fun i => -F39.sign (x i)
      circle := fun i => by simpa only [neg_sq] using hc i
      signs := fun i => by
        rcases F39.sign_cases (x i) with hs | hs
        · right;rw [hs] <;> norm_num
        · left;rw [hs] <;> norm_num
      alignment := fun i => by simpa only [neg_mul_neg] using zZar (x i)
      population := by rw [Finset.sum_neg_distrib,hpop] <;> norm_num
      centered := by simpa only [neg_mul_neg] using hm
      odd := hn
      first := by simpa only [Finset.sum_neg_distrib,neg_sq] using hS
      minor := by simpa only [neg_sq] using hK }
    refine ⟨c,?_,?_⟩
    · simp only [K,c,neg_sq]
    · intro i j
      simp only [c,neg_mul_neg]
  · let c : Data n := {
      x := x
      y := y
      sigma := fun i => F39.sign (x i)
      circle := hc
      signs := fun i => F39.sign_cases (x i)
      alignment := fun i => zZar (x i)
      population := hpop
      centered := hm
      odd := hn
      first := hS
      minor := hK }
    exact ⟨c,rfl,fun _ _ => rfl⟩
end F26
namespace F31
abbrev XYCode (p : Code) : Prop := ∀ a ∈ p,∀ i ∈ a.1,i<15 ∨ 29 ≤ i
def zZ32 (v w : ℕ → ℝ) (p : Code)
    (hv : ∀ i,i<15 ∨ 29 ≤ i → v i=w i) (hp : XYCode p) : eval v p=eval w p := by
  revert hp
  induction p with
  | nil => intro hp;rfl
  | cons a p ih =>
    intro hp
    have hm : a.1.map v=a.1.map w := List.map_congr_left (fun i hi =>
      hv i (hp a (by simp) i hi))
    rw [eval_cons,eval_cons,hm,ih (fun b hb => hp b (by simp [hb]))]
end F31
namespace F26
open scoped BigOperators
open F31
noncomputable def Data.circleModel {n : ℕ} (c : Data n) : F12.Circle n :=
  ⟨c.x,c.y,c.circle,c.centered⟩
def Data.zZ18 {n : ℕ} (c : Data n) (i : ℕ) (hi : i<15 ∨ 29 ≤ i) :
    c.circleModel.raw i=c.raw i := by
  rcases hi with hi | hi
  · interval_cases i <;>
      simp only [Data.circleModel,F12.Circle.raw,F12.Circle.moment,
        raw,moment,pow_zero,mul_one]
  · by_cases he : i=29
    · subst i;rfl
    · obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le (by omega : 30 ≤ i)
      have hieq : i=j+30 := by omega
      rw [hieq]
      rfl
def Data.zZ17 {n : ℕ} (c : Data n) (p : Code) (hp : XYCode p) :
    eval c.circleModel.raw p=eval c.raw p := zZ32 _ _ p (c.zZ18) hp
def zZ2d : XYCode F33.energy7 := by decide +kernel
def Data.zZ16 (c : Data 7) :
    eval c.circleModel.raw F33.energy7=eval c.raw F33.energy7 :=
  c.zZ17 _ zZ2d
end F26
namespace F12
open scoped BigOperators
open F26
def zZ1q {n : ℕ} (c : Circle n) (hn : Odd n) (hS : c.S ≤ 1)
    {κ : ℝ} (hK : c.K ≤ κ) (hκ : κ ≤ 3/2) :
    ∃ d : Data n,d.K ≤ κ ∧
      ∀ i j,F11.affinity d.circleModel i j=F11.affinity c i j := by
  have hs : (∑ i,c.x i)^2+(∑ i,c.y i)^2 ≤ 1 := by
    simpa only [Circle.S,Circle.X,Circle.Y,Circle.moment,pow_zero,pow_one,mul_one,one_mul] using hS
  have hk : (∑ i,(c.y i)^2) ≤ 3/2 := by
    have h:=hK.trans hκ
    simpa only [Circle.K,Circle.moment,pow_zero,one_mul] using h
  obtain ⟨d,hKeq,hpair⟩:=zZ1p hn c.x c.y c.unit c.centered hs hk
  refine ⟨d,?_,?_⟩
  · have hKC : d.K=c.K := by
      simpa only [Circle.K,Circle.moment,pow_zero,one_mul] using hKeq
    rw [hKC]
    exact hK
  · intro i j
    unfold F11.affinity
    change (1+d.x i*d.x j+d.y i*d.y j)/2=(1+c.x i*c.x j+c.y i*c.y j)/2
    have h:=hpair i j
    linarith
end F12
namespace F11
open scoped BigOperators
open F12 F31 F25
def zZ2f (c : Circle 7) :
    eval c.raw F33.energy7=(∑ i,∑ j,
      F6.lowerKernel (11/100) (affinity c i j))-25 := by
  rw [←F33.zZ2c,zZ2x]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,zZ3n,eval_const,add_zero]
  rw [eval_bindAt,eval_const]
  have he : Function.update c.raw 29 ((7:ℚ):ℝ)=c.raw := by
    funext i
    by_cases hi : i=29
    · subst i;simp [Circle.raw]
    · simp [hi]
  rw [he,qSeven_sum]
  norm_num
def zZ2e (c : Circle 7) {p : ℝ} (hp : 0 < p) (hpu : p ≤ 89/50) :
    eval c.raw F33.energy7 ≤ excess c p := by
  rw [zZ2f]
  have hs:=Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
      F6.zZ4e hp hpu
        (zZa c i j).1 (zZa c i j).2))
  unfold excess powerSum
  norm_num
  linarith
end F11
namespace F0
open F11 F26 F31
def zZ4l
    (hcertificate : ∀ c : Data 7,c.K ≤ (9/8:ℝ) → eval c.raw F33.energy7 ≤ 0 →
      0 ≤ eval c.raw F33.energy7)
    {p : ℝ} (hp : 0 < p) (hpu : p ≤ 89/50) : Good 3 p := by
  intro X hX
  by_contra hbad
  obtain ⟨c,hhalf,hpair⟩:=zZ11 hX
  have hE : excess c p<0 := by
    rw [←zZ3y hX c hpair p]
    linarith
  have hS:=first_bound c hp (by linarith) hE.le
  have hminor:=F10.seven_minor c hhalf hp hpu hE.le
  obtain ⟨d,hK,hpaird⟩:=F12.zZ1q c (by decide) hS hminor (by norm_num)
  have he : excess d.circleModel p=excess c p := by
    unfold excess powerSum
    simp_rw [hpaird]
  have hQ:=zZ2e d.circleModel hp hpu
  rw [d.zZ16,he] at hQ
  have hc:=hcertificate d hK (hQ.trans hE.le)
  linarith
end F0
namespace F28
open scoped BigOperators
noncomputable def energy {α : Type*} (S : Finset α) (f : α → α → ℝ) : ℝ :=
  (∑ i ∈ S,∑ j ∈ S,f i j)-(S.card:ℝ)
def zZ2j {α : Type*} (S : Finset α) (f g : α → α → ℝ)
    (hfg : ∀ i j,f i j ≤ g i j) : energy S f ≤ energy S g := by
  unfold energy
  exact sub_le_sub_right
    (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hfg i j))) _
def zZ2g {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α → ℝ)
    (hdiag : ∀ i,f i i=1) (hsym : ∀ i j,f i j=f j i)
    (a : α) (ha : a ∉ S) :
    energy (insert a S) f=energy S f+2*(∑ j ∈ S,f a j) := by
  unfold energy
  rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha]
  simp_rw [Finset.sum_insert ha]
  rw [Finset.sum_add_distrib]
  have he : (∑ i ∈ S,f i a)=∑ i ∈ S,f a i :=
    Finset.sum_congr rfl (fun i _ => hsym i a)
  rw [he,hdiag a]
  push_cast
  ring
def zZ2h {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α → ℝ)
    (hdiag : ∀ i,f i i=1) (hsym : ∀ i j,f i j=f j i)
    (a b : α) (hab : a ≠ b) (ha : a ∉ S) (hb : b ∉ S) :
    energy (insert a (insert b S)) f=energy S f+
      2*(f a b+∑ j ∈ S,(f a j+f b j)) := by
  rw [zZ2g (insert b S) f hdiag hsym a (by simp [hab,ha]),
    zZ2g S f hdiag hsym b hb,Finset.sum_insert hb,Finset.sum_add_distrib]
  ring
noncomputable def rest {n : ℕ} (a b : Fin n) : Finset (Fin n) := (Finset.univ.erase a).erase b
def zZ6l {n : ℕ} (a b : Fin n) : a ∉ rest a b := by simp [rest]
def zZ6m {n : ℕ} (a b : Fin n) : b ∉ rest a b := by simp [rest]
def insert_rest {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    insert a (insert b (rest a b))=Finset.univ := by
  have hb : b ∈ Finset.univ.erase a := by simp [Ne.symm hab]
  rw [rest,Finset.insert_erase hb,Finset.insert_erase (Finset.mem_univ a)]
def rest_card {n : ℕ} (a b : Fin n) (hab : a ≠ b) : (rest a b).card+2=n := by
  have h:=congrArg Finset.card (insert_rest a b hab)
  rw [Finset.card_insert_of_notMem (by simp [hab,zZ6l a b]),
    Finset.card_insert_of_notMem (zZ6m a b)] at h
  simpa using h
noncomputable def row {n : ℕ} (f : Fin n → Fin n → ℝ) (a : Fin n) : ℝ :=
  (∑ j,f a j)-1
def zZ9e {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hdiag : ∀ i,f i i=1) (hsym : ∀ i j,f i j=f j i)
    (a b : Fin n) (hab : a ≠ b) :
    row f a+row f b-f a b=f a b+∑ j ∈ rest a b,(f a j+f b j) := by
  have ha:=zZ6l a b
  have hb:=zZ6m a b
  have hrow (i : Fin n) : (∑ j,f i j)=f i a+f i b+∑ j ∈ rest a b,f i j := by
    rw [←insert_rest a b hab,Finset.sum_insert (by simp [hab,ha]),Finset.sum_insert hb]
    ring
  unfold row
  rw [hrow a,hrow b,hdiag a,hdiag b,hsym b a,Finset.sum_add_distrib]
  ring
def zZ2k {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hdiag : ∀ i,f i i=1) (hsym : ∀ i j,f i j=f j i)
    (a b : Fin n) (hab : a ≠ b) :
    energy Finset.univ f=energy (rest a b) f+2*(row f a+row f b-f a b) := by
  rw [zZ9e f hdiag hsym a b hab,←insert_rest a b hab]
  exact zZ2h (rest a b) f hdiag hsym a b hab
    (zZ6l a b) (zZ6m a b)
def zZ9d {n : ℕ} (f g : Fin n → Fin n → ℝ)
    (hfdiag : ∀ i,f i i=1) (hfsym : ∀ i j,f i j=f j i)
    (hgdiag : ∀ i,g i i=1) (hgsym : ∀ i j,g i j=g j i)
    (hfg : ∀ i j,f i j ≤ g i j) (a b : Fin n) (hab : a ≠ b) :
    row f a+row f b-f a b ≤ row g a+row g b-g a b := by
  rw [zZ9e f hfdiag hfsym a b hab,zZ9e g hgdiag hgsym a b hab]
  exact add_le_add (hfg a b) (Finset.sum_le_sum (fun i _ => add_le_add (hfg a i) (hfg b i)))
def zZ7z {n : ℕ} (w e : Fin n → Fin n → ℝ)
    (hw : ∀ i j,0 ≤ w i j) (hdiag : ∀ i,w i i=0)
    (hpositive : 0 < ∑ i,∑ j,w i j*e i j) :
    ∃ a b,a ≠ b ∧ 0 < e a b := by
  classical
  by_contra h
  push_neg at h
  have hn : (∑ i,∑ j,w i j*e i j) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    apply Finset.sum_nonpos
    intro j hj
    by_cases hij : i=j
    · subst j
      rw [hdiag i,zero_mul] <;> exact le_rfl
    · exact mul_nonpos_of_nonneg_of_nonpos (hw i j) (h i j hij)
  linarith
end F28
namespace F0
open scoped BigOperators
open F28
def zZ9u {n m : ℕ} {X : Configuration n} (hX : unit X) (p : ℝ)
    (S : Finset (Fin n)) (hcard : S.card=m) :
    ∃ Y : Configuration m,unit Y ∧
      potential p Y=energy S (fun i j => pointKernel p (X i) (X j)) := by
  classical
  let e : Fin m ≃ S := (Finset.equivFinOfCardEq hcard).symm
  let Y : Configuration m := fun i => X (e i).val
  have hY : unit Y := fun i => hX (e i).val
  refine ⟨Y,hY,?_⟩
  rw [zZ80 hY]
  have hsum : (∑ i,∑ j,pointKernel p (Y i) (Y j))=
      ∑ a ∈ S,∑ b ∈ S,pointKernel p (X a) (X b) := by
    calc
      _ = ∑ i : Fin m,∑ b : S,pointKernel p (X (e i).val) (X b.val) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact e.sum_comp (fun b : S => pointKernel p (X (e i).val) (X b.val))
      _ = ∑ a : S,∑ b : S,pointKernel p (X a.val) (X b.val) :=
        e.sum_comp (fun a : S => ∑ b : S,pointKernel p (X a.val) (X b.val))
      _ = _ := by
        trans ∑ a ∈ S,∑ b : S,pointKernel p (X a) (X b.val)
        · exact Finset.sum_coe_sort S
            (fun a : Fin n => ∑ b : S,pointKernel p (X a) (X b.val))
        · apply Finset.sum_congr rfl
          intro a ha
          exact Finset.sum_coe_sort S (fun b : Fin n => pointKernel p (X a) (X b))
  rw [hsum]
  unfold energy
  rw [hcard]
def zZ2l {n : ℕ} {X : Configuration n} (hX : unit X) (p : ℝ) :
    energy Finset.univ (fun i j => pointKernel p (X i) (X j))=potential p X := by
  rw [zZ80 hX]
  simp only [energy,Finset.card_univ,Fintype.card_fin]
def zZ78 {n m : ℕ} (hn : n=m+2) (p A : ℝ)
    (hparent : ∀ Y : Configuration m,unit Y → A ≤ potential p Y)
    {X : Configuration n} (hX : unit X) (a b : Fin n) (hab : a ≠ b)
    (hcost : (m:ℝ) < row (fun i j => pointKernel p (X i) (X j)) a+
      row (fun i j => pointKernel p (X i) (X j)) b-pointKernel p (X a) (X b)) :
    A+2*(m:ℝ) < potential p X := by
  have hc : (rest a b).card=m := by have h:=rest_card a b hab;omega
  obtain ⟨Y,hY,hE⟩:=zZ9u hX p (rest a b) hc
  have hp:=hparent Y hY
  rw [hE] at hp
  have he:=zZ2k (fun i j => pointKernel p (X i) (X j))
    (fun i => zZ7e p (X i) (hX i))
    (fun i j => zZ7d p (X i) (X j)) a b hab
  rw [zZ2l hX p] at he
  linarith
def zZ44 {n m : ℕ} (hn : n=m+2) (p A : ℝ)
    (hparent : ∀ Y : Configuration m,unit Y → A ≤ potential p Y)
    {X : Configuration n} (hX : unit X)
    (q w : Fin n → Fin n → ℝ)
    (hqdiag : ∀ i,q i i=1) (hqsym : ∀ i j,q i j=q j i)
    (hqf : ∀ i j,q i j ≤ pointKernel p (X i) (X j))
    (hw : ∀ i j,0 ≤ w i j) (hwdiag : ∀ i,w i i=0)
    (hdual : 0 ≤
      (∑ i,∑ j,w i j*(row q i+row q j-q i j-(m:ℝ)))/(n:ℝ)+
        (energy Finset.univ q-(A+2*(m:ℝ)))) :
    A+2*(m:ℝ) ≤ potential p X := by
  by_contra hbad
  have hbad' : potential p X < A+2*(m:ℝ) := lt_of_not_ge hbad
  have hEq : energy Finset.univ q < A+2*(m:ℝ) := by
    have hm:=zZ2j Finset.univ q (fun i j => pointKernel p (X i) (X j)) hqf
    rw [zZ2l hX p] at hm
    exact hm.trans_lt hbad'
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hfrac : 0 <
      (∑ i,∑ j,w i j*(row q i+row q j-q i j-(m:ℝ)))/(n:ℝ) := by linarith
  have hnum : 0 < ∑ i,∑ j,w i j*(row q i+row q j-q i j-(m:ℝ)) := by
    have h:=(lt_div_iff₀ hnpos).mp hfrac
    simpa using h
  obtain ⟨a,b,hab,hcost⟩:=zZ7z w
    (fun i j => row q i+row q j-q i j-(m:ℝ)) hw hwdiag hnum
  have hmono:=zZ9d q (fun i j => pointKernel p (X i) (X j))
    hqdiag hqsym (fun i => zZ7e p (X i) (hX i))
    (fun i j => zZ7d p (X i) (X j)) hqf a b hab
  have hactual : (m:ℝ) < row (fun i j => pointKernel p (X i) (X j)) a+
      row (fun i j => pointKernel p (X i) (X j)) b-pointKernel p (X a) (X b) := by linarith
  have he:=zZ78 hn p A hparent hX a b hab hactual
  linarith
end F0
namespace F16
open scoped BigOperators
open F31 F25 F26 F20 F42
noncomputable def values {n : ℕ} (c : Data n) : ℕ → ℝ := zZ6z c (1/(n:ℝ))
noncomputable def affinity {n : ℕ} (c : Data n) (i j : Fin n) : ℝ :=
  (1+c.x i*c.x j+c.y i*c.y j)/2
noncomputable def q {n : ℕ} (c : Data n) (i j : Fin n) : ℝ :=
  F5.lowerKernel (2/(3*(n:ℝ))) (affinity c i j)
noncomputable def weight {n : ℕ} (c : Data n) (i j : Fin n) : ℝ := (1-affinity c i j)^2
def values_raw {n : ℕ} (c : Data n) (i : ℕ) (hi : i<30) : values c i=c.raw i :=
  zZ72 c _ i hi
def zZce {n : ℕ} (c : Data n) : values c 29=(n:ℝ) := zZ70 c _
def zZcf {n : ℕ} (c : Data n) : values c 30=1/(n:ℝ) := zZ71 c _
def zZ2w {n r : ℕ} (c : Data n) (x : Fin r → Fin n) (i j : Fin r) :
    eval (environment c (values c) x) (zZ14 i j)=affinity c (x i) (x j) :=
  zZ31 c (values c) x i j
def eval_delta {n r : ℕ} (c : Data n) (x : Fin r → Fin n) :
    eval (environment c (values c) x) (scale (2/3) (varCode 30))=2/(3*(n:ℝ)) := by
  rw [eval_scale,eval_var,zZ2t c _ x 30 (by norm_num),zZcf]
  norm_num
  ring
def eval_q {n r : ℕ} (c : Data n) (x : Fin r → Fin n) (i j : Fin r) :
    eval (environment c (values c) x)
      (zZn (scale (2/3) (varCode 30)) (zZ14 i j) 5)=q c (x i) (x j) := by
  rw [zZ2y,eval_delta,zZ2w]
  rfl
def eval_weight {n r : ℕ} (c : Data n) (x : Fin r → Fin n) (i j : Fin r) :
    eval (environment c (values c) x)
      (powerCode (subCode (constCode 1) (zZ14 i j)) 2)=weight c (x i) (x j) := by
  rw [zZ3e,zZ3n,eval_const,zZ2w]
  norm_num
  rfl
def q_sum {n : ℕ} (c : Data n) :
    eval (values c) F33.qFiveRaw=∑ i,∑ j,q c i j := by
  have h:=zZ5d c (values c) (values_raw c) F43.qFive _
    F43.zZ8c F43.zZ8b F43.zZ8d
  rw [F33.zZ8e,F45.sum_pair] at h
  simpa only [eval_q,Matrix.cons_val_zero,Matrix.cons_val_one] using h
def weight_sum {n : ℕ} (c : Data n) :
    eval (values c) F33.weightRaw=∑ i,∑ j,weight c i j := by
  have h:=zZ5d c (values c) (values_raw c) F43.weight _
    F43.zZcj F43.zZci F43.zZck
  rw [F33.zZcl,F45.sum_pair] at h
  simpa only [eval_weight,Matrix.cons_val_zero,Matrix.cons_val_one] using h
def zZd2 {n : ℕ} (c : Data n) :
    eval (values c) F33.zZco=∑ i,∑ j,weight c i j*q c i j := by
  have h:=zZ5d c (values c) (values_raw c) F43.zZcn _
    F43.zZcq F43.zZcp F43.zZcr
  rw [F33.zZcs,F45.sum_pair] at h
  simpa only [eval_mul,eval_weight,eval_q,Matrix.cons_val_zero,Matrix.cons_val_one] using h
def zZd3 {n : ℕ} (c : Data n) :
    eval (values c) F33.zZcv=∑ i,∑ j,∑ k,
      weight c i j*(q c i k+q c j k) := by
  have h:=zZ5d c (values c) (values_raw c) F43.zZcu _
    F43.zZcx F43.zZcw F43.zZcy
  rw [F33.zZcz,F45.sum_triple] at h
  simpa only [eval_mul,eval_add,eval_weight,eval_q,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using h
def zZa2 {n : ℕ} (c : Data n) :
    (∑ i,∑ j,weight c i j*(F28.row (q c) i+
      F28.row (q c) j-q c i j-((n:ℝ)-2)))=
      (∑ i,∑ j,∑ k,weight c i j*(q c i k+q c j k))-
        (∑ i,∑ j,weight c i j*q c i j)-(n:ℝ)*(∑ i,∑ j,weight c i j) := by
  have hp (i j : Fin n) : weight c i j*(F28.row (q c) i+
      F28.row (q c) j-q c i j-((n:ℝ)-2))=
      (∑ k,weight c i j*(q c i k+q c j k))-weight c i j*q c i j-(n:ℝ)*weight c i j := by
    rw [←Finset.mul_sum,Finset.sum_add_distrib]
    unfold F28.row
    ring
  simp_rw [hp,Finset.sum_sub_distrib,←Finset.mul_sum]
def zZ24 {n : ℕ} (c : Data n) :
    eval (values c) F33.dual=
      (∑ i,∑ j,weight c i j*(F28.row (q c) i+
        F28.row (q c) j-q c i j-((n:ℝ)-2)))/(n:ℝ)+
      (F28.energy Finset.univ (q c)-((n:ℝ)-1)^2/2) := by
  rw [←F33.zZ23,F33.dualCode,zZ2x]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,eval_mul,
    eval_scale,zZ2x,zZ3e,zZ3n,eval_const,eval_var,
    zZce,zZcf,zZd3,zZd2,weight_sum,q_sum,
    Rat.cast_neg,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,neg_one_mul,add_zero]
  rw [zZa2]
  simp only [F28.energy,Finset.card_univ,Fintype.card_fin]
  ring
def zZ25 {n : ℕ} (c : Data n) (hn : 0<n)
    (h : 0 ≤ eval (values c) F33.bernstein) :
    0 ≤ (∑ i,∑ j,weight c i j*(F28.row (q c) i+
        F28.row (q c) j-q c i j-((n:ℝ)-2)))/(n:ℝ)+
      (F28.energy Finset.univ (q c)-((n:ℝ)-1)^2/2) := by
  rw [←zZ24]
  rw [F33.eval_dual (values c) (zZ73 c hn)]
  exact h
end F16
namespace F0
open scoped BigOperators
open F31 F26 F11
def zZ4j
    (hcertificate : ∀ n : ℕ,9 ≤ n → ∀ d : Data n,
      0 ≤ eval (F16.values d) F33.bernstein)
    {k : ℕ} (hk : 3 ≤ k) {p : ℝ} (hp : 0 < p) (hparent : Good k p) : Good (k+1) p := by
  intro X hX
  by_contra hbad
  let n : ℕ := (k+1)+(k+1)+1
  let m : ℕ := k+k+1
  have hn : n=m+2 := by dsimp [n,m];omega
  have hn9 : 9 ≤ n := by dsimp [n];omega
  have hpu : p ≤ 2-4/(3*(n:ℝ)) := by
    have h:=zZ4h (by omega : 1 ≤ k) hparent
    have he : 2*k+3=n := by dsimp [n];omega
    simpa only [he] using h.le
  have hp2 : p ≤ 2 := by
    have hnreal : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
    have hd : (0:ℝ) ≤ 4/(3*(n:ℝ)) := by positivity
    linarith
  obtain ⟨c,hhalf,hpair⟩:=zZ11 hX
  have hE : excess c p<0 := by rw [←zZ3y hX c hpair p];linarith
  have hS:=first_bound c hp hp2 hE.le
  have hminor:=F10.zZc8 c (by omega) hhalf hp hpu hE.le
  have hnOdd : Odd n := by refine ⟨k+1,?_⟩;dsimp [n];omega
  obtain ⟨d,hK,hpaird⟩:=F12.zZ1q c hnOdd hS hminor le_rfl
  have hdPair (i j : Fin n) : (dot X i j)^2=F16.affinity d i j :=
    (hpair i j).trans (hpaird i j).symm
  have hqdiag (i : Fin n) : F16.q d i i=1 := by
    change F5.lowerKernel _ (affinity d.circleModel i i)=1
    rw [zZc]
    simp [F5.lowerKernel,F5.series]
  have hqsym (i j : Fin n) : F16.q d i j=F16.q d j i := by
    unfold F16.q
    congr 1
    exact zZb d.circleModel i j
  have hqf (i j : Fin n) : F16.q d i j ≤ pointKernel p (X i) (X j) := by
    change F5.lowerKernel _ (F16.affinity d i j) ≤ |dot X i j|^p
    rw [←F29.zZa3,hdPair]
    exact F5.frame_bound (by omega) hp hpu
      (zZa d.circleModel i j).1 (zZa d.circleModel i j).2
  have hw (i j : Fin n) : 0 ≤ F16.weight d i j := sq_nonneg _
  have hwdiag (i : Fin n) : F16.weight d i i=0 := by
    change (1-affinity d.circleModel i i)^2=0
    rw [zZc]
    norm_num
  have hdual:=F16.zZ25 d (by omega)
    (hcertificate n hn9 d)
  have hNm : (n:ℝ)-2=(m:ℝ) := by
    have h : (n:ℝ)=(m:ℝ)+2 := by exact_mod_cast hn
    linarith
  have hAxis : ((n:ℝ)-1)^2/2=2*(k:ℝ)^2+2*(m:ℝ) := by
    dsimp [n,m]
    push_cast
    ring
  rw [hNm,hAxis] at hdual
  have hresult:=zZ44 hn p (2*(k:ℝ)^2) hparent hX
    (F16.q d) (F16.weight d) hqdiag hqsym hqf hw hwdiag hdual
  have hTarget : 2*(k:ℝ)^2+2*(m:ℝ)=2*((k+1:ℕ):ℝ)^2 := by
    dsimp [m]
    push_cast
    ring
  rw [hTarget] at hresult
  exact hbad hresult
def zZ4m
    (hseven : ∀ c : Data 7,c.K ≤ (9/8:ℝ) → eval c.raw F33.energy7 ≤ 0 →
      0 ≤ eval c.raw F33.energy7)
    (hlarge : ∀ n : ℕ,9 ≤ n → ∀ d : Data n,
      0 ≤ eval (F16.values d) F33.bernstein) :
    ∀ k,1 ≤ k → ∀ p,0 < p → Good k p → Good (k+1) p := by
  intro k hk p hp hparent
  by_cases hk1 : k=1
  · subst k
    exact good_five hp (zZ4k hparent).le
  · by_cases hk2 : k=2
    · subst k
      exact zZ4l hseven hp (zZ4n hparent).le
    · exact zZ4j hlarge (by omega) hp hparent
def zZbm
    (hseven : ∀ c : Data 7,c.K ≤ (9/8:ℝ) → eval c.raw F33.energy7 ≤ 0 →
      0 ≤ eval c.raw F33.energy7)
    (hlarge : ∀ n : ℕ,9 ≤ n → ∀ d : Data n,
      0 ≤ eval (F16.values d) F33.bernstein) :
    MonotoneOn (F44.threshold Good) (Set.Ici 1) ∧
      Filter.Tendsto (F44.threshold Good) Filter.atTop (nhds 2) :=
  zZbn (zZ4m hseven hlarge)
end F0
namespace F8
open scoped BigOperators
open F31 F25 F26
def zZ1i {n : ℕ} (c : Data n) (i : Fin 7) :
    eval (F16.values c) (F33.coefficients.getD i.val [])=
      eval c.raw (F33.coefficients.getD i.val []) := by
  apply zZ33 _ _ 29 _ ?_ (F33.zZ1j i)
  intro j hj
  exact F16.values_raw c j (by omega)
def zZm {n : ℕ} (c : Data n) :
    eval (F16.values c) F33.bernstein=
      (∑ i : Fin 7,F4.B6 i (9/(n:ℝ))*
        eval c.raw (F33.coefficients.getD i.val []))+(c.K+c.Y^2)/1000 := by
  rw [←F33.zZl,zZ2x]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [F33.zZk,eval_add,zZ2x]
  simp only [List.map_map,Function.comp_def,eval_mul,eval_scale,
    F20.zZ3e,zZ3n,eval_const,eval_var,
    F16.zZcf]
  have h0:=zZ1i c (⟨0,by decide⟩:Fin 7)
  have h1:=zZ1i c (⟨1,by decide⟩:Fin 7)
  have h2:=zZ1i c (⟨2,by decide⟩:Fin 7)
  have h3:=zZ1i c (⟨3,by decide⟩:Fin 7)
  have h4:=zZ1i c (⟨4,by decide⟩:Fin 7)
  have h5:=zZ1i c (⟨5,by decide⟩:Fin 7)
  have h6:=zZ1i c (⟨6,by decide⟩:Fin 7)
  have hv0 : F16.values c 0=c.K := by rw [F16.values_raw c 0 (by norm_num),c.raw_K]
  have hv2 : F16.values c 2=c.Y := by rw [F16.values_raw c 2 (by norm_num),c.raw_Y]
  norm_num only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,Fin.sum_univ_succ,Fin.sum_univ_zero,
    F4.B6,Nat.choose,Fin.val_zero,Fin.val_succ,add_zero,zero_add,
    pow_zero,pow_one,Rat.cast_natCast,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at h0 h1 h2 h3 h4 h5 h6 ⊢
  rw [h0,h1,h2,h3,h4,h5,h6]
  simp only [eval_scale,eval_add,eval_var,F20.zZ3e,hv0,hv2]
  norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  ring
end F8
namespace F9
open scoped BigOperators
open F31 F25 F26 F13 F14
noncomputable def zZah : Code := sumTerms (9/8) F33.energy7 templates
  (zZag (9/8)) directions sevenTerms
noncomputable def zZai : Code := residual F33.energy7
  [fixed 7 zZah,scale (1/1000) (varCode 0)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def energyEven : F34.evenCode F33.energy7=F33.energy7 := by
  decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def sevenCheck : ResidualOK zZai := by decide +kernel
def seven (c : Data 7) (hκ : c.K ≤ (9/8 : ℝ))
    (hE : eval c.raw F33.energy7 ≤ 0) : 0 ≤ eval c.raw F33.energy7 := by
  have havg:=zZ35 c F33.energy7
  rw [energyEven] at havg
  have hER : eval c.reflection.raw F33.energy7 ≤ 0 := by linarith
  have hp:=zZb6 c (9/8) F33.energy7 templates (zZag (9/8))
    directions hκ hE hER sevenTerms
  exact zZak c F33.energy7 zZah hp sevenCheck
noncomputable def zZ9c : Fin 7 → List Term :=
  ![zZbu,zZbw,zZby,zZc0,zZc2,zZc4,zZc6]
noncomputable def classTerms : Fin 6 → List Term :=
  ![zZbv,zZbx,zZbz,zZc1,zZc3,zZc5]
noncomputable def zZ93 (i : Fin 7) : Code := sumTerms (3/2) [] templates (zZc7 (3/2)) directions (zZ9c i)
noncomputable def classActual (i : Fin 6) : Code := sumTerms (3/2) [] templates (zZc7 (3/2)) directions (classTerms i)
noncomputable def regular (i : Fin 7) : Code := fixed 9 (zZ93 i)
noncomputable def endpoints (i : Fin 6) : Code := zZ1g (classActual i)
noncomputable def lefts (i : Fin 6) : Code := classLeft (classActual i)
noncomputable def zZx (f : Fin 7 → Code) (g h : Fin 6 → Code) : Fin 7 → List Code :=
  ![[f 0,scale 6 (h 0)],
    [f 1,g 0,scale (5/2) (h 1)],
    [f 2,g 1,scale (4/3) (h 2)],
    [f 3,g 2,scale (3/4) (h 3)],
    [f 4,g 3,scale (2/5) (h 4)],
    [f 5,g 4,scale (1/6) (h 5)],
    [f 6,g 5]]
def zZ30 (v : ℕ → ℝ) (f : Fin 7 → Code) (g h : Fin 6 → Code) (i : Fin 7) :
    ((zZx f g h i).map (eval v)).sum=
      F4.carried (fun j => eval v (f j)) (fun j => eval v (g j))
        (fun j => eval v (h j)) i := by
  fin_cases i <;> norm_num [zZx,F4.carried,eval_scale] <;> ring
noncomputable def residuals (i : Fin 7) : Code := residual (F33.coefficients.getD i.val [])
  (zZx regular endpoints lefts i)
def zZ94 {n : ℕ} (c : Data n) (i : Fin 7) :
    0 ≤ eval c.raw (zZ93 i) :=
  zZb6 c (3/2) [] templates (zZc7 (3/2)) directions c.minor
    (by simp) (by simp) (zZ9c i)
def zZ19 {n : ℕ} (c : Data n) (i : Fin 6) :
    0 ≤ eval c.raw (classActual i) :=
  zZb6 c (3/2) [] templates (zZc7 (3/2)) directions c.minor
    (by simp) (by simp) (classTerms i)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ95 : difference (zZ93 0) (regular 0)=[] := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ96 : difference (zZ93 1) (regular 1)=[] := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ97 : difference (zZ93 2) (regular 2)=[] := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ98 : difference (zZ93 3) (regular 3)=[] := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ99 : difference (zZ93 4) (regular 4)=[] := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ9a : difference (zZ93 5) (regular 5)=[] := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ9b : difference (zZ93 6) (regular 6)=[] := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ1a : AffineOK (classActual 0) := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ1b : AffineOK (classActual 1) := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ1c : AffineOK (classActual 2) := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ1d : AffineOK (classActual 3) := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ1e : AffineOK (classActual 4) := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ1f : AffineOK (classActual 5) := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ9j : ResidualOK (residuals 0) := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ9k : ResidualOK (residuals 1) := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ9l : ResidualOK (residuals 2) := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ9m : ResidualOK (residuals 3) := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ9n : ResidualOK (residuals 4) := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ9o : ResidualOK (residuals 5) := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def zZ9p : ResidualOK (residuals 6) := by decide +kernel
def regularFree (i : Fin 7) : difference (zZ93 i) (regular i)=[] := by
  fin_cases i
  · exact zZ95
  · exact zZ96
  · exact zZ97
  · exact zZ98
  · exact zZ99
  · exact zZ9a
  · exact zZ9b
def classAffine (i : Fin 6) : AffineOK (classActual i) := by
  fin_cases i
  · exact zZ1a
  · exact zZ1b
  · exact zZ1c
  · exact zZ1d
  · exact zZ1e
  · exact zZ1f
def zZ9i (i : Fin 7) : ResidualOK (residuals i) := by
  fin_cases i
  · exact zZ9j
  · exact zZ9k
  · exact zZ9l
  · exact zZ9m
  · exact zZ9n
  · exact zZ9o
  · exact zZ9p
def large {n : ℕ} (hn : 9 ≤ n) (c : Data n) :
    0 ≤ eval (F16.values c) F33.bernstein := by
  let z : ℝ := 9/(n : ℝ)
  have hnr : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : z ≤ 1 := by dsimp [z]; exact (div_le_one hn0).mpr hnr
  have hNz : c.raw 29*z=9 := by
    change (n : ℝ)*(9/(n : ℝ))=9
    field_simp [hn0.ne']
  let f : Fin 7 → ℝ := fun i => eval c.raw (regular i)
  let g : Fin 6 → ℝ := fun i => eval c.raw (endpoints i)
  let h : Fin 6 → ℝ := fun i => eval c.raw (lefts i)
  let R : Fin 7 → ℝ := fun i => eval c.raw (residuals i)
  let P : Fin 7 → ℝ := fun i => eval c.raw (F33.coefficients.getD i.val [])
  have hf : ∀ i,0 ≤ f i := fun i =>
    zZ4d c (zZ93 i) (zZ94 c i) (regularFree i)
  have hgh : ∀ i,0 ≤ z*g i+(1-z)*h i := fun i =>
    zZ9 c (classActual i) (zZ19 c i) (classAffine i) z hz hNz
  have hR : ∀ i,-(c.K/1250) ≤ R i := fun i =>
    (abs_le.mp (zZ9q c (residuals i) (zZ9i i))).1
  have hP : ∀ i,P i=F4.carried f g h i+R i := by
    intro i
    have he:=zZ9s c.raw (F33.coefficients.getD i.val [])
      (zZx regular endpoints lefts i)
    rw [zZ30] at he
    exact he
  have hglue:=F4.glue_lower P f g h R (c.K/1250) hz hz1 hf hgh hR hP
  change -(c.K/1250) ≤ ∑ i : Fin 7,F4.B6 i (9/(n : ℝ))*
    eval c.raw (F33.coefficients.getD i.val []) at hglue
  rw [F8.zZm]
  nlinarith only [hglue,c.zZ2,sq_nonneg c.Y]
end F9
namespace F0
open scoped BigOperators
noncomputable def zZ9f (k : ℕ) : Configuration (k+k+1) :=
  fun i c => if c=(if i.val ≤ k then 0 else 1) then 1 else 0
def axis0_apply (c : Fin 2) : axis0 c=(if c=0 then 1 else 0) := by
  fin_cases c <;> rfl
def axis1_apply (c : Fin 2) : axis1 c=(if c=1 then 1 else 0) := by
  fin_cases c <;> rfl
def zZ9g (k : ℕ) : zZ9f k=clusters k axis0 axis0 axis1 := by
  funext i c
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [zZ9f,Fin.val_zero,Nat.zero_le,if_true,clusters,Fin.cons_zero]
      using (axis0_apply c).symm
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · have ha : a.val+1 ≤ k := by omega
      simpa only [zZ9f,Fin.val_succ,Fin.val_castAdd,ha,if_true,
        clusters,Fin.cons_succ,Fin.append_left] using (axis0_apply c).symm
    · have hb : ¬k+b.val+1 ≤ k := by omega
      simpa only [zZ9f,Fin.val_succ,Fin.val_natAdd,hb,if_false,
        clusters,Fin.cons_succ,Fin.append_right] using (axis1_apply c).symm
def zZ9h (k : ℕ) {p : ℝ} (hp : 0<p) :
    potential p (zZ9f k)=2*(k:ℝ)^2 := by
  rw [zZ9g]
  exact zZi k hp
end F0
namespace F35
open F0 F31 F26
def zZaz (k : ℕ) {p : ℝ} (hp : 0<p) :
    OMA.S_arxiv_2212_04444.framePotential p (OMA.S_arxiv_2212_04444.repeatedAxes k)=2*(k:ℝ)^2 := by
  let E : ℕ → ℝ := fun N => F0.potential p
    (fun (i : Fin N) (c : Fin 2) => if c=(if i.val ≤ k then 0 else 1) then 1 else 0)
  change E (2*k+1)=2*(k:ℝ)^2
  rw [show 2*k+1=k+k+1 by omega]
  exact F0.zZ9h k hp
def zZ4i (k : ℕ) {p : ℝ} (hp : 0<p) : Good k p ↔
    ∀ X : OMA.S_arxiv_2212_04444.Configuration (2*k+1),
      OMA.S_arxiv_2212_04444.UnitConfiguration X →
      OMA.S_arxiv_2212_04444.framePotential p (OMA.S_arxiv_2212_04444.repeatedAxes k) ≤
        OMA.S_arxiv_2212_04444.framePotential p X := by
  rw [zZaz k hp]
  let G : ℕ → Prop := fun N => ∀ X : F0.Configuration N,
    F0.unit X → 2*(k:ℝ)^2 ≤ F0.potential p X
  change G (k+k+1) ↔ G (2*k+1)
  rw [show 2*k+1=k+k+1 by omega]
def zZbg (k : ℕ) :
    F44.threshold Good k=OMA.S_arxiv_2212_04444.transition k := by
  unfold F44.threshold F44.pfx OMA.S_arxiv_2212_04444.transition
  congr 1
  ext q
  constructor
  · intro h p hp hpq
    exact (zZ4i k hp).mp (h p hp hpq)
  · intro h p hp hpq
    exact (zZ4i k hp).mpr (h p hp hpq)
def zZba
    (hseven : ∀ c : Data 7,c.K ≤ (9/8:ℝ) → eval c.raw F33.energy7 ≤ 0 →
      0 ≤ eval c.raw F33.energy7)
    (hlarge : ∀ n : ℕ,9 ≤ n → ∀ d : Data n,
      0 ≤ eval (F16.values d) F33.bernstein) :
    type_of% @OMA.S_arxiv_2212_04444.main := by
  have h:=F0.zZbm hseven hlarge
  have he : F44.threshold Good=OMA.S_arxiv_2212_04444.transition :=
    funext zZbg
  rw [he] at h
  exact h
end F35
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_04444.main := by
 exact F35.zZba F9.seven (fun n hn d => F9.large hn d)
end
