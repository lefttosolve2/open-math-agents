import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R2
import Mathlib

-- Credit: @Acelogic
namespace SevenCycleCubicSeparators
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section
open Classical

abbrev Letter := ZMod 7
abbrev Block (n : ℕ) := Fin n → Letter

def LetterNear (a b : Letter) : Prop := a=b ∨ (SimpleGraph.cycleGraph 7).Adj a b
def Near {n} (u v : Block n) : Prop := ∀ i, LetterNear (u i) (v i)

/-- The transmitted symbols are the input assignment and the values of the check functions. -/
def Systematic {I J : Type*} (F : (I → Letter) → J → Letter) : Prop :=
  ∀ x y, (∀ i, LetterNear (x i) (y i)) → (∀ j, LetterNear (F x j) (F y j)) → x=y

private def digitNear (a b : Letter) := a=b ∨
  ((a:Fin 7)-(b:Fin 7)).val=1 ∨ ((b:Fin 7)-(a:Fin 7)).val=1

private theorem of_digitNear {a b : Letter} (h : digitNear a b) : LetterNear a b :=
  h.elim Or.inl (fun e => Or.inr (SimpleGraph.cycleGraph_adj'.mpr e))

private theorem neighbors : ∀ a : Letter, a≠a+1 ∧ LetterNear a (a+1) := by
  have H : ∀ a : Letter, a≠a+1 ∧ digitNear a (a+1) := by unfold digitNear; decide +kernel
  exact fun a => ⟨(H a).1,of_digitNear (H a).2⟩

/-- The prime-field check vanishes exactly at the four separating differences. -/
def checkGate (a b : Letter) : ZMod 7 :=
  let d := (b.val : ZMod 7)-(a.val : ZMod 7)
  d^4+d^2+1

private theorem gate_ne_iff (a b : Letter) : checkGate a b≠0 ↔ LetterNear a b := by
  have h : ∀ u v : Letter, checkGate u v≠0 ↔ digitNear u v := by
    unfold checkGate digitNear
    decide +kernel
  exact ⟨fun hz => of_digitNear ((h a b).mp hz),
    fun e => (h a b).mpr (e.elim Or.inl (fun adj => Or.inr (SimpleGraph.cycleGraph_adj'.mp adj)))⟩

private def centers {h} (w : Block h) : Finset (Block h) :=
  Fintype.piFinset fun i => {w i,w i+1}

private theorem centers_card {h} (w : Block h) : (centers w).card=2^h := by
  have two (v : Letter) : ({v,v+1} : Finset Letter).card=2 := by
    simp [(neighbors v).1]
  simp [centers,Fintype.card_piFinset,two]

private theorem same_center_near {h} {u v w : Block h} (hu : w∈centers u) (hv : w∈centers v) :
    Near u v := by
  have local_near : ∀ a b c : Letter, c∈({a,a+1}:Finset Letter) → c∈({b,b+1}:Finset Letter) →
      digitNear a b := by unfold digitNear; decide +kernel
  exact fun i => of_digitNear (local_near _ _ _ (Fintype.mem_piFinset.mp hu i) (Fintype.mem_piFinset.mp hv i))

/-- An identity matrix on every adjacent output box bounds the domain size, even when
the h omitted checks are arbitrary. T indexes rank-one summands in the remaining kernel. -/
theorem box_rank_budget {A T : Type*} [Fintype A] [Fintype T] {h} (W : A → Block h)
    (L : A → T → ZMod 7) (R : T → A → ZMod 7)
    (diag : ∀ x, (∑ t, L x t*R t x)=1)
    (zero : ∀ x y, x≠y → Near (W x) (W y) → (∑ t, L x t*R t y)=0) :
    Fintype.card A*2^h≤7^h*Fintype.card T := by
  classical
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  let box (c : Block h) := univ.filter (fun x : A => c∈centers (W x))
  have sized (c : Block h) : (box c).card≤Fintype.card T := by
    let U : Matrix (box c) T (ZMod 7) := fun x t => L x.val t
    let V : Matrix T (box c) (ZMod 7) := fun t y => R t y.val
    have ident : U*V=1 := by
      ext x y
      rw [Matrix.mul_apply,Matrix.one_apply]
      by_cases eq : x=y
      · subst y
        simpa only [U,V,if_true] using diag x.val
      · rw [if_neg eq]
        exact zero _ _ (fun e => eq (Subtype.ext e))
          (same_center_near (mem_filter.mp x.property).2 (mem_filter.mp y.property).2)
    have rank := (Matrix.rank_mul_le_left U V).trans U.rank_le_card_width
    simpa [ident] using rank
  have total : (∑ c, (box c).card)=Fintype.card A*2^h := by
    simp only [box,card_filter]
    rw [sum_comm]
    simp [centers_card]
  rw [←total]
  simpa [Fintype.card_fun] using (sum_le_sum (s:=univ) (fun c _ => sized c))

theorem rank_large_degree_count {k h : ℕ} (hk : 0<k)
    (budget : (1059/1000:ℝ)^k≤(117/10:ℝ)^h) : k<43*h := by
  by_contra! bad
  by_cases he : h=0
  · subst h
    have big := one_lt_pow₀ (by norm_num : (1:ℝ)<1059/1000) hk.ne'
    simpa using (not_lt_of_ge budget) big
  · have hi := pow_lt_pow_left₀ (by norm_num : (117/10:ℝ)<(1059/1000)^43) (by norm_num) he
    rw [←pow_mul] at hi
    exact (not_lt_of_ge budget) (hi.trans_le (pow_le_pow_right₀ (by norm_num) bad))

private def reducedPower (n : ℕ) : Fin 7 :=
  ⟨if n=0 then 0 else (n-1)%6+1, by split_ifs <;> omega⟩

private theorem reduced_le (n : ℕ) : (reducedPower n).val≤n := by
  dsimp [reducedPower]
  split_ifs <;> omega

private theorem eval_reduced (x : ZMod 7) (n : ℕ) : x^(reducedPower n).val=x^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<7
    · have eq : (reducedPower n).val=n := by dsimp [reducedPower]; split_ifs <;> omega
      rw [eq]
    · have eq : reducedPower n=reducedPower (n-6) := by
        apply Fin.ext
        dsimp [reducedPower]
        split_ifs <;> omega
      have seventh : ∀ a : ZMod 7, a^7=a := by decide +kernel
      calc
        _ = x^(n-6) := by rw [eq,ih _ (by omega)]
        _ = x^(n-7)*x := by rw [show n-6=n-7+1 by omega,pow_succ]
        _ = x^(n-7)*x^7 := by rw [seventh]
        _ = x^n := by rw [←pow_add,show n-7+7=n by omega]

def rankPoint {m} (x y : Block m) : Fin m ⊕ Fin m → ZMod 7 :=
  Sum.elim (fun i => (x i).val) (fun i => (y i).val)

private def rankMon {m} (e : Fin m → Fin 7) (x : Block m) : ZMod 7 :=
  ∏ i, ((x i).val : ZMod 7)^(e i).val

def lowExponents (m d : ℕ) := {e : Fin m → Fin 7 // (∑ i, (e i).val)≤d}

noncomputable instance (m d : ℕ) : Fintype (lowExponents m d) := by
  unfold lowExponents
  infer_instance

/-- A bivariate polynomial of total degree at most 2d+1 factors through two copies
of the reduced monomials of degree at most d, on the actual seven-letter input space. -/
theorem polynomial_rank_factors {m d} (P : MvPolynomial (Fin m ⊕ Fin m) (ZMod 7))
    (degree : P.totalDegree≤2*d+1) :
    ∃ (L : Block m → lowExponents m d ⊕ lowExponents m d → ZMod 7)
      (R : lowExponents m d ⊕ lowExponents m d → Block m → ZMod 7),
      ∀ x y, (∑ k, L x k*R k y)=MvPolynomial.eval (rankPoint x y) P := by
  classical
  let a (t : P.support) (i : Fin m) := reducedPower (t.val (Sum.inl i))
  let b (t : P.support) (i : Fin m) := reducedPower (t.val (Sum.inr i))
  let cost (v : Fin m → Fin 7) := ∑ i, (v i).val
  have budget (t : P.support) : cost (a t)+cost (b t)≤2*d+1 := by
    have h := MvPolynomial.le_totalDegree t.property
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fintype.sum_sum_type] at h
    exact (add_le_add (sum_le_sum (fun i _ => reduced_le (t.val (Sum.inl i))))
      (sum_le_sum (fun i _ => reduced_le (t.val (Sum.inr i))))).trans (h.trans degree)
  let key (t : P.support) : lowExponents m d ⊕ lowExponents m d :=
    if h : cost (a t)≤d then .inl ⟨a t,h⟩ else .inr ⟨b t,by change cost (b t)≤d; have := budget t; omega⟩
  have ka (t : P.support) (u : lowExponents m d) (hu : key t=.inl u) : a t=u.val := by
    dsimp [key] at hu
    split_ifs at hu <;> cases hu <;> rfl
  have kb (t : P.support) (u : lowExponents m d) (hu : key t=.inr u) : b t=u.val := by
    dsimp [key] at hu
    split_ifs at hu <;> cases hu <;> rfl
  let L (x : Block m) : lowExponents m d ⊕ lowExponents m d → ZMod 7 :=
    Sum.elim (fun u => rankMon u.val x) (fun v =>
      ∑ t : P.support, if key t=.inr v then P.coeff t.val*rankMon (a t) x else 0)
  let R (k : lowExponents m d ⊕ lowExponents m d) (y : Block m) : ZMod 7 :=
    Sum.elim (fun u => ∑ t : P.support, if key t=.inl u then P.coeff t.val*rankMon (b t) y else 0)
      (fun v => rankMon v.val y) k
  refine ⟨L,R,?_⟩
  intro x y
  let term (t : P.support) := P.coeff t.val*rankMon (a t) x*rankMon (b t) y
  have group (k) : L x k*R k y=∑ t : P.support, if key t=k then term t else 0 := by
    cases k with
    | inl u =>
      simp only [L,R,Sum.elim_inl,mul_sum]
      apply sum_congr rfl
      intro t _
      by_cases eq : key t=.inl u
      · simp only [eq,if_true,term,ka t u eq]
        ring
      · simp [eq]
    | inr v =>
      simp only [L,R,Sum.elim_inr,sum_mul]
      apply sum_congr rfl
      intro t _
      by_cases eq : key t=.inr v
      · simp only [eq,if_true,term,kb t v eq]
      · simp [eq]
  simp_rw [group]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,if_true]
  rw [MvPolynomial.eval_eq']
  calc
    _ = ∑ t : P.support, P.coeff t.val*∏ i, rankPoint x y i^(t.val i) := by
      apply sum_congr rfl
      intro t _
      rw [Fintype.prod_sum_type]
      simp [term,a,b,rankPoint,rankMon,eval_reduced,mul_assoc]
    _ = _ := by
      simpa only [attach_eq_univ] using (sum_attach P.support
        (fun t => P.coeff t*∏ i, rankPoint x y i^(t i)))

theorem polynomial_box_rank {m d h} (P : MvPolynomial (Fin m ⊕ Fin m) (ZMod 7))
    (degree : P.totalDegree≤2*d+1) (W : Block m → Block h)
    (diag : ∀ x, MvPolynomial.eval (rankPoint x x) P=1)
    (zero : ∀ x y, x≠y → Near (W x) (W y) → MvPolynomial.eval (rankPoint x y) P=0) :
    7^m*2^h≤7^h*(2*Fintype.card (lowExponents m d)) := by
  obtain ⟨L,R,factor⟩ := polynomial_rank_factors P degree
  have B := box_rank_budget W L R (fun x => (factor x x).trans (diag x))
    (fun x y e near => (factor x y).trans (zero x y e near))
  simpa [Fintype.card_fun,Fintype.card_sum,two_mul] using B

private def rawGate {m} (i : Fin m) : MvPolynomial (Fin m ⊕ Fin m) (ZMod 7) :=
  let v := MvPolynomial.X (Sum.inr i)-MvPolynomial.X (Sum.inl i)
  v^4+v^2+1

private theorem raw_degree {m} (i : Fin m) : (rawGate i).totalDegree≤4 := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  let v : MvPolynomial (Fin m ⊕ Fin m) (ZMod 7) :=
    MvPolynomial.X (Sum.inr i)-MvPolynomial.X (Sum.inl i)
  have d : v.totalDegree≤1 := by
    apply (MvPolynomial.totalDegree_sub _ _).trans
    simp [MvPolynomial.totalDegree_X]
  have d₄ := MvPolynomial.totalDegree_pow v 4
  have d₂ := MvPolynomial.totalDegree_pow v 2
  have sum := MvPolynomial.totalDegree_add (v^4) (v^2)
  have all := MvPolynomial.totalDegree_add (v^4+v^2) 1
  change (v^4+v^2+1).totalDegree≤4
  simp only [MvPolynomial.totalDegree_one] at all
  omega

def chosenKernel {m l} (S : Fin l → MvPolynomial (Fin m ⊕ Fin m) (ZMod 7)) :=
  (∏ i : Fin m, rawGate i)*(∏ j, S j)

theorem chosen_degree {m l} (S : Fin l → MvPolynomial (Fin m ⊕ Fin m) (ZMod 7)) :
    (chosenKernel S).totalDegree≤4*m+∑ j, (S j).totalDegree := by
  have h := (MvPolynomial.totalDegree_finsetProd univ (@rawGate m)).trans
    (sum_le_sum (s:=univ) (fun i _ => raw_degree i))
  have raw : (∏ i : Fin m, rawGate i).totalDegree≤4*m := by simpa [Nat.mul_comm] using h
  exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add raw (MvPolynomial.totalDegree_finsetProd _ _))

theorem systematic_kernel {m l h} (F : Block m → Block l) (W : Block m → Block h)
    (code : Systematic (fun x => Fin.append (F x) (W x)))
    (S : Fin l → MvPolynomial (Fin m ⊕ Fin m) (ZMod 7))
    (norm : ∀ j x, MvPolynomial.eval (rankPoint x x) (S j)=1)
    (sep : ∀ j x y, Near x y → ¬LetterNear (F x j) (F y j) →
      MvPolynomial.eval (rankPoint x y) (S j)=0) :
    (∀ x, MvPolynomial.eval (rankPoint x x) (chosenKernel S)=1) ∧
    (∀ x y, x≠y → Near (W x) (W y) → MvPolynomial.eval (rankPoint x y) (chosenKernel S)=0) := by
  have raw (x y : Block m) (i : Fin m) :
      MvPolynomial.eval (rankPoint x y) (rawGate i)=checkGate (x i) (y i) := by
    simp [rawGate,rankPoint,checkGate]
  constructor
  · intro x
    simp [chosenKernel,raw,checkGate,norm]
  · intro x y ne wide
    simp only [chosenKernel,map_mul,map_prod,raw]
    by_cases near : Near x y
    · have missing : ¬Near (F x) (F y) := by
        intro small
        apply ne (code x y near _)
        apply Fin.addCases
        · intro i; simpa only [Fin.append_left] using small i
        · intro i; simpa only [Fin.append_right] using wide i
      unfold Near at missing
      push Not at missing
      obtain ⟨j,hj⟩ := missing
      rw [prod_eq_zero (mem_univ j) (sep j x y near hj),mul_zero]
    · unfold Near at near
      push Not at near
      obtain ⟨i,hi⟩ := near
      rw [prod_eq_zero (mem_univ i) (not_ne_iff.mp (mt (gate_ne_iff _ _).mp hi)),zero_mul]

def digitSeries (z : ℝ) := ∑ v : Fin 7, z^v.val

theorem weighted_monomial_count (m d : ℕ) {z : ℝ} (hz : 0<z) (hz' : z≤1) :
    (Fintype.card (lowExponents m d):ℝ)*z^d≤(digitSeries z)^m := by
  classical
  let S := univ.filter (fun e : Fin m → Fin 7 => (∑ i, (e i).val)≤d)
  let weight (e : Fin m → Fin 7) := z^(∑ i, (e i).val)
  have card : Fintype.card (lowExponents m d)=S.card := by
    unfold lowExponents
    exact Fintype.card_subtype _
  have bound := sum_le_sum (s:=S) (fun e he =>
    pow_le_pow_of_le_one hz.le hz' ((mem_filter.mp he).2))
  have up : (∑ e ∈ S, weight e)≤∑ e, weight e :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => pow_nonneg hz.le _)
  have total : (∑ e, weight e)=(digitSeries z)^m := by
    unfold weight
    simp_rw [←Finset.prod_pow_eq_pow_sum]
    rw [←Fintype.prod_sum (fun (_ : Fin m) (v : Fin 7) => z^v.val)]
    simp [digitSeries]
  rw [card,←total]
  apply le_trans _ up
  simpa [weight] using bound

private theorem polynomial_weight_budget {m D h} (P : MvPolynomial (Fin m ⊕ Fin m) (ZMod 7))
    (degree : P.totalDegree≤D) (W : Block m → Block h)
    (diag : ∀ x, MvPolynomial.eval (rankPoint x x) P=1)
    (zero : ∀ x y, x≠y → Near (W x) (W y) → MvPolynomial.eval (rankPoint x y) P=0)
    {z : ℝ} (hz : 0<z) (hz' : z≤1) :
    ((7:ℝ)^m*2^h)^2*z^D≤4*((7:ℝ)^h*(digitSeries z)^m)^2 := by
  let d := D/2
  have rank := polynomial_box_rank (d:=d) P (by dsimp [d]; omega) W diag zero
  have realRank : (7:ℝ)^m*2^h≤7^h*(2*(Fintype.card (lowExponents m d):ℝ)) := by
    exact_mod_cast rank
  have price := weighted_monomial_count m d hz hz'
  have one : ((7:ℝ)^m*2^h)*z^d≤2*(7^h*(digitSeries z)^m) := calc
    _ ≤ (7:ℝ)^h*(2*(Fintype.card (lowExponents m d):ℝ))*z^d :=
      mul_le_mul_of_nonneg_right realRank (pow_nonneg hz.le _)
    _ = 2*7^h*((Fintype.card (lowExponents m d):ℝ)*z^d) := by ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left price (by positivity : (0:ℝ)≤2*7^h)]
  calc
    _ ≤ ((7:ℝ)^m*2^h)^2*z^(d*2) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hz.le hz' (by dsimp [d]; omega)) (by positivity)
    _ = (((7:ℝ)^m*2^h)*z^d)^2 := by rw [pow_mul]; ring
    _ ≤ _ := by
      have v := pow_le_pow_left₀ (by positivity) one 2
      nlinarith only [v]

private def blockAt {m L} (j : Fin L) (x : Block (m*L)) : Block m :=
  fun i => x (finProdFinEquiv (i,j))

private def repeatedChecks {m h} (W : Block m → Block h) (L : ℕ) (x : Block (m*L)) :
    Block (h*L) := fun c => W (blockAt (finProdFinEquiv.symm c).2 x) (finProdFinEquiv.symm c).1

private def liftedFactor {m L} (P : MvPolynomial (Fin m ⊕ Fin m) (ZMod 7)) (j : Fin L) :
    MvPolynomial (Fin (m*L) ⊕ Fin (m*L)) (ZMod 7) :=
  MvPolynomial.rename (Sum.map (fun i => finProdFinEquiv (i,j)) (fun i => finProdFinEquiv (i,j))) P

private theorem eval_lifted {m L} (P : MvPolynomial (Fin m ⊕ Fin m) (ZMod 7))
    (j : Fin L) (x y : Block (m*L)) :
    MvPolynomial.eval (rankPoint x y) (liftedFactor P j)=
      MvPolynomial.eval (rankPoint (blockAt j x) (blockAt j y)) P := by
  rw [liftedFactor,MvPolynomial.eval_rename]
  apply congrArg (fun f : (Fin m ⊕ Fin m) → ZMod 7 => MvPolynomial.eval f P)
  funext i
  cases i <;> rfl

/-- Concatenating independent copies removes the constant from the finite rank bound. -/
theorem tensor_polynomial_bound {m D h} (P : MvPolynomial (Fin m ⊕ Fin m) (ZMod 7))
    (degree : P.totalDegree≤D) (W : Block m → Block h)
    (diag : ∀ x, MvPolynomial.eval (rankPoint x x) P=1)
    (zero : ∀ x y, x≠y → Near (W x) (W y) → MvPolynomial.eval (rankPoint x y) P=0)
    {z : ℝ} (hz : 0<z) (hz' : z≤1) :
    ((7:ℝ)^m*2^h)^2*z^D≤((7:ℝ)^h*(digitSeries z)^m)^2 := by
  let A := ((7:ℝ)^m*2^h)^2*z^D
  let B := ((7:ℝ)^h*(digitSeries z)^m)^2
  have copies (L : ℕ) : A^L≤4*B^L := by
    let Q := ∏ j : Fin L, liftedFactor P j
    have deg : Q.totalDegree≤D*L := by
      have b (j : Fin L) : (liftedFactor P j).totalDegree≤D :=
        (MvPolynomial.totalDegree_rename_le _ P).trans degree
      have h' := (MvPolynomial.totalDegree_finsetProd univ (liftedFactor P)).trans
        (sum_le_sum (s:=univ) (fun j _ => b j))
      simpa [Q,Nat.mul_comm] using h'
    have diagQ (x : Block (m*L)) : MvPolynomial.eval (rankPoint x x) Q=1 := by
      simp [Q,eval_lifted,diag]
    have zeroQ (x y : Block (m*L)) (ne : x≠y) (near : Near (repeatedChecks W L x) (repeatedChecks W L y)) :
        MvPolynomial.eval (rankPoint x y) Q=0 := by
      have different : ∃ j : Fin L, blockAt j x≠blockAt j y := by
        by_contra! same
        apply ne
        funext k
        obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
        exact congrFun (same j) i
      obtain ⟨j,hj⟩ := different
      simp only [Q,map_prod,eval_lifted]
      have inside : Near (W (blockAt j x)) (W (blockAt j y)) := by
        intro i
        simpa [repeatedChecks] using near (finProdFinEquiv (i,j))
      exact prod_eq_zero (mem_univ j) (zero _ _ hj inside)
    have v := polynomial_weight_budget Q deg (repeatedChecks W L) diagQ zeroQ hz hz'
    have commute (t : ℝ) : (t^2)^L=(t^L)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    unfold A B
    rw [mul_pow,commute,commute]
    simpa only [mul_pow,pow_mul] using v
  change A≤B
  by_contra! bad
  have apos : 0<A := by dsimp [A]; positivity
  obtain ⟨L,small⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ)<1/4)
    ((div_lt_one apos).mpr bad)
  rw [div_pow,div_lt_iff₀ (pow_pos apos L)] at small
  linarith only [small,copies L]

/-- At the target rate, more than k/43 checks lie outside every family with joint
separators of total degree at most three, even for dense nonlinear encoders. -/
theorem systematic_high_joint_degree {k l h : ℕ} (hk : 0<k) (size : l+h=33*k)
    (F : Block (53*k) → Block l) (W : Block (53*k) → Block h)
    (code : Systematic (fun x => Fin.append (F x) (W x)))
    (S : Fin l → MvPolynomial (Fin (53*k) ⊕ Fin (53*k)) (ZMod 7))
    (norm : ∀ j x, MvPolynomial.eval (rankPoint x x) (S j)=1)
    (sep : ∀ j x y, Near x y → ¬LetterNear (F x j) (F y j) →
      MvPolynomial.eval (rankPoint x y) (S j)=0)
    (cheap : ∀ j, (S j).totalDegree≤3) : k<43*h := by
  let z : ℝ := 63/64
  let A := digitSeries z
  have zp : 0<z := by norm_num [z]
  have ap : 0<A := by norm_num [A,z,digitSeries,Fin.sum_univ_succ]
  have di := systematic_kernel F W code S norm sep
  have total : (∑ j, (S j).totalDegree)≤3*l := by
    simpa [Nat.mul_comm] using (sum_le_sum (s:=univ) (fun j _ => cheap j))
  have budget := tensor_polynomial_bound (chosenKernel S)
    ((chosen_degree S).trans (Nat.add_le_add_left total _)) W di.1 di.2 zp (by norm_num [z])
  have q (a : ℝ) (n : ℕ) : (a^(53*n))^2=(a^106)^n := by
    rw [←pow_mul,←pow_mul]; congr 1 <;> omega
  have p (a : ℝ) (n : ℕ) : (a^n)^2=(a^2)^n := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have en : 4*(53*k)+3*l+3*h=311*k := by omega
  have lhs : (((7:ℝ)^(53*k)*2^h)^2*z^(4*(53*k)+3*l))*z^(3*h) =
      ((7:ℝ)^106*z^311)^k*4^h := by
    rw [mul_assoc _ (z^_) _,←pow_add,en,mul_pow,q,p (2:ℝ),mul_pow,pow_mul z 311 k]
    norm_num only [show (2:ℝ)^2=4 by norm_num]
    ring
  have rhs : (((7:ℝ)^h*A^(53*k))^2)*z^(3*h)=(49*z^3)^h*(A^106)^k := by
    rw [mul_pow,p (7:ℝ),q,mul_pow,pow_mul z 3 h]
    norm_num only [show (7:ℝ)^2=49 by norm_num]
    ring
  have middle : ((7:ℝ)^106*z^311)^k*4^h≤(49*z^3)^h*(A^106)^k := by
    rw [←lhs,←rhs]
    exact mul_le_mul_of_nonneg_right budget (pow_nonneg zp.le _)
  have lo : (1059/1000:ℝ)*A^106≤7^106*z^311 := by
    rw [show 311=155+156 by decide,pow_add z 155 156]
    norm_num [A,z,digitSeries,Fin.sum_univ_succ]
  have hi : 49*z^3≤(117/10:ℝ)*4 := by norm_num [z]
  have last : (1059/1000:ℝ)^k*((A^106)^k*4^h)≤(117/10:ℝ)^h*((A^106)^k*4^h) := calc
    _ = ((1059/1000:ℝ)*A^106)^k*4^h := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) lo k) (by positivity)
    _ ≤ _ := middle
    _ ≤ ((117/10:ℝ)*4)^h*(A^106)^k :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi h) (by positivity)
    _ = _ := by rw [mul_pow]; ring
  exact rank_large_degree_count hk (le_of_mul_le_mul_right last (by positivity))

def HasCubicSeparator {m} (f : Block m → Letter) : Prop :=
  ∃ S : MvPolynomial (Fin m ⊕ Fin m) (ZMod 7), S.totalDegree≤3 ∧
    (∀ x, MvPolynomial.eval (rankPoint x x) S=1) ∧
    ∀ x y, Near x y → ¬LetterNear (f x) (f y) → MvPolynomial.eval (rankPoint x y) S=0

/-- Intrinsic count for a single encoder, without a supplied partition of its checks. -/
theorem noncubic_checks {k : ℕ} (hk : 0<k) (F : Block (53*k) → Block (33*k))
    (code : Systematic F) :
    k<43*(univ.filter (fun j => ¬HasCubicSeparator (fun x => F x j))).card := by
  classical
  let cheap (j : Fin (33*k)) := HasCubicSeparator (fun x => F x j)
  let lo := univ.filter cheap
  let hi := univ.filter (fun j => ¬cheap j)
  let u := lo.equivFin.symm
  let v := hi.equivFin.symm
  let f (x : Block (53*k)) (j : Fin lo.card) := F x (u j).val
  let w (x : Block (53*k)) (j : Fin hi.card) := F x (v j).val
  have hc : Systematic (fun x => Fin.append (f x) (w x)) := by
    intro x y raw checks
    apply code x y raw
    intro j
    by_cases hj : cheap j
    · let t : lo := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
      simpa [f,t] using checks (Fin.castAdd hi.card (u.symm t))
    · let t : hi := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
      simpa [w,t] using checks (Fin.natAdd lo.card (v.symm t))
  have small (j : Fin lo.card) : HasCubicSeparator (fun x => f x j) :=
    (mem_filter.mp (u j).property).2
  choose S hd hn hs using small
  have dims : lo.card+hi.card=33*k := by
    simpa [lo,hi] using (card_filter_add_card_filter_not (s:=univ) cheap)
  exact systematic_high_joint_degree hk dims f w hc S hn hs hd

end
end SevenCycleCubicSeparators

open SevenCycleCubicSeparators in
theorem OMA.solution : OMA.R_itp_shannon_capacity_c7_R2_H1_R2.H2 := by
  classical
  intro k hk F
  dsimp only
  intro code
  apply lt_of_lt_of_eq (noncubic_checks hk F code)
  apply congrArg (fun S : Finset (Fin (33*k)) => 43 * S.card)
  exact @Finset.filter_congr_decidable _ _ _ _ (fun j => Classical.propDecidable _)
