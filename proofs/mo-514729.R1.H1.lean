import OMAReductions.R_mo_514729_R1

/-! A uniform curvature bound for weighted Bernoulli sums near both endpoints. The site asks for radius 1/(32m log(2m)). The proof below establishes radius 1/(10m log(2m)). It uses the Fisher identity from the parent reduction by @manolosake. -/
-- Credit: @ordinarybob

open scoped BigOperators
open OMA.S_mo_514729 Set
namespace SolverBWords
def paths (a : ℕ → ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0,i => if i=0 then [(1,0)] else if i=1 then [(0,1)] else []
  | n+1,i =>
    (if i < a n then (paths a n i).map (fun z => (z.1+1,z.2)) else []) ++
    (if a (n+1)-a n ≤ i ∧ i < a (n+1) then (paths a n (i-(a (n+1)-a n))).map (fun z => (z.1,z.2+1)) else [])

noncomputable def fold (L : List (ℕ × ℕ)) (F : ℕ → ℕ → ℝ) : ℝ :=
  (L.map (fun z => F z.1 z.2)).sum
lemma fold_add (L : List (ℕ × ℕ)) (F G : ℕ → ℕ → ℝ) :
    fold L (fun k l => F k l + G k l) = fold L F + fold L G := by
  induction L with
  | nil => simp [fold]
  | cons z L ih => simp only [fold,List.map_cons,List.sum_cons] at ih ⊢; linarith
lemma fold_scale (L : List (ℕ × ℕ)) (F : ℕ → ℕ → ℝ) (c : ℝ) :
    fold L (fun k l => c*F k l) = c*fold L F := by
  induction L with
  | nil => simp [fold]
  | cons z L ih => simp only [fold,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]; ring
lemma fold_step (a : ℕ → ℕ) (n i : ℕ) (F : ℕ → ℕ → ℝ) :
    fold (paths a (n+1) i) F =
    (if i < a n then fold (paths a n i) (fun k l => F (k+1) l) else 0) +
    (if a (n+1)-a n ≤ i ∧ i < a (n+1) then fold (paths a n (i-(a (n+1)-a n))) (fun k l => F k (l+1)) else 0) := by
  by_cases hi : i < a n <;> by_cases hj : a (n+1)-a n ≤ i ∧ i < a (n+1) <;>
    simp only [paths,hi,hj,if_true,if_false] <;> simp [fold,Function.comp_def]
lemma mass_fold (a : ℕ → ℕ) (n i : ℕ) (p : ℝ) :
    mass a p n i=fold (paths a n i) (fun k l => p^k*(1-p)^l) := by
  induction n generalizing i with
  | zero => by_cases h : i=0 <;> by_cases j : i=1 <;> simp [mass,paths,fold,h,j]
  | succ n ih =>
    rw [fold_step]
    have l : (fun k l : ℕ => p^(k+1)*(1-p)^l) = fun k l => p*(p^k*(1-p)^l) := by funext k l; rw [pow_succ]; ring
    have r : (fun k l : ℕ => p^k*(1-p)^(l+1)) = fun k l => (1-p)*(p^k*(1-p)^l) := by funext k l; rw [pow_succ]; ring
    rw [l,r]
    simp only [fold_scale, mass,← ih]
    split <;> split <;> simp_all

lemma path_len (a : ℕ → ℕ) (n i k l : ℕ) (h : (k,l) ∈ paths a n i) : k+l=n+1 := by
  induction n generalizing i k l with
  | zero =>
    by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> simp [paths,h0,h1] at h <;> omega
  | succ n ih =>
    simp only [paths,List.mem_append] at h
    rcases h with h|h
    · split at h <;> simp only [List.mem_map,List.not_mem_nil] at h
      obtain ⟨⟨u,v⟩,mem,eqn⟩ := h
      have l0 := ih _ u v mem
      simp only [Prod.mk.injEq] at eqn
      omega
    · split at h <;> simp only [List.mem_map,List.not_mem_nil] at h
      obtain ⟨⟨u,v⟩,mem,eqn⟩ := h
      have l0 := ih _ u v mem
      simp only [Prod.mk.injEq] at eqn
      omega

private lemma pad (u d : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (u+d), (if i < u then f i else 0) = ∑ i ∈ Finset.range u, f i := by
  rw [Finset.sum_range_add]
  have front : (∑ i ∈ Finset.range u, if i < u then f i else 0) = ∑ i ∈ Finset.range u,f i :=
    Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)
  simp [front]
private lemma slide (u d : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (d+u), (if d ≤ i ∧ i < d+u then f (i-d) else 0) = ∑ i ∈ Finset.range u,f i := by
  rw [Finset.sum_range_add]
  have front : (∑ i ∈ Finset.range d, if d ≤ i ∧ i < d+u then f (i-d) else 0)=0 :=
    Finset.sum_eq_zero fun i hi => if_neg fun h => (Nat.not_le_of_gt (Finset.mem_range.mp hi)) h.1
  rw [front,zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]

noncomputable def allFold : ℕ → (ℕ → ℕ → ℝ) → ℝ
  | 0,F => F 0 0
  | n+1,F => allFold n (fun k l => F (k+1) l) + allFold n (fun k l => F k (l+1))
lemma aggregate (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0=2) (n : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range (a n), fold (paths a n i) F = allFold (n+1) F := by
  induction n generalizing F with
  | zero => simp [start,Finset.sum_range_succ,paths,fold,allFold]
  | succ n ih =>
    let d := a (n+1)-a n
    have len : a n+d=a (n+1) := Nat.add_sub_of_le (inc.monotone (Nat.le_succ n))
    have L := pad (a n) d (fun i => fold (paths a n i) (fun k l => F (k+1) l))
    have R := slide (a n) d (fun i => fold (paths a n i) (fun k l => F k (l+1)))
    rw [len] at L
    rw [Nat.add_comm d (a n),len] at R
    simp only [fold_step,Finset.sum_add_distrib]
    rw [L,R,ih,ih]
    rfl
end SolverBWords

open SolverBWords
namespace SolverBMoments
lemma allFold_add (n : ℕ) (F G : ℕ → ℕ → ℝ) :
    allFold n (fun k l => F k l + G k l) = allFold n F + allFold n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    simp only [allFold]
    rw [ih (fun k l => F (k+1) l) (fun k l => G (k+1) l),
      ih (fun k l => F k (l+1)) (fun k l => G k (l+1))]
    ring
lemma allFold_scale (n : ℕ) (c : ℝ) (F : ℕ → ℕ → ℝ) :
    allFold n (fun k l => c*F k l) = c*allFold n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [allFold]
    rw [ih (fun k l => F (k+1) l), ih (fun k l => F k (l+1))]
    ring
lemma allFold_swap (n : ℕ) (F : ℕ → ℕ → ℝ) :
    allFold n (fun k l => F l k) = allFold n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [allFold]
    rw [ih (fun k l => F k (l+1)),ih (fun k l => F (k+1) l)]
    ring

noncomputable def moment (n : ℕ) (p q : ℝ) (F : ℝ → ℝ) : ℝ :=
  allFold n (fun k l => p^k*q^l*F k)

lemma moment_step (n : ℕ) (p q c : ℝ) (pq : p+q=1) (F G : ℝ → ℝ)
    (step : ∀ t, F (t+1)=F t+c*G t) :
    moment (n+1) p q F = moment n p q F + p*c*moment n p q G := by
  let U : ℕ → ℕ → ℝ := fun k l => p^k*q^l*F k
  let V : ℕ → ℕ → ℝ := fun k l => p^k*q^l*G k
  have L : (fun k l : ℕ => p^(k+1)*q^l*F (k+1:ℕ)) = fun k l => p*U k l+(p*c)*V k l := by
    funext k l
    simp only [Nat.cast_add,Nat.cast_one,step,pow_succ,U,V]
    ring
  have R : (fun k l : ℕ => p^k*q^(l+1)*F k) = fun k l => q*U k l := by
    funext k l
    simp only [pow_succ,U]
    ring
  change allFold n (fun k l : ℕ => p^(k+1)*q^l*F (k+1:ℕ)) +
    allFold n (fun k l : ℕ => p^k*q^(l+1)*F k) = allFold n U + p*c*allFold n V
  rw [L,R,allFold_add,allFold_scale,allFold_scale,allFold_scale]
  linear_combination allFold n U * pq

lemma moment_pack (n : ℕ) (p q : ℝ) (pq : p+q=1) :
    moment n p q (fun _ => 1)=1 ∧
    moment n p q (fun k => k)=(n:ℝ)*p ∧
    moment n p q (fun k => k*(k-1))=(n:ℝ)*(n-1)*p^2 ∧
    moment n p q (fun k => k*(k-1)*(k-2))=(n:ℝ)*(n-1)*(n-2)*p^3 := by
  induction n with
  | zero => norm_num [moment,allFold]
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := ih
    have ea := moment_step n p q 0 pq (fun _ => 1) (fun _ => 1) (fun _ => by ring)
    have eb := moment_step n p q 1 pq (fun k => k) (fun _ => 1) (fun _ => by ring)
    have ec := moment_step n p q 2 pq (fun k => k*(k-1)) (fun k => k) (fun _ => by ring)
    have ed := moment_step n p q 3 pq (fun k => k*(k-1)*(k-2)) (fun k => k*(k-1)) (fun _ => by ring)
    simp only [ea,eb,ec,ed,a,b,c,d,Nat.cast_succ]
    constructor
    · ring
    constructor
    · ring
    constructor <;> ring
end SolverBMoments

open scoped Topology
open Set SolverBWords OMA.S_mo_514729
namespace SolverBWordScores

noncomputable def w (k l : ℕ) (p : ℝ) : ℝ := p^k*(1-p)^l
noncomputable def v (k l : ℕ) (p : ℝ) : ℝ := w k l p*((k:ℝ)/p-(l:ℝ)/(1-p))
noncomputable def z (k l : ℕ) (p : ℝ) : ℝ :=
  w k l p*(((k:ℝ)/p-(l:ℝ)/(1-p))^2-(k:ℝ)/p^2-(l:ℝ)/(1-p)^2)
lemma w_deriv (k l : ℕ) {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (w k l) (v k l p) p := by
  have positive := hp.1
  have q := sub_pos.mpr hp.2
  apply (((hasDerivAt_id' p).fun_pow k).mul (((hasDerivAt_id' p).const_sub 1).fun_pow l)).congr_deriv
  cases k <;> cases l <;> simp [v,w,Nat.cast_succ,pow_succ] <;> field_simp [positive.ne',q.ne'] <;> ring
lemma v_deriv (k l : ℕ) {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (v k l) (z k l p) p := by
  have pp := hp.1
  have q := sub_pos.mpr hp.2
  have D : HasDerivAt (fun t : ℝ => (k:ℝ)/t-(l:ℝ)/(1-t)) (-(k:ℝ)/p^2-(l:ℝ)/(1-p)^2) p := by
    apply (((hasDerivAt_const p (k:ℝ)).div (hasDerivAt_id' p) pp.ne').sub
      ((hasDerivAt_const p (l:ℝ)).div ((hasDerivAt_id' p).const_sub 1) q.ne')).congr_deriv
    ring
  apply ((w_deriv k l hp).mul D).congr_deriv
  dsimp only [v,z]
  ring

lemma word_score_upper (k l : ℕ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    z k l p ≤ w k l p * ((k:ℝ)*(k-1)/p^2+(l:ℝ)*(l-1)/(1-p)^2) := by
  have pp := hp.1
  have q := sub_pos.mpr hp.2
  have wpos : 0 ≤ w k l p := by unfold w; positivity
  unfold z
  apply mul_le_mul_of_nonneg_left _ wpos
  have diff : ((k:ℝ)/p-(l:ℝ)/(1-p))^2-(k:ℝ)/p^2-(l:ℝ)/(1-p)^2 =
    (k:ℝ)*(k-1)/p^2+(l:ℝ)*(l-1)/(1-p)^2-2*((k:ℝ)/p)*((l:ℝ)/(1-p)) := by
    field_simp [pp.ne',q.ne']; ring
  rw [diff]
  have non : 0 ≤ 2*((k:ℝ)/p)*((l:ℝ)/(1-p)) := by positivity
  linarith

lemma fold_derivs (L : List (ℕ × ℕ)) {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => fold L (fun k l => w k l t)) (fold L (fun k l => v k l p)) p ∧
    HasDerivAt (fun t => fold L (fun k l => v k l t)) (fold L (fun k l => z k l p)) p := by
  induction L with
  | nil => exact ⟨hasDerivAt_const p 0,hasDerivAt_const p 0⟩
  | cons u L ih =>
    exact ⟨(w_deriv u.1 u.2 hp).add ih.1,(v_deriv u.1 u.2 hp).add ih.2⟩

lemma mass_second (a : ℕ → ℕ) (n i : ℕ) {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    deriv (deriv (fun x => mass a x n i)) p = fold (paths a n i) (fun k l => z k l p) := by
  have eqn : (fun x => mass a x n i) = (fun x => fold (paths a n i) (fun k l => w k l x)) :=
    funext (mass_fold a n i)
  rw [eqn]
  have ev : deriv (fun x => fold (paths a n i) (fun k l => w k l x)) =ᶠ[𝓝 p]
      (fun x => fold (paths a n i) (fun k l => v k l x)) := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with x hx using (fold_derivs (paths a n i) hx).1.deriv
  rw [ev.deriv_eq]
  exact (fold_derivs (paths a n i) hp).2.deriv
end SolverBWordScores

open scoped BigOperators Topology
open Set OMA.S_mo_514729
namespace SolverBEdge

lemma top_mass (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0=2) (n : ℕ) (p : ℝ) :
    mass a p n (a n-1)=(1-p)^(n+1) := by
  induction n with
  | zero => simp [mass,start]
  | succ n ih =>
    have h : a n < a (n+1) := inc (Nat.lt_succ_self n)
    have b := inc.monotone (Nat.zero_le n)
    have left : ¬a (n+1)-1 < a n := by omega
    have right : a (n+1)-a n ≤ a (n+1)-1 ∧ a (n+1)-1 < a (n+1) := by omega
    have eq_ : a (n+1)-1-(a (n+1)-a n)=a n-1 := by omega
    rw [mass,if_neg left,if_pos right,eq_,ih]
    ring

lemma mass_nonneg (a : ℕ → ℕ) (n i : ℕ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : 0 ≤ mass a p n i := by
  rcases EntropyRegular.mass_zero_or_positive a n i with h|h
  · rw [h p]
  · exact (h p hp).le

lemma mass_deriv_zero (a : ℕ → ℕ) (n i : ℕ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hz : mass a p n i=0) : deriv (fun x => mass a x n i) p=0 := by
  rcases EntropyRegular.mass_zero_or_positive a n i with h|h
  · have eqn : (fun x => mass a x n i) = fun _ => (0:ℝ) := funext h
    rw [eqn,deriv_const]
  · exact ((h p hp).ne' hz).elim

lemma sum_deriv (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0=2) (n : ℕ) (p : ℝ) :
    ∑ i ∈ Finset.range (a n), deriv (fun x => mass a x n i) p=0 := by
  let f (i : ℕ) (x : ℝ) := mass a x n i
  have ds := HasDerivAt.fun_sum (u:=Finset.range (a n)) (fun i _ =>
    ((EntropyRegular.mass_smooth a n i 2).contDiffAt.differentiableAt (by decide)).hasDerivAt (x:=p))
  have eqn : (fun x => ∑ i ∈ Finset.range (a n), mass a x n i) = fun _ => (1:ℝ) := funext (EntropyMass.total a inc start n)
  change HasDerivAt (fun x => ∑ i ∈ Finset.range (a n), mass a x n i) _ p at ds
  rw [eqn] at ds
  exact ds.unique (hasDerivAt_const p 1)

lemma fisher_bound (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0=2) (n : ℕ)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    ((n:ℝ)+1)*(1-p)^(2*n)/p ≤ ∑ i ∈ Finset.range (a n), (deriv (fun x => mass a x n i) p)^2/mass a p n i := by
  classical
  let E := Finset.range (a n)
  let z := a n-1
  let f (i : ℕ) := mass a p n i
  let g (i : ℕ) := deriv (fun x => mass a x n i) p
  let W (i : ℕ) := (g i)^2/f i
  have h0 := inc.monotone (Nat.zero_le n)
  have ze : z∈E := Finset.mem_range.mpr (by dsimp [z]; omega)
  have t0 : (fun x => mass a x n z) = fun x => (1-x)^(n+1) := funext (top_mass a inc start n)
  have gd : g z = -(((n:ℝ)+1)*(1-p)^n) := by
    dsimp only [g]
    rw [t0]
    have h : HasDerivAt (fun x : ℝ => (1-x)^(n+1)) (-(((n:ℝ)+1)*(1-p)^n)) p := by
      simpa [Nat.cast_succ] using ((hasDerivAt_id' p).const_sub 1).fun_pow (n+1)
    exact h.deriv
  have f0 : ∑ i ∈ E.erase z, f i = 1-(1-p)^(n+1) := by
    have h := Finset.sum_erase_add E f ze
    change (∑ i ∈ E.erase z, f i) + mass a p n (a n-1) = ∑ i ∈ Finset.range (a n), mass a p n i at h
    rw [top_mass a inc start n p,EntropyMass.total a inc start n p] at h
    linarith
  have ga : ∑ i ∈ E.erase z, g i = ((n:ℝ)+1)*(1-p)^n := by
    have h := Finset.sum_erase_add E g ze
    have eqn : ∑ i ∈ E, g i=0 := sum_deriv a inc start n p
    rw [eqn,gd] at h
    linarith
  have fn (i : ℕ) : 0≤f i := mass_nonneg a n i hp
  have wn (i : ℕ) : 0≤W i := div_nonneg (sq_nonneg _) (fn i)
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (E.erase z) (r:=g) (f:=f) (g:=W)
    (fun i _ => fn i) (fun i _ => wn i) (fun i _ => by
      by_cases h : f i=0
      · have hg : g i=0 := mass_deriv_zero a n i hp h
        simp [hg,h]
      · dsimp only [W]
        exact le_of_eq (by field_simp))
  have sub : ∑ i ∈ E.erase z, W i ≤ ∑ i ∈ E, W i := by
    have h := Finset.sum_erase_add E W ze
    linarith [wn z]
  have q := sub_pos.mpr hp.2
  have powlow := one_add_mul_le_pow (a := -p) (by linarith [hp.2]) (n+1)
  have den : 1-(1-p)^(n+1) ≤ ((n:ℝ)+1)*p := by
    simpa only [sub_eq_add_neg,Nat.cast_succ] using (show 1-(1-p)^(n+1) ≤ ((n:ℝ)+1)*p by
      simp only [Nat.cast_succ,← sub_eq_add_neg] at powlow
      linarith)
  rw [ga,f0] at cs
  have tot := cs.trans (mul_le_mul den sub (Finset.sum_nonneg fun i _ => wn i) (mul_nonneg (by positivity) hp.1.le))
  change ((n:ℝ)+1)*(1-p)^(2*n)/p ≤ ∑ i ∈ E,W i
  apply (div_le_iff₀ hp.1).mpr
  apply le_of_mul_le_mul_left (a:=((n:ℝ)+1)) _ (by positivity)
  rw [two_mul,pow_add]
  nlinarith only [tot]
end SolverBEdge

open Set
open scoped BigOperators Topology
namespace SolverBEdge
open OMA.S_mo_514729

lemma bias_constants {m p : ℝ} (hm : 2 ≤ m) (hp : 0 < p)
    (hb : p ≤ 1/(10*m*Real.log (2*m))) :
    m*p ≤ 1/10 ∧ m*p*Real.log (1/p) ≤ 3/10 ∧
    p ≤ 1/2 ∧ Real.log (1/(1-p)) ≤ 2*p := by
  have mm : 0 < m := by linarith
  have tm : 0 < 2*m := by positivity
  let A := 10*m*Real.log (2*m)
  have l1 : 1 ≤ Real.log (2*m) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
  have lpos : 0 < Real.log (2*m) := by linarith
  have apos : 0 < A := by dsimp [A]; positivity
  have pa : p*A ≤ 1 := (le_div_iff₀ apos).mp hb
  have mp : m*p ≤ 1/10 := by
    have prod := mul_nonneg (mul_nonneg mm.le hp.le) (sub_nonneg.mpr l1)
    dsimp [A] at pa
    nlinarith
  have ph : p ≤ 1/2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hm) hp.le]
  have q : 0 < 1-p := by linarith
  have l2 : Real.log (2*m) ≤ m := by
    rw [Real.log_mul (by norm_num) mm.ne']
    linarith [Real.log_le_sub_one_of_pos mm,Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have aL : Real.log A ≤ 3*Real.log (2*m) := by
    have temp : A ≤ (2*m)^3 := by
      dsimp [A]
      have z := mul_le_mul_of_nonneg_left l2 (by positivity : 0 ≤ 10*m)
      nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hm)]
    have h := Real.log_le_log apos temp
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  have a1 : 1 ≤ Real.log A := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    dsimp [A]
    nlinarith [Real.exp_one_lt_three,mul_nonneg mm.le (sub_nonneg.mpr l1)]
  have I : Real.log (1/p) = Real.log A + Real.log (1/(p*A)) := by
    rw [← Real.log_mul apos.ne' (by positivity)]
    congr 1
    field_simp
  have J := Real.log_le_sub_one_of_pos (by positivity : 0 < 1/(p*A))
  have line : p*Real.log (1/p) ≤ (1/A)*Real.log A := by
    rw [I]
    have U := mul_le_mul_of_nonneg_left J hp.le
    have D := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr a1)
    change 0 ≤ (1/A-p)*(Real.log A-1) at D
    have eq : p*(1/(p*A)-1)=1/A-p := by field_simp <;> ring
    rw [eq] at U
    nlinarith
  have ml : m*p*Real.log (1/p) ≤ 3/10 := by
    have u := mul_le_mul_of_nonneg_left line mm.le
    have v := mul_le_mul_of_nonneg_left aL (by positivity : 0 ≤ m*(1/A))
    have eq : m*(1/A)*(3*Real.log (2*m))=3/10 := by
      calc m*(1/A)*(3*Real.log (2*m)) = (3*m*Real.log (2*m))/A := by ring
           _ = 3/10 := (div_eq_iff apos.ne').mpr (by dsimp [A]; ring)
    rw [eq] at v
    calc m*p*Real.log (1/p) ≤ m*(1/A)*Real.log A := by simpa only [mul_assoc] using u
         _ ≤ 3/10 := v
  refine ⟨mp,ml,ph,?_⟩
  have j := Real.log_le_sub_one_of_pos (by positivity : 0 < 1/(1-p))
  have le : 1/(1-p) ≤ 1+2*p := (div_le_iff₀ q).mpr (by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr ph)])
  linarith

lemma adverse_score {m p : ℝ} (hm : 2 ≤ m) (hp : 0 < p)
    (hb : p ≤ 1/(10*m*Real.log (2*m))) :
    (p/m)*(2*m*(m-1)*((1+(m-2)*p)*Real.log (1/p)+(1+(m-2)*(1-p))*Real.log (1/(1-p)))) ≤ 7/10 := by
  obtain ⟨mp,ml,ph,j⟩ := bias_constants hm hp hb
  have mm : 0 < m := by linarith
  have L : 0 ≤ Real.log (1/p) := Real.log_nonneg ((le_div_iff₀ hp).mpr (by linarith))
  have q : 0 < 1-p := by linarith
  have J : 0 ≤ Real.log (1/(1-p)) := Real.log_nonneg ((le_div_iff₀ q).mpr (by linarith))
  have x : 0 ≤ 1+(m-2)*p := by nlinarith [mul_nonneg (sub_nonneg.mpr hm) hp.le]
  have y : 0 ≤ 1+(m-2)*(1-p) := by nlinarith [mul_nonneg (sub_nonneg.mpr hm) q.le]
  have x' : 1+(m-2)*p ≤ 11/10 := by linarith
  have y' : 1+(m-2)*(1-p) ≤ m := by nlinarith [mul_nonneg (sub_nonneg.mpr hm) hp.le]
  have A := mul_le_mul x' ml (by positivity : 0 ≤ m*p*Real.log (1/p)) (by norm_num : 0 ≤ (11:ℝ)/10)
  have B := mul_le_mul y' j J mm.le
  have D := mul_le_mul_of_nonneg_left B (mul_nonneg mm.le hp.le)
  have M := mul_le_mul mp mp (mul_nonneg mm.le hp.le) (by norm_num : 0 ≤ (1:ℝ)/10)
  have N := mul_nonneg hp.le (add_nonneg (mul_nonneg x L) (mul_nonneg y J))
  field_simp [ne_of_gt mm] at ⊢
  nlinarith [mul_nonneg mm.le N, mul_nonneg mm.le (sub_nonneg.mpr A),
    mul_nonneg mm.le (sub_nonneg.mpr D), mul_nonneg mm.le (sub_nonneg.mpr M)]
end SolverBEdge

open scoped BigOperators
open Set SolverBWords SolverBWordScores OMA.S_mo_514729
namespace SolverBBinBudget
noncomputable def coef (k l : ℕ) (p : ℝ) : ℝ :=
  (k:ℝ)*(k-1)/p^2+(l:ℝ)*(l-1)/(1-p)^2
noncomputable def penalty (k l : ℕ) (p : ℝ) : ℝ :=
  w k l p * coef k l p * ((k:ℝ)*Real.log (1/p)+(l:ℝ)*Real.log (1/(1-p)))

lemma mono (L : List (ℕ × ℕ)) (F G : ℕ → ℕ → ℝ)
    (h : ∀ z ∈ L, F z.1 z.2 ≤ G z.1 z.2) : fold L F ≤ fold L G := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    exact add_le_add (h a (by simp)) (ih (fun z hz => h z (by simp [hz])))

lemma word_le (L : List (ℕ × ℕ)) (F : ℕ → ℕ → ℝ) (h : ∀ k l, 0 ≤ F k l)
    (z : ℕ × ℕ) (hz : z ∈ L) : F z.1 z.2 ≤ fold L F := by
  have nn (T : List (ℕ × ℕ)) : 0 ≤ fold T F := by
    induction T with
    | nil => rfl
    | cons u t H => exact add_nonneg (h u.1 u.2) H
  induction L with
  | nil => simp at hz
  | cons u T ih =>
    rcases List.mem_cons.mp hz with eqn|mem
    · subst z
      exact le_add_of_nonneg_right (nn T)
    · exact (ih mem).trans (le_add_of_nonneg_left (h u.1 u.2))

lemma bin_bound (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0=2) (n i : ℕ) (hi : i<a n)
    {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    -(deriv (deriv (fun x => mass a x n i)) p * Real.log (mass a p n i)) ≤
      fold (paths a n i) (fun k l => penalty k l p) := by
  let f := mass a p n i
  let T := paths a n i
  have pp := hp.1
  have qq := sub_pos.mpr hp.2
  have f0 : 0 ≤ f := SolverBEdge.mass_nonneg a n i hp
  have f1 : f≤1 := by
    have h := Finset.single_le_sum (f:=fun j => mass a p n j) (fun j _ => SolverBEdge.mass_nonneg a n j hp)
      (Finset.mem_range.mpr hi)
    rw [EntropyMass.total a inc start n p] at h
    exact h
  have lf : 0 ≤ -Real.log f := neg_nonneg.mpr (Real.log_nonpos f0 f1)
  have prob (k l : ℕ) : 0 < w k l p := by unfold w; positivity
  have coeff (k l : ℕ) : 0 ≤ coef k l p := by
    have h (t : ℕ) : 0 ≤ (t:ℝ)*(t-1) := by cases t <;> simp [Nat.cast_succ] <;> positivity
    exact add_nonneg (div_nonneg (h k) (sq_nonneg _)) (div_nonneg (h l) (sq_nonneg _))
  rw [mass_second a n i hp]
  change -(fold T (fun k l => z k l p)*Real.log f) ≤ fold T (fun k l => penalty k l p)
  calc
    _ = fold T (fun k l => (-Real.log f)*z k l p) := by rw [fold_scale]; ring
    _ ≤ _ := by
      apply mono
      intro pair mem
      obtain ⟨k,l⟩ := pair
      have wf : w k l p ≤ f := by
        change w k l p ≤ mass a p n i
        rw [mass_fold]
        exact word_le T (fun k l => w k l p) (fun k l => (prob k l).le) (k,l) mem
      have llog := Real.log_le_log (prob k l) wf
      have cw : -Real.log f ≤ (k:ℝ)*Real.log (1/p)+(l:ℝ)*Real.log (1/(1-p)) := by
        simp only [w,Real.log_mul (pow_ne_zero _ pp.ne') (pow_ne_zero _ qq.ne'),Real.log_pow] at llog
        simp only [one_div,Real.log_inv]
        linarith
      have zle := word_score_upper k l hp
      change z k l p ≤ w k l p*coef k l p at zle
      calc (-Real.log f)*z k l p ≤ (-Real.log f)*(w k l p*coef k l p) := mul_le_mul_of_nonneg_left zle lf
           _ ≤ penalty k l p := by
             unfold penalty
             rw [mul_comm (-Real.log f)]
             exact mul_le_mul_of_nonneg_left cw (mul_nonneg (prob k l).le (coeff k l))
end SolverBBinBudget

open scoped BigOperators
open Set SolverBWords SolverBWordScores SolverBBinBudget SolverBMoments OMA.S_mo_514729
namespace SolverBTotalBudget

lemma fold_congr (T : List (ℕ × ℕ)) (F G : ℕ → ℕ → ℝ)
    (h : ∀ z ∈ T, F z.1 z.2=G z.1 z.2) : fold T F=fold T G :=
  le_antisymm (mono T F G (fun z hz => (h z hz).le)) (mono T G F (fun z hz => (h z hz).ge))

lemma combo (n : ℕ) (p q u v : ℝ) (pq : p+q=1) :
    allFold n (fun k l => p^k*q^l*(u*((k:ℝ)*(k-1)*(k-2))+v*((k:ℝ)*(k-1)))) =
    u*((n:ℝ)*(n-1)*(n-2)*p^3)+v*((n:ℝ)*(n-1)*p^2) := by
  have eqn : (fun k l : ℕ => p^k*q^l*(u*((k:ℝ)*(k-1)*(k-2))+v*((k:ℝ)*(k-1)))) =
    fun k l : ℕ => u*(p^k*q^l*((k:ℝ)*(k-1)*(k-2)))+v*(p^k*q^l*((k:ℝ)*(k-1))) := by
    funext k l; ring
  rw [eqn,allFold_add,allFold_scale,allFold_scale]
  obtain ⟨_,_,h2,h3⟩ := moment_pack n p q pq
  change u*moment n p q (fun k => k*(k-1)*(k-2))+v*moment n p q (fun k => k*(k-1)) = _
  rw [h2,h3]

lemma total (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0=2) (n : ℕ) {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    (∑ i ∈ Finset.range (a n), fold (paths a n i) (fun k l => penalty k l p)) =
    let m := (n:ℝ)+1
    2*m*(m-1)*((1+(m-2)*p)*Real.log (1/p)+(1+(m-2)*(1-p))*Real.log (1/(1-p))) := by
  let m : ℝ := n+1
  let q := 1-p
  let L := Real.log (1/p)
  let J := Real.log (1/q)
  let U := (L-J)/p^2
  let V := (2*L+(m-2)*J)/p^2
  let X := (J-L)/q^2
  let Y := (2*J+(m-2)*L)/q^2
  let F (k l : ℕ) := p^k*q^l*(U*((k:ℝ)*(k-1)*(k-2))+V*((k:ℝ)*(k-1)))
  let G (k l : ℕ) := p^k*q^l*(X*((l:ℝ)*(l-1)*(l-2))+Y*((l:ℝ)*(l-1)))
  have hpen (i k l : ℕ) (h : (k,l)∈paths a n i) : penalty k l p=F k l+G k l := by
    have kl : (k:ℝ)+(l:ℝ)=m := by
      dsimp [m]
      exact_mod_cast path_len a n i k l h
    dsimp only [penalty,coef,w,F,G,U,V,X,Y]
    change p^k*q^l*(_/p^2+_/q^2)*((k:ℝ)*L+(l:ℝ)*J)=_
    rw [← kl]
    ring
  have sumid : (∑ i ∈ Finset.range (a n), fold (paths a n i) (fun k l => penalty k l p)) =
      allFold (n+1) F + allFold (n+1) G := by
    calc _ = ∑ i ∈ Finset.range (a n), fold (paths a n i) (fun k l => F k l+G k l) := by
               apply Finset.sum_congr rfl
               intro i _
               exact fold_congr _ _ _ (fun z hz => hpen i z.1 z.2 hz)
         _ = _ := by simp only [fold_add,Finset.sum_add_distrib,aggregate a inc start n]
  have pq : p+q=1 := by dsimp [q]; ring
  have T := combo (n+1) p q U V pq
  have R := combo (n+1) q p X Y (by linarith)
  have alt : G = fun k l : ℕ => q^l*p^k*(X*((l:ℝ)*(l-1)*(l-2))+Y*((l:ℝ)*(l-1))) := by
    funext k l; dsimp [G]; ring
  have g : allFold (n+1) G = X*(m*(m-1)*(m-2)*q^3)+Y*(m*(m-1)*q^2) := by
    rw [alt,allFold_swap (n+1) (fun k l => q^k*p^l*(X*((k:ℝ)*(k-1)*(k-2))+Y*((k:ℝ)*(k-1))))]
    simpa only [Nat.cast_add,Nat.cast_one,m] using R
  have f : allFold (n+1) F = U*(m*(m-1)*(m-2)*p^3)+V*(m*(m-1)*p^2) := by
    simpa only [F,Nat.cast_add,Nat.cast_one,m] using T
  rw [sumid,f,g]
  change _ = 2*m*(m-1)*((1+(m-2)*p)*L+(1+(m-2)*q)*J)
  dsimp only [U,V,X,Y]
  have pp := hp.1
  have qq : 0<q := sub_pos.mpr hp.2
  field_simp [pp.ne',qq.ne']
  dsimp [q]
  ring

lemma adverse (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0=2) (n : ℕ) {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    -(∑ i ∈ Finset.range (a n), deriv (deriv (fun x => mass a x n i)) p * Real.log (mass a p n i)) ≤
    let m := (n:ℝ)+1
    2*m*(m-1)*((1+(m-2)*p)*Real.log (1/p)+(1+(m-2)*(1-p))*Real.log (1/(1-p))) := by
  rw [← total a inc start n hp,← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum (fun i hi => bin_bound a inc start n i (Finset.mem_range.mp hi) hp)
end SolverBTotalBudget

open scoped BigOperators Topology
open OMA.S_mo_514729 Set
namespace SolverBReflection
lemma mass_symm (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0=2) (n i : ℕ) (hi : i<a n) (p : ℝ) :
    mass a p n i=mass a (1-p) n (a n-1-i) := by
  induction n generalizing i with
  | zero =>
    have : i=0 ∨ i=1 := by omega
    rcases this with rfl|rfl <;> simp [mass,start]
  | succ n ih =>
    change i<a (n+1) at hi
    let u := a n
    let t := a (n+1)
    let d := t-u
    let j := t-1-i
    have ut : u<t := inc (Nat.lt_succ_self n)
    have bs := inc.monotone (Nat.zero_le n)
    have u0 : 0<u := by dsimp [u]; omega
    have jt : j<t := by dsimp [j]; omega
    have it : i<t := hi
    have h1 : j<u ↔ d ≤ i := by dsimp [j,d]; omega
    have h2 : d ≤ j ↔ i<u := by dsimp [j,d]; omega
    change p*(if i<u then mass a p n i else 0)+(1-p)*(if d ≤ i ∧ i<t then mass a p n (i-d) else 0) =
      (1-p)*(if j<u then mass a (1-p) n j else 0)+(1-(1-p))*(if d ≤ j ∧ j<t then mass a (1-p) n (j-d) else 0)
    simp only [it,jt,and_true,h1,h2,sub_sub_cancel]
    by_cases left : i<u <;> by_cases right : d ≤ i
    · have A := ih i left
      have pr : i-d<u := by dsimp [d]; omega
      have B := ih (i-d) pr
      have x : u-1-i=j-d := by dsimp [j,d]; omega
      have y : u-1-(i-d)=j := by dsimp [j,d]; omega
      change mass a p n i=mass a (1-p) n (u-1-i) at A
      change mass a p n (i-d)=mass a (1-p) n (u-1-(i-d)) at B
      simp [left,right,A,B,x,y,add_comm]
    · have A := ih i left
      have x : u-1-i=j-d := by dsimp [j,d]; omega
      change mass a p n i=mass a (1-p) n (u-1-i) at A
      simp [left,right,A,x]
    · have pr : i-d<u := by dsimp [d]; omega
      have B := ih (i-d) pr
      have y : u-1-(i-d)=j := by dsimp [j,d]; omega
      change mass a p n (i-d)=mass a (1-p) n (u-1-(i-d)) at B
      simp [left,right,B,y]
    · simp [left,right]

lemma entropy_symm (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0=2) (n : ℕ) (p : ℝ) :
    entropy a n p=entropy a n (1-p) := by
  unfold entropy
  congr 1
  calc _ = ∑ i ∈ Finset.range (a n), mass a (1-p) n (a n-1-i) * Real.log (mass a (1-p) n (a n-1-i)) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [mass_symm a inc start n i (Finset.mem_range.mp hi) p]
       _ = _ := Finset.sum_range_reflect (fun i => mass a (1-p) n i * Real.log (mass a (1-p) n i)) (a n)
lemma second_symm (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0=2) (n : ℕ)
    {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    deriv (deriv (entropy a n)) p = deriv (deriv (entropy a n)) (1-p) := by
  let H := entropy a n
  have first (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) : deriv H x = -deriv H (1-x) := by
    have hy : 1-x∈Ioo (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have ds := ((EntropyRegular.smooth_entropy_at a n 2 hy).differentiableAt (by decide)).hasDerivAt
    have c := ds.comp x ((hasDerivAt_id' x).const_sub 1)
    have eqn : H = fun t => H (1-t) := funext (entropy_symm a inc start n)
    change HasDerivAt (fun t => H (1-t)) (deriv H (1-x)*(-1)) x at c
    rw [← eqn] at c
    simpa using c.deriv
  have hy : 1-p∈Ioo (0:ℝ) 1 := ⟨by linarith [hp.2],by linarith [hp.1]⟩
  have dh := ((EntropyRegular.smooth_entropy_at a n 2 hy).derivWithin (m:=1) (by norm_num)).differentiableAt_one.hasDerivAt
  have c := (dh.comp p ((hasDerivAt_id' p).const_sub 1)).neg
  have ev : deriv H =ᶠ[𝓝 p] fun x => -deriv H (1-x) := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with x hx using first x hx
  change deriv (deriv H) p=deriv (deriv H) (1-p)
  rw [ev.deriv_eq]
  change HasDerivAt (fun x : ℝ => -deriv H (1-x)) (-(deriv (deriv H) (1-p)*(-1))) p at c
  rw [show -(deriv (deriv H) (1-p)*(-1)) = deriv (deriv H) (1-p) by ring] at c
  exact c.deriv
end SolverBReflection

open scoped BigOperators
open Set OMA.S_mo_514729
namespace SolverBEdge
lemma low_curvature (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0=2) (n : ℕ) {p : ℝ} (hp : p∈Ioo (0:ℝ) 1)
    (small : p ≤ 1/(10*((n+1:ℕ):ℝ)*Real.log (2*((n+1:ℕ):ℝ)))) :
    deriv (deriv (entropy a n)) p < 0 := by
  let m : ℝ := (n:ℝ)+1
  let A := ∑ i ∈ Finset.range (a n), deriv (deriv (fun x => mass a x n i)) p * Real.log (mass a p n i)
  let I := ∑ i ∈ Finset.range (a n), (deriv (fun x => mass a x n i) p)^2/mass a p n i
  have mm : 0 < m := by dsimp [m]; positivity
  have pp := hp.1
  have qq := sub_pos.mpr hp.2
  have hA := SolverBTotalBudget.adverse a inc start n hp
  change -A ≤ 2*m*(m-1)*((1+(m-2)*p)*Real.log (1/p)+(1+(m-2)*(1-p))*Real.log (1/(1-p))) at hA
  have hI := fisher_bound a inc start n hp
  change m*(1-p)^(2*n)/p ≤ I at hI
  have sumpos : 0 < A+I := by
    by_cases hn : n=0
    · subst n
      simp only [m,Nat.cast_zero,zero_add,sub_self,mul_zero,zero_mul] at hA
      have fi : 0 < I := lt_of_lt_of_le (by positivity) hI
      linarith
    · have m2 : 2 ≤ m := by
        have : 1≤n := Nat.one_le_iff_ne_zero.mpr hn
        dsimp [m]
        exact_mod_cast (show 2≤n+1 by omega)
      have S : p≤1/(10*m*Real.log (2*m)) := by simpa only [m,Nat.cast_add,Nat.cast_one] using small
      obtain ⟨mp,_,_,_⟩ := bias_constants m2 pp S
      have C := adverse_score m2 pp S
      have fac : 0 < p/m := div_pos pp mm
      have a' := (mul_le_mul_of_nonneg_left hA fac.le).trans C
      have powlow := one_add_mul_le_pow (a := -p) (by linarith [hp.2]) (2*n)
      have pow : (4:ℝ)/5 ≤ (1-p)^(2*n) := by
        simp only [Nat.cast_mul,Nat.cast_ofNat,← sub_eq_add_neg] at powlow
        dsimp [m] at mp
        nlinarith
      have i' : (4:ℝ)/5 ≤ (p/m)*I := by
        calc (4:ℝ)/5 ≤ (1-p)^(2*n) := pow
             _ = (p/m)*(m*(1-p)^(2*n)/p) := by field_simp
             _ ≤ _ := mul_le_mul_of_nonneg_left hI fac.le
      have good : 0 < (p/m)*(A+I) := by linarith
      exact pos_of_mul_pos_right good fac.le
  rw [EntropyMass.fisher_identity a inc start n hp]
  change -(∑ i ∈ Finset.range (a n), (deriv (deriv (fun x => mass a x n i)) p * Real.log (mass a p n i) +
    (deriv (fun x => mass a x n i) p)^2/mass a p n i)) < 0
  rw [Finset.sum_add_distrib]
  exact neg_neg_of_pos sumpos
end SolverBEdge

theorem OMA.solution : OMA.R_mo_514729_R1.H1 := by
  intro a inc start n p hp h
  let m : ℝ := ((n+1:ℕ):ℝ)
  have mm : 0 < m := by dsimp [m]; positivity
  have one : 1 ≤ m := by dsimp [m]; norm_cast; omega
  have L : 0 < Real.log (2*m) := Real.log_pos (by linarith)
  have bound : 1/(32*m*Real.log (2*m)) ≤ 1/(10*m*Real.log (2*m)) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_pos mm L]
  have curv : deriv (deriv (entropy a n)) p < 0 := by
    rcases h with low|high
    · exact SolverBEdge.low_curvature a inc start n hp (low.trans bound)
    · have hq : 1-p∈Ioo (0:ℝ) 1 := ⟨by linarith [hp.2],by linarith [hp.1]⟩
      change 1-1/(32*m*Real.log (2*m)) ≤ p at high
      have close : 1-p ≤ 1/(10*m*Real.log (2*m)) := by linarith
      rw [SolverBReflection.second_symm a inc start n hp]
      exact SolverBEdge.low_curvature a inc start n hq close
  rw [EntropyMass.fisher_identity a inc start n hp] at curv
  exact neg_lt_zero.mp curv
