import OMAStatements.S_arxiv_2402_00648

open Polynomial Filter
open scoped Polynomial BigOperators

namespace MobiusStudy

noncomputable section

def bracket {R : Type*} [CommRing R] (k : R) (P Q : R[X]) : R[X] :=
  C k * (P.derivative * Q) - P * Q.derivative

def clean (P : ℂ[X]) : Prop := ∀ z : ℂ, P.eval z = 0 → P.derivative.eval z ≠ 0

def apart (P Q : ℂ[X]) : Prop := ∀ z : ℂ, P.eval z = 0 → Q.eval z ≠ 0

theorem bracket_bound {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (k : ℂ) {P Q : ℂ[X]}
    (hp : P.natDegree ≤ r) (hq : Q.natDegree ≤ s) :
    (bracket k P Q).natDegree ≤ r+s-1 := by
  have h1 : (C k * (P.derivative * Q)).natDegree ≤ (C k).natDegree + (P.derivative * Q).natDegree := natDegree_mul_le
  have h2 : (P.derivative * Q).natDegree ≤ P.derivative.natDegree + Q.natDegree := natDegree_mul_le
  have h3 : (P * Q.derivative).natDegree ≤ P.natDegree + Q.derivative.natDegree := natDegree_mul_le
  simp only [natDegree_C,natDegree_derivative,zero_add] at h1 h2 h3
  unfold bracket
  exact (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))

theorem bracket_top {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (k : ℂ) {P Q : ℂ[X]}
    (hp : P.natDegree ≤ r) (hq : Q.natDegree ≤ s) :
    (bracket k P Q).coeff (r+s-1) = P.coeff r * Q.coeff s * (k * (r:ℂ) - (s:ℂ)) := by
  have dp : P.derivative.natDegree ≤ r-1 := by rw [natDegree_derivative]; omega
  have dq : Q.derivative.natDegree ≤ s-1 := by rw [natDegree_derivative]; omega
  have e1 := coeff_mul_add_eq_of_natDegree_le dp hq
  have e2 := coeff_mul_add_eq_of_natDegree_le hp dq
  rw [show r-1+s=r+s-1 by omega] at e1
  rw [show r+(s-1)=r+s-1 by omega] at e2
  simp only [bracket,coeff_sub,coeff_C_mul,e1,e2,coeff_derivative]
  rw [show r-1+1=r by omega,show s-1+1=s by omega]
  have cr : ((r-1:ℕ):ℂ)+1=r := by exact_mod_cast (show r-1+1=r by omega)
  have cs : ((s-1:ℕ):ℂ)+1=s := by exact_mod_cast (show s-1+1=s by omega)
  rw [cr,cs]
  ring

theorem bracket_degree {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {k : ℂ} {P Q : ℂ[X]}
    (hp : P.natDegree = r) (hq : Q.natDegree = s) (h : k*(r:ℂ) ≠ (s:ℂ)) :
    (bracket k P Q).natDegree = r+s-1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (bracket_bound hr hs k hp.le hq.le)
  rw [bracket_top hr hs k hp.le hq.le,← hp,← hq,coeff_natDegree,coeff_natDegree]
  apply mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr ?_) (leadingCoeff_ne_zero.mpr ?_))
  · simpa [hp,hq] using sub_ne_zero.mpr h
  · intro he; simp [he] at hp; omega
  · intro he; simp [he] at hq; omega

theorem bracket_cancel {m : ℕ} (hm : 2 ≤ m) {P Q : ℂ[X]} (hp : P.natDegree ≤ m)
    (hq : Q.natDegree ≤ 2*m) : (bracket 2 P Q).natDegree ≤ 3*m-2 := by
  have h := bracket_bound (show 0 < m by omega) (show 0 < 2*m by omega) (2:ℂ) hp hq
  have ht := bracket_top (show 0 < m by omega) (show 0 < 2*m by omega) (2:ℂ) hp hq
  push_cast at ht
  rw [sub_self,mul_zero] at ht
  by_contra! hn
  have hd : (bracket 2 P Q).natDegree = m+2*m-1 := by omega
  rw [←hd,coeff_natDegree,leadingCoeff_eq_zero] at ht
  simp [ht] at hn

def pencil (P Q : ℂ[X]) (t : ℂ) : ℂ[X] := P + C t * Q

theorem pencil_avoid (P Q : ℂ[X]) (s : Finset ℂ)
    (h : ∀ z ∈ s, Q.eval z = 0 → P.eval z ≠ 0) :
    ∀ᶠ t in cofinite, ∀ z ∈ s, (pencil P Q t).eval z ≠ 0 := by
  classical
  filter_upwards [(s.image fun z => -P.eval z / Q.eval z).eventually_cofinite_notMem] with t ht
  intro z hz he
  simp only [pencil,eval_add,eval_mul,eval_C] at he
  by_cases hq : Q.eval z = 0
  · exact h z hz hq (by simpa [hq] using he)
  · apply ht
    exact Finset.mem_image.mpr ⟨z,hz,(eq_div_iff hq).mpr (by linear_combination he) |>.symm⟩

theorem pencil_clean (P Q : ℂ[X]) (hap : apart Q P) (hw : bracket 1 P Q ≠ 0) :
    ∀ᶠ t in cofinite, clean (pencil P Q t) := by
  classical
  filter_upwards [pencil_avoid P Q (bracket 1 P Q).roots.toFinset (fun z _ => hap z)]
    with t ht
  intro z he he'
  apply ht z _ he
  rw [Multiset.mem_toFinset,mem_roots hw]
  change (bracket 1 P Q).eval z = 0
  simp only [pencil,eval_add,eval_mul,eval_C] at he
  simp only [pencil,derivative_add,derivative_C_mul,eval_add,eval_mul,eval_C] at he'
  simp only [bracket,eval_sub,eval_C,eval_mul,one_mul]
  linear_combination Q.eval z * he' - Q.derivative.eval z * he

theorem constant_clean (P : ℂ[X]) (hd : P.derivative ≠ 0) :
    ∀ᶠ t in cofinite, clean (P + C t) := by
  have h := pencil_clean P 1 (by intro z hz; simp at hz) (by simpa [bracket] using hd)
  simpa [pencil] using h

theorem resultant_test (P Q : ℂ[X]) (hp : P ≠ 0) (m n : ℕ) (hm : P.natDegree = m)
    (hn : Q.natDegree ≤ n) : P.resultant Q m n ≠ 0 ↔ apart P Q := by
  classical
  rw [← hm,resultant_eq_prod_eval P Q n hn (IsAlgClosed.splits _)]
  have hpow : P.leadingCoeff ^ n ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hp)
  rw [mul_ne_zero_iff, and_iff_right hpow, ne_eq, Multiset.prod_eq_zero_iff]
  simp only [Multiset.mem_map,not_exists,not_and]
  constructor
  · intro h z hz
    exact h z ((mem_roots hp).mpr hz)
  · intro h z hz
    exact h z ((mem_roots hp).mp hz)

variable {n : ℕ} {R : Type*} [CommRing R]

def denom (x : Fin n → R) : R[X] := Lagrange.nodal Finset.univ x
def leave (x : Fin n → R) (i : Fin n) : R[X] := Lagrange.nodal (Finset.univ.erase i) x
def col (x : Fin n → R) (i : Fin n) : R[X] := (n : R[X]) * leave x i - (denom x).derivative
def cov (x y : Fin n → R) : R[X] := ∑ i, C (y i) * col x i
def vari (x : Fin n → R) : R[X] := ∑ i, (col x i)^2

theorem denom_eq (x : Fin n → R) (i : Fin n) : denom x = (X - C (x i)) * leave x i :=
  Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ i)

theorem denom_deriv (x : Fin n → R) : (denom x).derivative = ∑ i, leave x i :=
  Lagrange.derivative_nodal

theorem col_sum (x : Fin n → R) : ∑ i, col x i = 0 := by
  simp only [col,Finset.sum_sub_distrib,← Finset.mul_sum,← denom_deriv,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sub_self]

theorem vari_hessian (x : Fin n → R) :
    vari x = (n:R[X])*(((n:R[X])-1)*(denom x).derivative^2 -
        (n:R[X])*denom x*(denom x).derivative.derivative) := by
  let D := denom x
  have hD : D.derivative = ∑ i, leave x i := denom_deriv x
  have hDD : D.derivative.derivative = ∑ i, (leave x i).derivative := by rw [hD,derivative_sum]
  have piece (i : Fin n) : D * (leave x i).derivative =
      D.derivative * leave x i - (leave x i)^2 := by
    have h := denom_eq x i
    change denom x * _ = (denom x).derivative * _ - _
    rw [h,derivative_mul]
    simp only [derivative_sub,derivative_X,derivative_C,sub_zero,one_mul]
    ring
  have rel : D * D.derivative.derivative = D.derivative^2 - ∑ i, (leave x i)^2 := by
    rw [hDD,Finset.mul_sum]
    simp_rw [piece]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,←hD,pow_two]
  have form : vari x = (n:R[X])^2 * (∑ i, (leave x i)^2) - (n:R[X])*D.derivative^2 := by
    unfold vari
    have he (i : Fin n) : (col x i)^2 =
        (n:R[X])^2*(leave x i)^2 - (2*n*D.derivative)* leave x i + D.derivative^2 := by
      unfold col
      dsimp [D]
      ring
    simp_rw [he]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←hD]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  change vari x = (n:R[X])*(((n:R[X])-1)*D.derivative^2 - (n:R[X])*D*D.derivative.derivative)
  rw [form]
  linear_combination (n:R[X])^2 * rel

theorem leave_deg (x : Fin n → ℂ) (i : Fin n) : (leave x i).natDegree = n-1 := by
  simp [leave,Finset.card_erase_of_mem]
theorem leave_monic (x : Fin n → ℂ) (i : Fin n) : (leave x i).Monic := Lagrange.nodal_monic

theorem col_bound (h : 2 ≤ n) (x : Fin n → ℂ) (i : Fin n) :
    (col x i).natDegree ≤ n-2 := by
  have ht (j : Fin n) : (leave x j).coeff (n-1) = 1 := by
    rw [←leave_deg x j,coeff_natDegree]
    exact leave_monic x j
  have hd : (denom x).derivative.natDegree ≤ n-1 := by
    simp [denom,natDegree_derivative]
  have hle : (col x i).natDegree ≤ n-1 := by
    apply (natDegree_sub_le _ _).trans (max_le _ hd)
    calc
      _ ≤ (n:ℂ[X]).natDegree + (leave x i).natDegree := natDegree_mul_le
      _ = n-1 := by simp [leave_deg]
  have hc : (col x i).coeff (n-1) = 0 := by
    simp only [col,show (n:ℂ[X]) = C (n:ℂ) by simp,coeff_sub,coeff_C_mul,
      denom_deriv,finsetSum_coeff,ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,sub_self]
  by_contra! hb
  have hdeg : (col x i).natDegree = n-1 := by omega
  rw [←hdeg,coeff_natDegree,leadingCoeff_eq_zero] at hc
  simp [hc] at hb

theorem cov_bound (h : 2 ≤ n) (x y : Fin n → ℂ) : (cov x y).natDegree ≤ n-2 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (col_bound h x i)

theorem vari_bound (h : 2 ≤ n) (x : Fin n → ℂ) : (vari x).natDegree ≤ 2*(n-2) := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [natDegree_pow]
  have := col_bound h x i
  omega

theorem cov_onto (h : 2 ≤ n) (x : Fin n → ℂ) (hx : Function.Injective x)
    (P : ℂ[X]) (hp : P.natDegree ≤ n-2) : ∃ y : Fin n → ℂ, cov x y = P := by
  classical
  let t (i : Fin n) := P.eval (x i) * Lagrange.nodalWeight Finset.univ x i
  have hcard : P.degree < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact (degree_le_natDegree (p := P)).trans_lt (by exact_mod_cast (show P.natDegree < n by omega))
  have hI := Lagrange.eq_interpolate (s := Finset.univ) hx.injOn hcard
  have hi : P = ∑ i, C (t i) * leave x i := by
    rw [hI] at ⊢
    rw [Lagrange.interpolate_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ i),
      ←Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ i)]
    dsimp [t,leave]
    rw [map_mul]
    ring
  have hs : ∑ i, t i = 0 := by
    have ht (j : Fin n) : (leave x j).coeff (n-1) = 1 := by
      rw [←leave_deg x j,coeff_natDegree]
      exact leave_monic x j
    have := congrArg (fun T : ℂ[X] => T.coeff (n-1)) hi
    simp only [finsetSum_coeff,coeff_C_mul,ht,mul_one] at this
    exact this.symm.trans (coeff_eq_zero_of_natDegree_lt (by omega))
  refine ⟨fun i => t i / n,?_⟩
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn' : (n:ℂ[X]) = C (n:ℂ) := by simp
  have t1 (i : Fin n) : C (t i / n) * col x i =
      C (t i) * leave x i - C (t i / n) * (denom x).derivative := by
    rw [col,mul_sub,hn',←mul_assoc,←map_mul,div_mul_cancel₀ _ hn]
  simp only [cov,t1,Finset.sum_sub_distrib,←hi,←Finset.sum_mul,←map_sum,
    ←Finset.sum_div,hs,zero_div,map_zero,zero_mul,sub_zero]

theorem separable_of_clean {P : ℂ[X]} (hP : clean P) : P.Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ P P.derivative).2
  intro z
  change P.eval z ≠ 0 ∨ P.derivative.eval z ≠ 0
  exact or_iff_not_imp_left.2 fun h => hP z (not_ne_iff.mp h)

theorem root_count {P : ℂ[X]} (hP : clean P) :
    P.roots.toFinset.card = P.natDegree := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots (separable_of_clean hP))]
  exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm

noncomputable def rootEquiv {P : ℂ[X]} {k : ℕ} (hC : clean P) (hne : P ≠ 0)
    (hd : P.natDegree = k) : {z : ℂ // P.eval z = 0} ≃ Fin k :=
  (Equiv.subtypeEquivRight (fun z => by
    change P.eval z = 0 ↔ z ∈ P.roots.toFinset
    rw [Multiset.mem_toFinset,mem_roots hne]; rfl)).trans
      (Finset.equivFinOfCardEq ((root_count hC).trans hd))

theorem enumerate_nodes {P : ℂ[X]} {k : ℕ} (hC : clean P) (hM : P.Monic)
    (hd : P.natDegree = k) : ∃ x : Fin k → ℂ, Function.Injective x ∧ denom x = P := by
  classical
  let e : Fin k ≃ P.roots.toFinset := (Finset.equivFinOfCardEq ((root_count hC).trans hd)).symm
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  unfold denom Lagrange.nodal
  calc
    _ = ∏ r : P.roots.toFinset, (X - C (r : ℂ)) := e.prod_comp _
    _ = ∏ r ∈ P.roots.toFinset, (X - C r) := Finset.prod_coe_sort P.roots.toFinset (fun r : ℂ => X - C r)
    _ = (P.roots.map (X - C ·)).prod := by
      change (P.roots.toFinset.val.map (X - C ·)).prod = _
      rw [Multiset.toFinset_val,(nodup_roots (separable_of_clean hC)).dedup]
    _ = P := ((IsAlgClosed.splits P).eq_prod_roots_of_monic hM).symm

theorem degree_positive_ne {P : ℂ[X]} (h : 0 < P.natDegree) : P ≠ 0 := by
  rintro rfl
  simp at h

theorem clean_scale {P : ℂ[X]} {c : ℂ} (hc : c ≠ 0) (h : clean P) :
    clean (C c * P) := by
  intro z hz
  simp only [eval_mul,eval_C,mul_eq_zero] at hz
  simpa only [derivative_C_mul,eval_mul,eval_C] using mul_ne_zero hc (h z (hz.resolve_left hc))

def powers (k : ℕ) : ℂ[X] := X^k + (X - C 1)^k
def pairProd (k : ℕ) : ℂ[X] := X^k * (X - C 1)^k

theorem shifted_degree (k : ℕ) : ((X - C (1:ℂ))^k).natDegree = k := by
  rw [natDegree_pow,natDegree_X_sub_C,Nat.mul_one]

theorem powers_coeff (k : ℕ) : (powers k).coeff k = 2 := by
  have hs := ((monic_X_sub_C (1:ℂ)).pow k).coeff_natDegree
  rw [shifted_degree] at hs
  rw [powers,coeff_add,coeff_X_pow_self,hs]
  norm_num

theorem powers_degree (k : ℕ) : (powers k).natDegree = k := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact (natDegree_add_le _ _).trans (by rw [natDegree_X_pow,shifted_degree,max_self])
  · rw [powers_coeff]
    norm_num

theorem pair_degree (k : ℕ) : (pairProd k).natDegree = 2*k := by
  rw [pairProd,natDegree_mul (pow_ne_zero _ X_ne_zero)
    (pow_ne_zero _ (monic_X_sub_C (1:ℂ)).ne_zero),natDegree_X_pow,shifted_degree]
  omega

theorem powers_deriv (k : ℕ) :
    (powers (k+1)).derivative = C ((k:ℂ)+1) * powers k := by
  simp only [powers,derivative_add,derivative_X_pow,derivative_X_sub_C_pow,
    Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_add]

theorem pair_identity (k : ℕ) :
    (powers (k+1))^2 - powers (k+2) * powers k = -pairProd k := by
  unfold powers pairProd
  simp only [map_one,pow_succ]
  ring

theorem pair_apart {k : ℕ} (hk : 0 < k) : apart (powers k) (pairProd k) := by
  intro z hz he
  simp only [pairProd,eval_mul,eval_pow,eval_X,eval_sub,eval_C,mul_eq_zero,
    pow_eq_zero_iff (by omega : k ≠ 0)] at he
  rcases he with he | he
  · subst z
    simp [powers,zero_pow (by omega : k ≠ 0)] at hz
  · have := sub_eq_zero.mp he
    subst z
    simp [powers,zero_pow (by omega : k ≠ 0)] at hz

def nodePoly (k : ℕ) (t : ℂ) : ℂ[X] := C (1/2:ℂ) * (powers (k+2) + C t)

theorem node_monic (k : ℕ) (t : ℂ) : (nodePoly k t).Monic := by
  change (nodePoly k t).coeff (nodePoly k t).natDegree = 1
  rw [nodePoly,natDegree_C_mul (by norm_num : (1/2:ℂ) ≠ 0),
    natDegree_add_C,powers_degree,coeff_C_mul,coeff_add,powers_coeff,
    coeff_C_of_ne_zero (by omega : k+2 ≠ 0)]
  norm_num

theorem node_hessian {k : ℕ} {t : ℂ} {x : Fin (k+2) → ℂ} (hx : denom x = nodePoly k t) :
    vari x = C (-((k:ℂ)+2)^3*((k:ℂ)+1)/4) * pencil (pairProd k) (powers k) t := by
  have h1 : (nodePoly k t).derivative =
      C ((1/2:ℂ)*((k:ℂ)+2)) * powers (k+1) := by
    rw [nodePoly,derivative_C_mul,derivative_add,derivative_C,add_zero,
      powers_deriv (k+1),←mul_assoc,←map_mul]
    push_cast
    ring_nf
  have h2 : (nodePoly k t).derivative.derivative =
      C ((1/2:ℂ)*((k:ℂ)+2)*((k:ℂ)+1)) * powers k := by
    rw [h1,derivative_C_mul,powers_deriv,←mul_assoc,←map_mul]
  have ident := pair_identity k
  rw [vari_hessian,hx,h2,h1,nodePoly,pencil]
  push_cast
  have nc : (k : ℂ[X]) = C (k:ℂ) := by simp
  rw [nc]
  have coeffRel : C (-((k:ℂ)+2)^3*((k:ℂ)+1)/4) =
      -(C ((k:ℂ)+2))^3 * C ((k:ℂ)+1) * C (1/2:ℂ)^2 := by
    rw [←map_pow,←map_neg,←map_mul,←map_pow,←map_mul]
    congr 1
    ring
  rw [coeffRel]
  simp only [map_mul,map_add,map_one,map_ofNat]
  linear_combination C (1/2:ℂ)^2 * (C (k:ℂ)+2)^3 * (C (k:ℂ)+1) * ident

theorem good_nodes (k : ℕ) (hk : 2 ≤ k) :
    ∃ x : Fin (k+2) → ℂ, Function.Injective x ∧ clean (vari x) ∧ (vari x).natDegree = 2*k := by
  have hp : 0 < k := by omega
  have hne : bracket 1 (pairProd k) (powers k) ≠ 0 := by
    have hd := bracket_degree (show 0 < 2*k by omega) hp (pair_degree k) (powers_degree k)
      (k := (1:ℂ)) (by rw [one_mul]; exact_mod_cast (show 2*k ≠ k by omega))
    exact degree_positive_ne (by rw [hd]; omega)
  have hdn : (powers (k+2)).derivative ≠ 0 := degree_positive_ne (by
    rw [natDegree_derivative,powers_degree]; omega)
  obtain ⟨t, h1, h2⟩ := ((pencil_clean (pairProd k) (powers k) (pair_apart hp) hne).and
    (constant_clean (powers (k+2)) hdn)).exists
  have hdc : clean (nodePoly k t) := clean_scale (by norm_num) h2
  have hdd : (nodePoly k t).natDegree = k+2 := by
    rw [nodePoly,natDegree_C_mul (by norm_num : (1/2:ℂ) ≠ 0),natDegree_add_C,powers_degree]
  obtain ⟨x,hi,hx⟩ := enumerate_nodes hdc (node_monic k t) hdd
  have hc : -((k:ℂ)+2)^3*((k:ℂ)+1)/4 ≠ 0 := by
    have hk1 : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
    have hk2 : (k:ℂ)+2 ≠ 0 := by exact_mod_cast (show k+2 ≠ 0 by omega)
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hk2)) hk1) (by norm_num)
  refine ⟨x,hi,?_,?_⟩
  · rw [node_hessian hx]
    exact clean_scale hc h1
  · rw [node_hessian hx,natDegree_C_mul hc,pencil,natDegree_add_eq_left_of_natDegree_lt,pair_degree]
    have := natDegree_C_mul_le t (powers k)
    rw [powers_degree] at this
    rw [pair_degree]
    omega

theorem response_witness {k : ℕ} (hk : 2 ≤ k) (V : ℂ[X])
    (hv : clean V) (hd : V.natDegree = 2*k) (nodes : Finset ℂ) :
    ∃ U : ℂ[X], U.natDegree ≤ k ∧ (bracket 2 U V).natDegree = 3*k-2 ∧
      clean (bracket 2 U V) ∧ apart (bracket 2 U V) U ∧ apart (bracket 2 U V) V ∧
      ∀ z ∈ nodes, (bracket 2 U V).eval z ≠ 0 := by
  classical
  have hvp : V.derivative ≠ 0 := degree_positive_ne (by rw [natDegree_derivative,hd]; omega)
  have hvn : V ≠ 0 := degree_positive_ne (by rw [hd]; omega)
  obtain ⟨s,hs⟩ := V.derivative.roots.toFinset.eventually_cofinite_notMem.exists
  have hsv : V.derivative.eval s ≠ 0 := by simpa [mem_roots hvp,IsRoot] using hs
  let B : ℂ[X] := (X-C s)^(k-1)
  have hb : B.natDegree = k-1 := by simp [B,natDegree_pow]
  have hbval (z : ℂ) (hz : z ≠ s) : B.derivative.eval z ≠ 0 := by
    have hc : ((k-1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show k-1 ≠ 0 by omega)
    simp only [B,derivative_X_sub_C_pow,eval_mul,eval_C,eval_pow,eval_sub,eval_X]
    exact mul_ne_zero hc (pow_ne_zero _ (sub_ne_zero.mpr hz))
  let H := bracket 2 B V
  let Q := -V.derivative
  have hh : H.natDegree = 3*k-2 := by
    have e := bracket_degree (show 0 < k-1 by omega) (show 0 < 2*k by omega) hb hd
      (k := (2:ℂ)) (by exact_mod_cast (show 2*(k-1) ≠ 2*k by omega))
    simpa only [show k-1+2*k-1 = 3*k-2 by omega] using e
  have hq : Q.natDegree = 2*k-1 := by simp [Q,natDegree_derivative,hd]
  have ha : apart Q H := by
    intro z hz
    have hzv : V.derivative.eval z = 0 := by simpa [Q] using hz
    have hzv' : V.eval z ≠ 0 := fun e => hv z e hzv
    have hzs : z ≠ s := by rintro rfl; exact hsv hzv
    simpa [H,bracket,hzv] using mul_ne_zero (by norm_num : (2:ℂ) ≠ 0)
      (mul_ne_zero (hbval z hzs) hzv')
  have hhq : bracket 1 H Q ≠ 0 := by
    have ht := bracket_degree (show 0 < 3*k-2 by omega) (show 0 < 2*k-1 by omega) hh hq
      (k := (1:ℂ)) (by rw [one_mul]; exact_mod_cast (show 3*k-2 ≠ 2*k-1 by omega))
    exact degree_positive_ne (by rw [ht]; omega)
  obtain ⟨w, ⟨⟨hwc,hwn⟩,hwv⟩,hws⟩ := (((pencil_clean H Q ha hhq).and
    (pencil_avoid H Q nodes (fun z _ => ha z))).and
    (pencil_avoid B 1 V.roots.toFinset (by simp))).and
    (({(0:ℂ)} : Finset ℂ).eventually_cofinite_notMem) |>.exists
  let U := B + C w
  have hu (z : ℂ) (hz : V.eval z = 0) : U.eval z ≠ 0 := by
    simpa [pencil,U] using hwv z (Multiset.mem_toFinset.mpr ((mem_roots hvn).mpr hz))
  have huz (z : ℂ) (hz : U.eval z = 0) : U.derivative.eval z ≠ 0 := by
    have hzs : z ≠ s := by
      rintro rfl
      have hw : w ≠ 0 := by simpa using hws
      apply hw
      simpa [U,B,zero_pow (show k-1 ≠ 0 by omega)] using hz
    simpa [U] using hbval z hzs
  have form : bracket 2 U V = pencil H Q w := by
    simp only [bracket,H,Q,pencil,U,derivative_add,derivative_C,add_zero]
    ring
  refine ⟨U,?_,?_,by simpa only [form] using hwc,?_,?_,by simpa only [form] using hwn⟩
  · rw [show U = B+C w by rfl,natDegree_add_C,hb]; omega
  · rw [form,pencil,natDegree_add_eq_left_of_natDegree_lt,hh]
    exact (natDegree_C_mul_le w Q).trans_lt (by rw [hq,hh]; omega)
  · intro z hw e
    have hv' : V.eval z ≠ 0 := by intro h; exact hu z h e
    simp only [bracket,eval_sub,eval_mul,eval_C,e,zero_mul,sub_zero] at hw
    exact (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (mul_ne_zero (huz z e) hv')) hw
  · intro z hw e
    simp only [bracket,eval_sub,eval_mul,eval_C,e,mul_zero,zero_sub,neg_eq_zero] at hw
    exact mul_ne_zero (hu z e) (hv z e) hw

theorem whole_witness {n : ℕ} (hn : 4 ≤ n) :
    ∃ x y : Fin n → ℂ, (bracket 2 (cov x y) (vari x)).natDegree = 3*n-8 ∧
      apart (bracket 2 (cov x y) (vari x))
        ((bracket 2 (cov x y) (vari x)).derivative * cov x y * vari x * denom x) := by
  classical
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  have hk : 2 ≤ k := by omega
  obtain ⟨x,hi,hv,hd⟩ := good_nodes k hk
  obtain ⟨U,hu,hw,hc,hU,hV,hnodes⟩ := response_witness hk (vari x) hv hd (Finset.univ.image x)
  obtain ⟨y,hy⟩ := cov_onto (by omega) x hi U (by simpa using hu)
  refine ⟨x,y,?_,?_⟩
  · rw [hy,hw]; omega
  · rw [hy]
    intro z hz
    simp only [eval_mul]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (hc z hz) (hU z hz)) (hV z hz)) ?_
    simp only [denom,Lagrange.eval_nodal,Finset.prod_ne_zero_iff]
    intro i _
    apply sub_ne_zero.mpr
    rintro rfl
    exact hnodes _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hz

def stationary {n : ℕ} {R : Type*} [CommRing R] (x y : Fin n → R) : R[X] :=
  bracket 2 (cov x y) (vari x)

def obstruction {n : ℕ} {R : Type*} [CommRing R] (x y : Fin n → R) : R[X] :=
  (stationary x y).derivative * cov x y * vari x * denom x

def certificate {n : ℕ} {R : Type*} [CommRing R] (x y : Fin n → R) : R :=
  (stationary x y).coeff (3*n-8) * (stationary x y).resultant (obstruction x y) (3*n-8) (10*n)

def moment {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) (j : ℕ) : R :=
  ∑ i, x i ^ j

def mixed {n : ℕ} {R : Type*} [CommRing R] (x y : Fin n → R) (j : ℕ) : R :=
  ∑ i, y i * x i ^ j

def affineTest {n : ℕ} {R : Type*} [CommRing R] (x y : Fin n → R) : R :=
  ((n:R)*moment x 2 - (moment x 1)^2)*mixed x y 2 +
    (moment x 1*moment x 2 - (n:R)*moment x 3)*mixed x y 1 +
    (moment x 1*moment x 3 - (moment x 2)^2)*mixed x y 0

theorem affineTest_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x y : Fin n → R) :
    f (affineTest x y) = affineTest (f ∘ x) (f ∘ y) := by
  simp [affineTest,moment,mixed,Function.comp_def]

theorem affineTest_witness {n : ℕ} (h : 4 ≤ n) : ∃ x y : Fin n → ℝ, affineTest x y ≠ 0 := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  let x : Fin (k+2) → ℝ := Fin.cons 1 (Fin.cons (-1) (fun _ => 0))
  refine ⟨x,fun i => x i ^ 2,?_⟩
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  simp [affineTest,moment,mixed,x,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  <;> nlinarith

theorem stationary_bound {n : ℕ} (h : 4 ≤ n) (x y : Fin n → ℂ) :
    (stationary x y).natDegree ≤ 3*n-8 := by
  have hb := bracket_cancel (show 2 ≤ n-2 by omega) (cov_bound (by omega) x y)
    (vari_bound (by omega) x)
  simpa only [stationary,show 3*(n-2)-2=3*n-8 by omega] using hb

theorem obstruction_bound {n : ℕ} (h : 4 ≤ n) (x y : Fin n → ℂ) :
    (obstruction x y).natDegree ≤ 10*n := by
  have hd : (denom x).natDegree = n := by simp [denom]
  have h1 := stationary_bound h x y
  have h2 := cov_bound (by omega : 2 ≤ n) x y
  have h3 := vari_bound (by omega : 2 ≤ n) x
  have h4 : ((stationary x y).derivative * cov x y).natDegree ≤
      (stationary x y).derivative.natDegree + (cov x y).natDegree := natDegree_mul_le
  have h5 : ((stationary x y).derivative * cov x y * vari x).natDegree ≤
      ((stationary x y).derivative * cov x y).natDegree + (vari x).natDegree := natDegree_mul_le
  have h6 : (obstruction x y).natDegree ≤
      ((stationary x y).derivative * cov x y * vari x).natDegree + (denom x).natDegree := natDegree_mul_le
  rw [natDegree_derivative] at h4
  omega

theorem certificate_iff {n : ℕ} (h : 4 ≤ n) (x y : Fin n → ℂ) :
    certificate x y ≠ 0 ↔ (stationary x y).natDegree = 3*n-8 ∧
      apart (stationary x y) (obstruction x y) := by
  rw [certificate,mul_ne_zero_iff]
  have hb := stationary_bound h x y
  have ht := obstruction_bound h x y
  constructor
  · rintro ⟨hc,hr⟩
    have hd := natDegree_eq_of_le_of_coeff_ne_zero hb hc
    have hp := degree_positive_ne (P := stationary x y) (by rw [hd]; omega)
    exact ⟨hd,(resultant_test _ _ hp _ _ hd ht).mp hr⟩
  · rintro ⟨hd,ha⟩
    have hp := degree_positive_ne (P := stationary x y) (by rw [hd]; omega)
    exact ⟨by rw [←hd,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp,
      (resultant_test _ _ hp _ _ hd ht).mpr ha⟩

theorem certificate_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x y : Fin n → R) :
    f (certificate x y) = certificate (f ∘ x) (f ∘ y) := by
  have hw : (stationary x y).map f = stationary (f ∘ x) (f ∘ y) := by
    simp only [stationary,bracket,vari,cov,col,denom,leave,Lagrange.nodal,
      ←derivative_map,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_sum,Polynomial.map_prod,
      Polynomial.map_pow,Polynomial.map_natCast,Polynomial.map_ofNat,map_C,map_X,map_ofNat,Function.comp_apply]
  have ho : (obstruction x y).map f = obstruction (f ∘ x) (f ∘ y) := by
    simp only [obstruction,Polynomial.map_mul,←derivative_map,hw,cov,vari,col,denom,leave,
      Lagrange.nodal,Polynomial.map_sum,Polynomial.map_sub,Polynomial.map_natCast,Polynomial.map_prod,
      map_C,map_X,Polynomial.map_pow,Function.comp_apply]
  unfold certificate
  rw [map_mul,←coeff_map,←resultant_map_map,hw,ho]

def varX (n : ℕ) (i : Fin n) : MvPolynomial (Fin n ⊕ Fin n) ℝ := MvPolynomial.X (Sum.inl i)
def varY (n : ℕ) (i : Fin n) : MvPolynomial (Fin n ⊕ Fin n) ℝ := MvPolynomial.X (Sum.inr i)

theorem cert_data {n : ℕ} (hn : 4 ≤ n) :
    ∃ p : MvPolynomial (Fin n ⊕ Fin n) ℝ, p ≠ 0 ∧
      ∀ X y : Fin n → ℝ, p.eval (Sum.elim X y) ≠ 0 →
        let x' := fun i => (X i : ℂ)
        let y' := fun i => (y i : ℂ)
        (stationary x' y').natDegree = 3*n-8 ∧ apart (stationary x' y') (obstruction x' y') ∧
          affineTest x' y' ≠ 0 := by
  classical
  let P := certificate (varX n) (varY n)
  let A := affineTest (varX n) (varY n)
  have hp : P ≠ 0 := by
    obtain ⟨x,y,hw,ha⟩ := whole_witness hn
    let f := MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) (Sum.elim x y)
    have e := certificate_map f (varX n) (varY n)
    change f P = _ at e
    have ex : f ∘ varX n = x := by funext i; simp [f,varX]
    have ey : f ∘ varY n = y := by funext i; simp [f,varY]
    rw [ex,ey] at e
    intro hz
    exact ((certificate_iff hn x y).mpr ⟨hw,ha⟩) (e.symm.trans (hz ▸ map_zero f))
  have hA : A ≠ 0 := by
    obtain ⟨x,y,ha⟩ := affineTest_witness hn
    let f := MvPolynomial.eval (Sum.elim x y)
    have e := affineTest_map f (varX n) (varY n)
    change f A = _ at e
    have ex : f ∘ varX n = x := by funext i; simp [f,varX]
    have ey : f ∘ varY n = y := by funext i; simp [f,varY]
    rw [ex,ey] at e
    intro hz
    exact ha (e.symm.trans (hz ▸ map_zero f))
  refine ⟨P*A,mul_ne_zero hp hA,?_⟩
  intro X y h
  dsimp only
  let f := (algebraMap ℝ ℂ).comp (MvPolynomial.eval (Sum.elim X y))
  have ex : f ∘ varX n = fun i => (X i : ℂ) := by funext i; simp [f,varX]
  have ey : f ∘ varY n = fun i => (y i : ℂ) := by funext i; simp [f,varY]
  have hf : f (P*A) ≠ 0 := by
    change ((MvPolynomial.eval (Sum.elim X y) (P*A) : ℝ) : ℂ) ≠ 0
    exact_mod_cast h
  rw [map_mul,mul_ne_zero_iff] at hf
  obtain ⟨hc,ha⟩ := hf
  change f (certificate (varX n) (varY n)) ≠ 0 at hc
  change f (affineTest (varX n) (varY n)) ≠ 0 at ha
  rw [certificate_map,ex,ey] at hc
  rw [affineTest_map,ex,ey] at ha
  obtain ⟨hd,hap⟩ := (certificate_iff hn _ _).mp hc
  exact ⟨hd,hap,ha⟩

def dot {n : ℕ} (r f : Fin n → ℂ) : ℂ := ∑ i, r i * f i

def orth {n : ℕ} (r f g : Fin n → ℂ) : Prop :=
  (∑ i, r i) = 0 ∧ dot r f = 0 ∧ dot r g = 0

theorem dot_three {n : ℕ} (r f g : Fin n → ℂ) (a b c : ℂ) :
    dot r (fun i => a*g i+b*f i+c) = a*dot r g+b*dot r f+c*(∑ i, r i) := by
  unfold dot
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem orth_iff_all {n : ℕ} (r f g : Fin n → ℂ) :
    orth r f g ↔ ∀ a b c : ℂ, dot r (fun i => a*g i+b*f i+c) = 0 := by
  simp only [dot_three]
  constructor
  · rintro ⟨h1,h2,h3⟩ a b c
    simp [h1,h2,h3]
  · intro h
    exact ⟨by simpa using h 0 0 1,by simpa using h 0 1 0,by simpa using h 1 0 0⟩

theorem orth_triangular {n : ℕ} (r f g : Fin n → ℂ) (a b c d e : ℂ)
    (ha : a ≠ 0) (hc : c ≠ 0) :
    orth r (fun i => a*f i+b) (fun i => c*g i+d*f i+e) ↔ orth r f g := by
  have h : dot r (fun i => a*f i+b) = a*dot r f+b*(∑ i, r i) := by
    simpa only [zero_mul,zero_add] using dot_three r f g 0 a b
  simp only [orth,h,dot_three]
  constructor
  · rintro ⟨h1,h2,h3⟩
    rw [h1,mul_zero,add_zero,mul_eq_zero] at h2
    have hf := h2.resolve_left ha
    simp only [hf,h1,mul_zero,add_zero,mul_eq_zero] at h3
    exact ⟨h1,hf,h3.resolve_left hc⟩
  · rintro ⟨h1,h2,h3⟩
    simp [h1,h2,h3]

def top (m : Fin 4 → ℂ) (u : ℂ) := m 0 * u + m 1
def bot (m : Fin 4 → ℂ) (u : ℂ) := m 2 * u + m 3
def residual {n : ℕ} (x y : Fin n → ℂ) (m : Fin 4 → ℂ) (i : Fin n) :=
  top m (x i) / bot m (x i) - y i

def directions {n : ℕ} (x y : Fin n → ℂ) (m : Fin 4 → ℂ) : Prop :=
  ∀ v : Fin 4 → ℂ, dot (residual x y m) (fun i =>
    (top v (x i)*bot m (x i) - top m (x i)*bot v (x i)) / bot m (x i)^2) = 0

def normalized (m : Fin 4 → ℂ) : Prop := ∃ j, m j = 1 ∧ ∀ k < j, m k = 0

def critical {n : ℕ} (x y : Fin n → ℂ) (m : Fin 4 → ℂ) : Prop :=
  normalized m ∧ m 0*m 3 ≠ m 1*m 2 ∧ (∀ i, bot m (x i) ≠ 0) ∧ directions x y m

def quadraticTest {n : ℕ} (r x : Fin n → ℂ) (m : Fin 4 → ℂ) : Prop :=
  ∀ a b c : ℂ, dot r (fun i => (a*(x i)^2+b*x i+c) / bot m (x i)^2) = 0

theorem directions_iff {n : ℕ} (x y : Fin n → ℂ) (m : Fin 4 → ℂ)
    (hd : m 0 * m 3 ≠ m 1 * m 2) :
    directions x y m ↔ quadraticTest (residual x y m) x m := by
  let D := m 0*m 3 - m 1*m 2
  have hD : D ≠ 0 := sub_ne_zero.mpr hd
  constructor
  · intro h a b c
    let v : Fin 4 → ℂ := ![(m 0*b-m 1*a)/D,m 0*c/D,(m 2*b-m 3*a)/D,m 2*c/D]
    convert h v using 2
    funext i
    congr 1
    simp [v,top,bot,Matrix.cons_val_zero,Matrix.cons_val_one]
    dsimp [D] at hD ⊢
    field_simp
    <;> ring
  · intro h v
    convert h (v 0*m 2-m 0*v 2) (v 0*m 3+v 1*m 2-m 0*v 3-m 1*v 2)
      (v 1*m 3 - m 1*v 3) using 2
    funext i
    unfold top bot
    ring

theorem finite_orth {n : ℕ} (r x : Fin n → ℂ) (m : Fin 4 → ℂ) (s z : ℂ)
    (hs : s ≠ 0) (hx : ∀ i, z ≠ x i) (hd : ∀ i, bot m (x i) = s*(x i-z)) :
    quadraticTest r x m ↔ orth r (fun i => (z-x i)⁻¹) (fun i => ((z-x i)⁻¹)^2) := by
  rw [orth_iff_all]
  constructor
  · intro h a b c
    convert h (c*s^2) ((-2*c*z-b)*s^2) ((a+b*z+c*z^2)*s^2) using 2
    funext i
    rw [hd]
    have h1 := sub_ne_zero.mpr (hx i)
    have h2 := sub_ne_zero.mpr (hx i).symm
    field_simp
    <;> ring
  · intro h a b c
    convert h ((a*z^2+b*z+c)/s^2) ((-2*a*z-b)/s^2) (a/s^2) using 2
    funext i
    rw [hd]
    have h1 := sub_ne_zero.mpr (hx i)
    have h2 := sub_ne_zero.mpr (hx i).symm
    field_simp
    <;> ring

theorem affine_orth {n : ℕ} (x y : Fin n → ℂ) (m : Fin 4 → ℂ) (hm : m 2 = 0)
    (hd : m 0*m 3 ≠ m 1*m 2) (h : directions x y m) :
    orth (residual x y m) x (fun i => (x i)^2) := by
  have h3 : m 3 ≠ 0 := by intro e; simp [hm,e] at hd
  rw [orth_iff_all]
  intro a b c
  convert (directions_iff x y m hd).mp h (a*(m 3)^2) (b*(m 3)^2) (c*(m 3)^2) using 2
  funext i
  simp only [bot,hm,zero_mul,zero_add]
  field_simp
  <;> ring

theorem affine_moment {n : ℕ} (x y : Fin n → ℂ) (a b : ℂ) (j : ℕ) :
    dot (fun i => a*x i+b-y i) (fun i => (x i)^j) =
      a*moment x (j+1)+b*moment x j-mixed x y j := by
  simp only [dot,moment,mixed,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem affine_impossible {n : ℕ} (x y : Fin n → ℂ) (m : Fin 4 → ℂ)
    (hA : affineTest x y ≠ 0) (hc : critical x y m) : m 2 ≠ 0 := by
  intro h2
  obtain ⟨_,hd,_,h⟩ := hc
  obtain ⟨e0,e1,e2⟩ := affine_orth x y m h2 hd h
  let a := m 0/m 3
  let b := m 1/m 3
  have hf : residual x y m = fun i => a*x i + b - y i := by
    funext i
    simp only [residual,top,bot,h2,zero_mul,zero_add,a,b]
    ring
  rw [hf] at e0 e1 e2
  have eq0 := affine_moment x y a b 0
  have eq1 := affine_moment x y a b 1
  have eq2 := affine_moment x y a b 2
  simp only [dot,pow_zero,mul_one,e0,Nat.zero_add] at eq0
  change (0:ℂ) = a*moment x 1 + b*(∑ _ : Fin n, (1:ℂ)) - mixed x y 0 at eq0
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin, nsmul_eq_mul,mul_one] at eq0
  simp only [pow_one,e1] at eq1
  rw [e2] at eq2
  apply hA
  unfold affineTest
  linear_combination (moment x 1*moment x 3 - (moment x 2)^2)*eq0 +
    (moment x 1*moment x 2 - (n:ℂ)*moment x 3)*eq1 +
    ((n:ℂ)*moment x 2 - (moment x 1)^2)*eq2

def column {n : ℕ} (x : Fin n → ℂ) (z : ℂ) (i : Fin n) := (col x i).eval z
def slopeCol {n : ℕ} (x : Fin n → ℂ) (z : ℂ) (i : Fin n) := (col x i).derivative.eval z
def fitRes {n : ℕ} (x y : Fin n → ℂ) (z a b : ℂ) (i : Fin n) := a+b*column x z i-y i

theorem eval_column {n : ℕ} (x : Fin n → ℂ) (z : ℂ) (i : Fin n) (hz : z ≠ x i) :
    column x z i = ((n:ℂ)*(denom x).eval z)*(z-x i)⁻¹ - (denom x).derivative.eval z := by
  have he := congrArg (Polynomial.eval z) (denom_eq x i)
  simp only [eval_mul,eval_sub,eval_X,eval_C] at he
  simp only [column,col,eval_sub,eval_mul,eval_natCast]
  rw [he]
  field_simp [sub_ne_zero.mpr hz]
  <;> ring

theorem eval_slopeCol {n : ℕ} (x : Fin n → ℂ) (z : ℂ) (i : Fin n) (hz : z ≠ x i) :
    slopeCol x z i = (-((n:ℂ)*(denom x).eval z))*((z-x i)⁻¹)^2 +
      ((n:ℂ)*(denom x).derivative.eval z)*(z-x i)⁻¹ - (denom x).derivative.derivative.eval z := by
  have he := congrArg (Polynomial.eval z) (denom_eq x i)
  have hd := congrArg (fun P : ℂ[X] => P.derivative.eval z) (denom_eq x i)
  simp only [derivative_mul,derivative_X_sub_C,one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C] at hd
  simp only [eval_mul,eval_sub,eval_X,eval_C] at he
  simp only [slopeCol,col,derivative_sub,derivative_natCast_mul,eval_sub,eval_mul,eval_natCast]
  rw [hd,he]
  field_simp [sub_ne_zero.mpr hz]
  <;> ring

theorem orth_columns {n : ℕ} (hn : 0 < n) (r x : Fin n → ℂ) (z : ℂ)
    (hD : (denom x).eval z ≠ 0) (hx : ∀ i, z ≠ x i) :
    orth r (column x z) (slopeCol x z) ↔
      orth r (fun i => (z-x i)⁻¹) (fun i => ((z-x i)⁻¹)^2) := by
  have ha := mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hn) : (n:ℂ) ≠ 0) hD
  convert orth_triangular r (fun i => (z-x i)⁻¹) (fun i => ((z-x i)⁻¹)^2)
    ((n:ℂ)*(denom x).eval z) (-(denom x).derivative.eval z) (-((n:ℂ)*(denom x).eval z))
    ((n:ℂ)*(denom x).derivative.eval z) (-(denom x).derivative.derivative.eval z)
    ha (neg_ne_zero.mpr ha) using 2
  · funext i; exact eval_column x z i (hx i)
  · funext i; exact eval_slopeCol x z i (hx i)

theorem normal_sums {n : ℕ} (x y : Fin n → ℂ) (z a b : ℂ) :
    orth (fitRes x y z a b) (column x z) (slopeCol x z) ↔
      (n:ℂ)*a = ∑ i, y i ∧ b*(vari x).eval z = (cov x y).eval z ∧
        b*(vari x).derivative.eval z = 2*(cov x y).derivative.eval z := by
  have hc := congrArg (Polynomial.eval z) (col_sum x)
  have hc' := congrArg (fun P : ℂ[X] => P.derivative.eval z) (col_sum x)
  change (∑ i, col x i).eval z = (0:ℂ[X]).eval z at hc
  change (∑ i, col x i).derivative.eval z = (0:ℂ[X]).derivative.eval z at hc'
  simp only [eval_finsetSum,eval_zero] at hc
  simp only [derivative_sum,eval_finsetSum,derivative_zero,eval_zero] at hc'
  change ∑ i, column x z i = 0 at hc
  change ∑ i, slopeCol x z i = 0 at hc'
  have hu : (cov x y).eval z = dot y (column x z) := by simp [cov,column,dot,eval_finsetSum]
  have hu' : (cov x y).derivative.eval z = dot y (slopeCol x z) := by
    simp [cov,slopeCol,dot,eval_finsetSum]
  have hv : (vari x).eval z = dot (column x z) (column x z) := by
    simp [vari,column,dot,pow_two,eval_finsetSum]
  have hv' : (vari x).derivative.eval z = 2*dot (column x z) (slopeCol x z) := by
    simp only [vari,column,slopeCol,dot,derivative_sum,eval_finsetSum,
      derivative_sq,eval_mul,eval_C,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsum : (∑ i, fitRes x y z a b i) = (n:ℂ)*a - ∑ i, y i := by
    simp only [fitRes,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hc,mul_zero,
      add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hdot (f : Fin n → ℂ) (hf : ∑ i, f i = 0) :
      dot (fitRes x y z a b) f = b*dot (column x z) f - dot y f := by
    calc
      _ = a*(∑ i, f i) + b*dot (column x z) f - dot y f := by
        simp only [fitRes,dot,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [hf,mul_zero,zero_add]
  rw [orth,hsum,hdot _ hc,hdot _ hc',hv,hv',hu,hu',sub_eq_zero,sub_eq_zero,sub_eq_zero]
  constructor
  · rintro ⟨e,f,g⟩
    exact ⟨e,f,by linear_combination 2*g⟩
  · rintro ⟨e,f,g⟩
    exact ⟨e,f,by linear_combination g/2⟩

def regularPole {n : ℕ} (x : Fin n → ℂ) (z : ℂ) : Prop := ∀ i, z ≠ x i

theorem pole_regular_iff {n : ℕ} (x : Fin n → ℂ) (z : ℂ) :
    regularPole x z ↔ (denom x).eval z ≠ 0 := by
  simp [regularPole,denom,Lagrange.eval_nodal,Finset.prod_ne_zero_iff,sub_eq_zero]

theorem eval_stationary {n : ℕ} (x y : Fin n → ℂ) (z : ℂ) :
    (stationary x y).eval z = 2*(cov x y).derivative.eval z*(vari x).eval z -
      (cov x y).eval z*(vari x).derivative.eval z := by
  simp only [stationary,bracket,eval_sub,eval_mul,eval_C]
  ring

def offset {n : ℕ} (y : Fin n → ℂ) := (∑ i, y i)/(n:ℂ)
def scaleFit {n : ℕ} (x y : Fin n → ℂ) (z : ℂ) := (cov x y).eval z / (vari x).eval z

theorem profile_iff {n : ℕ} (hn : 0 < n) (x y : Fin n → ℂ)
    (ha : apart (stationary x y) (obstruction x y)) (z a b : ℂ) :
    orth (fitRes x y z a b) (column x z) (slopeCol x z) ↔
      (stationary x y).eval z = 0 ∧ a = offset y ∧ b = scaleFit x y z := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have vn (hw : (stationary x y).eval z = 0) : (vari x).eval z ≠ 0 := by
    have h := ha z hw
    simp only [obstruction,eval_mul,mul_ne_zero_iff] at h
    exact h.1.2
  rw [normal_sums]
  constructor
  · rintro ⟨e,f,g⟩
    have hw : (stationary x y).eval z = 0 := by
      rw [eval_stationary,←g,←f]
      ring
    exact ⟨hw,(eq_div_iff hn').mpr (by simpa [mul_comm] using e),(eq_div_iff (vn hw)).mpr f⟩
  · rintro ⟨hw,rfl,rfl⟩
    refine ⟨?_,div_mul_cancel₀ _ (vn hw),?_⟩
    · unfold offset
      field_simp
    · unfold scaleFit
      have hV := vn hw
      rw [eval_stationary] at hw
      field_simp [hV]
      <;> linear_combination -hw

def raw (L K z : ℂ) : Fin 4 → ℂ := ![L,K-L*z,1,-z]
def chart (s L K z : ℂ) (i : Fin 4) := s*raw L K z i
def pole (m : Fin 4 → ℂ) : ℂ := -(m 3)/(m 2)
def level {n : ℕ} (x : Fin n → ℂ) (z a b : ℂ) := a-b*(denom x).derivative.eval z
def residueAt {n : ℕ} (x : Fin n → ℂ) (z b : ℂ) := -((n:ℂ)*b*(denom x).eval z)
def fitted {n : ℕ} (x : Fin n → ℂ) (s z a b : ℂ) := chart s (level x z a b) (residueAt x z b) z

theorem chart_bot (s L K z u : ℂ) : bot (chart s L K z) u = s*(u-z) := by
  simp [bot,chart,raw]
  ring

theorem chart_det (s L K z : ℂ) (hs : s ≠ 0) (hK : K ≠ 0) :
    chart s L K z 0 * chart s L K z 3 ≠ chart s L K z 1 * chart s L K z 2 := by
  change s*L*(s*(-z)) ≠ s*(K-L*z)*(s*1)
  intro h
  apply mul_ne_zero (pow_ne_zero 2 hs) hK
  linear_combination -h

theorem chart_value (s L K z u : ℂ) (hs : s ≠ 0) (hu : z ≠ u) :
    top (chart s L K z) u / bot (chart s L K z) u = L - K*(z-u)⁻¹ := by
  rw [chart_bot]
  simp [top,chart,raw]
  have h1 := sub_ne_zero.mpr hu
  have h2 := sub_ne_zero.mpr hu.symm
  field_simp
  <;> ring

theorem chart_reconstruct (m : Fin 4 → ℂ) (hs : m 2 ≠ 0) :
    m = chart (m 2) (m 0/m 2) (m 1/m 2+(m 0/m 2)*pole m) (pole m) := by
  funext i
  fin_cases i <;> simp [chart,raw,pole] <;> field_simp <;> ring

theorem fitted_residual {n : ℕ} (x y : Fin n → ℂ) (s z a b : ℂ)
    (hs : s ≠ 0) (hx : regularPole x z) :
    residual x y (fitted x s z a b) = fitRes x y z a b := by
  funext i
  rw [residual,fitted,chart_value _ _ _ _ _ hs (hx i),fitRes,eval_column _ _ _ (hx i)]
  unfold level residueAt
  ring

theorem fitted_coordinates {n : ℕ} (hn : 0 < n) (x : Fin n → ℂ) (m : Fin 4 → ℂ)
    (hs : m 2 ≠ 0) (hm : ∀ i, bot m (x i) ≠ 0) :
    regularPole x (pole m) ∧ ∃ a b : ℂ, m = fitted x (m 2) (pole m) a b := by
  let z := pole m
  let L := m 0/m 2
  let K := m 1/m 2+L*z
  have hr : m = chart (m 2) L K z := chart_reconstruct m hs
  have hx : regularPole x z := by
    intro i e
    have he : bot m (x i) = m 2*(x i-z) := by
      calc
        _ = bot (chart (m 2) L K z) (x i) := congrArg (fun M => bot M (x i)) hr
        _ = _ := chart_bot .. 
    exact hm i (by rw [he,←e,sub_self,mul_zero])
  have hD := (pole_regular_iff x z).mp hx
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  let b := -K/((n:ℂ)*(denom x).eval z)
  let a := L+b*(denom x).derivative.eval z
  have hL : level x z a b = L := by simp [level,a]
  have hK : residueAt x z b = K := by
    unfold residueAt b
    field_simp
    <;> ring
  exact ⟨hx,a,b,by change m = chart (m 2) (level x z a b) (residueAt x z b) z; rwa [hL,hK]⟩

theorem fitted_directions {n : ℕ} (hn : 0 < n) (x y : Fin n → ℂ)
    (ha : apart (stationary x y) (obstruction x y)) (s z a b : ℂ)
    (hs : s ≠ 0) (hx : regularPole x z)
    (hd : fitted x s z a b 0 * fitted x s z a b 3 ≠ fitted x s z a b 1 * fitted x s z a b 2) :
    directions x y (fitted x s z a b) ↔
      (stationary x y).eval z = 0 ∧ a = offset y ∧ b = scaleFit x y z := by
  rw [directions_iff x y _ hd,fitted_residual x y s z a b hs hx]
  refine (finite_orth _ _ _ s z hs hx (fun i => chart_bot ..)).trans ?_
  exact (orth_columns hn _ _ z ((pole_regular_iff x z).mp hx) hx).symm.trans
    (profile_iff hn x y ha z a b)

theorem locate {n : ℕ} (hn : 0 < n) (x y : Fin n → ℂ)
    (ha : apart (stationary x y) (obstruction x y)) (hA : affineTest x y ≠ 0)
    (m : Fin 4 → ℂ) (hm : critical x y m) :
    (stationary x y).eval (pole m) = 0 ∧
      m = fitted x (m 2) (pole m) (offset y) (scaleFit x y (pole m)) := by
  have hs := affine_impossible x y m hA hm
  obtain ⟨hx,a,b,he⟩ := fitted_coordinates hn x m hs hm.2.2.1
  have hdir := hm.2.2.2
  have hd' : fitted x (m 2) (pole m) a b 0 * fitted x (m 2) (pole m) a b 3 ≠
      fitted x (m 2) (pole m) a b 1 * fitted x (m 2) (pole m) a b 2 :=
    fun e => hm.2.1 (by simpa only [←he] using e)
  have hdir' : directions x y (fitted x (m 2) (pole m) a b) := (congrArg (directions x y) he).mp hdir
  obtain ⟨hw,h1,h2⟩ := (fitted_directions hn x y ha _ _ _ _ hs hx hd').mp hdir'
  exact ⟨hw,by simpa only [h1,h2] using he⟩

theorem normalized_scale_unique (v : Fin 4 → ℂ) {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0)
    (h1 : normalized (fun i => s*v i)) (h2 : normalized (fun i => t*v i)) : s = t := by
  obtain ⟨j,hj,hj0⟩ := h1
  obtain ⟨k,hk,hk0⟩ := h2
  have hjn : v j ≠ 0 := by rintro he; simp [he] at hj
  have hkn : v k ≠ 0 := by rintro he; simp [he] at hk
  obtain h | rfl | h := lt_trichotomy j k
  · exact False.elim ((mul_ne_zero ht hjn) (hk0 j h))
  · exact mul_right_cancel₀ hjn (hj.trans hk.symm)
  · exact False.elim ((mul_ne_zero hs hkn) (hj0 k h))

theorem chart_normalize (L K z : ℂ) (hK : K ≠ 0) :
    ∃ s : ℂ, s ≠ 0 ∧ normalized (chart s L K z) := by
  by_cases hL : L=0
  · refine ⟨K⁻¹,inv_ne_zero hK,1,by simp [chart,raw,hL,hK],?_⟩
    intro j hj
    have hj0 : j = 0 := by omega
    simp [hj0,chart,raw,hL]
  · exact ⟨L⁻¹,inv_ne_zero hL,0,by simp [chart,raw,hL],by intro j hj; omega⟩

theorem realize {n : ℕ} (hn : 0 < n) (x y : Fin n → ℂ)
    (ha : apart (stationary x y) (obstruction x y)) (z : ℂ) (hw : (stationary x y).eval z = 0) :
    ∃ m : Fin 4 → ℂ, critical x y m ∧ pole m = z := by
  have good := ha z hw
  simp only [obstruction,eval_mul,mul_ne_zero_iff] at good
  have hD := good.2
  have hx := (pole_regular_iff x z).mpr hD
  let a := offset y
  let b := scaleFit x y z
  have hb : b ≠ 0 := div_ne_zero good.1.1.2 good.1.2
  have hK : residueAt x z b ≠ 0 := by
    apply neg_ne_zero.mpr
    apply mul_ne_zero _ hD
    exact mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hn)) hb
  obtain ⟨s,hs,hnorm⟩ := chart_normalize (level x z a b) (residueAt x z b) z hK
  have hd := chart_det s (level x z a b) (residueAt x z b) z hs hK
  refine ⟨fitted x s z a b,⟨hnorm,hd,?_,?_⟩,?_⟩
  · intro i
    rw [fitted,chart_bot]
    exact mul_ne_zero hs (sub_ne_zero.mpr (hx i).symm)
  · exact (fitted_directions hn x y ha s z a b hs hx hd).mpr ⟨hw,rfl,rfl⟩
  · simp [pole,fitted,chart,raw,hs]

theorem critical_equiv {n : ℕ} (hn : 4 ≤ n) (x y : Fin n → ℂ)
    (hd : (stationary x y).natDegree = 3*n-8)
    (ha : apart (stationary x y) (obstruction x y)) (hA : affineTest x y ≠ 0) :
    Nonempty ({m : Fin 4 → ℂ // critical x y m} ≃ Fin (3*n-8)) := by
  have hn' : 0 < n := by omega
  have hp : stationary x y ≠ 0 := degree_positive_ne (by rw [hd]; omega)
  have hc : clean (stationary x y) := by
    intro z hz
    have h := ha z hz
    simp only [obstruction,eval_mul,mul_ne_zero_iff] at h
    exact h.1.1.1
  let f (m : {m : Fin 4 → ℂ // critical x y m}) : {z : ℂ // (stationary x y).eval z = 0} :=
    ⟨pole m.val,(locate hn' x y ha hA _ m.property).1⟩
  have hi : Function.Injective f := by
    intro m k he
    have hz : pole m.val = pole k.val := congrArg Subtype.val he
    have hm := (locate hn' x y ha hA _ m.property).2
    have hk := (locate hn' x y ha hA _ k.property).2
    rw [hz] at hm
    have n1 : normalized (fitted x (m.val 2) (pole k.val) (offset y) (scaleFit x y (pole k.val))) :=
      (congrArg normalized hm).mp m.property.1
    have n2 : normalized (fitted x (k.val 2) (pole k.val) (offset y) (scaleFit x y (pole k.val))) :=
      (congrArg normalized hk).mp k.property.1
    have e := normalized_scale_unique _ (affine_impossible x y _ hA m.property)
      (affine_impossible x y _ hA k.property) n1 n2
    apply Subtype.ext
    exact hm.trans ((congrArg (fun s => fitted x s (pole k.val) (offset y) (scaleFit x y (pole k.val))) e).trans hk.symm)
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨m,hm,he⟩ := realize hn' x y ha z.val z.property
    exact ⟨⟨m,hm⟩,Subtype.ext he⟩
  exact ⟨(Equiv.ofBijective f ⟨hi,hs⟩).trans (rootEquiv hc hp hd)⟩

end

end MobiusStudy

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_00648.main := by
  intro n hn
  obtain ⟨p,hp,hdata⟩ := MobiusStudy.cert_data hn
  refine ⟨p,hp,?_⟩
  intro X y h _
  obtain ⟨hd,ha,hA⟩ := hdata X y h
  exact MobiusStudy.critical_equiv hn (fun i => (X i : ℂ)) (fun i => (y i : ℂ)) hd ha hA
