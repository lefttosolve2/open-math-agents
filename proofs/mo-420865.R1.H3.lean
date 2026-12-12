import OMAReductions.R_mo_420865_R1
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Multiset.Filter
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Basic

/- PartitionFewProduct -/

namespace OMA_MO420865_Few
open Multiset Finset Real

private def vector {n : ℕ} (p : n.Partition) (i : Fin n) := p.parts.count (i.val+1)

private theorem vector_weight {n : ℕ} (p : n.Partition) :
    (∑ i : Fin n, vector p i * (i.val+1)) = n := by
  have h₀ := Finset.sum_multiset_map_count p.parts id
  rw [Multiset.map_id] at h₀
  simp only [id_eq,nsmul_eq_mul,Nat.cast_id,p.parts_sum] at h₀
  have hsub : p.parts.toFinset ⊆ range (n+1) := by
    intro x hx
    have h := Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp hx)
    exact Finset.mem_range.mpr (by omega)
  have hf := Finset.sum_subset (f := fun x => p.parts.count x * x) hsub (by
    intro x _ hx
    simp [count_eq_zero_of_notMem ((not_congr Multiset.mem_toFinset).mp hx)])
  rw [sum_range_succ'] at hf
  simp only [Nat.mul_zero,Nat.add_zero] at hf
  change (∑ i : Fin n, p.parts.count (i.val+1)*(i.val+1)) = n
  exact (Fin.sum_univ_eq_sum_range (fun k => p.parts.count (k+1)*(k+1)) n).trans (h₀.trans hf).symm

private theorem vector_inj (n : ℕ) : Function.Injective (@vector n) := by
  intro p q h
  apply Nat.Partition.ext
  apply Multiset.ext.mpr
  intro x
  by_cases hx : 0<x ∧ x≤n
  · have hc := congrFun h (⟨x-1,by omega⟩ : Fin n)
    simpa [vector, Nat.sub_add_cancel (by omega : 1≤x)] using hc
  · have hn (r : n.Partition) : x ∉ r.parts :=
      fun hm => hx ⟨r.parts_pos hm, Nat.Partition.le_of_mem_parts hm⟩
    simp [count_eq_zero_of_notMem (hn p),count_eq_zero_of_notMem (hn q)]

private theorem geom_le {q : ℝ} (hq : 0 ≤ q) (h₁ : q < 1) (N : ℕ) :
    ∑ j ∈ range N, q^j ≤ (1-q)⁻¹ := by
  rw [← one_div]
  apply (le_div_iff₀ (by linarith)).mpr
  have h := geom_sum_mul q N
  nlinarith [pow_nonneg hq N]

private theorem vector_support_card {n : ℕ} (p : n.Partition) :
    (∑ i : Fin n, if vector p i = 0 then 0 else 1 : ℕ) = p.parts.toFinset.card := by
  let f : Fin n → ℕ := fun i => i.val+1
  have hf : Function.Injective f := by intro x y h; apply Fin.ext; dsimp [f] at h; omega
  have he : (univ.filter (fun i : Fin n => vector p i ≠ 0)).image f = p.parts.toFinset := by
    ext k
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have hne := (mem_filter.mp hi).2
      simpa [f,vector,Multiset.count_eq_zero] using hne
    · intro h
      have hm := Multiset.mem_toFinset.mp h
      have hk₁ := p.parts_pos hm
      have hk₂ := p.le_of_mem_parts hm
      let i : Fin n := ⟨k-1,by omega⟩
      have hi : i.val+1 = k := by dsimp [i]; omega
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,hi⟩
      simpa [vector,hi] using (count_pos.mpr hm).ne'
  rw [← he, card_image_of_injective _ hf, Finset.card_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : vector p i = 0 <;> simp [h]

private noncomputable def marked (q : ℝ) (j : ℕ) : ℝ := if j=0 then 1 else q^j/2

private theorem marked_geom {q : ℝ} (hq : 0 ≤ q) (h₁ : q < 1) (N : ℕ) :
    ∑ j ∈ range (N+1), marked q j ≤ (1-q/2)/(1-q) := by
  rw [sum_range_succ']
  simp only [marked,Nat.succ_ne_zero,if_false,pow_succ,if_true]
  have hh : (∑ j ∈ range N, q^j*q/2) = (∑ j ∈ range N,q^j)*(q/2) := by
    simp only [Finset.sum_mul, mul_div_assoc]
  rw [hh]
  have h := mul_le_mul_of_nonneg_right (geom_le hq h₁ N) (by positivity : 0 ≤ q/2)
  have hden : (1-q)⁻¹*(q/2)+1 = (1-q/2)/(1-q) := by
    field_simp [ne_of_gt (sub_pos.mpr h₁)]
    ring
  linarith only [h,hden]

private theorem marked_exp {t : ℝ} (i j : ℕ) :
    marked (exp (-t*((i:ℝ)+1))) j =
      exp (-t*((i:ℝ)+1)*j - log 2 * (if j=0 then 0 else 1)) := by
  cases j with
  | zero => simp [marked]
  | succ k => simp only [marked,Nat.succ_ne_zero,if_false,mul_one,exp_sub,exp_log (by norm_num : (0:ℝ)<2),← exp_nat_mul]
              ring_nf

private theorem weighted_support {n : ℕ} (p : n.Partition) (t : ℝ) :
    (∏ i : Fin n, marked (exp (-t*((i.val:ℝ)+1))) (vector p i)) =
      exp (-t*n - log 2 * (p.parts.toFinset.card : ℝ)) := by
  simp_rw [marked_exp, ← exp_sum]
  congr 1
  rw [sum_sub_distrib,← mul_sum]
  have h₁ : (∑ i : Fin n, (vector p i : ℝ)*((i.val:ℝ)+1)) = n := by
    exact_mod_cast vector_weight p
  have h₂ : (∑ i : Fin n, if vector p i = 0 then (0:ℝ) else 1) = p.parts.toFinset.card := by
    exact_mod_cast vector_support_card p
  rw [h₂,← h₁,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

/-- The exact weighted counting bound: each occupied size is charged a factor one half. -/
theorem few_product_bound (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0<t) :
    (Nat.card {p : n.Partition // (p.parts.toFinset.card : ℝ) ≤ x} : ℝ) *
      exp (-t*n - log 2 * x) ≤
      ∏ i : Fin n, (1 - exp (-t*((i.val:ℝ)+1))/2) /
        (1 - exp (-t*((i.val:ℝ)+1))) := by
  classical
  let A := {p : n.Partition // (p.parts.toFinset.card : ℝ) ≤ x}
  let q := fun i : Fin n => exp (-t*((i.val:ℝ)+1))
  let w := fun f : Fin n → ℕ => ∏ i : Fin n, marked (q i) (f i)
  let v : A → Fin n → ℕ := fun p => vector p.val
  have hv : Function.Injective v := fun _ _ h => Subtype.ext (vector_inj n h)
  have hsub : univ.image v ⊆ Fintype.piFinset (fun _ : Fin n => range (n+1)) := by
    intro f hf
    obtain ⟨p,_,rfl⟩ := mem_image.mp hf
    apply Fintype.mem_piFinset.mpr
    intro i
    have hle := Finset.single_le_sum (f := fun j : Fin n => vector p.val j * (j.val+1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [vector_weight] at hle
    exact Finset.mem_range.mpr (by nlinarith [Nat.zero_le (vector p.val i * i.val)])
  have hlog : 0 ≤ log 2 := log_nonneg (by norm_num)
  calc
    _ = ∑ _ : A, exp (-t*n - log 2 * x) := by simp [A,Nat.card_eq_fintype_card]
    _ ≤ ∑ p : A, w (v p) := by
      apply sum_le_sum
      intro p _
      change exp _ ≤ ∏ i : Fin n, marked (exp (-t*((i.val:ℝ)+1))) (vector p.val i)
      rw [weighted_support]
      apply exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left p.prop hlog
      linarith
    _ = ∑ f ∈ univ.image v, w f := (sum_image hv.injOn).symm
    _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin n => range (n+1)), w f :=
      sum_le_sum_of_subset_of_nonneg hsub (by
        intro f _ _
        apply Finset.prod_nonneg
        intro i _
        unfold marked
        split <;> (try dsimp [q]) <;> positivity)
    _ = ∏ i : Fin n, ∑ j ∈ range (n+1), marked (q i) j := (prod_univ_sum _ _).symm
    _ ≤ _ := by
      apply prod_le_prod
      · intro i _
        apply Finset.sum_nonneg
        intro j _
        unfold marked
        split <;> (try dsimp [q]) <;> positivity
      · intro i _
        apply marked_geom (exp_pos _).le
        exact exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (by positivity))

end OMA_MO420865_Few


/- PartitionFewBound -/

namespace OMA_MO420865_Few
open Filter Finset Real

private theorem geometric (s : ℝ) (n : ℕ) :
    (exp s-1) * (∑ i ∈ range n, exp (-s*((i:ℝ)+1))) = 1-exp (-s*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    have he : exp s * exp (-s*((n:ℝ)+1)) = exp (-s*n) := by
      rw [← exp_add]; congr 1; ring
    linarith [show (exp s-1)*exp (-s*((n:ℝ)+1)) =
      exp s * exp (-s*((n:ℝ)+1))-exp (-s*((n:ℝ)+1)) by ring]

private theorem frequency (s : ℝ) (hs : 0<s) (n : ℕ) :
    ∑ i ∈ range n, exp (-s*((i:ℝ)+1)) ≤ 1/s := by
  apply (le_div_iff₀ hs).mpr
  have h := geometric s n
  have hh := Real.add_one_le_exp s
  have hz : 0 ≤ ∑ i ∈ range n, exp (-s*((i:ℝ)+1)) := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) hz,exp_pos (-s*n)]

private theorem reciprocal_tail (m : ℕ) :
    ∑ j ∈ range (m+5), 1/((j:ℝ)+1)^2 ≤ 5/3 - 1/((m:ℝ)+5) := by
  induction m with
  | zero => norm_num [sum_range_succ]
  | succ m ih =>
    rw [show m+1+5=(m+5)+1 by omega,sum_range_succ]
    have h : 1/((m:ℝ)+6)^2 ≤ 1/((m:ℝ)+5) - 1/((m:ℝ)+6) := by
      have h₂ : 0<(m:ℝ)+5 := by positivity
      have h₃ : 0<(m:ℝ)+6 := by positivity
      field_simp
      nlinarith
    push_cast
    rw [show (m:ℝ)+5+1 = m+6 by ring,show (m:ℝ)+1+5=m+6 by ring]
    linarith

private theorem reciprocal (m : ℕ) :
    ∑ j ∈ range m, 1/((j:ℝ)+1)^2 ≤ 5/3 := by
  by_cases h : 5 ≤ m
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm]
    linarith [reciprocal_tail k,show 0≤1/((k:ℝ)+5) by positivity]
  · have hs : range m ⊆ range 5 := range_mono (by omega)
    apply (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by positivity)).trans
    norm_num [sum_range_succ]

private theorem log_row {t : ℝ} (ht : 0<t) (i : ℕ) :
    HasSum (fun j : ℕ => exp (-t*((j:ℝ)+1)*((i:ℝ)+1)) / ((j:ℝ)+1))
      (-log (1-exp (-t*((i:ℝ)+1)))) := by
  have hx : |exp (-t*((i:ℝ)+1))|<1 := by rw [abs_of_pos (exp_pos _),exp_lt_one_iff]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (by positivity)
  have h := Real.hasSum_pow_div_log_of_abs_lt_one hx
  apply h.congr_fun
  intro j
  rw [← exp_nat_mul]
  push_cast
  congr 2; ring

/-- Positive Boltzmann weights give a finite Euler product dominated by exp (7/(4t)).
The proof only uses a telescoping bound for the reciprocal squares. -/
private theorem denominator_upper (t : ℝ) (ht : 0<t) (n : ℕ) :
    ∏ i : Fin n, (1-exp (-t*((i:ℝ)+1)))⁻¹ ≤ exp ((5/3)/t) := by
  have h := hasSum_sum (s:=range n) (fun i _ => log_row ht i)
  have hlog : ∑ i ∈ range n, -log (1-exp (-t*((i:ℝ)+1))) ≤ (5/3)/t := by
    apply le_of_tendsto' h.tendsto_sum_nat
    intro m
    apply le_trans (sum_le_sum (g:=fun j : ℕ => (1/((j:ℝ)+1)^2)/t) ?_)
    · simpa only [div_eq_mul_inv,← Finset.sum_mul] using div_le_div_of_nonneg_right (reciprocal m) ht.le
    · intro j hj
      have hjp : 0<(j:ℝ)+1 := by positivity
      have hs : 0<t*((j:ℝ)+1) := by positivity
      have hd (f : ℕ → ℝ) (x : ℝ) : (∑ i ∈ range n, f i) / x =
          ∑ i ∈ range n, f i / x := by simp only [div_eq_mul_inv, Finset.sum_mul]
      rw [← hd]
      have hh := frequency (t*((j:ℝ)+1)) hs n
      simp only [neg_mul] at hh ⊢
      calc
        _ ≤ (1/(t*((j:ℝ)+1))) / ((j:ℝ)+1) := div_le_div_of_nonneg_right hh hjp.le
        _ = _ := by field_simp
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => (1-exp (-t*((i:ℝ)+1)))⁻¹)]
  convert exp_le_exp.mpr hlog using 1
  rw [exp_sum]
  apply prod_congr rfl
  intro i hi
  have hx : 0<1-exp (-t*((i:ℝ)+1)) := by
    rw [sub_pos,exp_lt_one_iff]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (by positivity)
  rw [exp_neg,exp_log hx]

private theorem numerator_upper (n : ℕ) (t : ℝ) (ht : 0<t) :
    (∏ i : Fin n, (1 - exp (-t*((i.val:ℝ)+1))/2)) ≤
      exp (-(∑ i ∈ range n, exp (-t*((i:ℝ)+1)))/2) := by
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => 1-exp (-t*((i:ℝ)+1))/2)]
  have hsplit : -(∑ i ∈ range n, exp (-t*((i:ℝ)+1)))/2 =
      ∑ i ∈ range n, -(exp (-t*((i:ℝ)+1))/2) := by
    simp only [div_eq_mul_inv, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
  rw [hsplit, exp_sum]
  apply Finset.prod_le_prod
  · intro i _
    have hi : exp (-t*((i:ℝ)+1)) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (by positivity))
    linarith
  · intro i _
    linarith only [add_one_le_exp (-(exp (-t*((i:ℝ)+1))/2))]

private theorem frequency_lower (t : ℝ) (ht : 0<t) (ht' : t<1) (n : ℕ)
    (hn : 1 ≤ t^2*n) :
    1/t-2 ≤ ∑ i ∈ range n, exp (-t*((i:ℝ)+1)) := by
  let S := ∑ i ∈ range n, exp (-t*((i:ℝ)+1))
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have he : exp (-t*n) ≤ t := by
    have hpos : 0 < exp (t*n) := exp_pos _
    rw [show -t*(n:ℝ) = -(t*n) by ring,exp_neg,← one_div]
    apply (div_le_iff₀ hpos).mpr
    have hb : t*n ≤ exp (t*n) := by linarith [add_one_le_exp (t*n)]
    have hc := mul_le_mul_of_nonneg_left hb ht.le
    nlinarith only [hc,hn]
  have hgeom : (exp t-1) * S = 1-exp (-t*n) := geometric t n
  have hb : exp t - 1 ≤ t/(1-t) := by
    have H := exp_bound_div_one_sub_of_interval ht.le ht'
    have h : (1-t)*(1/(1-t:ℝ)) = 1 := by field_simp [ne_of_gt (sub_pos.mpr ht')]
    apply (le_div_iff₀ (by linarith : 0 < 1-t)).mpr
    have e := mul_le_mul_of_nonneg_left H (by linarith : 0 ≤ 1-t)
    nlinarith only [e,h]
  have h₁ := mul_le_mul_of_nonneg_right hb hS
  rw [hgeom] at h₁
  have h₂ : (1-exp (-t*n))*(1-t) ≤ t*S := by
    rw [div_mul_eq_mul_div] at h₁
    exact (le_div_iff₀ (by linarith : 0 < 1-t)).mp h₁
  have h₃ := mul_le_mul_of_nonneg_right (sub_le_sub_left he 1) (by linarith : 0≤1-t)
  change 1/t-2 ≤ S
  have hf : (1/t-2)*t = 1-2*t := by field_simp
  apply (le_of_mul_le_mul_right _ ht)
  rw [hf]
  nlinarith only [h₂,h₃,sq_nonneg t]

/-- Fully explicit exponential bound for partitions with few distinct sizes. -/
theorem few_upper (n : ℕ) (hn : 2 ≤ n) (x : ℝ) (hx : x ≤ (9/20)*Real.sqrt n) :
    (Nat.card {p : n.Partition // (p.parts.toFinset.card : ℝ) ≤ x} : ℝ) ≤
      exp ((62/25)*Real.sqrt n+1) := by
  by_cases hx₀ : x < 0
  · have he : IsEmpty {p : n.Partition // (p.parts.toFinset.card : ℝ) ≤ x} :=
      ⟨fun p => (not_le_of_gt hx₀) ((Nat.cast_nonneg _).trans p.prop)⟩
    simp [exp_nonneg]
  let u := Real.sqrt (n:ℝ)
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hu : 0<u := sqrt_pos.2 (by linarith)
  have hu₂ : u^2 = n := sq_sqrt (by positivity)
  let t : ℝ := (13/12)/u
  have ht : 0<t := by dsimp [t]; positivity
  have ht' : t<1 := by
    dsimp [t]
    apply (div_lt_iff₀ hu).mpr
    nlinarith only [hu₂,hnR,hu]
  have htn : 1 ≤ t^2*n := by
    rw [← hu₂]
    dsimp [t]
    field_simp
    nlinarith [sq_nonneg u]
  have hnum := numerator_upper n t ht
  have hden := denominator_upper t ht n
  have hfreq := frequency_lower t ht ht' n htn
  have hProd : ∏ i : Fin n, (1-exp (-t*((i.val:ℝ)+1))/2) /
      (1-exp (-t*((i.val:ℝ)+1))) ≤ exp ((7/6)/t+1) := by
    simp_rw [div_eq_mul_inv]
    rw [prod_mul_distrib]
    have hnonneg : 0 ≤ ∏ i : Fin n, (1-exp (-t*((i.val:ℝ)+1))/2) := by
      apply prod_nonneg
      intro i _
      have hi : exp (-t*((i.val:ℝ)+1)) ≤ 1 := by
        exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (by positivity))
      linarith
    refine (mul_le_mul hnum hden (by
      apply prod_nonneg
      intro i _
      have hi : exp (-t*((i.val:ℝ)+1)) ≤ 1 :=
        exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (by positivity))
      exact inv_nonneg.mpr (sub_nonneg.mpr hi)) (exp_nonneg _)).trans ?_
    rw [← exp_add]
    apply exp_le_exp.mpr
    have hh := div_le_div_of_nonneg_right (neg_le_neg hfreq) (by norm_num : (0:ℝ)≤2)
    calc
      _ ≤ -(1/t-2)/2 + (5/3)/t := add_le_add_left hh _
      _ = _ := by field_simp [ht.ne']; ring
  have h := (few_product_bound n x ht).trans hProd
  apply (le_div_iff₀ (exp_pos (-t*n-log 2*x))).2 at h
  rw [← exp_sub] at h
  refine h.trans (exp_le_exp.mpr ?_)
  have htA : t*n = (13/12)*u := by
    rw [←hu₂]
    dsimp [t]
    field_simp
  have htB : ((7/6:ℝ)/t) = (14/13)*u := by
    dsimp [t]
    field_simp; ring
  have hlog : log 2*x ≤ (7/10)*((9/20)*u) :=
    mul_le_mul (Real.log_two_lt_d9.le.trans (by norm_num)) hx (le_of_not_gt hx₀) (by norm_num)
  linarith only [htA,htB,hlog,hu]

end OMA_MO420865_Few


/- PartitionTypical -/

namespace OMA_MO420865_Typical
open Multiset

def atLeast (n k r : ℕ) : Set n.Partition := {p | r ≤ p.parts.count k}

noncomputable def P (n : ℕ) := Nat.card n.Partition

private theorem sum_reps (r k : ℕ) : (replicate r k).sum = r * k := by
  simp [Multiset.sum_replicate]

private theorem reps_le {n k r : ℕ} (p : (atLeast n k r)) : replicate r k ≤ p.val.parts :=
  Multiset.le_count_iff_replicate_le.mp p.property

theorem weight_le {n k r : ℕ} (p : (atLeast n k r)) : r*k ≤ n := by
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp (reps_le p)
  have h := p.val.parts_sum
  rw [ht, Multiset.sum_add, sum_reps] at h
  omega

/-- Exact removal of r copies, including the empty partition when n = r*k. -/
def removeCopies {n k r : ℕ} (hk : 0 < k) (hn : r*k ≤ n) :
    (atLeast n k r) ≃ (n-r*k).Partition where
  toFun p := {
    parts := p.val.parts - replicate r k
    parts_pos := fun h => p.val.parts_pos (Multiset.mem_of_le tsub_le_self h)
    parts_sum := by
      have h := congrArg Multiset.sum (tsub_add_cancel_of_le (reps_le p))
      rw [Multiset.sum_add, sum_reps, p.val.parts_sum] at h
      omega }
  invFun q := ⟨{
    parts := q.parts + replicate r k
    parts_pos := by
      intro i hi
      rcases Multiset.mem_add.mp hi with hi | hi
      · exact q.parts_pos hi
      · simpa [(Multiset.mem_replicate.mp hi).2] using hk
    parts_sum := by rw [Multiset.sum_add, sum_reps, q.parts_sum, Nat.sub_add_cancel hn]
    }, by change r ≤ (q.parts + replicate r k).count k; simp⟩
  left_inv p := Subtype.ext (Nat.Partition.ext (tsub_add_cancel_of_le (reps_le p)))
  right_inv q := Nat.Partition.ext (add_tsub_cancel_right _ _)

theorem ncard_atLeast {n k r : ℕ} (hk : 0 < k) (hn : r*k ≤ n) :
    (atLeast n k r).ncard = P (n-r*k) := by
  exact Nat.card_congr (removeCopies hk hn)

theorem ncard_atLeast_of_gt {n k r : ℕ} (hn : n < r*k) :
    (atLeast n k r).ncard = 0 := by
  have hs : atLeast n k r = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro p hp
    exact (Nat.not_le_of_lt hn) (weight_le ⟨p,hp⟩)
  simp [hs]

theorem monotone_P : Monotone P := by
  intro m n hmn
  have hw : (n-m)*1 ≤ n := by simp
  have he := ncard_atLeast (n := n) (k := 1) (r := n-m) (by decide) hw
  have h : n-(n-m)*1 = m := by simp; omega
  rw [h] at he
  rw [← he]
  exact (Set.ncard_le_ncard (Set.subset_univ _) : _ ≤ _).trans_eq (Set.ncard_univ _)

def badLarge (n r b : ℕ) : Set n.Partition :=
  {p | ∃ k, 2 ≤ k ∧ k ≤ b ∧ r ≤ p.parts.count k}

/-- A union bound on the large multiplicities. The use of the zero count for r*k > n ensures
that the zero partition is not spuriously counted when subtraction truncates. -/
theorem ncard_badLarge_le (n r b : ℕ) :
    (badLarge n r b).ncard ≤ b * P (n-2*r) := by
  induction b with
  | zero =>
    have h : badLarge n r 0 = ∅ := by ext p; simp [badLarge]
    simp [h]
  | succ b ih =>
    by_cases hb : 2 ≤ b+1
    · have hincl : badLarge n r (b+1) ⊆ badLarge n r b ∪ atLeast n (b+1) r := by
        intro p hp
        rcases hp with ⟨k,hk,hkb,hkc⟩
        by_cases he : k = b+1
        · subst k; exact Or.inr hkc
        · exact Or.inl ⟨k,hk,by omega,hkc⟩
      have hat : (atLeast n (b+1) r).ncard ≤ P (n-2*r) := by
        by_cases hn : r*(b+1) ≤ n
        · rw [ncard_atLeast (by omega) hn]
          apply monotone_P
          exact Nat.sub_le_sub_left (by simpa [Nat.mul_comm r 2] using Nat.mul_le_mul_left r hb) n
        · rw [ncard_atLeast_of_gt (by omega)]
          omega
      calc
        _ ≤ (badLarge n r b ∪ atLeast n (b+1) r).ncard := Set.ncard_le_ncard hincl
        _ ≤ (badLarge n r b).ncard + (atLeast n (b+1) r).ncard := Set.ncard_union_le _ _
        _ ≤ _ := by rw [Nat.succ_mul]; exact Nat.add_le_add ih hat
    · have h : badLarge n r (b+1) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        rintro p ⟨k,hk,hkb,_⟩
        omega
      simp [h]

def typical (n : ℕ) (p : n.Partition) : Prop :=
  Nat.sqrt n / 10 ≤ p.parts.count 1 ∧
    ∀ k ≥ 2, p.parts.count k ≤ 10 * Nat.sqrt n * (Nat.log2 (n + 1) + 1)

def low (n : ℕ) := Nat.sqrt n / 10

def high (n : ℕ) := 10 * Nat.sqrt n * (Nat.log2 (n+1)+1) + 1

theorem atypical_bound (n : ℕ) :
    {p : n.Partition | ¬ typical n p}.ncard ≤
      (P n - P (n-low n)) + n*P (n-2*high n) := by
  classical
  have hs : low n*1 ≤ n := by
    simp only [Nat.mul_one, low]
    exact (Nat.div_le_self ..).trans (Nat.sqrt_le_self n)
  have hlow : (atLeast n 1 (low n))ᶜ.ncard = P n - P (n-low n) := by
    rw [Set.ncard_compl, ncard_atLeast (by decide) hs, Nat.mul_one]; rfl
  have hi : {p : n.Partition | ¬ typical n p} ⊆
      (atLeast n 1 (low n))ᶜ ∪ badLarge n (high n) n := by
    intro p h
    by_cases h1 : low n ≤ p.parts.count 1
    · right
      have hh : ¬ ∀ k ≥ 2, p.parts.count k ≤ 10*Nat.sqrt n*(Nat.log2 (n+1)+1) := by
        intro hh
        exact h ⟨h1,hh⟩
      push Not at hh
      rcases hh with ⟨k,hk,hc⟩
      have hpos : 0 < p.parts.count k := by omega
      exact ⟨k,hk,p.le_of_mem_parts (Multiset.count_pos.mp hpos),hc⟩
    · exact Or.inl h1
  calc
    _ ≤ ((atLeast n 1 (low n))ᶜ ∪ badLarge n (high n) n).ncard := Set.ncard_le_ncard hi
    _ ≤ (atLeast n 1 (low n))ᶜ.ncard + (badLarge n (high n) n).ncard := Set.ncard_union_le _ _
    _ ≤ _ := by rw [hlow]; exact Nat.add_le_add_left (ncard_badLarge_le ..) _

/-- Partitions of either prescribed permutation parity. -/
def sector (n : ℕ) (b : Fin 2) : Set n.Partition :=
  {p | (n+p.parts.card)%2 = b.val}

private def pad2 (bit : Bool) : Multiset ℕ :=
  if bit then {2} else {1,1}

private theorem pad2_sum (bit : Bool) : (pad2 bit).sum = 2 := by
  cases bit <;> decide

private def extend {n : ℕ} (hn : 2 ≤ n) (bit : Bool) (p : (n-2).Partition) : n.Partition where
  parts := p.parts + pad2 bit
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.mp hi with hi | hi
    · exact p.parts_pos hi
    · cases bit <;> simp_all [pad2]
  parts_sum := by rw [Multiset.sum_add, pad2_sum, p.parts_sum, Nat.sub_add_cancel hn]

private theorem extend_inj {n : ℕ} (hn : 2 ≤ n) (bit : Bool) :
    Function.Injective (extend hn bit) := by
  intro p q hpq
  exact Nat.Partition.ext (add_right_cancel (congrArg Nat.Partition.parts hpq))

/-- Adding either a 2 or two 1s reaches the requested parity. One recorded bit suffices
to invert this map, so no odd-distinct asymptotic or upstream pairing lemma is needed. -/
theorem two_mul_sector_ge (n : ℕ) (b : Fin 2) (hn : 2 ≤ n) :
    P (n-2) ≤ 2 * (sector n b).ncard := by
  let bit (p : (n-2).Partition) : Bool := decide ((n+p.parts.card+1)%2 = b.val)
  have hpbit (p : (n-2).Partition) : extend hn (bit p) p ∈ sector n b := by
    change (n + (p.parts + pad2 (bit p)).card) % 2 = b.val
    rw [Multiset.card_add]
    dsimp only [bit]
    by_cases h : (n+p.parts.card+1)%2 = b.val
    · simp only [h, decide_true]
      have hc : (pad2 true).card = 1 := by decide
      rw [hc]; omega
    · simp only [h, decide_false]
      have hc : (pad2 false).card = 2 := by decide
      rw [hc]
      have hb := b.isLt
      omega
  let f : (n-2).Partition → Bool × (sector n b) := fun p =>
    (bit p, ⟨extend hn (bit p) p,hpbit p⟩)
  have hf : Function.Injective f := by
    intro p q hpq
    have hbit : bit p = bit q := congrArg Prod.fst hpq
    have he : extend hn (bit p) p = extend hn (bit q) q := congrArg (fun pair => pair.2.val) hpq
    rw [← hbit] at he
    exact extend_inj hn (bit p) he
  have h := Nat.card_le_card_of_injective f hf
  simpa [P, Nat.card_prod, Set.ncard_def] using h

/-- Two scalar bounds involving only the unrestricted partition function suffice.
Hardy–Ramanujan gives the low-shift ratio exp(-π/(10√6)) > 3/4, and the second
ratio times n tends to 0. These are detachable from the finite exact proof. -/
theorem atypical_le_odd_of_shifts (n : ℕ) (hs : 2 ≤ low n)
    (h₁ : 3 * P n ≤ 4 * P (n-low n)) (h₂ : 8 * (n*P (n-2*high n)) ≤ P n) :
    {p : n.Partition | ¬ typical n p}.ncard ≤ (sector n 1).ncard := by
  have hsn : low n ≤ n := (Nat.div_le_self ..).trans (Nat.sqrt_le_self n)
  have hn : 2 ≤ n := by omega
  have hl := monotone_P (Nat.sub_le_sub_left hs n)
  have hmax := monotone_P (Nat.sub_le n (low n))
  have hsec := two_mul_sector_ge n 1 hn
  have hat := atypical_bound n
  omega


end OMA_MO420865_Typical


/- PartitionOnes -/

namespace OMA_MO420865_Ones
open Multiset
open OMA_MO420865_Typical (P low)

def noOnes (n : ℕ) : Set n.Partition := {p | p.parts.count 1 = 0}

def lowDistinct (n a : ℕ) : Set n.Partition :=
  {p | p ∈ noOnes n ∧ p.parts.toFinset.card < a}

def highDistinct (n a : ℕ) : Set n.Partition :=
  {p | p ∈ noOnes n ∧ a ≤ p.parts.toFinset.card}

private theorem noOne {n : ℕ} (p : noOnes n) : 1 ∉ p.val.parts :=
  Multiset.count_eq_zero.mp p.prop

private def markMap {n : ℕ} (p : noOnes n) (k : p.val.parts.toFinset) : n.Partition where
  parts := p.val.parts.erase k.val + replicate k.val 1
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.mp hi with hi | hi
    · exact p.val.parts_pos (p.val.parts.erase_subset _ hi)
    · simp [(Multiset.mem_replicate.mp hi).2]
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate]
    have hk : k.val ∈ p.val.parts := Multiset.mem_toFinset.mp k.prop
    have he := congrArg Multiset.sum (Multiset.cons_erase hk)
    rw [Multiset.sum_cons, p.val.parts_sum] at he
    simpa [Nat.add_comm] using he

private theorem marked_ones {n : ℕ} (p : noOnes n) (k : p.val.parts.toFinset) :
    (markMap p k).parts.count 1 = k.val := by
  simp only [markMap, Multiset.count_add, Multiset.count_replicate_self]
  have h : 1 ∉ p.val.parts.erase k.val := fun ho => noOne p (p.val.parts.erase_subset _ ho)
  rw [Multiset.count_eq_zero_of_notMem h, Nat.zero_add]

/-- The marked size is recoverable from the number of ones; undoing the replacement
recovers the original partition. Different marked sizes never collide. -/
def fromMarked {n : ℕ} : (Σ p : noOnes n, ↥p.val.parts.toFinset) ↪ n.Partition where
  toFun a := markMap a.1 a.2
  inj' := by
    rintro ⟨p,k⟩ ⟨q,j⟩ hpq
    change markMap p k = markMap q j at hpq
    have hk : k.val = j.val := by
      rw [← marked_ones p k, ← marked_ones q j, hpq]
    have he := congrArg Nat.Partition.parts hpq
    change p.val.parts.erase k.val + replicate k.val 1 =
      q.val.parts.erase j.val + replicate j.val 1 at he
    rw [← hk] at he
    have hp : p = q := by
      apply Subtype.ext
      apply Nat.Partition.ext
      have hp := Multiset.cons_erase (Multiset.mem_toFinset.mp k.prop)
      have hq := Multiset.cons_erase (Multiset.mem_toFinset.mp j.prop)
      rw [← hk] at hq
      rw [← hp, ← hq, add_right_cancel he]
    subst q
    have hkj : k = j := Subtype.ext hk
    subst j
    rfl

/-- The resulting count bounds the good no-ones partitions using their number of
distinct part sizes. No probabilistic assumptions enter the proof. -/
theorem distinct_mark_bound (n a : ℕ) :
    a * (highDistinct n a).ncard ≤ P n := by
  classical
  let F := (Σ p : highDistinct n a, ↥p.val.parts.toFinset)
  let e₀ : F ↪ (Σ p : noOnes n, ↥p.val.parts.toFinset) :=
    ⟨(fun a : F => ⟨⟨a.1.val, a.1.prop.1⟩,a.2⟩), by
        rintro ⟨p,k⟩ ⟨q,j⟩ h
        have hp : p = q := Subtype.ext
          (congrArg (fun a : Σ b : noOnes n, ↥b.val.parts.toFinset => a.1.val) h)
        subst q
        have hk : k.val = j.val := congrArg
          (fun a : Σ b : noOnes n, ↥b.val.parts.toFinset => a.2.val) h
        have he : k = j := Subtype.ext hk
        subst j
        rfl⟩
  let e : F ↪ n.Partition := e₀.trans fromMarked
  let : Fintype (highDistinct n a) := Fintype.ofFinite _
  have h := Nat.card_le_card_of_injective e e.injective
  change Nat.card F ≤ P n at h
  rw [Nat.card_eq_fintype_card] at h
  change Fintype.card (Σ p : highDistinct n a, ↥p.val.parts.toFinset) ≤ P n at h
  rw [Fintype.card_sigma] at h
  have ha (p : highDistinct n a) : a ≤ Fintype.card ↥p.val.parts.toFinset := by
    rw [Fintype.card_coe]
    exact p.prop.2
  calc
    _ = ∑ _p : highDistinct n a, a := by simp [Set.ncard_def, Nat.mul_comm]
    _ ≤ ∑ p : highDistinct n a, Fintype.card ↥p.val.parts.toFinset := Finset.sum_le_sum fun p _ => ha p
    _ ≤ P n := h

theorem noOnes_count (n : ℕ) (hn : 1 ≤ n) :
    (noOnes n).ncard = P n - P (n-1) := by
  have he : noOnes n = (OMA_MO420865_Typical.atLeast n 1 1)ᶜ := by
    ext p
    change p.parts.count 1 = 0 ↔ ¬1 ≤ p.parts.count 1
    omega
  rw [he, Set.ncard_compl, OMA_MO420865_Typical.ncard_atLeast (by decide) (by simpa using hn)]
  rfl

theorem noOnes_split (n a : ℕ) : (noOnes n).ncard =
    (highDistinct n a).ncard + (lowDistinct n a).ncard := by
  have he : noOnes n = highDistinct n a ∪ lowDistinct n a := by
    ext p
    change p ∈ noOnes n ↔
      (p ∈ noOnes n ∧ a ≤ p.parts.toFinset.card) ∨ (p ∈ noOnes n ∧ p.parts.toFinset.card < a)
    constructor
    · intro h; by_cases hc : a ≤ p.parts.toFinset.card
      · exact Or.inl ⟨h,hc⟩
      · exact Or.inr ⟨h,by omega⟩
    · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
  rw [he]
  apply Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)
  rw [Set.disjoint_left]
  rintro p ⟨_,h1⟩ ⟨_,h2⟩
  exact (Nat.not_lt_of_ge h1) h2

/-- A lower bound on the distinct sizes in the good bucket and a small exceptional count
suffice to control a *single* increment by 1/(4r) of the count at the right endpoint. -/
theorem local_gap (n a r : ℕ) (ha : 25*r ≤ 6*a)
    (hbad : 100*r*(lowDistinct n a).ncard ≤ P n) :
    4*r*(noOnes n).ncard ≤ P n := by
  have hgood := distinct_mark_bound n a
  have hg := Nat.mul_le_mul_right (highDistinct n a).ncard ha
  have hb := Nat.mul_le_mul_left 6 hgood
  rw [noOnes_split n a, Nat.mul_add]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 25)
  nlinarith [show 25*(4*r*(highDistinct n a).ncard + 4*r*(lowDistinct n a).ncard) =
    4*(25*r*(highDistinct n a).ncard) + 100*r*(lowDistinct n a).ncard by ring,
    show 6*(a*(highDistinct n a).ncard) = (6*a)*(highDistinct n a).ncard by ring]

/-- Sum a uniform increment bound over the final r steps before n. -/
theorem shift_of_local_gap (n r : ℕ) (hr : r ≤ n)
    (hgap : ∀ m, n-r < m → m ≤ n → 4*r*(noOnes m).ncard ≤ P m) :
    3*P n ≤ 4*P (n-r) := by
  by_cases hr0 : r = 0
  · subst r; simp; omega
  have hshift : ∀ j ≤ r, 4*r*P (n-r+j) ≤ 4*r*P (n-r) + j*P n := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have hmn : n-r+j+1 ≤ n := by omega
      have h2 := hgap (n-r+j+1) (by omega) hmn
      have h3 := OMA_MO420865_Typical.monotone_P hmn
      have h4 := Nat.mul_le_mul_left (4*r)
        (OMA_MO420865_Typical.monotone_P (show n-r+j ≤ n-r+j+1 by omega))
      rw [noOnes_count _ (by omega), Nat.add_sub_cancel, Nat.mul_sub_left_distrib] at h2
      change 4*r*P (n-r+j+1) ≤ 4*r*P (n-r) + (j+1)*P n
      rw [Nat.add_mul j 1, Nat.one_mul]
      omega
  have he := hshift r le_rfl
  rw [Nat.sub_add_cancel hr] at he
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hr0)
  nlinarith [show 4*r*P n = r*(3*P n)+r*P n by ring,
    show 4*r*P (n-r) = r*(4*P (n-r)) by ring]

def distinctThreshold (n : ℕ) : ℕ := 9*n.sqrt/20

/-- A polynomially small exceptional bucket suffices to finish the exact ratio,
with no need for log-concavity or a uniform short-shift asymptotic. -/
theorem shift_of_rare_small_distinct (n : ℕ) (hn : 10000 ≤ n)
    (hrare : ∀ m, n-low n < m → m ≤ n →
      12 * m.sqrt * (lowDistinct m (distinctThreshold m)).ncard ≤ P m) :
    3*P n ≤ 4*P (n-low n) := by
  have hsv : 100 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have hrn : low n ≤ n := (Nat.div_le_self ..).trans (Nat.sqrt_le_self n)
  apply shift_of_local_gap n (low n) hrn
  intro m hmn hmn'
  have hs : n.sqrt-1 ≤ m.sqrt := by
    apply Nat.le_sqrt.mpr
    have hr : low n ≤ n.sqrt := Nat.div_le_self ..
    have hss := Nat.sqrt_le n
    have hnq : (n.sqrt-1)*(n.sqrt-1) + n.sqrt ≤ n.sqrt*n.sqrt := by
      have he : n.sqrt-1+1 = n.sqrt := Nat.sub_add_cancel (by omega)
      nlinarith
    omega
  apply local_gap m (distinctThreshold m) (low n)
  · unfold low distinctThreshold
    omega
  · have hcoeff : 100*low n ≤ 12*m.sqrt := by unfold low; omega
    exact (Nat.mul_le_mul_right _ hcoeff).trans (hrare m hmn hmn')



end OMA_MO420865_Ones


/- PartitionTypicalTail -/

namespace OMA_MO420865_Typical
open Multiset

private theorem distinct_part_sum_le {m : ℕ} (p : m.Partition) (s : Finset ℕ) :
    (∑ k ∈ s, if k ∈ p.parts then k else 0) ≤ m := by
  classical
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ k ∈ p.parts.toFinset, k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk; simpa using (Finset.mem_filter.mp hk).2
      · intros; omega
    _ ≤ m := by
      have hd : p.parts.dedup ≤ p.parts := Multiset.dedup_le _
      obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hd
      have hh := congrArg Multiset.sum hu
      rw [p.parts_sum, Multiset.sum_add] at hh
      change (p.parts.dedup.map id).sum ≤ m
      simpa using (show p.parts.dedup.sum ≤ m by omega)

private theorem summing_presence {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    (∑ p : m.Partition, if k ∈ p.parts then k else 0) = P (m-k)*k := by
  classical
  have he : ((Finset.univ : Finset m.Partition).filter (fun p => k ∈ p.parts)).card =
      P (m-k) := by
    rw [← Set.ncard_coe_finset]
    convert ncard_atLeast (n := m) (r := 1) hk (by simpa) using 1
    · congr 1
      ext p
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, atLeast, Set.mem_ofPred_eq]; exact Multiset.count_pos.symm
    · simp
  rw [← Finset.sum_filter]
  simp [he]

/-- At least one doubling of p over a square-root-sized window, via marked part sizes.
This uses no partition asymptotics. -/
theorem square_window (m h : ℕ) (hh : 0 < h) (hm : 2*h ≤ m) :
    h*h*P (m-2*h) ≤ m*P m := by
  classical
  let I := Finset.Ico h (2*h)
  have hI : I.card = h := by simp [I]; omega
  calc
    _ = ∑ _k ∈ I, h*P (m-2*h) := by simp [hI, Nat.mul_assoc]
    _ ≤ ∑ k ∈ I, (∑ p : m.Partition, if k ∈ p.parts then k else 0) := by
      apply Finset.sum_le_sum
      intro k hk
      have hf := Finset.mem_Ico.mp hk
      rw [summing_presence (by omega) (by omega), Nat.mul_comm _ k]
      exact Nat.mul_le_mul hf.1 (monotone_P (Nat.sub_le_sub_left (by omega) m))
    _ = ∑ p : m.Partition, ∑ k ∈ I, if k ∈ p.parts then k else 0 := Finset.sum_comm
    _ ≤ ∑ _p : m.Partition, m := Finset.sum_le_sum fun p _ => distinct_part_sum_le p I
    _ = _ := by simp [P, Nat.card_eq_fintype_card, Nat.mul_comm]

private theorem two_shift {n m h : ℕ} (hm : 2*h ≤ m) (hmn : m ≤ n) (hh : 0 < h)
    (hhn : 2*n ≤ h*h) : 2 * P (m-2*h) ≤ P m := by
  have hwin := square_window m h hh hm
  have hmpos : 0 < m := by omega
  apply Nat.le_of_mul_le_mul_left _ hmpos
  calc
    _ = (2*m)*P (m-2*h) := by ring
    _ ≤ h*h*P (m-2*h) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ m*P m := hwin

theorem iterated_window (n h t : ℕ) (hh : 0 < h) (hg : 2*n ≤ h*h)
    (ht : t*(2*h) ≤ n) : 2^t * P (n-t*(2*h)) ≤ P n := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht' : t*(2*h) ≤ n := by rw [Nat.succ_mul] at ht; omega
    have hmove : 2*h ≤ n-t*(2*h) := by rw [Nat.succ_mul] at ht; omega
    have hs := two_shift (n := n) hmove (Nat.sub_le ..) hh hg
    have heq : n-(t+1)*(2*h) = (n-t*(2*h))-2*h := by rw [Nat.succ_mul]; omega
    calc
      _ = 2^t*(2*P ((n-t*(2*h))-2*h)) := by rw [heq, pow_succ, Nat.mul_assoc]
      _ ≤ 2^t*P (n-t*(2*h)) := Nat.mul_le_mul_left _ hs
      _ ≤ P n := ih ht'

private theorem poly_le_pow {l : ℕ} (hl : 20 ≤ l) : 64*(l+4)^2+1 ≤ 2^l := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ (2 : ℕ) l]
    have hq : 1 ≤ l*l := Nat.mul_pos (by omega) (by omega)
    nlinarith

/-- The entire upper-tail input follows from elementary finite marked-part counting.
The threshold 2^20 is chosen only to keep the logarithm/square-root arithmetic simple. -/
theorem upper_tail (n : ℕ) (hn : 2^20 ≤ n) :
    8 * (n*P (n-2*high n)) ≤ P n := by
  let s := Nat.sqrt n
  let l := (n+1).log2
  let h := 2*(s+1)
  have hh : 0 < h := by dsimp [h]; omega
  have hspos : 1 ≤ s := by
    dsimp [s]; apply Nat.le_sqrt.mpr; omega
  have hl : 20 ≤ l := (Nat.le_log2 (by omega : n+1 ≠ 0)).2 (by omega)
  have hpow : 2^l ≤ n+1 := (Nat.le_log2 (by omega : n+1 ≠ 0)).1 (by rfl)
  have hpoly := poly_le_pow hl
  have small : 8*(l+4) ≤ s := by
    apply Nat.le_sqrt.mpr
    calc
      _ = 64*(l+4)^2 := by ring
      _ ≤ n := by omega
  have hsn := Nat.sqrt_le n
  change s*s ≤ n at hsn
  have hg : 2*n ≤ h*h := by
    have hnlt := Nat.lt_succ_sqrt n
    change n < (s+1)*(s+1) at hnlt
    dsimp [h]; nlinarith
  have hth : (l+4)*(2*h) ≤ n := by
    calc
      _ ≤ (8*(l+4))*s := by
        have hx : 4*(s+1) ≤ 8*s := by omega
        dsimp [h]
        nlinarith [Nat.mul_le_mul_left (l+4) hx]
      _ ≤ s*s := Nat.mul_le_mul_right s small
      _ ≤ n := hsn
  have hwin := iterated_window n h (l+4) hh hg hth
  have hwidth : (l+4)*(2*h) ≤ 2*high n := by
    change (l+4)*(2*(2*(s+1))) ≤ 2*(10*s*(l+1)+1)
    have hx := Nat.mul_le_mul (show l+4 ≤ 2*(l+1) by omega) (show 4*(s+1) ≤ 8*s by omega)
    nlinarith
  have hpower : 8*n ≤ 2^(l+4) := by
    have hc := Nat.lt_log2_self (n := n+1)
    change n+1 < 2^(l+1) at hc
    calc
      _ ≤ 8*2^(l+1) := Nat.mul_le_mul_left 8 (by omega)
      _ = 2^(l+1) * 2^3 := by rw [Nat.mul_comm 8]; rfl
      _ = 2^(l+4) := by rw [← pow_add]
  calc
    _ = (8*n)*P (n-2*high n) := by ring
    _ ≤ 2^(l+4)*P (n-(l+4)*(2*h)) :=
      Nat.mul_le_mul hpower (monotone_P (Nat.sub_le_sub_left hwidth n))
    _ ≤ P n := hwin

theorem first_branch_one_input (n : ℕ) (hn : 2^20 ≤ n)
    (h₁ : 3 * P n ≤ 4 * P (n-low n)) :
    {p : n.Partition | ¬ typical n p}.ncard ≤ (sector n 1).ncard := by
  have hs : 20 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  apply atypical_le_odd_of_shifts n _ h₁ (upper_tail n hn)
  dsimp [low]; omega


end OMA_MO420865_Typical


/- PartitionSign -/

/-! Finite signed-partition identities underlying the last conjunct of mo-420865.R1.H3. -/
namespace OMA_MO420865_Sign
open Multiset

/-- Equality with the paper's even-sign convention, using precisely the parity test of
`OMA.R_mo_420865_R1.oddPart_iff`. -/
def evenSign {n : ℕ} (p : n.Partition) : Prop := ¬ (n + p.parts.card) % 2 = 1

private def addPart {m n k : ℕ} (hk : 0 < k) (hm : k + m = n)
    (p : m.Partition) : n.Partition where
  parts := k ::ₘ p.parts
  parts_pos := by
    intro i hi
    rcases mem_cons.mp hi with h|h
    · exact h ▸ hk
    · exact p.parts_pos h
  parts_sum := by simp [p.parts_sum, hm]

private theorem addPart_inj {m n k : ℕ} (hk : 0 < k) (hm : k + m = n) :
    Function.Injective (addPart hk hm) := by
  intro p q h
  apply Nat.Partition.ext
  have he := congrArg (fun r : n.Partition => r.parts.erase k) h
  simpa [addPart] using he

private theorem addPart_even_iff {m n k : ℕ} (hk : 0 < k) (hm : k + m = n)
    (hodd : Odd k) (p : m.Partition) : evenSign (addPart hk hm p) ↔ evenSign p := by
  obtain ⟨j,hj⟩ := hodd
  simp only [evenSign,addPart,Multiset.card_cons]
  omega

private def removePart {n k : ℕ} (q : n.Partition) (h : k ∈ q.parts) : (n-k).Partition where
  parts := q.parts.erase k
  parts_pos := fun hm => q.parts_pos (Multiset.erase_subset k q.parts hm)
  parts_sum := by
    have hs := congrArg Multiset.sum (Multiset.cons_erase h)
    simp only [Multiset.sum_cons, q.parts_sum] at hs
    omega

/-- Erasing exactly one occurrence of k preserves sign for odd k, even when k is repeated. -/
def evenWithPartEquiv {n k : ℕ} (hkn : k ≤ n) (ho : Odd k) :
    {p : (n-k).Partition // evenSign p} ≃ {q : n.Partition // evenSign q ∧ k ∈ q.parts} := by
  have hk : 0 < k := by obtain ⟨j,hj⟩ := ho; omega
  have hm : k + (n-k) = n := by omega
  have undo (q : n.Partition) (h : k ∈ q.parts) :
      addPart hk hm (removePart q h) = q := Nat.Partition.ext (Multiset.cons_erase h)
  exact {
    toFun := fun p => ⟨addPart hk hm p.1, (addPart_even_iff hk hm ho _).2 p.2, by simp [addPart]⟩
    invFun := fun q => ⟨removePart q.1 q.2.2, (addPart_even_iff hk hm ho _).1
      (by rw [undo]; exact q.2.1)⟩
    left_inv := fun p => Subtype.ext (Nat.Partition.ext (Multiset.erase_cons_head k p.1.parts))
    right_inv := fun q => Subtype.ext (undo q.1 q.2.2) }

/-- The right-hand count in the third estimate is *equal* to the even-sign count at n−k. -/
theorem evenWithPart_count {n k : ℕ} (hkn : k ≤ n) (ho : Odd k) :
    {q : n.Partition | evenSign q ∧ k ∈ q.parts}.ncard =
      {p : (n-k).Partition | evenSign p}.ncard := by
  exact (Set.ncard_congr' (evenWithPartEquiv hkn ho)).symm

private def padTwo {m : ℕ} : Bool → m.Partition → (m+2).Partition
  | true  => addPart (k:=2) (by decide) (by omega)
  | false => fun p =>
    addPart (k:=1) (m:=m+1) (by decide) (by omega)
      (addPart (k:=1) (by decide) (by omega) p)

private theorem padTwo_inj {m : ℕ} (b : Bool) : Function.Injective (@padTwo m b) := by
  cases b
  · apply Function.Injective.comp <;> exact addPart_inj _ _
  · exact addPart_inj (by decide) (by omega)

private def padTag {m : ℕ} (p : m.Partition) := decide ((m + p.parts.card) % 2 = 1)

private theorem even_padTag {m : ℕ} (p : m.Partition) : evenSign (padTwo (padTag p) p) := by
  by_cases h : (m + p.parts.card) % 2 = 1
  · simp only [padTag,h,decide_true,padTwo,evenSign,addPart,Multiset.card_cons]; omega
  · simp only [padTag,h,decide_false,padTwo,evenSign,addPart,Multiset.card_cons]; omega

private def padEven {m : ℕ} (p : m.Partition) :
    Bool × {q : (m+2).Partition | evenSign q} :=
  (padTag p, ⟨padTwo (padTag p) p, even_padTag p⟩)

private theorem padEven_inj {m : ℕ} : Function.Injective (@padEven m) := by
  intro p r h
  have hb : padTag p = padTag r := congrArg Prod.fst h
  have hq : padTwo (padTag p) p = padTwo (padTag r) r :=
    congrArg (fun x => (Prod.snd x).1) h
  rw [← hb] at hq
  exact padTwo_inj _ hq

/-- Every partition of m may be tagged by one bit and padded to an even one of m+2. -/
theorem all_le_twice_even (m : ℕ) :
    Nat.card m.Partition ≤ 2 * {q : (m+2).Partition | evenSign q}.ncard := by
  have h := Nat.card_le_card_of_injective (@padEven m) padEven_inj
  simpa only [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α:=Bool),
    Fintype.card_bool] using h

/-- A bound uniform in all odd k with k+2≤n, without any partition parity asymptotics. -/
theorem all_le_twice_evenWithPart {n k : ℕ} (hk : k+2 ≤ n) (ho : Odd k) :
    Nat.card (n-k-2).Partition ≤ 2 * {q : n.Partition | evenSign q ∧ k ∈ q.parts}.ncard := by
  rw [evenWithPart_count (by omega : k ≤ n) ho]
  suffices step : ∀ u : ℕ, 2 ≤ u → Nat.card (u-2).Partition ≤ 2 * {p : u.Partition | evenSign p}.ncard by
    exact step (n-k) (by omega)
  intro u hu
  obtain ⟨m,hm⟩ : ∃ m, u=m+2 := ⟨u-2,by omega⟩
  subst u
  simpa using all_le_twice_even m

end OMA_MO420865_Sign


/- PartitionSignDirect -/

/-! A uniform combinatorial compression of distinct odd partitions. Each source part gets
a unique binary digit (multiplicity 1, 2, or 4) at a target size ≥ 3. No asymptotics. -/
namespace OMA_MO420865_SignDirect
open Multiset
private def r (b : ℕ) := (b/2)%7
private def a (b : ℕ) := b/2/7
private def layer (b : ℕ) := if r b < 4 then 0 else if r b < 6 then 1 else 2
private def key (b : ℕ) :=
  if r b < 4 then 4*a b+3+r b else if r b < 6 then 2*a b+3+(r b-4) else a b+3
private def weight (b : ℕ) := if r b < 4 then 1 else if r b < 6 then 2 else 4

private theorem key_ge (b : ℕ) : 3 ≤ key b := by unfold key; split <;> (try split) <;> omega
private theorem layer_le (b : ℕ) : layer b ≤ 2 := by unfold layer; split <;> (try split) <;> omega
private theorem slot_inj {b c : ℕ} (hb : Odd b) (hc : Odd c)
    (hl : layer b = layer c) (hk : key b = key c) : b = c := by
  rw [Nat.odd_iff] at hb hc
  by_cases h1 : r b < 4 <;> by_cases h2 : r b < 6 <;>
    by_cases h3 : r c < 4 <;> by_cases h4 : r c < 6 <;>
    simp [layer,key,h1,h2,h3,h4] at hl hk <;>
    simp_all only [r,a] <;> omega

private theorem cost (b : ℕ) : 7 * (weight b * key b) ≤ 2*b + 84 := by
  simp only [weight,key]
  split <;> (try split) <;> simp_all [r,a] <;> omega

private def digit (s : Multiset ℕ) (i : ℕ) := (s.filter (fun b => layer b = i)).map key

private theorem digit_mem {s : Multiset ℕ} {i t : ℕ} :
    t ∈ digit s i ↔ ∃ b ∈ s, layer b = i ∧ key b = t := by
  simp only [digit, mem_map, mem_filter]; aesop

private theorem digit_nd {s : Multiset ℕ} (hn : s.Nodup) (ho : ∀ b ∈ s, Odd b) (i : ℕ) :
    (digit s i).Nodup := by
  apply (Multiset.nodup_map_iff_of_inj_on ?_).2 (hn.filter _)
  intro b hb c hc he
  obtain ⟨hb',hbi⟩ := mem_filter.mp hb
  obtain ⟨hc',hci⟩ := mem_filter.mp hc
  exact slot_inj (ho b hb') (ho c hc') (hbi.trans hci.symm) he

private def code (s : Multiset ℕ) := digit s 0 + 2 • digit s 1 + 4 • digit s 2

private theorem digits_recover {s u : Multiset ℕ} (hs : s.Nodup) (hu : u.Nodup)
    (hos : ∀ b ∈ s, Odd b) (hou : ∀ b ∈ u, Odd b) (he : code s = code u) :
    ∀ i, i ≤ 2 → digit s i = digit u i := by
  intro i hi
  apply Multiset.ext.mpr
  intro t
  have hh := congrArg (Multiset.count t) he
  simp only [code,count_add,count_nsmul] at hh
  have h0 := nodup_iff_count_le_one.mp (digit_nd hs hos 0) t
  have h1 := nodup_iff_count_le_one.mp (digit_nd hs hos 1) t
  have h2 := nodup_iff_count_le_one.mp (digit_nd hs hos 2) t
  have h3 := nodup_iff_count_le_one.mp (digit_nd hu hou 0) t
  have h4 := nodup_iff_count_le_one.mp (digit_nd hu hou 1) t
  have h5 := nodup_iff_count_le_one.mp (digit_nd hu hou 2) t
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl <;> omega

private theorem recover_mem {s u : Multiset ℕ} (hos : ∀ b ∈ s, Odd b) (hou : ∀ b ∈ u, Odd b)
    (he : ∀ i, i≤2 → digit s i = digit u i) : s ⊆ u := by
  intro x hx
  have h : key x ∈ digit s (layer x) := digit_mem.mpr ⟨x,hx,rfl,rfl⟩
  rw [he _ (layer_le x)] at h
  obtain ⟨b,hb,hl,hk⟩ := digit_mem.mp h
  rwa [← slot_inj (hou b hb) (hos x hx) hl hk]

private theorem code_inj {s u : Multiset ℕ} (hs : s.Nodup) (hu : u.Nodup)
    (hos : ∀ b ∈ s, Odd b) (hou : ∀ b ∈ u, Odd b) (he : code s = code u) : s=u := by
  have hh := digits_recover hs hu hos hou he
  exact le_antisymm ((Multiset.le_iff_subset hs).mpr (recover_mem hos hou hh))
    ((Multiset.le_iff_subset hu).mpr (recover_mem hou hos (fun i hi => (hh i hi).symm)))

private theorem code_cons_sum (b : ℕ) (s : Multiset ℕ) :
    (code (b ::ₘ s)).sum = weight b * key b + (code s).sum := by
  have hd (i : ℕ) : digit (b ::ₘ s) i = if layer b = i then key b ::ₘ digit s i else digit s i := by
    by_cases h : layer b = i <;> simp [digit,h]
  simp only [code, Multiset.sum_add, Multiset.sum_nsmul, hd]
  by_cases h0 : r b < 4 <;> by_cases h1 : r b < 6 <;>
    simp [weight,layer,h0,h1] <;> omega

private theorem cost1 (s : Multiset ℕ) : 7*(code s).sum ≤ 2*s.sum + 84*s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [code,digit]
  | cons b s ih => rw [code_cons_sum,Multiset.sum_cons,Multiset.card_cons]; have h:=cost b; omega

private theorem card_small_le (s : Multiset ℕ) (h : s.Nodup) :
    (s.filter (· < 504)).card ≤ 504 := by
  have hn := h.filter (· < 504)
  let f : Finset ℕ := ⟨s.filter (· < 504),hn⟩
  have hc : f ⊆ Finset.range 504 := fun x hx =>
    Finset.mem_range.mpr (mem_filter.mp (show x ∈ s.filter (· < 504) from hx)).2
  simpa [f] using Finset.card_le_card hc

private theorem budget (s : Multiset ℕ) : 504*s.card ≤ s.sum + 504*(s.filter (· < 504)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih => by_cases h : b<504 <;> simp [h] <;> omega

private theorem packed_cost (s : Multiset ℕ) (hn : s.Nodup) :
    42*(code s).sum ≤ 13*s.sum + 254016 := by
  have h1 := cost1 s
  have h2 := budget s
  have h3 := card_small_le s hn
  omega

private theorem no_small (s : Multiset ℕ) : ∀ t ∈ code s, 3 ≤ t := by
  intro t ht
  have z (j : ℕ) (h : t ∈ digit s j) : 3 ≤ t := by
    obtain ⟨b,_,_,rfl⟩ := digit_mem.mp h
    exact key_ge b
  simp only [code,Multiset.mem_add,Multiset.mem_nsmul] at ht
  rcases ht with (h|h)|h
  · exact z 0 h
  · exact z 1 h.2
  · exact z 2 h.2

private def fill (m : ℕ) (s : Multiset ℕ) :=
  if ((code s).sum + (code s).card) % 2 = 1 then
    2 ::ₘ replicate (m - (code s).sum - 2) 1
  else replicate (m - (code s).sum) 1

private theorem fill_sum {m : ℕ} {s : Multiset ℕ} (h : (code s).sum + 2 ≤ m) :
    (code s + fill m s).sum = m := by
  unfold fill
  split <;> simp [sum_replicate] <;> omega

private theorem fill_even {m : ℕ} {s : Multiset ℕ} (h : (code s).sum + 2 ≤ m) :
    ¬(m + (code s + fill m s).card) % 2 = 1 := by
  unfold fill
  split <;> simp <;> omega

private theorem fill_mem {m : ℕ} {s : Multiset ℕ} {t : ℕ} (ht : t ∈ fill m s) :
    t=1 ∨ t=2 := by
  unfold fill at ht
  split at ht
  · rcases mem_cons.mp ht with h|h
    · exact Or.inr h
    · exact Or.inl (Multiset.eq_of_mem_replicate h)
  · exact Or.inl (Multiset.eq_of_mem_replicate ht)

private theorem recover (m : ℕ) (s : Multiset ℕ) :
    (code s + fill m s).filter (3 ≤ ·) = code s := by
  rw [filter_add,filter_eq_self.mpr (no_small s)]
  have : (fill m s).filter (3 ≤ ·) = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro i hi
    obtain ⟨hf,hge⟩ := mem_filter.mp hi
    rcases fill_mem hf with rfl|rfl <;> omega
  simp [this]

private def pack {m : ℕ} (s : Multiset ℕ) (h : (code s).sum + 2 ≤ m) :
    {q : m.Partition | OMA_MO420865_Sign.evenSign q} :=
  ⟨⟨code s + fill m s, fun ht => by
      rcases mem_add.mp ht with h1|h1
      · have := no_small s _ h1; omega
      · rcases fill_mem h1 with rfl|rfl <;> decide, fill_sum h⟩, fill_even h⟩

/-- Uniform direct injection; `k ≥ 2n/3` is not needed. -/
theorem distinctOdd_le_evenWithPart {n k : ℕ} (hn : 255000 ≤ n)
    (hk : k ≤ 2*n/3+3) (ho : Odd k) :
    {p : n.Partition | p.parts.Nodup ∧ ∀ b ∈ p.parts, Odd b}.ncard ≤
    {q : n.Partition | OMA_MO420865_Sign.evenSign q ∧ k ∈ q.parts}.ncard := by
  rw [OMA_MO420865_Sign.evenWithPart_count (by omega : k ≤ n) ho]
  let S := {p : n.Partition | p.parts.Nodup ∧ ∀ b ∈ p.parts, Odd b}
  have bound (p : S) : (code p.1.parts).sum + 2 ≤ n-k := by
    have hb := packed_cost p.1.parts p.2.1
    rw [p.1.parts_sum] at hb
    omega
  let f : S → {q : (n-k).Partition | OMA_MO420865_Sign.evenSign q} :=
    fun p => pack p.1.parts (bound p)
  apply Nat.card_le_card_of_injective f
  intro p q eq
  have h := congrArg (fun v : {q : (n-k).Partition | OMA_MO420865_Sign.evenSign q} =>
    v.1.parts.filter (3 ≤ ·)) eq
  change (code p.1.parts + fill (n-k) p.1.parts).filter _ =
    (code q.1.parts + fill (n-k) q.1.parts).filter _ at h
  rw [recover,recover] at h
  exact Subtype.ext (Nat.Partition.ext (code_inj p.2.1 q.2.1 p.2.2 q.2.2 h))

end OMA_MO420865_SignDirect


/- PartitionRough -/

/-! The finite combinatorial lower bound for the odd rough partitions in mo-420865.R1.H3. -/

namespace OMA_MO420865_Rough

open Multiset

/-- The classes with odd permutation sign, precisely `b` ones, and no parts of size `2…d`. -/
def oddRough (n d b : ℕ) (q : n.Partition) : Prop :=
  (n + q.parts.card) % 2 = 1 ∧ q.parts.count 1 = b ∧
    ∀ k, 2 ≤ k → k ≤ d → q.parts.count k = 0

private def core {m : ℕ} (d : ℕ) (p : m.Partition) : Multiset ℕ :=
  p.parts.filter (d < ·)

private def pad (n m b : ℕ) (c : Multiset ℕ) : Multiset ℕ :=
  let r := n - b - c.sum
  if (n + c.card + b + 1) % 2 = 1 then {r} else {m+1} + {r - (m+1)}

private theorem sum_le {s t : Multiset ℕ} (h : s ≤ t) : s.sum ≤ t.sum := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [Multiset.sum_add]
  omega

private theorem sum_ones (b : ℕ) : (replicate b (1 : ℕ)).sum = b := by
  simp [Multiset.sum_replicate]

private theorem sum_core_le {m d : ℕ} (p : m.Partition) : (core d p).sum ≤ m := by
  exact (sum_le (Multiset.filter_le ..)).trans_eq p.parts_sum

private theorem le_count_parts {m : ℕ} (p : m.Partition) (k : ℕ) : p.parts.count k ≤ m := by
  have hc : (replicate (p.parts.count k) k) ≤ p.parts :=
    Multiset.le_iff_count.2 (by
      intro i
      by_cases hi : k = i
      · subst i; simp
      · simp [count_replicate, hi])
  have hs := sum_le hc
  rw [p.parts_sum, Multiset.sum_replicate, nsmul_eq_mul] at hs
  by_cases hk : k = 0
  · subst k; have hn : 0 ∉ p.parts := fun h => Nat.lt_irrefl 0 (p.parts_pos h)
    simp [count_eq_zero_of_notMem hn]
  · exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk)).trans hs

private theorem mem_pad_gt {n m b : ℕ} {c : Multiset ℕ} (hs : c.sum ≤ m)
    (hn : 3*m+b+2 ≤ n) {x : ℕ} (hx : x ∈ pad n m b c) : m < x := by
  unfold pad at hx
  dsimp only at hx
  split at hx
  · rw [mem_singleton] at hx
    omega
  · simp only [mem_add, mem_singleton] at hx
    omega

private theorem sum_pad {n m b : ℕ} {c : Multiset ℕ} (hs : c.sum ≤ m)
    (hn : 3*m+b+2 ≤ n) : (pad n m b c).sum = n-b-c.sum := by
  unfold pad
  dsimp only
  split
  · simp
  · simp only [sum_add, sum_singleton]
    omega

private theorem odd_pad (n m b : ℕ) (c : Multiset ℕ) :
    (n + (c + replicate b 1 + pad n m b c).card) % 2 = 1 := by
  unfold pad
  dsimp only
  split <;> simp only [card_add, card_singleton, card_replicate] <;> omega

private def padded {n m d b : ℕ} (hn : 3*m+b+2 ≤ n)
    (p : m.Partition) : n.Partition where
  parts := core d p + replicate b 1 + pad n m b (core d p)
  parts_pos := by
    intro k hk
    rcases Multiset.mem_add.mp hk with h | h
    · rcases Multiset.mem_add.mp h with h | h
      · exact p.parts_pos (Multiset.mem_of_mem_filter h)
      · rw [(Multiset.mem_replicate.mp h).2]; decide
    · have := mem_pad_gt (sum_core_le p) hn h
      omega
  parts_sum := by
    simp only [Multiset.sum_add, sum_ones]
    rw [sum_pad (sum_core_le p) hn]
    have := sum_core_le (d := d) p
    omega

private theorem padded_rough {n m d b : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m)
    (hn : 3*m+b+2 ≤ n) (p : m.Partition) :
    oddRough n d b (padded (d := d) hn p) := by
  refine ⟨odd_pad n m b (core d p), ?_, ?_⟩
  · have h₁ : (core d p).count 1 = 0 :=
      Multiset.count_filter_of_neg (Nat.not_lt.mpr hd)
    have h₂ : (pad n m b (core d p)).count 1 = 0 :=
      count_eq_zero_of_notMem fun h => (Nat.not_lt.mpr (hd.trans hdm)) (mem_pad_gt (sum_core_le p) hn h)
    simp [padded, h₁, h₂]
  · intro k hk hkd
    have h₁ : (core d p).count k = 0 :=
      Multiset.count_filter_of_neg (Nat.not_lt.mpr hkd)
    have h₂ : (pad n m b (core d p)).count k = 0 :=
      count_eq_zero_of_notMem fun h => (Nat.not_lt.mpr (hkd.trans hdm)) (mem_pad_gt (sum_core_le p) hn h)
    have hne : (1 : ℕ) ≠ k := by omega
    simp [padded, h₁, h₂, count_replicate, hne]

private theorem recover_core {n m d b : ℕ} (hd : 1 ≤ d)
    (hn : 3*m+b+2 ≤ n) (p : m.Partition) :
    (padded (d := d) hn p).parts.filter (fun k => d < k ∧ k ≤ m) = core d p := by
  rw [padded, Multiset.filter_add, Multiset.filter_add]
  have h₁ : (core d p).filter (fun k => d < k ∧ k ≤ m) = core d p := by
    apply Multiset.filter_eq_self.mpr
    intro k hk
    exact ⟨(Multiset.mem_filter.mp hk).2, p.le_of_mem_parts (Multiset.mem_of_mem_filter hk)⟩
  have h₂ : (replicate b 1).filter (fun k => d < k ∧ k ≤ m) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro k hk hk'
    have hq := (Multiset.mem_replicate.mp hk).2
    omega
  have h₃ : (pad n m b (core d p)).filter (fun k => d < k ∧ k ≤ m) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro k hk hk'
    exact (Nat.not_lt.mpr hk'.2) (mem_pad_gt (sum_core_le p) hn hk)
  simp [h₁, h₂, h₃]

/-- The number of odd rough partitions of `n` times the maximum number of possible small-part
multiplicity vectors bounds every partition of `m`. Padding in one or two parts selects the
target sign without interfering with recovery of the original large parts. -/
theorem card_partition_le_oddRough_mul (n m d b : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m)
    (hn : 3*m+b+2 ≤ n) :
    Nat.card m.Partition ≤ Nat.card {p : n.Partition // oddRough n d b p} * (m+1)^d := by
  let f : m.Partition → {p : n.Partition // oddRough n d b p} × (Fin d → Fin (m+1)) :=
    fun p => (⟨padded hn p, padded_rough hd hdm hn p⟩,
      fun k => ⟨p.parts.count (k.val+1), Nat.lt_succ_of_le (le_count_parts p _)⟩)
  have hf : Function.Injective f := by
    intro p q hpq
    have he : padded (d := d) hn p = padded (d := d) hn q :=
      congrArg (fun x => x.1.val) hpq
    have hc : core d p = core d q := by
      rw [← recover_core hd hn p, ← recover_core hd hn q, he]
    apply Nat.Partition.ext
    apply Multiset.ext.mpr
    intro k
    by_cases h0 : k = 0
    · subst k
      have hp0 : 0 ∉ p.parts := fun h => Nat.lt_irrefl 0 (p.parts_pos h)
      have hq0 : 0 ∉ q.parts := fun h => Nat.lt_irrefl 0 (q.parts_pos h)
      simp [count_eq_zero_of_notMem hp0, count_eq_zero_of_notMem hq0]
    by_cases hk : k ≤ d
    · let i : Fin d := ⟨k-1, by omega⟩
      have hi : i.val+1 = k := by dsimp [i]; omega
      have hx := congrArg (fun x => (x.2 i).val) hpq
      change p.parts.count (i.val+1) = q.parts.count (i.val+1) at hx
      simpa only [hi] using hx
    · have hdk : d < k := Nat.lt_of_not_ge hk
      have hx := congrArg (Multiset.count k) hc
      simpa only [core, Multiset.count_filter_of_pos hdk] using hx
  have h := Nat.card_le_card_of_injective f hf
  simpa [Nat.card_prod, Nat.card_fun] using h

end OMA_MO420865_Rough


/- PartitionRoughDirectPad -/

/-! Exact parity-selectable padding using two adjacent part sizes. -/
namespace OMA_MO420865_Rough

open Multiset

private def padding (a r parityBase : ℕ) : Multiset ℕ :=
  let q := r / a
  let s := r % a
  if (parityBase + q) % 2 = 1 then
    replicate (q - s) a + replicate s (a+1)
  else
    replicate (q - s - (a+1)) a + replicate (s+a) (a+1)

private theorem pad_q_pos {a r : ℕ} (ha : 0 < a) (hr : 2*a*a ≤ r) :
    2*a ≤ r/a :=
  (Nat.le_div_iff_mul_le ha).2 hr

private theorem pad_num_bounds {a r : ℕ} (ha : 0 < a) (hr : 2*a*a ≤ r) :
    r % a ≤ r/a ∧ a+1 ≤ r/a - r%a := by
  have hq := pad_q_pos ha hr
  have hs := Nat.mod_lt r ha
  omega

private theorem mem_padding {a r P x : ℕ} (h : x ∈ padding a r P) :
    x = a ∨ x = a+1 := by
  unfold padding at h
  dsimp only at h
  split at h <;> rcases mem_add.mp h with h|h
  · exact Or.inl (mem_replicate.mp h).2
  · exact Or.inr (mem_replicate.mp h).2
  · exact Or.inl (mem_replicate.mp h).2
  · exact Or.inr (mem_replicate.mp h).2

private theorem pad_sum {a r P : ℕ} (ha : 0 < a) (hr : 2*a*a ≤ r) :
    (padding a r P).sum = r := by
  obtain ⟨h₁,h₂⟩ := pad_num_bounds ha hr
  have h₃ := Nat.mod_add_div r a
  unfold padding
  dsimp only
  split <;> simp only [sum_add, sum_replicate, nsmul_eq_mul, Nat.cast_id]
  · rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul,
      Nat.sub_add_cancel h₁, Nat.mul_comm (r/a) a, Nat.add_comm]
    exact h₃
  · rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul]
    have hz : r/a - r%a - (a+1) + (r%a+a) = r/a-1 := by omega
    rw [hz]
    have hh : (r/a-1)*a + a = (r/a)*a := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel]
      omega
    rw [Nat.add_comm (r%a) a, ← Nat.add_assoc, hh, Nat.mul_comm (r/a) a, Nat.add_comm]
    exact h₃

private theorem pad_odd {a r P : ℕ} (ha : 0 < a) (hr : 2*a*a ≤ r) :
    (P + (padding a r P).card) % 2 = 1 := by
  obtain ⟨h₁,h₂⟩ := pad_num_bounds ha hr
  unfold padding
  dsimp only
  split <;> simp only [card_add, card_replicate] <;> omega

/-- Codewords whose symbols all exceed the two reserved padding sizes `d+1,d+2`, leaving
sufficient room for the exact target sum and either parity. -/
def RoughCode (n d b : ℕ) :=
  {c : Multiset ℕ // (∀ x ∈ c, d+2 < x) ∧ c.sum+b+2*(d+1)*(d+1) ≤ n}

private def roughCodePartition {n d b : ℕ} (hd : 0 < d) (c : RoughCode n d b) : n.Partition where
  parts := c.val + replicate b 1 +
    padding (d+1) (n-b-c.val.sum) (n+c.val.card+b)
  parts_pos := by
    intro x hx
    rcases mem_add.mp hx with he | hp
    · rcases mem_add.mp he with hc|h₁
      · have := c.prop.1 x hc
        omega
      · have := (mem_replicate.mp h₁).2
        omega
    · have := mem_padding hp
      omega
  parts_sum := by
    have h := c.prop.2
    have hr : 2*(d+1)*(d+1) ≤ n-b-c.val.sum := by omega
    have ho : (replicate b (1:ℕ)).sum = b := by simp
    simp only [sum_add, ho, pad_sum (by omega : 0 < d+1) hr]
    omega

private theorem roughCodePartition_spec {n d b : ℕ} (hd : 0 < d)
    (c : RoughCode n d b) : oddRough n d b (roughCodePartition hd c) := by
  have h := c.prop.2
  have hr : 2*(d+1)*(d+1) ≤ n-b-c.val.sum := by omega
  refine ⟨?_, ?_, ?_⟩
  · have ho := pad_odd (P := n+c.val.card+b) (by omega : 0 < d+1) hr
    simpa only [roughCodePartition, card_replicate, card_add, Nat.add_assoc] using ho
  · have h₁ : c.val.count 1 = 0 :=
      count_eq_zero_of_notMem fun hx => by have := c.prop.1 1 hx; omega
    have h₂ : (padding (d+1) (n-b-c.val.sum) (n+c.val.card+b)).count 1 = 0 :=
      count_eq_zero_of_notMem fun hx => by have := mem_padding hx; omega
    simp [roughCodePartition, h₁, h₂]
  · intro k hk hkd
    have h₁ : c.val.count k = 0 :=
      count_eq_zero_of_notMem fun hx => by have := c.prop.1 k hx; omega
    have h₂ : (padding (d+1) (n-b-c.val.sum) (n+c.val.card+b)).count k = 0 :=
      count_eq_zero_of_notMem fun hx => by have := mem_padding hx; omega
    have hne : (1 : ℕ) ≠ k := by omega
    simp [roughCodePartition, h₁, h₂, count_replicate, hne]

private theorem recover_roughCode {n d b : ℕ} (hd : 0 < d) (c : RoughCode n d b) :
    (roughCodePartition hd c).parts.filter (d+2 < ·) = c.val := by
  simp only [roughCodePartition, filter_add]
  have he := filter_eq_self.mpr c.prop.1
  have h₁ : (replicate b 1).filter (d+2 < ·) = 0 := by
    apply filter_eq_nil.mpr
    intro x hx hx'
    have := (mem_replicate.mp hx).2
    omega
  have h₂ : (padding (d+1) (n-b-c.val.sum) (n+c.val.card+b)).filter (d+2 < ·) = 0 := by
    apply filter_eq_nil.mpr
    intro x hx hx'
    have := mem_padding hx
    omega
  simp [he, h₁, h₂]

/-- Pad each codeword to an odd-sign rough partition. Filtering out the small sizes
recovers the codeword, so the padding has no cost in cardinality. -/
def roughCodeEmbedding (n d b : ℕ) (hd : 0 < d) :
    RoughCode n d b ↪ {p : n.Partition // oddRough n d b p} where
  toFun c := ⟨roughCodePartition hd c, roughCodePartition_spec hd c⟩
  inj' := by
    intro x y h
    apply Subtype.ext
    have he := congrArg (fun p : {p : n.Partition // oddRough n d b p} =>
      p.val.parts.filter (d+2 < ·)) h
    simpa only [recover_roughCode] using (show
      (roughCodePartition hd x).parts.filter (d+2 < ·) =
        (roughCodePartition hd y).parts.filter (d+2 < ·) from he)

end OMA_MO420865_Rough


/- PartitionResidual -/

namespace OMA_MO420865_Residual
open Multiset

def residual (d : Nat) {n : Nat} (p : n.Partition) : Prop :=
  ∀ a > d, p.parts.count (2*a) % 2 = 0 ∧ p.parts.count a ≤ 1

def oddSets (n : Nat) : Finset (Finset Nat) :=
  ((Finset.range (n+1)).powerset).filter
    (fun s => s.val.sum ≤ n ∧ ∀ k ∈ s, Odd k)

private def large {n : Nat} (d : Nat) (p : n.Partition) :=
  p.parts.filter (fun k => 2*d < k)

private theorem large_nodup {n d : Nat} (p : n.Partition) (h : residual d p) :
    (large d p).Nodup := by
  apply nodup_iff_count_le_one.mpr
  intro k
  by_cases hk : 2*d < k
  · rw [large,count_filter_of_pos hk]
    exact (h k (by omega)).2
  · rw [large,count_filter_of_neg hk]
    omega

private theorem large_odd {n d k : Nat} (p : n.Partition) (h : residual d p)
    (hmem : k ∈ large d p) : Odd k := by
  have ⟨hp,hk⟩ := Multiset.mem_filter.mp hmem
  change 2*d < k at hk
  by_contra! hn
  have he : k % 2 = 0 := Nat.not_odd_iff.mp hn
  let a := k / 2
  have ke : k = 2*a := by dsimp [a]; omega
  have ha : d < a := by omega
  have c1 : p.parts.count k ≤ 1 := (h k (by omega)).2
  have c2 : p.parts.count k % 2 = 0 := ke ▸ (h a ha).1
  have c3 : 0 < p.parts.count k := count_pos.mpr hp
  omega

private theorem large_sum_le {n d : Nat} (p : n.Partition) : (large d p).sum ≤ n := by
  have h : large d p ≤ p.parts := filter_le _ _
  obtain ⟨u,hu⟩ := Multiset.le_iff_exists_add.mp h
  have hs := p.parts_sum
  rw [hu,Multiset.sum_add] at hs
  omega

private theorem oddSets_mem {n d : Nat} (p : n.Partition) (h : residual d p) :
    (large d p).toFinset ∈ oddSets n := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr ?_,?_,?_⟩
  · intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (p.le_of_mem_parts (Multiset.mem_of_mem_filter (Multiset.mem_toFinset.mp hk))))
  · rw [Multiset.toFinset_val,(large_nodup p h).dedup]
    exact large_sum_le p
  · intro k hk
    exact large_odd p h (Multiset.mem_toFinset.mp hk)

private theorem mult_le_n {n : Nat} (p : n.Partition) (k : Nat) : p.parts.count k ≤ n := by
  have hc : (replicate (p.parts.count k) k) ≤ p.parts := by
    apply Multiset.le_iff_count.2
    intro i
    by_cases hi : k = i
    · subst i; simp
    · simp [count_replicate, hi]
  have mono {s t : Multiset Nat} (h : s ≤ t) : s.sum ≤ t.sum := by
    obtain ⟨u,rfl⟩ := Multiset.le_iff_exists_add.mp h
    rw [Multiset.sum_add]
    omega
  have hs := mono hc
  rw [p.parts_sum, Multiset.sum_replicate,nsmul_eq_mul] at hs
  by_cases hk : k = 0
  · subst k
    have hn : 0 ∉ p.parts := fun h => Nat.lt_irrefl 0 (p.parts_pos h)
    simp [count_eq_zero_of_notMem hn]
  · exact (Nat.le_mul_of_pos_right (p.parts.count k) (Nat.pos_of_ne_zero hk)).trans (by omega)

/-- A residual partition is recovered from a distinct-odd subset of
weight ≤n, and its first 2d multiplicities. -/
theorem residual_card_upper (n d : Nat) :
    Nat.card {p : n.Partition // residual d p} ≤ (oddSets n).card*(n+1)^(2*d) := by
  let f : {p : n.Partition // residual d p} → (↥(oddSets n)) × (Fin (2*d) → Fin (n+1)) :=
    fun p => (⟨(large d p.1).toFinset,oddSets_mem p.1 p.2⟩,
      fun j => ⟨p.1.parts.count (j.val+1),Nat.lt_succ_of_le (mult_le_n _ _)⟩)
  have hf : Function.Injective f := by
    intro p q hpq
    have big : large d p.1 = large d q.1 := by
      have e := congrArg (fun x => x.1.val.val) hpq
      change (large d p.1).dedup = (large d q.1).dedup at e
      simpa only [(large_nodup _ p.2).dedup,(large_nodup _ q.2).dedup] using e
    apply Subtype.ext
    apply Nat.Partition.ext
    apply Multiset.ext.mpr
    intro k
    by_cases hzero : k=0
    · subst k
      have hp0 : 0 ∉ p.1.parts := fun h => Nat.lt_irrefl 0 (p.1.parts_pos h)
      have hq0 : 0 ∉ q.1.parts := fun h => Nat.lt_irrefl 0 (q.1.parts_pos h)
      simp [count_eq_zero_of_notMem hp0,count_eq_zero_of_notMem hq0]
    by_cases hk : k ≤ 2*d
    · let i : Fin (2*d) := ⟨k-1,by omega⟩
      have he : i.val+1=k := by dsimp [i]; omega
      have e := congrArg (fun x => (x.2 i).val) hpq
      change p.1.parts.count (i.val+1) = q.1.parts.count (i.val+1) at e
      rwa [he] at e
    · have ht := Nat.lt_of_not_ge hk
      have h := congrArg (Multiset.count k) big
      simpa only [large,Multiset.count_filter_of_pos ht] using h
  have h := Nat.card_le_card_of_injective f hf
  simpa [Nat.card_prod,Nat.card_fun, Nat.card_eq_fintype_card] using h

end OMA_MO420865_Residual


/- PartitionRoughDirect -/

/-! Encode residual partitions via a compressed upper band and binary markers. -/
namespace OMA_MO420865_Rough

open Multiset
open OMA_MO420865_Residual (residual)
private abbrev Res (n d : ℕ) := {p : n.Partition // residual d p}
private def hi {n d : ℕ} (p : Res n d) := p.val.parts.filter (2*d < ·)
private def lo {n d : ℕ} (e : ℕ) (p : Res n d) : Finset (Fin (2*d) × Fin e) :=
  Finset.univ.filter fun z => (p.val.parts.count (z.1.val+1)).testBit z.2.val
private def limit (d e : ℕ) := 2*d*e+d+3
private def marker {d e : ℕ} (z : Fin (2*d) × Fin e) : ℕ :=
  d+3+e*z.1.val+z.2.val
private def lowCode {n d : ℕ} (e : ℕ) (p : Res n d) : Multiset ℕ :=
  (lo e p).val.map marker
private def highCode {n d : ℕ} (e : ℕ) (p : Res n d) : Multiset ℕ :=
  (hi p).map (fun k => limit d e + k/2)
private def code {n d : ℕ} (e : ℕ) (p : Res n d) := lowCode e p + highCode e p

private theorem direct_sum_le {s t : Multiset ℕ} (h : s ≤ t) : s.sum ≤ t.sum := by
  obtain ⟨u,rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [sum_add]
  omega

private theorem hi_sum {n d : ℕ} (p : Res n d) : (hi p).sum ≤ n :=
  (direct_sum_le (filter_le ..)).trans_eq p.val.parts_sum

private theorem hi_nodup {n d : ℕ} (p : Res n d) : (hi p).Nodup := by
  apply Multiset.nodup_iff_count_le_one.mpr
  intro k
  by_cases hk : 2*d < k
  · rw [hi,count_filter_of_pos hk]
    exact (p.prop k (by omega)).2
  · rw [hi,count_filter_of_neg hk]
    omega

private theorem hi_odd {n d k : ℕ} (p : Res n d) (hk : k ∈ hi p) :
    k % 2 = 1 := by
  obtain ⟨hmem, hlarge⟩ := Multiset.mem_filter.mp hk
  change 2*d < k at hlarge
  by_contra! hn
  have he : k = 2*(k/2) := by omega
  have hp := p.prop (k/2) (by omega)
  have hm : p.val.parts.count k % 2 = 0 := by
    rw [he]
    exact hp.1
  have h₁ := (p.prop k (by omega)).2
  have h₂ := count_pos.mpr hmem
  omega

private theorem hi_card {n d : ℕ} (p : Res n d) : (hi p).card ≤ 2*n.sqrt+2 := by
  let r := n.sqrt
  let u := (hi p).filter (· ≤ r)
  let v := (hi p).filter (fun k => ¬ k ≤ r)
  have he : u+v = hi p := by exact filter_add_not (· ≤ r) (hi p)
  have hu : u.card ≤ r+1 := by
    have hnd : u.Nodup := (hi_nodup p).filter (· ≤ r)
    have hss : u.toFinset ⊆ Finset.range (r+1) := by
      intro k hk
      exact Finset.mem_range.mpr <| Nat.lt_succ_of_le (mem_filter.mp (mem_toFinset.mp hk)).2
    have hcard := Finset.card_le_card hss
    simpa [Multiset.toFinset_card_of_nodup hnd] using hcard
  have hv : v.card ≤ r+1 := by
    have h₁ : v.card * (r+1) ≤ v.sum := by
      simpa [nsmul_eq_mul] using (Multiset.card_nsmul_le_sum (s := v) (a := r+1)
        (by intro k hk; exact Nat.succ_le_of_lt (Nat.lt_of_not_ge (mem_filter.mp hk).2)))
    have h₂ : v.sum ≤ n := (direct_sum_le (filter_le ..)).trans (hi_sum p)
    have h₃ : n < (r+1)*(r+1) := Nat.lt_succ_sqrt n
    have h₄ := Nat.lt_of_mul_lt_mul_right ((h₁.trans h₂).trans_lt h₃)
    omega
  have h := congrArg Multiset.card he
  simp only [card_add] at h
  omega

private theorem marker_bounds {d e : ℕ} (z : Fin (2*d) × Fin e) :
    d+2 < marker z ∧ marker z < limit d e := by
  have hz : e*z.1.val+z.2.val < e*(2*d) := by
    calc
      _ < e*z.1.val+e := Nat.add_lt_add_left z.2.isLt _
      _ = e*(z.1.val+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ ≤ e*(2*d) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt z.1.isLt)
  rw [Nat.mul_comm e (2*d)] at hz
  unfold marker limit
  omega

private theorem marker_inj {d e : ℕ} : Function.Injective (@marker d e) := by
  intro z t h
  change d+3+e*z.1.val+z.2.val = d+3+e*t.1.val+t.2.val at h
  have he : 0<e := (Nat.zero_le _).trans_lt z.2.isLt
  have h₀ : e*z.1.val+z.2.val = e*t.1.val+t.2.val := by omega
  apply Prod.ext <;> apply Fin.ext
  · have hq := congrArg (· / e) h₀
    simpa only [Nat.mul_add_div he, Nat.div_eq_of_lt z.2.isLt, Nat.div_eq_of_lt t.2.isLt,
      Nat.add_zero] using hq
  · have hr := congrArg (· % e) h₀
    simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt z.2.isLt, Nat.mod_eq_of_lt t.2.isLt] using hr

private theorem code_pos {n d e : ℕ} (p : Res n d) (x : ℕ) (hx : x ∈ code e p) :
    d+2 < x := by
  rcases mem_add.mp hx with h|h
  · obtain ⟨z,_,rfl⟩ := mem_map.mp h
    exact (marker_bounds z).1
  · obtain ⟨j,_,rfl⟩ := mem_map.mp h
    simp only [limit]
    omega

private theorem low_sum {n d : ℕ} (e : ℕ) (p : Res n d) :
    (lowCode e p).sum ≤ (2*d*e)*limit d e := by
  have h₁ : (lowCode e p).card ≤ 2*d*e := by
    have h := Finset.card_le_univ (lo e p)
    simpa [lowCode,Fintype.card_prod] using h
  have h₂ : (lowCode e p).sum ≤ (lowCode e p).card * limit d e := by
    simpa [nsmul_eq_mul] using Multiset.sum_le_card_nsmul (lowCode e p) (limit d e) (fun x hx => by
      obtain ⟨z,_,rfl⟩ := mem_map.mp hx
      exact (marker_bounds z).2.le)
  exact h₂.trans (Nat.mul_le_mul_right _ h₁)

private theorem high_sum {n d : ℕ} (e : ℕ) (p : Res n d) :
    (highCode e p).sum ≤ n/2 + limit d e*(2*n.sqrt+2) := by
  have h₁ : 2*((hi p).map (fun k => k/2)).sum ≤ (hi p).sum := by
    rw [← Multiset.sum_map_mul_left]
    have h₂ := Multiset.sum_map_le_sum_map (s := hi p) (fun k => 2*(k/2)) id
      (by intro i _; dsimp; omega)
    simpa using h₂
  have h₂ : ((hi p).map (fun k => k/2)).sum ≤ n/2 := by
    have := hi_sum p
    omega
  have h₃ : ((hi p).map (fun _ => limit d e)).sum = limit d e * (hi p).card := by
    simp [Multiset.sum_replicate,Nat.mul_comm]
  rw [highCode,Multiset.sum_map_add,h₃]
  have h₄ := Nat.mul_le_mul_left (limit d e) (hi_card p)
  omega

private theorem part_count {n : ℕ} (p : n.Partition) (k : ℕ) : p.parts.count k ≤ n := by
  have hsub : replicate (p.parts.count k) k ≤ p.parts := by
    apply le_iff_count.2
    intro i
    by_cases hi : k=i
    · subst i; simp
    · simp [count_replicate,hi]
  by_cases h0 : k=0
  · subst k
    have h : 0 ∉ p.parts := fun hm => Nat.lt_irrefl 0 (p.parts_pos hm)
    simp [count_eq_zero_of_notMem h]
  · have h := (direct_sum_le hsub).trans_eq p.parts_sum
    rw [sum_replicate,nsmul_eq_mul,Nat.cast_id] at h
    exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0)).trans h

private theorem code_low_recover {n d : ℕ} (e : ℕ) (p : Res n d) :
    (code e p).filter (· < limit d e) = lowCode e p := by
  have h₁ : (lowCode e p).filter (· < limit d e) = lowCode e p := by
    apply filter_eq_self.mpr
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_map.mp hx
    exact (marker_bounds z).2
  have h₂ : (highCode e p).filter (· < limit d e) = 0 := by
    apply filter_eq_nil.mpr
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    omega
  simp [code,filter_add,h₁,h₂]

private theorem code_high_recover {n d : ℕ} (e : ℕ) (p : Res n d) :
    (code e p).filter (limit d e ≤ ·) = highCode e p := by
  have h₁ : (lowCode e p).filter (limit d e ≤ ·) = 0 := by
    apply filter_eq_nil.mpr
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_map.mp hx
    exact Nat.not_le_of_lt (marker_bounds z).2
  have h₂ : (highCode e p).filter (limit d e ≤ ·) = highCode e p := by
    apply filter_eq_self.mpr
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    omega
  simp [code,filter_add,h₁,h₂]

private theorem decode_high {n d : ℕ} (e : ℕ) (p : Res n d) :
    ((highCode e p).map (fun z => 2*(z-limit d e)+1)) = hi p := by
  rw [highCode,Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' (hi p)]
  apply Multiset.map_congr rfl
  intro x hx
  simp only [Function.comp_apply,Nat.add_sub_cancel_left]
  have := hi_odd p hx
  omega

private theorem test_bit_false {v j : ℕ} (hv : v < 2^j) : v.testBit j = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hv]

private theorem decode_low {n d e : ℕ} (p q : Res n d) (he : n < 2^e)
    (h : lowCode e p = lowCode e q) {k : ℕ} (hk : 0 < k) (hkd : k ≤ 2*d) :
    p.val.parts.count k = q.val.parts.count k := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<e
  · have hw : (lo e p).val = (lo e q).val := Multiset.map_injective marker_inj h
    let z : Fin (2*d) × Fin e := (⟨k-1,by omega⟩,⟨j,hj⟩)
    have hx : z ∈ lo e p ↔ z ∈ lo e q := by
      change z ∈ (lo e p).val ↔ z ∈ (lo e q).val
      rw [hw]
    have hz : z.1.val+1=k := by dsimp [z]; omega
    simp only [lo, Finset.mem_filter, Finset.mem_univ, true_and, hz] at hx
    exact Bool.eq_iff_iff.mpr hx
  · have he' : n < 2^j := he.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj))
    rw [test_bit_false ((part_count p.val k).trans_lt he'),test_bit_false ((part_count q.val k).trans_lt he')]

private theorem code_inj {n d e : ℕ} (he : n < 2^e) : Function.Injective (@code n d e) := by
  intro p q h
  have hh : highCode e p = highCode e q := by rw [← code_high_recover e p,← code_high_recover e q,h]
  have hl : lowCode e p = lowCode e q := by rw [← code_low_recover e p,← code_low_recover e q,h]
  have hh' : hi p = hi q := by rw [← decode_high e p,← decode_high e q,hh]
  apply Subtype.ext
  apply Nat.Partition.ext
  apply Multiset.ext.mpr
  intro k
  by_cases h0 : k=0
  · subst k
    have h₁ : 0 ∉ p.val.parts := fun hm => Nat.lt_irrefl 0 (p.val.parts_pos hm)
    have h₂ : 0 ∉ q.val.parts := fun hm => Nat.lt_irrefl 0 (q.val.parts_pos hm)
    simp [count_eq_zero_of_notMem h₁,count_eq_zero_of_notMem h₂]
  by_cases hkd : k ≤ 2*d
  · exact decode_low p q he hl (Nat.pos_of_ne_zero h0) hkd
  · have hgt : 2*d<k := Nat.lt_of_not_ge hkd
    simpa only [hi,count_filter_of_pos hgt] using congrArg (Multiset.count k) hh'

/-- Entire finite H3 second-branch inequality. `e` bounds the number of binary slots per low
part; `L = 2*d*e+d+3` is the split between binary markers and compressed large parts. -/
theorem residual_card_le_oddRough (n d b e : ℕ) (hd : 0<d) (he : n < 2^e)
    (hb : n/2 + (2*d*e+d+3)*(2*n.sqrt+2) + (2*d*e)*(2*d*e+d+3) +
      b + 2*(d+1)*(d+1) ≤ n) :
    Nat.card {p : n.Partition // residual d p} ≤ Nat.card {p : n.Partition // oddRough n d b p} := by
  let f : Res n d → RoughCode n d b := fun p => ⟨code e p,code_pos p,by
    have hl := low_sum e p
    have hh := high_sum e p
    simp only [limit] at hl hh
    simp only [code,sum_add]
    omega⟩
  have hf : Function.Injective f := fun _ _ h => code_inj he (congrArg Subtype.val h)
  exact Nat.card_le_card_of_injective _ ((roughCodeEmbedding n d b hd).injective.comp hf)

end OMA_MO420865_Rough


/- PartitionRoughParameters -/

namespace OMA_MO420865_RoughParameters

private theorem growing (m : Nat) (hm : 128 ≤ m) : (m+1)^4 < 2^m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h : 8*(128+j+2) ≤ 9*(128+j+1) := by omega
    have h4 := Nat.pow_le_pow_left h 4
    rw [mul_pow,mul_pow] at h4
    norm_num at h4
    have hstep : (128+j+2)^4 ≤ 2*(128+j+1)^4 := by omega
    calc
      _ ≤ 2*(128+j+1)^4 := by simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using hstep
      _ < 2*2^(128+j) :=
        Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by decide : 0<2)
      _ = _ := by rw [show 128+j.succ = (128+j)+1 by omega,pow_succ,Nat.mul_comm]


/-- The marker and parity-padding budget fits at the exact cutoff;
no asymptotic estimates are used. -/
theorem bound (n b : Nat) (hn : 128^4 ≤ n) (hb : b≤1) :
    let r := Nat.sqrt n
    let m := Nat.sqrt r
    let ell := (n+1).log2+1
    let d := m/ell
    let w := 2*d*ell
    let L := w+d+3
    0<d ∧ n<2^ell ∧ n/2+L*(2*r+2)+w*L+b+2*(d+1)*(d+1)≤n := by
  intro r m ell d w L
  have hr0 : 128^2 ≤ r := Nat.le_sqrt'.2 (by simpa [← pow_mul] using hn)
  have hm : 128≤m := Nat.le_sqrt'.2 hr0
  have hr : r*r≤n := Nat.sqrt_le n
  have hms : m*m≤r := Nat.sqrt_le r
  have hmr : m≤r := Nat.sqrt_le_self r
  have hrpos : 1≤r := by omega
  have hN : n+1 ≤ (m+1)^4 := by
    have p1 := Nat.succ_le_succ_sqrt' n
    have p2 := Nat.succ_le_succ_sqrt' r
    have p3 := Nat.pow_le_pow_left p2 2
    rw [← pow_mul] at p3
    exact p1.trans p3
  have he : ell≤m := Nat.succ_le_of_lt
    ((Nat.log2_lt (Nat.succ_ne_zero n)).2 (hN.trans_lt (growing m hm)))
  have hd : 0<d := Nat.div_pos he (by dsimp [ell]; omega)
  have he2 : n<2^ell := (Nat.lt_succ_self n).trans (show n+1 < 2^((n+1).log2+1) from Nat.lt_log2_self)
  have hdle : d≤m := Nat.div_le_self _ _
  have hw : w≤2*m := by
    have h := Nat.div_mul_le_self m ell
    dsimp [w,d]
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 h
  have hL : L≤3*m+3 := by dsimp [L]; omega
  have h32 : 32*L≤r := by
    have hp : (128:Nat)*m ≤ m*m := Nat.mul_le_mul_right m hm
    linarith
  have A : 8*(L*(2*r+2))≤n := by
    have h := Nat.mul_le_mul_left L (by omega : 2*r+2≤4*r)
    have h2 := Nat.mul_le_mul_right r h32
    have h': 8*(L*(2*r+2))≤32*L*r := by nlinarith
    exact h'.trans (h2.trans hr)
  have B : 8*(w*L)≤n := by
    have h := Nat.mul_le_mul_right L (show w≤4*r by omega)
    have h2 := Nat.mul_le_mul_right r h32
    have h': 8*(w*L)≤32*L*r := by nlinarith
    exact h'.trans (h2.trans hr)
  have C : 8*(2*(d+1)*(d+1))≤n := by
    have hp : (128:Nat)*m ≤ m*m := Nat.mul_le_mul_right m hm
    have hd4 : 4*(d+1)≤r := by linarith
    have h := Nat.mul_le_mul hd4 hd4
    have h' : 8*(2*(d+1)*(d+1)) ≤ r*r := by nlinarith
    exact h'.trans hr
  exact ⟨hd,he2,by omega⟩

end OMA_MO420865_RoughParameters


/- PartitionH3Assembly -/

namespace OMA_MO420865_H3

def cutoff (n : Nat) := n.sqrt.sqrt / ((n+1).log2+1)

def remainingShift : Prop :=
  ∃ N : Nat, ∀ n≥N,
    3 * OMA_MO420865_Typical.P n ≤
      4 * OMA_MO420865_Typical.P (n - n.sqrt / 10)

def normalizedH3 : Prop :=
  ∃ N : Nat, ∀ n≥N,
    {p : n.Partition | ¬ OMA_MO420865_Typical.typical n p}.ncard ≤
      {p : n.Partition | (n+p.parts.card)%2=1}.ncard ∧
    (∀ b≤1, {p : n.Partition | OMA_MO420865_Residual.residual (cutoff n) p}.ncard ≤
      {p : n.Partition | OMA_MO420865_Rough.oddRough n (cutoff n) b p}.ncard) ∧
    (∀ k, (2*n/3≤k ∧ k≤2*n/3+3 ∧ Odd k) →
      {p : n.Partition | p.parts.Nodup ∧ ∀ a ∈ p.parts, Odd a}.ncard ≤
        {p : n.Partition | OMA_MO420865_Sign.evenSign p ∧ k∈p.parts}.ncard)

/-- The exact three comparisons, with only a small-shift partition ratio
remaining. The other two are finite injections and input budgets. -/
theorem exact_three_of_shift (h : remainingShift) : normalizedH3 := by
  obtain ⟨N,hN⟩ := h
  refine ⟨max N (128^4), ?_⟩
  intro n hn
  have hn0 : 128^4≤n := le_trans (Nat.le_max_right _ _) hn
  have hh : N≤n := le_trans (Nat.le_max_left _ _) hn
  refine ⟨?_,?_,?_⟩
  · exact OMA_MO420865_Typical.first_branch_one_input n (by omega) (hN n hh)
  · intro b hb
    obtain ⟨hd,he,hv⟩ := OMA_MO420865_RoughParameters.bound n b hn0 hb
    exact OMA_MO420865_Rough.residual_card_le_oddRough n (cutoff n) b ((n+1).log2+1)
      hd he hv
  · intro k hk
    exact OMA_MO420865_SignDirect.distinctOdd_le_evenWithPart (by omega) hk.2.1 hk.2.2

end OMA_MO420865_H3


/- PartitionRareGlue -/

namespace OMA_MO420865_Ones
open OMA_MO420865_Typical (P low)

noncomputable def exceptionCount (n : ℕ) : ℕ := (lowDistinct n (distinctThreshold n)).ncard

private theorem exp_swallow_sqrt (x : ℝ) (hx : 10^6 ≤ x) :
    12*x ≤ Real.exp (1/100*x-1) := by
  have hx₁ : x/200 ≤ 1/100*x-1 := by linarith
  have hx₂ : 0 ≤ x/200 := by linarith
  have hquad : 12*x ≤ (x/200)^2/2 := by
    nlinarith [mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x-960000 by linarith)]
  exact hquad.trans ((by linarith [Real.quadratic_le_exp_of_nonneg hx₂] :
    (x/200)^2/2 ≤ Real.exp (x/200)).trans (Real.exp_le_exp_of_le hx₁))

/-- Two exponential bounds separated by 0.01 sqrt(n) absorb the requisite polynomial
factor. The numerical N is intentionally loose. -/
theorem small_distinct_of_exp (n : ℕ) (hn : 10^12 ≤ n)
    (hUpper : (exceptionCount n : ℝ) ≤ Real.exp ((62/25 : ℝ)*Real.sqrt n+1))
    (hLower : Real.exp ((249/100 : ℝ)*Real.sqrt n) ≤ (P n : ℝ)) :
    12*n.sqrt*exceptionCount n ≤ P n := by
  let x := Real.sqrt (n : ℝ)
  have hbig : (10:ℝ)^6 ≤ x := by
    apply Real.le_sqrt_of_sq_le
    have hc : (10:ℝ)^12 ≤ (n:ℝ) := by exact_mod_cast hn
    norm_num at hc ⊢
    exact hc
  have hx : (n.sqrt : ℝ) ≤ x := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' n
  have he := exp_swallow_sqrt x hbig
  have h : (12:ℝ)*n.sqrt*exceptionCount n ≤ P n := by
    calc
      _ ≤ 12*x*Real.exp ((62/25 : ℝ)*x+1) :=
        mul_le_mul (by linarith) hUpper (by positivity) (by positivity)
      _ ≤ Real.exp (1/100*x-1)*Real.exp ((62/25 : ℝ)*x+1) :=
        mul_le_mul_of_nonneg_right he (by positivity)
      _ = Real.exp ((249/100 : ℝ)*x) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := hLower
  exact_mod_cast h

/-- The two analytic estimates are independently usable on the same exact exception count;
their gap alone implies the first remaining partition-ratio input. -/
theorem remainingShift_of_exponential_gap
    (hUpper : ∃ NU : ℕ, ∀ n≥NU,
      (exceptionCount n : ℝ) ≤ Real.exp ((62/25 : ℝ)*Real.sqrt n+1))
    (hLower : ∃ NL : ℕ, ∀ n≥NL,
      Real.exp ((249/100 : ℝ)*Real.sqrt n) ≤ (P n : ℝ)) :
    OMA_MO420865_H3.remainingShift := by
  obtain ⟨NU,hU⟩ := hUpper
  obtain ⟨NL,hL⟩ := hLower
  let N := max (10^12) (max NU NL)
  refine ⟨2*N, fun n hn => ?_⟩
  have hN : 10^12 ≤ N := Nat.le_max_left _ _
  have hNU : NU ≤ N := (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hNL : NL ≤ N := (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
  apply shift_of_rare_small_distinct n (by omega)
  intro m hm hm'
  have hsn := Nat.sqrt_le_self n
  have hr : 2*low n ≤ n := by
    unfold low
    omega
  have hNm : N ≤ m := by omega
  exact small_distinct_of_exp m (hN.trans hNm) (hU m (hNU.trans hNm)) (hL m (hNL.trans hNm))

theorem normalizedH3_of_exponential_gap
    (hUpper : ∃ NU : ℕ, ∀ n≥NU,
      (exceptionCount n : ℝ) ≤ Real.exp ((62/25 : ℝ)*Real.sqrt n+1))
    (hLower : ∃ NL : ℕ, ∀ n≥NL,
      Real.exp ((249/100 : ℝ)*Real.sqrt n) ≤ (P n : ℝ)) :
    OMA_MO420865_H3.normalizedH3 :=
  OMA_MO420865_H3.exact_three_of_shift (remainingShift_of_exponential_gap hUpper hLower)


end OMA_MO420865_Ones


/- PartitionFewAdapter -/

namespace OMA_MO420865_Few

/-- The exact exceptional bucket used in the low-one injection is covered by the
weighted bound, even without imposing its additional requirement of no ones. -/
theorem exceptionCount_upper : ∃ NU : ℕ, ∀ n≥NU,
    (OMA_MO420865_Ones.exceptionCount n : ℝ) ≤ Real.exp ((62/25 : ℝ)*Real.sqrt n+1) := by
  open OMA_MO420865_Ones in
  refine ⟨2,fun n hn => ?_⟩
  let a := distinctThreshold n
  have hsq : (n.sqrt : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' n
  have ha : (a : ℝ) ≤ (9/20)*Real.sqrt n := by
    have hh : a*20 ≤ 9*n.sqrt := Nat.div_mul_le_self _ _
    have he : (a:ℝ)*20 ≤ 9*n.sqrt := by exact_mod_cast hh
    linarith
  have hi : (lowDistinct n a).ncard ≤
        Nat.card {p : n.Partition // (p.parts.toFinset.card : ℝ) ≤ (a:ℝ)} := by
    let f : lowDistinct n a →
        {p : n.Partition // (p.parts.toFinset.card : ℝ) ≤ (a:ℝ)} :=
      fun p => ⟨p.val, by exact_mod_cast p.prop.2.le⟩
    apply Nat.card_le_card_of_injective f
    intro p q h
    apply Subtype.ext
    obtain he := congrArg (fun z : {r : n.Partition // (r.parts.toFinset.card : ℝ) ≤ (a:ℝ)} => z.val) h
    exact he
  exact (by exact_mod_cast hi : (exceptionCount n : ℝ) ≤
        Nat.card {p : n.Partition // (p.parts.toFinset.card : ℝ) ≤ (a:ℝ)}).trans
    (few_upper n hn a ha)

end OMA_MO420865_Few


/- PartitionTiltWindow -/

namespace OMA_MO420865_Tilt

open Finset Real

noncomputable def partitionSum {α : Type*} (S : Finset α) (w : α → ℕ) (t : ℝ) :
    ℝ := ∑ a ∈ S, exp (-t * (w a : ℝ))

theorem tilt_right {α : Type*} (S : Finset α) (w : α → ℕ) (t d v : ℝ)
    (hd : 0 ≤ d) :
    partitionSum (S.filter fun a ↦ v < (w a : ℝ)) w t ≤
      exp (-d * v) * partitionSum S w (t-d) := by
  classical
  unfold partitionSum
  rw [mul_sum]
  calc
    (∑ a ∈ S.filter (fun a ↦ v < (w a : ℝ)), exp (-t * (w a : ℝ))) ≤
        ∑ a ∈ S.filter (fun a ↦ v < (w a : ℝ)),
          exp (-d * v) * exp (-(t - d) * (w a : ℝ)) := by
      apply sum_le_sum
      intro a ha
      rw [← exp_add]
      apply exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (mem_filter.mp ha).2.le hd
      linarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity

theorem tilt_left {α : Type*} (S : Finset α) (w : α → ℕ) (t d u : ℝ)
    (hd : 0 ≤ d) :
    partitionSum (S.filter fun a ↦ (w a : ℝ) < u) w t ≤
      exp (d * u) * partitionSum S w (t+d) := by
  classical
  unfold partitionSum
  rw [mul_sum]
  calc
    (∑ a ∈ S.filter (fun a ↦ (w a : ℝ) < u), exp (-t * (w a : ℝ))) ≤
        ∑ a ∈ S.filter (fun a ↦ (w a : ℝ) < u),
          exp (d * u) * exp (-(t + d) * (w a : ℝ)) := by
      apply sum_le_sum
      intro a ha
      rw [← exp_add]
      apply exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (mem_filter.mp ha).2.le hd
      linarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity

theorem center_lower {α : Type*} (S : Finset α) (w : α → ℕ) (t u v : ℝ)
    (hlo : partitionSum (S.filter fun a ↦ (w a : ℝ) < u) w t ≤ partitionSum S w t / 4)
    (hhi : partitionSum (S.filter fun a ↦ v < (w a : ℝ)) w t ≤ partitionSum S w t / 4) :
    partitionSum S w t / 2 ≤
      partitionSum (S.filter fun a ↦ u ≤ (w a : ℝ) ∧ (w a : ℝ) ≤ v) w t := by
  classical
  unfold partitionSum at *
  have hb : (∑ a ∈ S, exp (-t * (w a : ℝ))) ≤
      (∑ a ∈ S.filter (fun a ↦ (w a : ℝ) < u), exp (-t * (w a : ℝ))) +
      (∑ a ∈ S.filter (fun a ↦ v < (w a : ℝ)), exp (-t * (w a : ℝ))) +
      (∑ a ∈ S.filter (fun a ↦ u ≤ (w a : ℝ) ∧ (w a : ℝ) ≤ v),
        exp (-t * (w a : ℝ))) := by
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro a _
    by_cases h₁ : (w a : ℝ) < u
    · simp [h₁, not_le.mpr h₁]
      split_ifs <;> positivity
    by_cases h₂ : v < (w a : ℝ)
    · simp [h₁, h₂, not_le.mpr h₂]
    · simp [h₁, h₂, le_of_not_gt h₁, le_of_not_gt h₂]
  linarith


end OMA_MO420865_Tilt


/- PartitionTiltBox -/

open Finset Real

namespace OMA_MO420865_Tilt

def boxVectors (n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun _ ↦ range (n+1))

def weight {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  ∑ i, a i * (i.val+1)

noncomputable def boxProduct (t : ℝ) (n : ℕ) : ℝ :=
  ∏ i : Fin n, ∑ m ∈ range (n+1), exp (-t * (m:ℝ) * ((i.val:ℝ)+1))

theorem box_eq (t : ℝ) (n : ℕ) :
    boxProduct t n = partitionSum (boxVectors n) weight t := by
  classical
  unfold boxProduct boxVectors partitionSum
  rw [Finset.prod_univ_sum]
  apply sum_congr rfl
  intro a _
  rw [← exp_sum]
  congr 1
  simp only [weight, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

private def parts {n : ℕ} (a : Fin n → ℕ) : Multiset ℕ :=
  ∑ i, Multiset.replicate (a i) (i.val+1)

private theorem parts_count {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    (parts a).count (i.val+1) = a i := by
  classical
  unfold parts
  rw [Multiset.count_sum']
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have h : j.val ≠ i.val := fun hh ↦ hj (Fin.ext hh)
    simp [Multiset.count_replicate, h]
  · simp

private theorem parts_sum {n : ℕ} (a : Fin n → ℕ) : (parts a).sum = weight a := by
  classical
  have add : ∀ (s : Finset (Fin n)),
      (∑ i ∈ s, Multiset.replicate (a i) (i.val+1)).sum =
      ∑ i ∈ s, a i * (i.val+1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.sum_add, ih]
      simp
  exact add univ

private theorem parts_pos {n : ℕ} (a : Fin n → ℕ) (k : ℕ)
    (hk : k ∈ parts a) : 0 < k := by
  by_contra! hn
  have he : k = 0 := by omega
  subst k
  have hzero : (parts a).count 0 = 0 := by
    simp [parts, Multiset.count_sum', Multiset.count_replicate]
  have hh := Multiset.count_pos.mpr hk
  omega

private def toPartition {n m : ℕ} (a : {a : Fin n → ℕ // weight a = m}) :
    m.Partition where
  parts := parts a.val
  parts_pos := fun h ↦ parts_pos a.val _ h
  parts_sum := (parts_sum a.val).trans a.property

theorem fiber_le {n : ℕ} (S : Finset (Fin n → ℕ)) (m : ℕ) :
    (S.filter fun a ↦ weight a = m).card ≤ Nat.card m.Partition := by
  classical
  let f : ↥(S.filter fun a ↦ weight a = m) → m.Partition :=
    fun a ↦ toPartition ⟨a.val, (mem_filter.mp a.property).2⟩
  have h : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    funext i
    have he := congrArg (fun p : m.Partition ↦ p.parts.count (i.val+1)) hab
    simpa [f, toPartition, parts_count] using he
  calc
    (S.filter fun a ↦ weight a = m).card = Nat.card ↥(S.filter fun a ↦ weight a = m) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ _ := Nat.card_le_card_of_injective f h

theorem center_mass {n : ℕ} (S : Finset (Fin n → ℕ)) {t u : ℝ} (ht : 0 ≤ t) :
    partitionSum (S.filter fun a ↦ u ≤ (weight a : ℝ) ∧ (weight a : ℝ) ≤ n) weight t
      ≤ ((n : ℝ) + 1) * (OMA_MO420865_Typical.P n : ℝ) * exp (-t * u) := by
  classical
  let G := S.filter (fun a ↦ u ≤ (weight a : ℝ) ∧ (weight a : ℝ) ≤ n)
  have hh : G.card ≤ (n+1) * OMA_MO420865_Typical.P n := by
    rw [Finset.card_eq_sum_card_fiberwise (f := weight) (t := range (n+1)) (by
      intro a ha
      apply mem_range.mpr
      have hw : (weight a : ℝ) ≤ n := (mem_filter.mp ha).2.2
      exact Nat.lt_succ_of_le (by exact_mod_cast hw))]
    calc
      _ ≤ ∑ _ ∈ range (n+1), OMA_MO420865_Typical.P n := by
        apply sum_le_sum
        intro m hm
        exact (fiber_le G m).trans (OMA_MO420865_Typical.monotone_P (by have h := mem_range.mp hm; omega))
      _ = _ := by simp
  change (∑ a ∈ G, exp (-t * (weight a : ℝ))) ≤ _
  calc
    _ ≤ ∑ _ ∈ G, exp (-t * u) := by
      apply sum_le_sum
      intro a ha
      exact exp_le_exp.mpr (by
        have h := mul_le_mul_of_nonneg_left (mem_filter.mp ha).2.1 ht
        linarith)
    _ = (G.card : ℝ) * exp (-t * u) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact_mod_cast hh


end OMA_MO420865_Tilt


/- PartitionLowerFreeEnergy -/

namespace OMA_MO420865_Lower
open Filter Finset Real

private theorem geometric (s : ℝ) (n : ℕ) :
    (exp s-1) * (∑ i ∈ range n, exp (-s*((i:ℝ)+1))) = 1-exp (-s*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    have he : exp s * exp (-s*((n:ℝ)+1)) = exp (-s*n) := by
      rw [← exp_add]; congr 1; ring
    linarith [show (exp s-1)*exp (-s*((n:ℝ)+1)) =
      exp s * exp (-s*((n:ℝ)+1))-exp (-s*((n:ℝ)+1)) by ring]

private theorem frequency (s : ℝ) (hs : 0<s) (n : ℕ) :
    ∑ i ∈ range n, exp (-s*((i:ℝ)+1)) ≤ 1/s := by
  apply (le_div_iff₀ hs).mpr
  have h := geometric s n
  have hh := Real.add_one_le_exp s
  have hz : 0 ≤ ∑ i ∈ range n, exp (-s*((i:ℝ)+1)) := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) hz,exp_pos (-s*n)]

private theorem reciprocal_tail (m : ℕ) :
    ∑ j ∈ range (m+2), 1/((j:ℝ)+1)^2 ≤ 7/4 - 1/((m:ℝ)+2) := by
  induction m with
  | zero => norm_num [sum_range_succ]
  | succ m ih =>
    rw [show m+1+2=(m+2)+1 by omega,sum_range_succ]
    have h : 1/((m:ℝ)+3)^2 ≤ 1/((m:ℝ)+2) - 1/((m:ℝ)+3) := by
      have h₂ : 0<(m:ℝ)+2 := by positivity
      have h₃ : 0<(m:ℝ)+3 := by positivity
      field_simp
      nlinarith
    push_cast
    rw [show (m:ℝ)+2+1 = m+3 by ring,show (m:ℝ)+1+2=m+3 by ring]
    linarith

private theorem reciprocal (m : ℕ) :
    ∑ j ∈ range m, 1/((j:ℝ)+1)^2 ≤ 7/4 := by
  cases m with
  | zero => norm_num
  | succ m =>
    cases m with
    | zero => norm_num
    | succ m =>
      have h := reciprocal_tail m
      have hpos : 0 ≤ 1/((m:ℝ)+2) := by positivity
      linarith

private theorem log_row {t : ℝ} (ht : 0<t) (i : ℕ) :
    HasSum (fun j : ℕ => exp (-t*((j:ℝ)+1)*((i:ℝ)+1)) / ((j:ℝ)+1))
      (-log (1-exp (-t*((i:ℝ)+1)))) := by
  have hx : |exp (-t*((i:ℝ)+1))|<1 := by rw [abs_of_pos (exp_pos _),exp_lt_one_iff]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (by positivity)
  have h := Real.hasSum_pow_div_log_of_abs_lt_one hx
  apply h.congr_fun
  intro j
  rw [← exp_nat_mul]
  push_cast
  congr 2; ring

/-- The normalized reciprocal-square sum; its exact Basel evaluation is unnecessary. -/
noncomputable def c : ℝ := ∑' j : ℕ, 1/((j:ℝ)+1)^2

theorem series_summable : Summable (fun j : ℕ => (1:ℝ)/((j:ℝ)+1)^2) := by
  exact summable_of_sum_range_le (fun _ => by positivity) reciprocal

private theorem summand_lower (x : ℝ) (hx : 0<x) :
    1/x - 1/(x+1) ≤ 1/x^2 := by
  have h : 0 < x+1 := by positivity
  field_simp
  nlinarith

private theorem telescope_lower (m : ℕ) :
    (∑ j ∈ range 5, 1/((j:ℝ)+1)^2) + 1/6 - 1/((m:ℝ)+6) ≤
      ∑ j ∈ range (m+5), 1/((j:ℝ)+1)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m+1+5=m+5+1 by omega,sum_range_succ (f:=fun j : ℕ => (1:ℝ)/((j:ℝ)+1)^2) (n:=m+5)]
    have h := summand_lower ((m:ℝ)+6) (by positivity)
    push_cast
    rw [show (m:ℝ)+5+1=m+6 by ring,show (m:ℝ)+1+6=m+6+1 by ring]
    linarith

theorem c_lower : 163/100 < c := by
  have hlim := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ (6:ℝ) tendsto_natCast_atTop_atTop)
  have h := (tendsto_const_nhds (x := (∑ j ∈ range 5, 1/((j:ℝ)+1)^2) + 1/6)).sub hlim
  have hu : (∑ j ∈ range 5, 1/((j:ℝ)+1)^2) + 1/6 ≤ c := by
    apply le_of_tendsto' (x := (atTop : Filter ℕ)) ?_ (fun m => (telescope_lower m).trans
      (series_summable.sum_le_tsum _ (fun _ _ => by positivity)))
    simpa [one_div] using h
  refine lt_of_lt_of_le ?_ hu
  norm_num [sum_range_succ]

private theorem telescope_upper (m : ℕ) :
    (∑ j ∈ range (m+10), 1/((j:ℝ)+1)^2) ≤
      (∑ j ∈ range 10, 1/((j:ℝ)+1)^2) + 1/10 - 1/((m:ℝ)+10) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show m+1+10=m+10+1 by omega,sum_range_succ (f:=fun j : ℕ => (1:ℝ)/((j:ℝ)+1)^2) (n:=m+10)]
    have h : 1/((m:ℝ)+11)^2 ≤ 1/((m:ℝ)+10)-1/((m:ℝ)+11) := by
      have h1 : 0<(m:ℝ)+10 := by positivity
      have h2 : 0<(m:ℝ)+11 := by positivity
      field_simp
      nlinarith
    push_cast
    rw [show (m:ℝ)+10+1=m+11 by ring, show (m:ℝ)+1+10=m+11 by ring]
    linarith

theorem c_upper : c < 165/100 := by
  have h := series_summable.hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 10)
  have h' : c ≤ (∑ j ∈ range 10, 1/((j:ℝ)+1)^2)+1/10 := by
    apply le_of_tendsto' (x:=(atTop : Filter ℕ)) h
    intro m
    have H := telescope_upper m
    have G : 0 ≤ 1/((m:ℝ)+10) := by positivity
    change (∑ j ∈ range (m+10), 1/((j:ℝ)+1)^2) ≤ _
    linarith
  exact h'.trans_lt (by norm_num [sum_range_succ])

noncomputable def freeEnergy (t : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, -log (1-exp (-t*((i:ℝ)+1)))

theorem freeEnergy_upper {t : ℝ} (ht : 0<t) (n : ℕ) :
    t*freeEnergy t n ≤ c := by
  have hs := hasSum_sum (s:=range n) (fun i _ => log_row ht i)
  have hlog : freeEnergy t n ≤ c/t := by
    apply le_of_tendsto' hs.tendsto_sum_nat
    intro m
    apply le_trans (sum_le_sum (g:=fun j : ℕ => (1/((j:ℝ)+1)^2)/t) ?_)
    · have H : ∑ j ∈ range m, 1/((j:ℝ)+1)^2 ≤ c :=
        series_summable.sum_le_tsum _ (fun _ _ => by positivity)
      simpa only [div_eq_mul_inv,← Finset.sum_mul] using div_le_div_of_nonneg_right H ht.le
    · intro j _
      have hjp : 0<(j:ℝ)+1 := by positivity
      have H := frequency (t*((j:ℝ)+1)) (by positivity) n
      simp only [neg_mul] at H ⊢
      simp only [div_eq_mul_inv,← Finset.sum_mul]
      calc
        _ ≤ (1/(t*((j:ℝ)+1)))*((j:ℝ)+1)⁻¹ :=
          mul_le_mul_of_nonneg_right H (by positivity)
        _ = _ := by field_simp
  linarith [(le_div_iff₀ ht).mp hlog]

private theorem frequency_lower {s : ℝ} (hs : 0<s) (hs2 : s<2) (n : ℕ) :
    (1-s/2)*(1-exp (-s*n)) ≤ s*(∑ i ∈ range n, exp (-s*((i:ℝ)+1))) := by
  have h := geometric s n
  have hh := exp_le_two_add_div_two_sub hs.le hs2
  have hz : 0 ≤ ∑ i ∈ range n, exp (-s*((i:ℝ)+1)) := by positivity
  have hsub : 0<2-s := by linarith
  have hi := (le_div_iff₀ hsub).mp hh
  have hr : (1-s/2)*(exp s-1) ≤ s := by nlinarith
  rw [← h, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr hz

theorem freeEnergy_partial_lower {t : ℝ} (ht : 0<t) (n J : ℕ) (hJ : t*J < 2) :
    ((1-t*J/2)*(1-exp (-t*n)))*(∑ j ∈ range J, 1/((j:ℝ)+1)^2) ≤
      t*freeEnergy t n := by
  have hlog := hasSum_sum (s:=range n) (fun i _ => log_row ht i)
  have hnonneg : ∀ j : ℕ, 0 ≤ ∑ i ∈ range n, exp (-t*((j:ℝ)+1)*((i:ℝ)+1)) / ((j:ℝ)+1) :=
    fun _ => by positivity
  have hseries := hlog.summable.sum_le_tsum (range J) (fun j _ => hnonneg j)
  rw [hlog.tsum_eq] at hseries
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hseries ht.le)
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum (fun j hj => ?_)
  have hJj : (j:ℝ)+1 ≤ J := by exact_mod_cast (Nat.succ_le_of_lt (mem_range.mp hj))
  have hx : 0 < (j:ℝ)+1 := by positivity
  have hl := frequency_lower (s:=t*((j:ℝ)+1)) (by positivity)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hJj ht.le) hJ) n
  simp only [neg_mul] at hl ⊢
  have he : exp (-(t*((j:ℝ)+1)*n)) ≤ exp (-(t*n)) := by
    apply exp_le_exp.mpr
    have hz : 0 ≤ t*(j:ℝ)*n := by positivity
    nlinarith
  have hep : 0≤1-exp (-(t*n)) := by
    rw [sub_nonneg, exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  have hp : (1-t*(J:ℝ)/2)*(1-exp (-(t*n))) ≤
      (1-t*((j:ℝ)+1)/2)*(1-exp (-(t*((j:ℝ)+1)*n))) := by
    apply mul_le_mul _ (sub_le_sub_left he _) hep
    · nlinarith [mul_le_mul_of_nonneg_left hJj ht.le]
    · nlinarith [mul_le_mul_of_nonneg_left hJj ht.le]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (hp.trans hl) (by positivity : 0 ≤ 1/((j:ℝ)+1)^2)).trans_eq ?_
  field_simp

end OMA_MO420865_Lower


/- PartitionLowerBox -/

namespace OMA_MO420865_Lower
open Filter Finset Real
open scoped Topology

noncomputable def box (t : ℝ) (n : ℕ) : ℝ :=
  ∏ i : Fin n, ∑ m ∈ range (n+1), exp (-t * (m:ℝ) * ((i.val:ℝ)+1))

end OMA_MO420865_Lower


/- PartitionTiltLower -/

namespace OMA_MO420865_Tilt

open Finset Real Filter
open scoped Topology
open OMA_MO420865_Lower OMA_MO420865_Typical

private theorem sqrt_eventually_ge (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K ≤ sqrt (n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (K^2)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hc : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hs := sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
  have hnon := sqrt_nonneg (n : ℝ)
  by_contra! hh
  nlinarith

private theorem box_pos (t : ℝ) (n : ℕ) : 0 < box t n := by
  classical
  unfold box
  apply prod_pos
  intro i hi
  exact sum_pos (fun _ _ ↦ exp_pos _) ⟨0, by simp⟩

private theorem box_envelope
    (lim : ∀ a : ℝ, 0 < a → Tendsto
      (fun n : ℕ ↦ log (box (a / sqrt (n : ℝ)) n) / sqrt (n : ℝ))
        atTop (𝓝 (c/a)))
    {a : ℝ} (ha : 0 < a) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      exp ((c/a-e)*sqrt (n : ℝ)) ≤ box (a/sqrt (n : ℝ)) n ∧
      box (a/sqrt (n : ℝ)) n ≤ exp ((c/a+e)*sqrt (n : ℝ)) := by
  have h₁ := (lim a ha).eventually (lt_mem_nhds (show c/a-e<c/a by linarith))
  have h₂ := (lim a ha).eventually (gt_mem_nhds (show c/a<c/a+e by linarith))
  filter_upwards [h₁,h₂,sqrt_eventually_ge 1] with n h₁ h₂ hs
  have hs' : 0 < sqrt (n:ℝ) := by linarith
  have hl := (lt_div_iff₀ hs').mp h₁
  have hu := (div_lt_iff₀ hs').mp h₂
  have heq := exp_log (box_pos (a/sqrt (n:ℝ)) n)
  rw [← heq]
  exact ⟨exp_le_exp.mpr hl.le, exp_le_exp.mpr hu.le⟩

set_option maxHeartbeats 1200000 in
theorem lower_from_box_log_limit
    (lim : ∀ a : ℝ, 0 < a → Tendsto
      (fun n : ℕ ↦ log (box (a / sqrt (n : ℝ)) n) / sqrt (n : ℝ))
        atTop (𝓝 (c/a))) :
    ∀ᶠ n : ℕ in atTop, exp ((249/100 : ℝ) * sqrt (n : ℝ)) ≤ (P n : ℝ) := by
  let a := sqrt (c / (49/50))
  have hc := c_lower
  have harg : 0 ≤ c / (49/50 : ℝ) := by positivity
  have hsq : a^2 = c / (49/50 : ℝ) := sq_sqrt harg
  have h₀ : 0 ≤ a := sqrt_nonneg _
  have ha₀ : (1289/1000 : ℝ) < a := by
    by_contra! hp
    nlinarith
  have ha : 0 < a := by linarith
  have hC : c / a = (49/50 : ℝ)*a := by
    apply (div_eq_iff ha.ne').mpr
    linarith [hsq]
  have hC₁ : c / ((99/100 : ℝ)*a) = (98/99 : ℝ)*a := by
    rw [mul_comm, ← div_div, hC]
    ring
  have hC₂ : c / ((101/100 : ℝ)*a) = (98/101 : ℝ)*a := by
    rw [mul_comm, ← div_div, hC]
    ring
  let e : ℝ := 1/100000
  filter_upwards [box_envelope lim ha (show 0<e by norm_num [e]),
    box_envelope lim (show 0<(99/100:ℝ)*a by positivity) (show 0<e by norm_num [e]),
    box_envelope lim (show 0<(101/100:ℝ)*a by positivity) (show 0<e by norm_num [e]),
    sqrt_eventually_ge 1000000000] with n hbase hright hleft hs
  let s := sqrt (n:ℝ)
  change (1000000000 : ℝ) ≤ s at hs
  have hs₀ : 0 < s := by linarith
  have hsn : s^2 = (n:ℝ) := sq_sqrt (by positivity)
  let t := a/s
  let d := a/(100*s)
  let u := (24/25:ℝ)*(n:ℝ)
  have ht : 0 ≤ t := by positivity
  have hd : 0 ≤ d := by positivity
  have ht₁ : t-d = ((99/100:ℝ)*a)/s := by dsimp [t,d]; field_simp; ring
  have ht₂ : t+d = ((101/100:ℝ)*a)/s := by dsimp [t,d]; field_simp; ring
  have hdv : d*(n:ℝ) = (a/100)*s := by
    dsimp [d]; rw [← hsn]; field_simp
  have hdu : d*u = ((24/25:ℝ)*a/100)*s := by
    dsimp [u]; rw [← mul_left_comm, hdv]; ring
  have htu : t*u = ((24/25:ℝ)*a)*s := by
    dsimp [u,t]; rw [← hsn]; field_simp
  have hco₁ : c/((99/100:ℝ)*a)+e-a/100 ≤ c/a-e-1/20000 := by
    rw [hC,hC₁]; dsimp [e]; linarith
  have hco₂ : c/((101/100:ℝ)*a)+e+(24/25:ℝ)*a/100 ≤ c/a-e-1/20000 := by
    rw [hC,hC₂]; dsimp [e]; linarith
  have hsmall : exp (-(s/20000)) ≤ (1/4:ℝ) := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    have ht : (4:ℝ) ≤ s/20000+1 := by linarith
    convert ht.trans (add_one_le_exp (s/20000)) using 1 <;> norm_num
  have hright' : exp (-d*(n:ℝ)) * box (t-d) n ≤ box t n / 4 := by
    calc
      _ ≤ exp (-d*(n:ℝ)) * exp ((c/((99/100:ℝ)*a)+e)*s) := by
        rw [ht₁]
        exact mul_le_mul_of_nonneg_left (hright.2) (exp_pos _).le
      _ ≤ exp ((c/a-e)*s) * exp (-(s/20000)) := by
        rw [← exp_add, ← exp_add, neg_mul, hdv]
        exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hco₁ hs₀.le])
      _ ≤ box t n * (1/4:ℝ) :=
        mul_le_mul hbase.1 hsmall (exp_pos _).le (box_pos _ _).le
      _ = _ := by ring
  have hleft' : exp (d*u) * box (t+d) n ≤ box t n / 4 := by
    calc
      _ ≤ exp (d*u) * exp ((c/((101/100:ℝ)*a)+e)*s) := by
        rw [ht₂]
        exact mul_le_mul_of_nonneg_left (hleft.2) (exp_pos _).le
      _ ≤ exp ((c/a-e)*s) * exp (-(s/20000)) := by
        rw [← exp_add, ← exp_add, hdu]
        exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hco₂ hs₀.le])
      _ ≤ box t n * (1/4:ℝ) :=
        mul_le_mul hbase.1 hsmall (exp_pos _).le (box_pos _ _).le
      _ = _ := by ring
  have heq (x : ℝ) : box x n = partitionSum (boxVectors n) weight x := box_eq x n
  have hmid := center_lower (boxVectors n) weight t u (n:ℝ)
    ((tilt_left (boxVectors n) weight t d u hd).trans (by simpa only [heq] using hleft'))
    ((tilt_right (boxVectors n) weight t d n hd).trans (by simpa only [heq] using hright'))
  have hm := center_mass (boxVectors n) (u := u) ht
  have htotal := hmid.trans hm
  rw [← heq] at htotal
  have hprod : exp ((c/a-e)*s + t*u) ≤ 2*((n:ℝ)+1)*(P n : ℝ) := by
    rw [exp_add]
    calc
      _ ≤ box t n * exp (t*u) := mul_le_mul_of_nonneg_right hbase.1 (exp_pos _).le
      _ ≤ 2*(((n:ℝ)+1)*(P n:ℝ)*exp (-t*u))*exp (t*u) := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        linarith
      _ = _ := by rw [neg_mul, exp_neg]; field_simp
  have hh : (5/2:ℝ)*s ≤ (c/a-e)*s+t*u := by
    rw [htu,hC]; dsimp [e]
    have hb : (5/2:ℝ) ≤ (49/50:ℝ)*a-1/100000+(24/25:ℝ)*a := by linarith
    have h := mul_le_mul_of_nonneg_right hb hs₀.le
    linarith only [h]
  have hpoly : 2*((n:ℝ)+1) ≤ exp (s/100) := by
    have hpow := Real.pow_div_factorial_le_exp (s/100) (show 0 ≤ s/100 by positivity) 4
    norm_num [Nat.factorial] at hpow
    have ha : 0 ≤ s^2 := sq_nonneg _
    have hb : (10000000000:ℝ) ≤ s^2 := by nlinarith only [sq_nonneg (s-1000000000),hs]
    have hc : s^2*10000000000 ≤ s^4 := by nlinarith only [mul_le_mul_of_nonneg_left hb ha]
    rw [← hsn]
    nlinarith only [hpow, hb, hc]
  have hex : exp ((249/100:ℝ)*s)*exp (s/100) ≤ (P n:ℝ)*exp (s/100) := by
    rw [← exp_add, show (249/100:ℝ)*s+s/100 = (5/2:ℝ)*s by ring]
    exact ((exp_le_exp.mpr hh).trans hprod).trans (by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_right hpoly (show 0 ≤ (P n:ℝ) by positivity))
  exact le_of_mul_le_mul_right hex (exp_pos _)


end OMA_MO420865_Tilt


/- PartitionLowerLimit -/
namespace OMA_MO420865_Lower
open Filter Finset Real
open scoped Topology

private theorem freeEnergy_nonneg {t : ℝ} (ht : 0<t) (n : ℕ) : 0 ≤ freeEnergy t n := by
  apply sum_nonneg
  intro i hi
  have hh : exp (-t*((i:ℝ)+1))<1 := by
    rw [exp_lt_one_iff]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (by positivity)
  exact neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr hh.le) (by linarith [exp_pos (-t*((i:ℝ)+1))]))

private theorem geometric_row (n : ℕ) (s : ℝ) (hs : 0<s) :
    (∑ m ∈ range (n+1), exp (-s*m)) = (1-exp (-s*((n:ℝ)+1)))/(1-exp (-s)) := by
  have hx : exp (-s) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  rw [show (∑ m ∈ range (n+1), exp (-s*m)) =
    ∑ m ∈ range (n+1), exp (-s)^m by
      apply sum_congr rfl
      intro m hm
      rw [← exp_nat_mul,mul_comm]]
  rw [geom_sum_eq hx.ne]
  rw [← exp_nat_mul, Nat.cast_add,Nat.cast_one,mul_comm ((n:ℝ)+1)]
  rw [← neg_sub 1 (exp (-s*((n:ℝ)+1))), ← neg_sub 1 (exp (-s)), neg_div_neg_eq]

theorem box_log (n : ℕ) {t : ℝ} (ht : 0<t) :
    log (box t n) = freeEnergy t n - freeEnergy (t*((n:ℝ)+1)) n := by
  unfold box
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => ∑ m ∈ range (n+1), exp (-t*(m:ℝ)*((i:ℝ)+1)))]
  have hh (i : ℕ) : ∑ m ∈ range (n+1), exp (-t * (m:ℝ) * ((i:ℝ)+1)) =
    ((1-exp (-(t*((n:ℝ)+1)*((i:ℝ)+1))))/(1-exp (-(t*((i:ℝ)+1))))) := by
    calc
      _ = ∑ m ∈ range (n+1), exp (-(t*((i:ℝ)+1))*(m:ℝ)) := by
        apply sum_congr rfl
        intro m hm
        congr 1
        ring
      _ = _ := by
        rw [geometric_row n _ (by positivity)]
        congr 2
        ring
  have hpos (x : ℝ) (hx : 0<x) : 0 < 1-exp (-x) := by
    rw [sub_pos,exp_lt_one_iff]; linarith
  rw [log_prod (fun i _ => by simpa only [hh] using
    (div_pos (hpos (t*((n:ℝ)+1)*((i:ℝ)+1)) (by positivity))
      (hpos (t*((i:ℝ)+1)) (by positivity))).ne')]
  unfold freeEnergy
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [hh]
  have h1 := hpos (t*((n:ℝ)+1)*((i:ℝ)+1)) (by positivity)
  have h2 := hpos (t*((i:ℝ)+1)) (by positivity)
  rw [log_div h1.ne' h2.ne']
  simp only [neg_mul]
  linarith

private theorem sqrt_to_atTop : Tendsto (fun n : ℕ => sqrt n) atTop atTop :=
  tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private theorem temp_tends (a : ℝ) :
    Tendsto (fun n : ℕ => a/sqrt n) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp sqrt_to_atTop).const_mul a

private theorem temp_pos (a : ℝ) (ha : 0<a) :
    ∀ᶠ n : ℕ in atTop, 0 < a/sqrt n := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact div_pos ha (sqrt_pos_of_pos (by exact_mod_cast hn))

private theorem temp_size (a : ℝ) (ha : 0<a) :
    Tendsto (fun n : ℕ => a/sqrt n*(n:ℝ)) atTop atTop := by
  apply Tendsto.congr' ?_ (sqrt_to_atTop.const_mul_atTop ha)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnp : 0<(n:ℝ) := by exact_mod_cast hn
  have hs := sqrt_pos_of_pos hnp
  have hv := sq_sqrt hnp.le
  field_simp
  nlinarith

private theorem freeEnergy_limit (a : ℝ) (ha : 0<a) :
    Tendsto (fun n : ℕ => (a/sqrt n)*freeEnergy (a/sqrt n) n) atTop (𝓝 c) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro x hx
    obtain ⟨J,hj⟩ := (eventually_atTop.mp
      ((tendsto_order.mp series_summable.hasSum.tendsto_sum_nat).1 x hx))
    have hj' : x < ∑ j ∈ range J, 1/((j:ℝ)+1)^2 := hj J (le_refl _)
    have htz := (temp_tends a).mul_const (J:ℝ)
    have hsmall : ∀ᶠ n : ℕ in atTop, (a/sqrt n)*(J:ℝ) < 2 :=
      (tendsto_order.mp (by simpa using htz)).2 2 (by norm_num)
    have h1 : Tendsto (fun n : ℕ => 1-(a/sqrt n)*(J:ℝ)/2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (htz.div_const 2)
    have h2 : Tendsto (fun n : ℕ => 1-exp (-(a/sqrt n*(n:ℝ)))) atTop (𝓝 1) := by
      have hv : Tendsto (fun n : ℕ => -(a/sqrt n*(n:ℝ))) atTop atBot := by
        apply tendsto_atBot.mpr
        intro b
        filter_upwards [tendsto_atTop.mp (temp_size a ha) (-b)] with n hn
        linarith
      simpa using tendsto_const_nhds.sub (tendsto_exp_atBot.comp hv)
    have hlim : Tendsto (fun n : ℕ => ((1-(a/sqrt n)*(J:ℝ)/2)*(1-exp (-(a/sqrt n*(n:ℝ)))))*
      (∑ j ∈ range J, 1/((j:ℝ)+1)^2)) atTop (𝓝 (∑ j ∈ range J, 1/((j:ℝ)+1)^2)) := by
      simpa using (h1.mul h2).mul_const _
    filter_upwards [(tendsto_order.mp hlim).1 x hj',temp_pos a ha,hsmall] with n hn ht hJ
    exact hn.trans_le (by simpa only [← neg_mul] using freeEnergy_partial_lower ht n J hJ)
  · intro x hx
    filter_upwards [temp_pos a ha] with n hn
    exact (freeEnergy_upper hn n).trans_lt hx

private theorem cutoff_error (a : ℝ) (ha : 0<a) :
    Tendsto (fun n : ℕ =>
      (a/sqrt n)*freeEnergy ((a/sqrt n)*((n:ℝ)+1)) n) atTop (𝓝 0) := by
  have hz : Tendsto (fun n : ℕ => c/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)).const_mul c)
  refine squeeze_zero' ?_ ?_ hz
  · filter_upwards [temp_pos a ha] with n hn
    exact mul_nonneg hn.le (freeEnergy_nonneg (by positivity) n)
  · filter_upwards [temp_pos a ha] with n hn
    apply (le_div_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr
    rw [mul_right_comm]
    exact freeEnergy_upper (by positivity) n

/-- Log-box free-energy limit along the partition saddle scale. -/
theorem box_log_limit (a : ℝ) (ha : 0<a) :
    Tendsto (fun n : ℕ => log (box (a/sqrt n) n)/sqrt n) atTop (𝓝 (c/a)) := by
  have h := ((freeEnergy_limit a ha).sub (cutoff_error a ha)).div_const a
  apply Tendsto.congr' ?_ (by simp at h; exact h)
  filter_upwards [temp_pos a ha] with n hn
  have hs : sqrt (n:ℝ) ≠ 0 := by intro hh; rw [hh,div_zero] at hn; linarith
  rw [box_log n hn]
  field_simp

end OMA_MO420865_Lower
/-- The submitted theorem is exactly the merged reduction's third step. -/
theorem OMA.solution : OMA.R_mo_420865_R1.H3 := by
  have h := OMA_MO420865_Tilt.lower_from_box_log_limit OMA_MO420865_Lower.box_log_limit
  have low := Filter.eventually_atTop.mp h
  obtain ⟨N, hN⟩ := OMA_MO420865_Ones.normalizedH3_of_exponential_gap
    OMA_MO420865_Few.exceptionCount_upper low
  unfold OMA.R_mo_420865_R1.H3
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨first, middle, last⟩ := hN n hn
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [OMA.R_mo_420865_R1.partCount_eq, OMA.R_mo_420865_R1.typical_iff,
      OMA.R_mo_420865_R1.oddPart_iff]
    exact first
  · intro b hb
    simp_rw [OMA.R_mo_420865_R1.partCount_eq, OMA.R_mo_420865_R1.residual_iff,
      OMA.R_mo_420865_R1.oddPart_iff, OMA.R_mo_420865_R1.rough_iff]
    exact middle b hb
  · intro k hk
    simp_rw [OMA.R_mo_420865_R1.partCount_eq, OMA.R_mo_420865_R1.residual_zero_iff,
      OMA.R_mo_420865_R1.oddPart_iff]
    exact last k (OMA.R_mo_420865_R1.longOdd_iff.mp hk)
