import OMAStatements.S_mo_221066

open OMA.S_mo_221066

noncomputable section
namespace GraphEdit
open Finset
open scoped Classical

section Mean
variable {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]

theorem mean_const (r : ℝ) : mean (fun _ : α => r) = r := by
  simp [mean, nsmul_eq_mul, mul_div_cancel_left₀, Fintype.card_ne_zero]

theorem mean_add (f g : α → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by simp [mean,sum_add_distrib,add_div]

theorem mean_smul (r : ℝ) (f : α → ℝ) :
    mean (fun x => r*f x) = r*mean f := by simp [mean,← mul_sum,mul_div_assoc]

theorem mean_sum (f : β → α → ℝ) :
    mean (fun x => ∑ i, f i x) = ∑ i, mean (f i) := by
  unfold mean
  rw [sum_comm, sum_div]

theorem mean_mono {f g : α → ℝ} (h : ∀ a,f a ≤ g a) : mean f ≤ mean g := by
  exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

theorem mean_reindex (e : α ≃ α) (f : α → ℝ) : mean (fun x => f (e x)) = mean f := by
  unfold mean
  rw [e.sum_comp]

theorem exp_mean (f : α → ℝ) : Real.exp (mean f) ≤ mean (fun x => Real.exp (f x)) := by
  have h (x : α) : (Real.exp (mean f)) * (1 + (f x - mean f)) ≤ Real.exp (f x) := by
    have w := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f x-mean f)) (Real.exp_pos (mean f)).le
    rw [← Real.exp_add] at w
    simpa only [add_comm (f x - mean f) 1,add_sub_cancel] using w
  have w := mean_mono h
  rw [mean_smul] at w
  have one : mean (fun x => 1 + (f x-mean f)) = 1 := by
    simp only [sub_eq_add_neg,mean_add,mean_const]
    ring
  simpa [one] using w
end Mean

theorem mgf {E : Type*} [Fintype E] [DecidableEq E] (w : E → ℝ) :
    mean (fun x : Bits E => Real.exp (∑ i, w i * sign (x i))) ≤ Real.exp ((∑ i, (w i)^2)/2) := by
  have eq1 : ∀ (a : ℝ), (∑ b : Bool, Real.exp (a * sign b)) = 2 * Real.cosh a := by
    intro a
    simp [sign,Real.cosh_eq]
    ring
  have v : mean (fun x : Bits E => Real.exp (∑ i, w i * sign (x i))) = ∏ i, Real.cosh (w i) := by
    unfold mean
    simp_rw [Real.exp_sum]
    rw [← Fintype.prod_sum (fun i (b : Bool) => Real.exp (w i * sign b))]
    simp_rw [eq1]
    rw [prod_mul_distrib]
    simp [Bits,Fintype.card_bool]
  rw [v,Finset.sum_div,Real.exp_sum]
  exact prod_le_prod (fun i _ => (Real.cosh_pos _).le) (fun i _ => Real.cosh_le_exp_half_sq _)

theorem mismatch (a b : Bool) : (if a=b then 0 else 1 : ℝ) =
    1/2 + (-sign a / 2) * sign b := by cases a <;> cases b <;> norm_num [sign]

theorem canonicalMean {E : Type*} [Fintype E] [DecidableEq E] (C : Bits E → Bits E) :
    mean (fun x => mean (fun y => hamming (C x) (C y))) =
    Fintype.card E / 2 - (∑ i, (bias C i)^2)/2 := by
  simp only [hamming,mismatch,mean_sum,mean_add,mean_const,mean_smul]
  simp_rw [show ∀ i x, (-sign (C x i) / 2) * mean (fun y => sign (C y i)) =
      (-bias C i / 2) * sign (C x i) by intros; unfold bias; ring]
  simp only [mean_smul]
  change (∑ i : E, ((1:ℝ)/2 + (-bias C i/2)*bias C i)) = _
  rw [sum_add_distrib]
  simp [nsmul_eq_mul, Finset.sum_div, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem biasBudget {E Γ : Type*} [Fintype E] [DecidableEq E] [Fintype Γ] [Nonempty Γ]
    (π : Γ → Equiv.Perm E) (C : Bits E → Bits E)
    (sel : ∀ x, ∃ g, C x = fun i => x (π g i)) :
    (∑ i, (bias C i)^2) ≤ 2 * Real.log (Fintype.card Γ) := by
  classical
  let L (x : Bits E) := ∑ i, bias C i * sign (x i)
  let B := ∑ i, (bias C i)^2
  have lin : mean (fun x => L (C x)) = B := by
    dsimp [L,B]
    rw [mean_sum]
    simp only [mean_smul]
    simp [bias,sq]
  have major (x : Bits E) : Real.exp (L (C x)) ≤ ∑ g, Real.exp (L (fun i => x (π g i))) := by
    obtain ⟨g,hg⟩ := sel x
    rw [hg]
    exact single_le_sum (f:=fun j => Real.exp (L (fun i => x (π j i)))) (fun j _ => (Real.exp_pos _).le) (mem_univ g)
  have lift (g : Γ) : mean (fun x : Bits E => Real.exp (L (fun i => x (π g i)))) =
      mean (fun x => Real.exp (L x)) := by
    let e : Bits E ≃ Bits E := (π g).symm.arrowCongr (Equiv.refl Bool)
    exact mean_reindex e (fun z => Real.exp (L z))
  have j := exp_mean (fun x => L (C x))
  rw [lin] at j
  have bound := j.trans (mean_mono major)
  rw [mean_sum] at bound
  simp_rw [lift] at bound
  simp only [sum_const,card_univ,nsmul_eq_mul] at bound
  have mm : mean (fun x => Real.exp (L x)) ≤ Real.exp (B/2) := mgf _
  have b := bound.trans (mul_le_mul_of_nonneg_left mm (by positivity))
  have hg : (0:ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  rw [← Real.exp_log hg, ← Real.exp_add, Real.exp_le_exp] at b
  change B ≤ _
  linarith

theorem dotDist {E : Type*} [Fintype E] (x y : Bits E) :
    (Fintype.card E : ℝ) - 2*hamming x y = ∑ i, sign (x i)*sign (y i) := by
  have one (b c : Bool) : (1:ℝ) - 2*(if b=c then 0 else 1) = sign b * sign c := by
    cases b <;> cases c <;> norm_num [sign]
  simp_rw [← one, sum_sub_distrib, ← mul_sum]
  simp [hamming]

theorem alignmentBudget {E Γ : Type*} [Fintype E] [DecidableEq E] [Fintype Γ] [Nonempty Γ]
    (π : Γ → Equiv.Perm E) (x : Bits E) {t : ℝ} (ht : 0 < t) :
    t * ((Fintype.card E : ℝ) - 2*mean (best π x)) ≤
      Real.log (Fintype.card Γ) + (Fintype.card E : ℝ)*t^2/2 := by
  classical
  let L (g : Γ) (y : Bits E) := ∑ i, (t*sign (x (π g i))) * sign (y i)
  let A (y : Bits E) := t * ((Fintype.card E : ℝ) - 2*best π x y)
  have lin : mean A = t * ((Fintype.card E : ℝ)-2*mean (best π x)) := by
    dsimp [A]
    simp_rw [sub_eq_add_neg, ← neg_mul]
    rw [mean_smul,mean_add,mean_const,mean_smul]
  have major (y : Bits E) : Real.exp (A y) ≤ ∑ g, Real.exp (L g y) := by
    obtain ⟨g,_,hg⟩ := exists_mem_eq_inf' (s:=univ) univ_nonempty (fun g => hamming (fun i => x (π g i)) y)
    have e : A y = L g y := by
      unfold A best L
      rw [hg,dotDist,mul_sum]
      simp [mul_assoc]
    rw [e]
    exact single_le_sum (f:=fun g => Real.exp (L g y)) (fun _ _ => (Real.exp_pos _).le) (mem_univ _)
  have one (b : Bool) : (t*sign b)^2 = t^2 := by cases b <;> simp [sign]
  have bound (g : Γ) : mean (fun y => Real.exp (L g y)) ≤ Real.exp ((Fintype.card E : ℝ)*t^2/2) := by
    simpa [L,one,nsmul_eq_mul] using mgf (fun i => t*sign (x (π g i)))
  have h := (exp_mean A).trans (mean_mono major)
  rw [mean_sum] at h
  have h' := h.trans (sum_le_sum (fun g _ => bound g))
  simp only [sum_const,card_univ,nsmul_eq_mul,lin] at h'
  have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  rw [← Real.exp_log hΓ,← Real.exp_add,Real.exp_le_exp] at h'
  exact h'

theorem relative {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (e : Edge n) :
    relabel (τ.symm.trans σ) (relabel τ e) = relabel σ e := by
  apply Subtype.ext
  change (τ.symm.trans σ).finsetCongr (τ.finsetCongr e.val) = σ.finsetCongr e.val
  rw [← Equiv.finsetCongr_trans, ← Equiv.finsetCongr_symm]
  change σ.finsetCongr (τ.finsetCongr.symm (τ.finsetCongr e.val)) = _
  rw [Equiv.symm_apply_apply]

theorem pointwise {n : ℕ} (C : Graph n → Graph n)
    (sel : ∀ x, ∃ σ : Equiv.Perm (Fin n), C x = fun i => x (relabel σ i)) (x y : Graph n) :
    distance x y ≤ hamming (C x) (C y) := by
  obtain ⟨σ,hx⟩ := sel x
  obtain ⟨τ,hy⟩ := sel y
  have h := inf'_le (s:=univ) (fun g => hamming (fun i => x (relabel g i)) y) (mem_univ (τ.symm.trans σ))
  apply h.trans_eq
  rw [hx,hy]
  unfold hamming
  rw [← Equiv.sum_comp (relabel τ) (fun i => if x (relabel (τ.symm.trans σ) i) = y i then (0:ℝ) else 1)]
  simp only [relative]

theorem gap_nonneg {n : ℕ} (C : Graph n → Graph n)
    (sel : ∀ x, ∃ σ : Equiv.Perm (Fin n), C x = fun i => x (relabel σ i)) : 0 ≤ expectedGap C := by
  unfold expectedGap expectation
  apply sub_nonneg.mpr
  apply mean_mono
  intro x
  apply mean_mono
  intro y
  exact pointwise C sel x y

theorem avgAlignment {n : ℕ} {t : ℝ} (ht : 0 < t) :
    t * ((n.choose 2 : ℝ) - 2*expectation (n:=n) distance) ≤
      Real.log (n.factorial : ℝ) + (n.choose 2 : ℝ)*t^2/2 := by
  have h (x : Graph n) := alignmentBudget (π:=@relabel n) x ht
  have hm := mean_mono h
  simp only [mean_const,mean_smul, sub_eq_add_neg,← neg_mul,mean_add] at hm
  unfold expectation distance
  simpa [Edge,Fintype.card_finset_len, Fintype.card_perm,sub_eq_add_neg] using hm

theorem explicitBounds {n : ℕ} (C : Graph n → Graph n)
    (sel : ∀ x, ∃ σ : Equiv.Perm (Fin n), C x = fun i => x (relabel σ i)) :
    let N : ℝ := n.choose 2
    let H := Real.log (n.factorial : ℝ)
    0 ≤ expectedGap C ∧ expectedGap C ≤ Real.sqrt (N*H/2) ∧
    N/2 - expectation (n:=n) distance - H ≤ expectedGap C ∧
    expectedGap C = N/2 - expectation (n:=n) distance - (∑ i, (bias C i)^2)/2 := by
  dsimp only
  have hc := canonicalMean C
  have hb := biasBudget relabel C sel
  simp only [Edge,Fintype.card_finset_len,Fintype.card_fin,Fintype.card_perm] at hc hb
  have hg := gap_nonneg C sel
  let N : ℝ := n.choose 2
  let H := Real.log (n.factorial : ℝ)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hH : 0 ≤ H := Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
  have eqn : expectedGap C = N/2 - expectation (n:=n) distance - (∑ i, (bias C i)^2)/2 := by
    unfold expectedGap expectation
    rw [hc]
    dsimp [N]
    ring
  have hsq : 0 ≤ ∑ i, (bias C i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have upper : expectedGap C ≤ N/2-expectation (n:=n) distance := by linarith [eqn]
  refine ⟨hg,?_,by change N/2-expectation (n:=n) distance-H ≤ _; dsimp [H]; linarith [eqn,hb],eqn⟩
  change expectedGap C ≤ Real.sqrt (N*H/2)
  by_cases nz : N = 0
  · have nonnegDist (x y : Graph n) : 0 ≤ distance x y :=
      by
        unfold distance best
        apply (le_inf'_iff _ _).mpr
        intro g _
        exact sum_nonneg fun _ _ => by split <;> norm_num
    have hd : 0 ≤ expectation (n:=n) distance := by
      have hh (x : Graph n) := mean_mono (nonnegDist x)
      have h := mean_mono hh
      simpa [mean_const,expectation] using h
    simp [nz] at upper ⊢
    linarith
  have npos := lt_of_le_of_ne hN (Ne.symm nz)
  by_cases zero : H = 0
  · have nf : n.factorial = 1 := by
      have hh := Real.exp_log (show (0:ℝ) < n.factorial by positivity)
      change Real.log (n.factorial : ℝ) = 0 at zero
      rw [zero,Real.exp_zero] at hh
      exact_mod_cast hh.symm
    have hn : n ≤ 1 := by
      by_contra! ha
      have h := Nat.factorial_le (show 2 ≤ n by omega)
      simp [nf] at h
    have : N = 0 := by dsimp [N]; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    contradiction
  have hp := lt_of_le_of_ne hH (Ne.symm zero)
  let z := Real.sqrt (N*H/2)
  have zp : 0 < z := Real.sqrt_pos.mpr (by positivity)
  have zz : z^2 = N*H/2 := Real.sq_sqrt (by positivity)
  have ht : 0 < 2*z/N := by positivity
  have w := avgAlignment (n:=n) ht
  change (2*z/N)*(N-2*expectation (n:=n) distance) ≤ H+N*(2*z/N)^2/2 at w
  field_simp [nz] at w
  change expectedGap C ≤ z
  apply le_of_mul_le_mul_right (a:=2*z) _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right upper zp.le]

theorem ham_integer {n : ℕ} (x y : Graph n) :
    ∃ k ≤ n.choose 2, hamming x y = (k : ℝ) := by
  let s := univ.filter (fun i => x i ≠ y i)
  refine ⟨s.card, ?_, ?_⟩
  · simpa [Edge,Fintype.card_finset_len] using card_le_univ s
  · change (∑ i, if x i = y i then 0 else 1 : ℝ) = _
    simpa only [ite_not] using sum_boole (R:=ℝ) (fun i => x i ≠ y i) univ

theorem layer_count {n : ℕ} (C : Graph n → Graph n)
    (sel : ∀ x, ∃ σ : Equiv.Perm (Fin n), C x = fun i => x (relabel σ i)) (x y : Graph n) :
    hamming (C x) (C y) - distance x y =
      ∑ r ∈ range (n.choose 2), if layer C r x y then (1 : ℝ) else 0 := by
  classical
  obtain ⟨g,_,hg⟩ := exists_mem_eq_inf' (s:=univ) univ_nonempty (fun g => hamming (fun i => x (relabel g i)) y)
  obtain ⟨a,ha,ea⟩ := ham_integer (fun i => x (relabel g i)) y
  have ed : distance x y = (a : ℝ) := hg.trans ea
  obtain ⟨b,hb,eb⟩ := ham_integer (C x) (C y)
  have ab := pointwise C sel x y
  rw [ed,eb] at ab
  have hab : a ≤ b := by exact_mod_cast ab
  have iffBall (r : ℕ) : y ∈ orbitBall x r ↔ a ≤ r := by
    simp only [orbitBall,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨j,hj⟩
      have h : distance x y ≤ (r : ℝ) := (inf'_le (s:=univ) _ (mem_univ j)).trans hj
      rw [ed] at h
      exact_mod_cast h
    · intro hr
      exact ⟨g,ea.trans_le (by exact_mod_cast hr)⟩
  have interval : (range (n.choose 2)).filter (fun r => layer C r x y) = Ico a b := by
    ext r
    simp only [mem_filter,mem_range,layer,iffBall,eb,Nat.cast_lt,mem_Ico]
    omega
  rw [ed,eb,sum_boole,interval,Nat.card_Ico,Nat.cast_sub hab]

theorem arbitraryLaw {n : ℕ} (C : Graph n → Graph n)
    (sel : ∀ x, ∃ σ : Equiv.Perm (Fin n), C x = fun i => x (relabel σ i))
    (w : Graph n → Graph n → ℝ) :
    weighted w (fun x y => hamming (C x) (C y) - distance x y) =
      ∑ r ∈ range (n.choose 2), weighted w (fun x y => if layer C r x y then 1 else 0) := by
  classical
  unfold weighted
  simp_rw [layer_count C sel,mul_sum]
  conv_lhs => enter [2,x]; rw [sum_comm]
  rw [sum_comm]

end GraphEdit

theorem OMA.solution : type_of% @OMA.S_mo_221066.main :=
  fun _ C sel => ⟨GraphEdit.arbitraryLaw C sel, GraphEdit.explicitBounds C sel⟩
