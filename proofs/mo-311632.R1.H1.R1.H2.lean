import OMAReductions.R_mo_311632_R1_H1_R1

/-!
At each root x compare xP'(x) with the leading term, and with the
constant term by subtracting D P(x). The sums of coefficient norms
weighted respectively by i and D-i determine which comparison works
at *all* roots. Multiplication over the roots then costs only 2^D.
-/

open Polynomial Finset

namespace EndpointDominance

private def S (p : ℂ[X]) := (p.support.erase p.natDegree).erase 0

private noncomputable def M (p : ℂ[X]) (f : ℕ → ℕ) :=
  ∑ i ∈ S p, (f i : ℝ) * ‖p.coeff i‖

private noncomputable def W (p : ℂ[X]) (x : ℂ) (f : ℕ → ℕ) :=
  ∑ i ∈ S p, (f i : ℂ) * p.coeff i * x^i

private theorem control (p : ℂ[X]) (x : ℂ) (f : ℕ → ℕ) :
    ‖W p x f‖ ≤ M p f * max 1 (‖x‖^p.natDegree) := by
  rw [W, M, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  have h : i ≤ p.natDegree := le_natDegree_of_mem_supp _
    (mem_of_mem_erase (mem_of_mem_erase hi))
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖x‖ 1 with h'|h'
  · exact (pow_le_one₀ (norm_nonneg _) h').trans (le_max_left _ _)
  · exact (pow_le_pow_right₀ h' h).trans (le_max_right _ _)

private theorem split (p : ℂ[X]) (x : ℂ) (f : ℕ → ℕ) (hd : 0 < p.natDegree)
    (hc : p.coeff 0 ≠ 0) :
    (∑ i ∈ p.support, (f i : ℂ) * p.coeff i * x^i) =
      (f p.natDegree:ℂ) * p.leadingCoeff * x^p.natDegree + (f 0:ℂ) * p.coeff 0 +
        W p x f := by
  have h : p ≠ 0 := by intro he; simp [he] at hc
  have h' : 0 ∈ p.support.erase p.natDegree :=
    mem_erase.mpr ⟨hd.ne, mem_support_iff.mpr hc⟩
  rw [← add_sum_erase _ _ (natDegree_mem_support_of_nonzero h),
    ← add_sum_erase _ _ h', pow_zero, mul_one, ← add_assoc, leadingCoeff, W, S]

private theorem compare (p : ℂ[X]) (x : ℂ) (hd : 0 < p.natDegree)
    (hc : p.coeff 0 ≠ 0) (hx : x ∈ p.roots) :
    (p.natDegree:ℝ) * ‖p.leadingCoeff‖ * ‖x‖^p.natDegree ≤
      ‖x‖ * ‖eval x p.derivative‖ + M p id * max 1 (‖x‖^p.natDegree) ∧
    (p.natDegree:ℝ) * ‖p.coeff 0‖ ≤
      ‖x‖ * ‖eval x p.derivative‖ + M p (p.natDegree - ·) * max 1 (‖x‖^p.natDegree) := by
  have h : p ≠ 0 := by intro he; simp [he] at hc
  have he : x * eval x p.derivative = ∑ i ∈ p.support, (i:ℂ) * p.coeff i * x^i := by
    rw [derivative_apply, sum_def, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X]
    cases i with
    | zero => simp
    | succ i => rw [Nat.succ_sub_one, pow_succ];ring
  have he' : -(x * eval x p.derivative) =
      ∑ i ∈ p.support, ((p.natDegree - i:ℕ):ℂ) * p.coeff i * x^i := by
    have hr := (mem_roots h).mp hx
    change eval x p = 0 at hr
    calc
      _ = (p.natDegree:ℂ) * eval x p - x * eval x p.derivative := by rw [hr,mul_zero,zero_sub]
      _ = _ := by
        rw [he,eval_eq_sum,sum_def,mul_sum,← sum_sub_distrib]
        refine sum_congr rfl fun i hi => ?_
        rw [Nat.cast_sub (le_natDegree_of_mem_supp _ hi)]
        ring
  have hf := split p x id hd hc
  have hg := split p x (p.natDegree - ·) hd hc
  simp only [id_eq, Nat.cast_zero, zero_mul, add_zero] at hf
  simp only [Nat.sub_self, Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add] at hg
  rw [hf] at he
  rw [hg] at he'
  rw [← norm_mul]
  constructor
  · have hi := norm_sub_le (x * eval x p.derivative) (W p x id)
    rw [show x * eval x p.derivative - W p x id =
      (p.natDegree:ℂ) * p.leadingCoeff * x^p.natDegree by rw [he, add_sub_cancel_right],
      norm_mul, norm_mul, Complex.norm_natCast, norm_pow] at hi
    exact hi.trans (add_le_add_right (control _ _ _) _)
  · have hi := norm_sub_le (-(x * eval x p.derivative)) (W p x (p.natDegree - ·))
    rw [show -(x * eval x p.derivative) - W p x (p.natDegree - ·) =
      (p.natDegree:ℂ) * p.coeff 0 by rw [he',add_sub_cancel_right],
      norm_mul,Complex.norm_natCast,norm_neg] at hi
    exact hi.trans (add_le_add_right (control _ _ _) _)

private theorem twice {A B U V Q : ℝ} (ha : A ≤ Q+U) (hb : B ≤ Q+V)
    (hm : U ≤ V) (hx : U + V ≤ max A B) : A ≤ 2*Q := by
  rcases le_max_iff.mp hx with h|h <;> linarith

private theorem choice (p : ℂ[X]) (hd : 0 < p.natDegree) (hc : p.coeff 0 ≠ 0)
    (ht : (∑ i ∈ S p, ‖p.coeff i‖) ≤ min ‖p.leadingCoeff‖ ‖p.coeff 0‖) :
    (∀ x ∈ p.roots, (p.natDegree:ℝ) * (‖p.leadingCoeff‖ * ‖x‖^p.natDegree) ≤
      2*(‖x‖ * ‖eval x p.derivative‖)) ∨
    (∀ x ∈ p.roots, (p.natDegree:ℝ) * ‖p.coeff 0‖ ≤
      2*(‖x‖ * ‖eval x p.derivative‖)) := by
  have sum : M p id + M p (p.natDegree - ·) =
      (p.natDegree:ℝ) * (∑ i ∈ S p, ‖p.coeff i‖) := by
    rw [M,M,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have h : i ≤ p.natDegree := le_natDegree_of_mem_supp _
      (mem_of_mem_erase (mem_of_mem_erase hi))
    rw [id_eq, Nat.cast_sub h]
    ring
  have hmax (x : ℂ) :
      M p id * max 1 (‖x‖^p.natDegree) +
      M p (p.natDegree - ·) * max 1 (‖x‖^p.natDegree) ≤
      max ((p.natDegree:ℝ) * ‖p.leadingCoeff‖ * ‖x‖^p.natDegree)
        ((p.natDegree:ℝ) * ‖p.coeff 0‖) := by
    rw [← add_mul,sum]
    rcases le_total 1 (‖x‖^p.natDegree) with h|h
    · rw [max_eq_right h]
      exact le_max_of_le_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_min_iff.mp ht).1 (by positivity)) (by positivity))
    · rw [max_eq_left h,mul_one]
      exact le_max_of_le_right (mul_le_mul_of_nonneg_left (le_min_iff.mp ht).2 (by positivity))
  rcases le_total (M p id) (M p (p.natDegree - ·)) with h|h
  · left
    intro x hx
    obtain ⟨ha,hb⟩ := compare p x hd hc hx
    rw [← mul_assoc]
    exact twice ha hb (mul_le_mul_of_nonneg_right h (by positivity)) (hmax x)
  · right
    intro x hx
    obtain ⟨ha,hb⟩ := compare p x hd hc hx
    refine twice hb ha (mul_le_mul_of_nonneg_right h (by positivity)) ?_
    rw [add_comm,max_comm ((p.natDegree:ℝ) * ‖p.coeff 0‖)]
    exact hmax x

private theorem coeff (p : ℂ[X]) :
    ‖p.coeff 0‖ = ‖p.leadingCoeff‖ * (p.roots.map (fun x => ‖x‖)).prod := by
  rw [(IsAlgClosed.splits p).coeff_zero_eq_leadingCoeff_mul_prod_roots, norm_mul, norm_mul,
    norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact congrArg (‖p.leadingCoeff‖ * ·) (map_multiset_prod normHom.toMonoidHom p.roots)

private theorem resultant (p : ℂ[X]) :
    ‖Polynomial.resultant p p.derivative p.natDegree (p.natDegree-1)‖ =
      ‖p.leadingCoeff‖^(p.natDegree-1) * (p.roots.map (fun x => ‖eval x p.derivative‖)).prod := by
  rw [resultant_eq_prod_eval _ _ _ (natDegree_derivative_le _) (IsAlgClosed.splits _),
    norm_mul,norm_pow]
  congr 1
  have h := map_multiset_prod normHom.toMonoidHom (p.roots.map p.derivative.eval)
  rw [Multiset.map_map] at h
  exact h

private theorem combine (p : ℂ[X]) (hd : 0 < p.natDegree) (hc : p.coeff 0 ≠ 0)
    (f : ℂ → ℝ) (h0 : ∀ x, 0 ≤ f x)
    (hp : (p.roots.map f).prod = ‖p.coeff 0‖^p.natDegree)
    (h : ∀ x ∈ p.roots, (p.natDegree:ℝ) * f x ≤ 2*(‖x‖ * ‖eval x p.derivative‖)) :
    (p.natDegree:ℝ)^p.natDegree * ‖p.leadingCoeff‖^p.natDegree * ‖p.coeff 0‖^(p.natDegree-1) ≤
      2^p.natDegree * ‖Polynomial.resultant p p.derivative p.natDegree (p.natDegree-1)‖ := by
  have hi := Multiset.prod_map_le_prod_map₀ (s := p.roots)
    (fun x => (p.natDegree:ℝ) * f x) (fun x => 2*(‖x‖ * ‖eval x p.derivative‖))
    (fun x _ => mul_nonneg (Nat.cast_nonneg _) (h0 x)) h
  rw [Multiset.prod_map_mul,Multiset.prod_map_mul,Multiset.prod_map_mul,
    Multiset.map_const',Multiset.map_const',Multiset.prod_replicate,Multiset.prod_replicate,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots,hp] at hi
  have he (a : ℝ) : a^p.natDegree = a^(p.natDegree-1)*a := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hc)
  rw [resultant]
  calc
    _ = ‖p.leadingCoeff‖^p.natDegree * ((p.natDegree:ℝ)^p.natDegree * ‖p.coeff 0‖^p.natDegree) := by
      rw [he ‖p.coeff 0‖];ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ ‖p.leadingCoeff‖^p.natDegree)).trans_eq
      (by rw [he ‖p.leadingCoeff‖, coeff];ring)

end EndpointDominance

open EndpointDominance

theorem OMA.solution : OMA.R_mo_311632_R1_H1_R1.H2 := by
  intro p D T hd hc ht
  rcases choice p hd hc ht with h|h
  · refine combine p hd hc _ (fun x => by positivity) ?_ h
    rw [Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots,Multiset.prod_map_pow,← mul_pow,
      EndpointDominance.coeff]
  · refine combine p hd hc _ (fun x => norm_nonneg _) ?_ h
    rw [Multiset.map_const',Multiset.prod_replicate,← (IsAlgClosed.splits p).natDegree_eq_card_roots]
