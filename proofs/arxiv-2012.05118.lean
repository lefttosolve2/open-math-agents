import OMAStatements.S_arxiv_2012_05118

/-!
Source: Oliver Matheau-Raven, Random Walks on the Symmetric Group:
Cutoff for One-sided Transposition Shuffles, 2020 PhD thesis,
arXiv:2012.05118v1, Lemma3.4.3 (a thesis, not a refereed journal article).
Uses: #133692 — canonical statement by @ignaciobernardo.

All proof code is newly written. The corrected n>=2 range follows from
a uniform error bound: H_(2n)-H_n+1/(4n) decreases strictly to log2.
Its exact decrement is a negative rational function. Generic Mathlib
harmonic-minus-log convergence proves the limit; a standard Mathlib
rational log2 bound finishes the inequality. The n=1 equality completes
the iff. This proves the whole exact root, not a shuffle-cutoff conjecture.
-/

open Filter
open scoped Topology

namespace OMA.Harmonic201205118

noncomputable def E (m : ℕ) : ℝ :=
  (harmonic (2*(m+1)) : ℝ)-(harmonic (m+1) : ℝ)+1/(4*((m+1 : ℕ) : ℝ))

lemma E_step (m : ℕ) :
    E (m+1)-E m = -1/(4*((m : ℝ)+1)*((m : ℝ)+2)*(2*(m : ℝ)+3)) := by
  have htop : harmonic (2*(m+2)) = harmonic (2*(m+1))+
      (((2*(m+1)+1 : ℕ) : ℚ))⁻¹+(((2*(m+1)+2 : ℕ) : ℚ))⁻¹ := by
    rw [show 2*(m+2)=(2*(m+1)+1)+1 by omega, harmonic_succ, harmonic_succ]
  have hbot : harmonic (m+2)=harmonic (m+1)+(((m+2 : ℕ) : ℚ))⁻¹ :=
    harmonic_succ (m+1)
  unfold E
  rw [htop,hbot]
  push_cast
  field_simp (disch := positivity)
  ring

lemma E_strictAnti : StrictAnti E := by
  apply strictAnti_nat_of_succ_lt
  intro m
  have h := E_step m
  have hneg : -1/(4*((m : ℝ)+1)*((m : ℝ)+2)*(2*(m : ℝ)+3)) < 0 := by
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  linarith

lemma E_limit : Tendsto E atTop (𝓝 (Real.log 2)) := by
  have hN1 : Tendsto (fun m : ℕ => m+1) atTop atTop :=
    tendsto_atTop_mono (f := fun m : ℕ => m) (fun m => by omega) tendsto_id
  have hN2 : Tendsto (fun m : ℕ => 2*(m+1)) atTop atTop :=
    tendsto_atTop_mono (f := fun m : ℕ => m) (fun m => by omega) tendsto_id
  have h1 := Real.tendsto_harmonic_sub_log.comp hN1
  have h2 := Real.tendsto_harmonic_sub_log.comp hN2
  have hreal : Tendsto (fun m : ℕ => ((m+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN1
  have hrec : Tendsto (fun m : ℕ => 1/(4*((m+1 : ℕ) : ℝ))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div, mul_inv_rev, zero_mul, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hreal).mul_const (4 : ℝ)⁻¹
  have heq (m : ℕ) : E m=
      (((harmonic (2*(m+1)) : ℝ)-Real.log ((2*(m+1) : ℕ) : ℝ))-
       ((harmonic (m+1) : ℝ)-Real.log ((m+1 : ℕ) : ℝ)))+
      Real.log 2+1/(4*((m+1 : ℕ) : ℝ)) := by
    unfold E
    push_cast
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)]
    ring
  rw [funext heq]
  simpa only [Function.comp_apply, sub_self, zero_add, add_zero] using
    ((h2.sub h1).add tendsto_const_nhds).add hrec

lemma log_lt_E (m : ℕ) : Real.log 2 < E m :=
  lt_of_le_of_lt (E_strictAnti.antitone.le_of_tendsto E_limit (m+1))
    (E_strictAnti (Nat.lt_succ_self m))

lemma double_bound (n : ℕ) (hn : 1 ≤ n) :
    Real.log 2-1/(4*(n : ℝ)) < (harmonic (2*n) : ℝ)-(harmonic n : ℝ) := by
  have h := log_lt_E (n-1)
  unfold E at h
  rw [Nat.sub_add_cancel hn] at h
  linarith

lemma strict_inequality (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℝ)+1)*((harmonic (2*n) : ℝ)-(harmonic (n+1) : ℝ)) >
      ((n : ℝ)-1)*Real.log 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb := double_bound n (by omega)
  have hH : (harmonic (n+1) : ℝ)=(harmonic n : ℝ)+1/((n : ℝ)+1) := by
    norm_num [harmonic_succ, one_div]
  have hm := mul_lt_mul_of_pos_left hb (by positivity : (0 : ℝ) < (n : ℝ)+1)
  have hs : ((n : ℝ)+1)/(4*(n : ℝ)) ≤ 3/8 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4*(n : ℝ))).mpr
    nlinarith
  have hp : ((n : ℝ)+1)*(1/(4*(n : ℝ)))=((n : ℝ)+1)/(4*(n : ℝ)) := by ring
  have hc : ((n : ℝ)+1)*(1/((n : ℝ)+1))=1 := by field_simp (disch := positivity)
  have hl : (11/16 : ℝ) < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  rw [hH]
  nlinarith

theorem full_target : ∀ n : ℕ, 1 ≤ n →
    (((n : ℝ)+1)*((harmonic (2*n) : ℝ)-(harmonic (n+1) : ℝ)) >
      ((n : ℝ)-1)*Real.log 2 ↔ 2 ≤ n) := by
  intro n hn
  constructor
  · intro h
    by_contra! hnot
    have heq : n=1 := by omega
    subst n
    norm_num at h
  · exact strict_inequality n

end OMA.Harmonic201205118


theorem OMA.solution : type_of% @OMA.S_arxiv_2012_05118.main :=
  OMA.Harmonic201205118.full_target
