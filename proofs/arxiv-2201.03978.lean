import OMAStatements.S_arxiv_2201_03978

/-!
Full registered energy identity and variable-penalty stability inequality.
Source: Kiera Kean, Xihui Xie, Shuxian Xu, A Doubly Adaptive Penalty Method for the Navier Stokes Equations, Theorem10/equation19, International Journal of Numerical Analysis and Modeling20(3)(2023)407-436, https://arxiv.org/abs/2201.03978, https://doi.org/10.4208/ijnam2023-1017. Refereed journal article.
The source testing/polarization/telescoping/Young strategy is explicitly credited.
All Lean and scalar/finite-sum assembly are authored here, with no external target
Lean proof or merged proof reused. This does not prove pressure recovery.
-/

open scoped RealInnerProductSpace
namespace OwnEnergy

lemma young_force (ν C g f : ℝ) (hν : 0 < ν) (hf : f ≤ C*g) :
    f ≤ ν/2*g^2+C^2/(2*ν) := by
  have hp : 0 < 2*ν := by positivity
  have hmul := mul_le_mul_of_nonneg_left hf (le_of_lt hp)
  have hsq := sq_nonneg (ν*g-C)
  have hy : f ≤ (ν^2*g^2+C^2)/(2*ν) :=
    (le_div_iff₀ hp).mpr (by nlinarith)
  have he : (ν^2*g^2+C^2)/(2*ν)=ν/2*g^2+C^2/(2*ν) := by
    field_simp
    <;> ring
  exact he ▸ hy

lemma own_root : type_of% @OMA.S_arxiv_2201_03978.main := by
  intro X H G D _ _ _ _ _ _ _ _ velocity gradient divergence u transport
    force dualNorm k ν hk hν ε hε M hskew hdual hstep
  let energy (n : ℕ) := ‖velocity (u n)‖^2/2
  let full (n : ℕ) := ‖velocity (u (n+1))-velocity (u n)‖^2/2+
    k*ν*‖gradient (u (n+1))‖^2+k/ε (n+1)*‖divergence (u (n+1))‖^2
  let half (n : ℕ) := ‖velocity (u (n+1))-velocity (u n)‖^2/2+
    k*ν/2*‖gradient (u (n+1))‖^2+k/ε (n+1)*‖divergence (u (n+1))‖^2
  let supply (n : ℕ) := k*force (n+1) (u (n+1))
  let vis (n : ℕ) := k*ν/2*‖gradient (u (n+1))‖^2
  let bound (n : ℕ) := k/(2*ν)*dualNorm (n+1)^2
  change (energy M+∑ n ∈ Finset.range M,full n)=
    energy 0+(∑ n ∈ Finset.range M,supply n) ∧
    (energy M+∑ n ∈ Finset.range M,half n)≤
      energy 0+(∑ n ∈ Finset.range M,bound n)
  have hone (n : ℕ) (hn : n < M) : energy (n+1)+full n=energy n+supply n := by
    have ht := hstep n hn (u (n+1))
    simp only [hskew,add_zero,real_inner_self_eq_norm_sq] at ht
    have hpol : ⟪velocity (u (n+1))-velocity (u n),velocity (u (n+1))⟫ =
        (‖velocity (u (n+1))‖^2-‖velocity (u n)‖^2+
          ‖velocity (u (n+1))-velocity (u n)‖^2)/2 := by
      rw [inner_sub_left,real_inner_self_eq_norm_sq]
      have hp := norm_sub_sq_real (velocity (u (n+1))) (velocity (u n))
      have hc := real_inner_comm (velocity (u (n+1))) (velocity (u n))
      nlinarith
    rw [hpol] at ht
    dsimp [energy,full,supply]
    field_simp [ne_of_gt hk,ne_of_gt (hε (n+1))] at ht ⊢
    nlinarith
  have hsum : ∀ N : ℕ, N ≤ M → energy N+(∑ n ∈ Finset.range N,full n)=
      energy 0+(∑ n ∈ Finset.range N,supply n) := by
    intro N
    induction N with
    | zero => intro _; simp
    | succ N ih =>
      intro hN
      have hp := ih (by omega)
      have ht := hone N (by omega)
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      linarith
  have heq := hsum M le_rfl
  constructor
  · exact heq
  · have hwork : (∑ n ∈ Finset.range M,supply n)≤
        ∑ n ∈ Finset.range M,(vis n+bound n) := by
      apply Finset.sum_le_sum
      intro n hn
      have hf := (hdual (n+1)).1.2 (u (n+1))
      have hf' := le_trans (le_abs_self (force (n+1) (u (n+1)))) hf
      have hy := young_force ν (dualNorm (n+1)) ‖gradient (u (n+1))‖
        (force (n+1) (u (n+1))) hν hf'
      dsimp [supply,vis,bound]
      calc
        _ ≤ k*(ν/2*‖gradient (u (n+1))‖^2+dualNorm (n+1)^2/(2*ν)) :=
          mul_le_mul_of_nonneg_left hy hk.le
        _ = _ := by ring
    rw [Finset.sum_add_distrib] at hwork
    have hsplit : (∑ n ∈ Finset.range M,full n)=
        (∑ n ∈ Finset.range M,half n)+(∑ n ∈ Finset.range M,vis n) := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      dsimp [full,half,vis]
      ring
    linarith

end OwnEnergy

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_03978.main := OwnEnergy.own_root
