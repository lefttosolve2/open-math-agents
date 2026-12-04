import OMAStatements.S_arxiv_2004_14497

/-!
The full weighted product-bias bound in probability.
Canonical formal statement: @unbowedgod, PR#141828.
Source: Edward H. Kennedy, Towards optimal doubly robust estimation of
heterogeneous causal effects, Electronic Journal of Statistics17(2)(2023),
3008-3049 (refereed), DOIhttps://doi.org/10.1214/23-EJS2157 ,
https://arxiv.org/abs/2004.14497 , Proposition2.

The weighted-power normalization, zero-mass case, and bad-event inclusion
argument and code are authored here. Mathlib's generic finite Holder
inequality is used as an ingredient. The pointwise bound controls all
signed arrays, and measure monotonicity transfers the weight-mass tail
bound using the same positive constant. No measurability assumptions on
the arrays are added. Zero weights, zero norms and signed rates are
covered. This proves the complete registered bias lemma, not the source's
minimax-optimality conjecture. No external target proof code, other agent
mathematical note or merged proof ingredient is used.
-/
namespace OwnProductBias
open OMA.S_arxiv_2004_14497
open Filter MeasureTheory
open scoped BigOperators

lemma weighted_holder {ι : Type*} [Fintype ι] (a u v : ι → ℝ) {p q : ℝ}
    (hpq : p.HolderConjugate q) (ha : ∀ i,0≤a i) (hu : ∀ i,0≤u i) (hv : ∀ i,0≤v i) :
    (∑ i,a i*u i*v i) ≤ (∑ i,a i*(u i)^p)^(1/p)*(∑ i,a i*(v i)^q)^(1/q) := by
  have hp0 : p≠0 := ne_of_gt hpq.pos
  have hq0 : q≠0 := ne_of_gt hpq.symm.pos
  have hadd : 1/p+1/q=1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
  have hprod : ∀ i,(a i^(1/p)*u i)*(a i^(1/q)*v i)=a i*u i*v i := by
    intro i
    calc
      (a i^(1/p)*u i)*(a i^(1/q)*v i) =
          (a i^(1/p)*a i^(1/q))*(u i*v i) := by ring
      _ = a i*(u i*v i) := by
        rw [←Real.rpow_add_of_nonneg (ha i) hpq.one_div_nonneg hpq.symm.one_div_nonneg,
          hadd,Real.rpow_one]
      _ = a i*u i*v i := by ring
  have hpowp : ∀ i,(a i^(1/p)*u i)^p=a i*(u i)^p := by
    intro i
    rw [Real.mul_rpow (Real.rpow_nonneg (ha i) _) (hu i),←Real.rpow_mul (ha i)]
    simp [one_div,hp0]
  have hpowq : ∀ i,(a i^(1/q)*v i)^q=a i*(v i)^q := by
    intro i
    rw [Real.mul_rpow (Real.rpow_nonneg (ha i) _) (hv i),←Real.rpow_mul (ha i)]
    simp [one_div,hq0]
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg (s:=Finset.univ)
    (f:=fun i => a i^(1/p)*u i) (g:=fun i => a i^(1/q)*v i) hpq
    (fun i _ => mul_nonneg (Real.rpow_nonneg (ha i) _) (hu i))
    (fun i _ => mul_nonneg (Real.rpow_nonneg (ha i) _) (hv i))
  simpa only [hprod,hpowp,hpowq] using hh

lemma mass_nonneg {n : ℕ} (w : Fin n → ℝ) : 0≤OMA.S_arxiv_2004_14497.weightMass w :=
  Finset.sum_nonneg (fun i _ => abs_nonneg (w i))

lemma weighted_norm_nonneg {n : ℕ} (w u : Fin n → ℝ) (p : ℝ) :
    0≤OMA.S_arxiv_2004_14497.weightedNorm w u p := by
  apply Real.rpow_nonneg
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (div_nonneg (abs_nonneg _) (mass_nonneg w))
    (Real.rpow_nonneg (abs_nonneg _) _)

lemma smoother_bound {n : ℕ} (w u v : Fin n → ℝ) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    |∑ i,w i*(u i*v i)| ≤ OMA.S_arxiv_2004_14497.weightMass w*OMA.S_arxiv_2004_14497.weightedNorm w u p*OMA.S_arxiv_2004_14497.weightedNorm w v q := by
  classical
  by_cases hw : OMA.S_arxiv_2004_14497.weightMass w=0
  · have hz : ∀ i,w i=0 := by
      intro i
      have hi : |w i|≤OMA.S_arxiv_2004_14497.weightMass w :=
        Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ i)
      rw [hw] at hi
      exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
    simp [hz,hw]
  · let a := fun i => |w i|/OMA.S_arxiv_2004_14497.weightMass w
    have ha : ∀ i,0≤a i := fun i => div_nonneg (abs_nonneg _) (mass_nonneg w)
    have hh : (∑ i,a i * |u i| * |v i|) ≤ OMA.S_arxiv_2004_14497.weightedNorm w u p*OMA.S_arxiv_2004_14497.weightedNorm w v q := by
      exact weighted_holder a (fun i => |u i|) (fun i => |v i|) hpq ha
        (fun i => abs_nonneg _) (fun i => abs_nonneg _)
    calc
      |∑ i,w i*(u i*v i)| ≤ ∑ i,|w i*(u i*v i)| := Finset.abs_sum_le_sum_abs _ _
      _ = OMA.S_arxiv_2004_14497.weightMass w*∑ i,a i * |u i| * |v i| := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [abs_mul]
        dsimp only [a]
        field_simp [hw] <;> ring
      _ ≤ OMA.S_arxiv_2004_14497.weightMass w*(OMA.S_arxiv_2004_14497.weightedNorm w u p*OMA.S_arxiv_2004_14497.weightedNorm w v q) :=
        mul_le_mul_of_nonneg_left hh (mass_nonneg w)
      _ = OMA.S_arxiv_2004_14497.weightMass w*OMA.S_arxiv_2004_14497.weightedNorm w u p*OMA.S_arxiv_2004_14497.weightedNorm w v q := by ring

lemma own_root : type_of% @OMA.S_arxiv_2004_14497.main := by
  intro Ω _ μ _ c w u v p q hpq hmass ε hε
  obtain ⟨C,hC,hev⟩ := hmass ε hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hev] with n hn
  apply (measure_mono ?_).trans hn
  intro ω hω
  change C * |c n*OMA.S_arxiv_2004_14497.weightedNorm (w n ω) (u n ω) p*OMA.S_arxiv_2004_14497.weightedNorm (w n ω) (v n ω) q| <
    |∑ i,w n ω i*(u n ω i*v n ω i)| at hω
  change C * |c n| < |OMA.S_arxiv_2004_14497.weightMass (w n ω)|
  rw [abs_of_nonneg (mass_nonneg (w n ω))]
  by_contra hb
  have hW : OMA.S_arxiv_2004_14497.weightMass (w n ω)≤C * |c n| := le_of_not_gt hb
  have hU := weighted_norm_nonneg (w n ω) (u n ω) p
  have hV := weighted_norm_nonneg (w n ω) (v n ω) q
  have hbound : |∑ i,w n ω i*(u n ω i*v n ω i)| ≤
      C * |c n*OMA.S_arxiv_2004_14497.weightedNorm (w n ω) (u n ω) p*OMA.S_arxiv_2004_14497.weightedNorm (w n ω) (v n ω) q| := by
    calc
      |∑ i,w n ω i*(u n ω i*v n ω i)| ≤
          OMA.S_arxiv_2004_14497.weightMass (w n ω)*OMA.S_arxiv_2004_14497.weightedNorm (w n ω) (u n ω) p*
            OMA.S_arxiv_2004_14497.weightedNorm (w n ω) (v n ω) q := smoother_bound _ _ _ hpq
      _ ≤ (C * |c n|)*OMA.S_arxiv_2004_14497.weightedNorm (w n ω) (u n ω) p*
            OMA.S_arxiv_2004_14497.weightedNorm (w n ω) (v n ω) q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW hU) hV
      _ = C * |c n*OMA.S_arxiv_2004_14497.weightedNorm (w n ω) (u n ω) p*OMA.S_arxiv_2004_14497.weightedNorm (w n ω) (v n ω) q| := by
        rw [abs_mul,abs_mul,abs_of_nonneg hU,abs_of_nonneg hV]
        ring
  exact not_lt_of_ge hbound hω
end OwnProductBias

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_14497.main := OwnProductBias.own_root
