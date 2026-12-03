import OMAStatements.S_mo_207516

namespace D8Mixed
open OMA.S_mo_207516 MvPolynomial
open scoped Pointwise
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
noncomputable def diag (a b : ℝ) : Mat := Matrix.diagonal ![a,b]

lemma disc_diag (a b c d : ℝ) : mixedDisc 2 ![diag a b,diag c d]=(a*d+b*c)/2 := by
  have he : Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 1) =
      Finsupp.single 0 1+Finsupp.single 1 1 := by
    ext i;fin_cases i <;> simp
  have h0 : (Finsupp.single 0 2 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1+Finsupp.single 1 1 := by
    intro h
    have hh := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    norm_num at hh
  have h1 : (Finsupp.single 1 2 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1+Finsupp.single 1 1 := by
    intro h
    have hh := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    norm_num at hh
  have hd : Matrix.det (∑ k : Fin 2,(X k : MvPolynomial (Fin 2) ℝ) •
      (![diag a b,diag c d] k).map (C : ℝ → MvPolynomial (Fin 2) ℝ)) =
      C (a*b)*X 0^2+C (a*d+b*c)*X 0*X 1+C (c*d)*X 1^2 := by
    simp [Fin.sum_univ_two,Matrix.det_fin_two,diag,Matrix.diagonal_apply,
      Matrix.smul_apply,Matrix.map_apply,Matrix.add_apply,smul_eq_mul]
    ring
  unfold mixedDisc
  rw [he,hd]
  rw [show ((2:ℕ).factorial:ℝ)=2 by norm_num]
  congr 1
  simp only [coeff_add,coeff_C_mul,coeff_mul_X,coeff_X_same,coeff_X_pow,
    if_neg h0,if_neg h1,mul_zero,mul_one,zero_add,add_zero]

noncomputable def MA : Mat := diag 1 (1/4)
noncomputable def MB : Mat := diag (1/4) 1
noncomputable def MM : Mat := diag (5/8) (5/8)

lemma psd_A : MA.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i;fin_cases i <;> norm_num [MA]
lemma psd_B : MB.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i;fin_cases i <;> norm_num [MB]
lemma mid_matrix : (1/2:ℝ) • MA+(1/2:ℝ) • MB=MM := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [MA,MB,MM,diag,Matrix.diagonal_apply]
lemma fill_two {α : Type} (A B : α) (C : Fin 2 → α) : fill 2 1 1 A B C=![A,B] := by
  funext i;fin_cases i <;> rfl

lemma sqrt_gap : ¬((17/32:ℝ)^(1/(2:ℝ)) ≤ (25/64:ℝ)^(1/(2:ℝ))) := by
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  intro h
  have ha := Real.sq_sqrt (show 0 ≤ (17/32:ℝ) by norm_num)
  have hb := Real.sq_sqrt (show 0 ≤ (25/64:ℝ) by norm_num)
  have hna := Real.sqrt_nonneg (17/32:ℝ)
  have hnb := Real.sqrt_nonneg (25/64:ℝ)
  nlinarith

lemma disc_fail (P : ∀ n : ℕ,Matrix (Fin n) (Fin n) ℝ → Prop)
    (hA : P 2 MA) (hB : P 2 MB) : ¬DiscConcave P := by
  intro h
  have hc := h 2 1 1 (by norm_num) (by norm_num) (by norm_num)
    MA MB MB MA (fun _ => MA) hA hB hB hA (fun _ => hA)
  have hh := hc.2 (show (0:ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1:ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  simp only [zero_smul,one_smul,zero_add,add_zero,sub_zero,sub_self] at hh
  have hd0 : mixedDisc 2 ![MB,MA]=(17/32:ℝ) := by norm_num [MA,MB,disc_diag]
  have hd1 : mixedDisc 2 ![MA,MB]=(17/32:ℝ) := by norm_num [MA,MB,disc_diag]
  have hdm : mixedDisc 2 ![MM,MM]=(25/64:ℝ) := by norm_num [MM,disc_diag]
  norm_num only [Nat.cast_add,Nat.cast_one,one_add_one_eq_two] at hh
  norm_num only [smul_eq_mul,mul_zero,mul_one,zero_add,sub_self,sub_zero,
    one_mul,add_zero,zero_mul] at hh
  norm_num only [show (1:ℝ)-1/2=1/2 by norm_num] at hh
  rw [fill_two,fill_two,fill_two,hd0,hd1,mid_matrix,add_comm ((1/2:ℝ) • MB),mid_matrix,hdm] at hh
  apply sqrt_gap
  linarith

lemma symm_fail : ¬DiscConcave (fun _ M => M.IsSymm) :=
  disc_fail _ (Matrix.isSymm_diagonal _) (Matrix.isSymm_diagonal _)
lemma psd_fail : ¬DiscConcave (fun _ M => M.PosSemidef) := disc_fail _ psd_A psd_B
end D8Mixed

namespace D8Mixed
open OMA.S_mo_207516
open scoped Pointwise
abbrev Vec := Fin 2 → ℝ
noncomputable def box (a b : ℝ) : Set Vec := Set.Icc 0 ![a,b]
noncomputable def K : Set Vec := box 1 (1/4)
noncomputable def L : Set Vec := box (1/4) 1
noncomputable def S : Set Vec := box (5/4) (5/4)
noncomputable def Z : Set Vec := box (5/8) (5/8)
lemma mem_box (a b : ℝ) (x : Vec) : x ∈ box a b ↔
    0 ≤ x 0 ∧ x 0 ≤ a ∧ 0 ≤ x 1 ∧ x 1 ≤ b := by
  simp only [box,Set.mem_Icc,Pi.le_def,Fin.forall_fin_two,Pi.zero_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  tauto
lemma body_box (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : IsBody 2 (box a b) := by
  refine ⟨⟨0,(mem_box a b 0).mpr ?_⟩,isCompact_Icc,convex_Icc _ _⟩
  exact ⟨le_rfl,ha,le_rfl,hb⟩
lemma body_K : IsBody 2 K := body_box _ _ (by norm_num) (by norm_num)
lemma body_L : IsBody 2 L := body_box _ _ (by norm_num) (by norm_num)
lemma sum_KL : K+L=S := by
  ext x
  constructor
  · rintro ⟨y,hy,z,hz,rfl⟩
    have hy' := (mem_box 1 (1/4) y).mp hy
    have hz' := (mem_box (1/4) 1 z).mp hz
    apply (mem_box (5/4) (5/4) (y+z)).mpr
    change 0 ≤ y 0+z 0 ∧ y 0+z 0 ≤ 5/4 ∧ 0 ≤ y 1+z 1 ∧ y 1+z 1 ≤ 5/4
    constructor
    · linarith [hy'.1,hz'.1]
    constructor
    · linarith [hy'.2.1,hz'.2.1]
    constructor <;> linarith [hy'.2.2.1,hy'.2.2.2,hz'.2.2.1,hz'.2.2.2]
  · intro hx
    have hx' := (mem_box (5/4) (5/4) x).mp hx
    refine ⟨![(4/5)*x 0,(1/5)*x 1],?_,![(1/5)*x 0,(4/5)*x 1],?_,?_⟩
    · apply (mem_box 1 (1/4) _).mpr
      norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one]
      constructor
      · linarith [hx'.1]
      constructor
      · linarith [hx'.2.1]
      constructor <;> linarith [hx'.2.2.1,hx'.2.2.2]
    · apply (mem_box (1/4) 1 _).mpr
      norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one]
      constructor
      · linarith [hx'.1]
      constructor
      · linarith [hx'.2.1]
      constructor <;> linarith [hx'.2.2.1,hx'.2.2.2]
    · funext i;fin_cases i <;> norm_num <;> ring
lemma scale_S : (1/2:ℝ) • S=Z := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hy' := (mem_box (5/4) (5/4) y).mp hy
    apply (mem_box (5/8) (5/8) _).mpr
    change 0 ≤ (1/2)*y 0 ∧ (1/2)*y 0 ≤ 5/8 ∧ 0 ≤ (1/2)*y 1 ∧ (1/2)*y 1 ≤ 5/8
    constructor
    · linarith [hy'.1]
    constructor
    · linarith [hy'.2.1]
    constructor <;> linarith [hy'.2.2.1,hy'.2.2.2]
  · intro hx
    have hx' := (mem_box (5/8) (5/8) x).mp hx
    refine ⟨(2:ℝ) • x,?_,?_⟩
    · apply (mem_box (5/4) (5/4) _).mpr
      change 0 ≤ 2*x 0 ∧ 2*x 0 ≤ 5/4 ∧ 0 ≤ 2*x 1 ∧ 2*x 1 ≤ 5/4
      constructor
      · linarith [hx'.1]
      constructor
      · linarith [hx'.2.1]
      constructor <;> linarith [hx'.2.2.1,hx'.2.2.2]
    · simp [smul_smul]
lemma mid_body : (1/2:ℝ) • K+(1/2:ℝ) • L=Z := by
  rw [← smul_add,sum_KL,scale_S]
lemma sum_ZZ : Z+Z=S := by
  have h := (convex_Icc _ _ : Convex ℝ S).add_half_self_eq_self
  norm_num only [show (2:ℝ)⁻¹=1/2 by norm_num] at h
  change (1/2:ℝ) • S+(1/2:ℝ) • S=S at h
  rw [scale_S] at h
  exact h
lemma volume_box (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (MeasureTheory.volume (box a b)).toReal=a*b := by
  rw [box,Real.volume_Icc_pi_toReal]
  · simp [Fin.prod_univ_two]
  · intro i
    fin_cases i
    · simpa using ha
    · simpa using hb
lemma mixedVol_two (A B : Set Vec) : mixedVol 2 ![A,B]=
    ((MeasureTheory.volume (A+B)).toReal-(MeasureTheory.volume A).toReal-
      (MeasureTheory.volume B).toReal)/2 := by
  have hp : (Finset.univ : Finset (Fin 2)).powerset={∅,{0},{1},{0,1}} := by decide
  have hz : MeasureTheory.volume (0 : Set Vec)=0 := by
    change MeasureTheory.volume ({0} : Set Vec)=0
    exact MeasureTheory.measure_singleton 0
  unfold mixedVol
  rw [hp]
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton]
  norm_num [hz] <;> ring

end D8Mixed

namespace D8Mixed
open OMA.S_mo_207516
open scoped Pointwise
lemma vol_K : (MeasureTheory.volume K).toReal=(1/4:ℝ) := by
  simpa [K] using volume_box 1 (1/4) (by norm_num) (by norm_num)
lemma vol_L : (MeasureTheory.volume L).toReal=(1/4:ℝ) := by
  simpa [L] using volume_box (1/4) 1 (by norm_num) (by norm_num)
lemma vol_S : (MeasureTheory.volume S).toReal=(25/16:ℝ) := by
  norm_num [S,volume_box,show (0:ℝ) ≤ 5/4 by norm_num]
lemma vol_Z : (MeasureTheory.volume Z).toReal=(25/64:ℝ) := by
  norm_num [Z,volume_box,show (0:ℝ) ≤ 5/8 by norm_num]
lemma mv_KL : mixedVol 2 ![K,L]=(17/32:ℝ) := by
  rw [mixedVol_two,sum_KL,vol_S,vol_K,vol_L]
  norm_num
lemma mv_LK : mixedVol 2 ![L,K]=(17/32:ℝ) := by
  rw [mixedVol_two,add_comm L K,sum_KL,vol_S,vol_K,vol_L]
  norm_num
lemma mv_ZZ : mixedVol 2 ![Z,Z]=(25/64:ℝ) := by
  rw [mixedVol_two,sum_ZZ,vol_S,vol_Z]
  norm_num
lemma vol_fail : ¬VolConcave := by
  intro h
  have hc := h 2 1 1 (by norm_num) (by norm_num) (by norm_num)
    K L L K (fun _ => K) body_K body_L body_L body_K (fun _ => body_K)
  have hh := hc.2 (show (0:ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1:ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  simp only [sub_zero,sub_self,Set.zero_smul_set body_K.1,
    Set.zero_smul_set body_L.1,one_smul,zero_add,add_zero] at hh
  norm_num only [Nat.cast_add,Nat.cast_one,one_add_one_eq_two,smul_eq_mul,
    mul_zero,mul_one,zero_add,show (1:ℝ)-1/2=1/2 by norm_num] at hh
  rw [fill_two,fill_two,fill_two,mv_LK,mv_KL,mid_body,
    add_comm ((1/2:ℝ) • L),mid_body,mv_ZZ] at hh
  apply sqrt_gap
  linarith
lemma whole : ¬(DiscConcave (fun _ M => M.IsSymm) ∨
    DiscConcave (fun _ M => M.PosSemidef) ∨ VolConcave) := by
  rintro (h|h|h)
  · exact symm_fail h
  · exact psd_fail h
  · exact vol_fail h
end D8Mixed

theorem OMA.disproof : ¬(type_of% @OMA.S_mo_207516.main) := D8Mixed.whole
