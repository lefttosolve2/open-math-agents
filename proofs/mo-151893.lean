import OMAStatements.S_mo_151893
import Mathlib

noncomputable section
open OMA.S_mo_151893 Matrix

private def M (a d c s : ℝ) : RealMatrix 4 := fun i j => (match i.val,j.val with
  | 0,0 => c*a+s | 0,1 => c*d+s | 0,2 => c*a-s | 0,_ => c*d-s
  | 1,0 => d | 1,1 => -a | 1,2 => d | 1,_ => -a
  | 2,0 => c-s*a | 2,1 => c-s*d | 2,2 => -c-s*a | 2,_ => -c-s*d
  | _,0 => 1 | _,1 => -1 | _,2 => -1 | _,_ => 1) / 2

private lemma orth (a d c s : ℝ) (h : a^2+d^2=2) (k : c^2+s^2=1) : M a d c s * (M a d c s).transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [M, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Fin.val_ofNat] <;> first | linear_combination | linear_combination c^2/2*h + k | linear_combination s^2/2*h + k | linear_combination -c*s/2*h | linear_combination h/2

private lemma ends (d : ℝ) (h : d=1 ∨ d= -1) : NormalizedHadamard (M 1 d 1 0) := by
  rcases h with rfl|rfl <;> constructor <;> first | apply orth <;> norm_num | intro i j; fin_cases i <;> fin_cases j <;> norm_num [M, Fin.val_ofNat]

private lemma bound (a d c s : ℝ) (ha : 141/100 - 42/100*d^2 ≤ a) (ha' : 0 ≤ a) (hc : 99/100 ≤ c) (hs : s=(1-d^2)/10) (hd : d^2 ≤ |d|) : energy (M a d c s) ≤ 23/10 := by
  have hab (x : ℝ) : x ≤ |x| := le_abs_self x
  have han (x : ℝ) : -x ≤ |x| := neg_le_abs x
  have ht : 2*s ≤ |c*d+s| + |c*d-s| := by linarith [hab (c*d+s), han (c*d-s)]
  unfold energy
  norm_num [M, Fin.sum_univ_four, Fin.val_ofNat, abs_div, abs_of_nonneg ha']
  nlinarith [hab (c*a+s), hab (c*a-s), hab (c-s*a), hab (c-s*d), han (-c-s*a), han (-c-s*d), mul_nonneg (sub_nonneg.mpr hc) ha', abs_nonneg d]

theorem OMA.solution : type_of% @OMA.S_mo_151893.main := by
  let d := fun t : ℝ => 1-2*t
  let a := fun t => Real.sqrt (2-d t^2)
  let s := fun t => (1-d t^2)/10
  let c := fun t => Real.sqrt (1-s t^2)
  let U := fun t => M (a t) (d t) (c t) (s t)
  have u0 : U 0 = M 1 1 1 0 := by norm_num [U,a,d,c,s]
  have u1 : U 1 = M 1 (-1) 1 0 := by norm_num [U,a,d,c,s]
  refine ⟨4,U,23/10, by decide, ?_, u0 ▸ ends 1 (Or.inl rfl), u1 ▸ ends (-1) (Or.inr rfl), ?_, ?_, ?_⟩
  · apply Continuous.continuousOn
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [U,M,Fin.val_ofNat,a,d,c,s] <;> fun_prop
  · rw [u0,u1]; intro h
    have hx := congrArg (fun m : RealMatrix 4 => m 1 0) h
    norm_num [M, Fin.val_ofNat] at hx
  · norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · intro t ht
    have h1 : -1 ≤ d t := by dsimp [d]; linarith [ht.2]
    have h2 : d t ≤ 1 := by dsimp [d]; linarith [ht.1]
    have h3 : d t ^ 2 ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1+d t) (by linarith : 0 ≤ 1-d t)]
    have A := Real.sq_sqrt (by linarith : 0 ≤ 2-d t^2)
    have A0 := Real.sqrt_nonneg (2-d t^2)
    change a t ^ 2 = _ at A
    change 0 ≤ a t at A0
    have S : 0 ≤ s t ∧ s t ≤ 1/10 := by dsimp [s]; constructor <;> nlinarith [sq_nonneg (d t)]
    have C := Real.sq_sqrt (by nlinarith [mul_nonneg S.1 (sub_nonneg.mpr S.2)] : 0 ≤ 1-s t^2)
    change c t ^ 2 = _ at C
    have C0 : 0 ≤ c t := Real.sqrt_nonneg _
    refine ⟨orth _ _ _ _ (by linarith) (by linarith), bound _ _ _ _ ?_ A0 ?_ rfl ?_⟩
    · have a1 : 1 ≤ a t := by nlinarith
      by_contra! hn
      nlinarith [mul_nonneg (by linarith : 0 ≤ a t-1) (sq_nonneg (d t)), mul_pos (by linarith : 0 < 141/100-42/100*d t^2-a t) (by linarith : 0 < a t+141/100)]
    · nlinarith [mul_nonneg S.1 (sub_nonneg.mpr S.2)]
    · rcases le_total 0 (d t) with h|h
      · rw [abs_of_nonneg h]; nlinarith [mul_nonneg h (sub_nonneg.mpr h2)]
      · rw [abs_of_nonpos h]; nlinarith [mul_nonneg (neg_nonneg.mpr h) (by linarith : 0 ≤ 1+d t)]
