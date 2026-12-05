import OMAStatements.S_mo_187525
import Mathlib
open OMA
 theorem OMA.solution : type_of% @OMA.S_mo_187525.main := by
  intro h
  obtain ⟨c, d, hc, hd, hu⟩ := h 1 (by norm_num)
  obtain ⟨A, k, hk, hp, ha⟩ := hu 1 (by norm_num)
  have hk1 : k = 1 := by
    have : (k : ℝ) = 1 := by simpa using hk
    exact_mod_cast this
  subst k
  rcases hp with ⟨rows, cols, color, hnon, hcover, hval⟩
  have hconst (i j : _) : A i j = color 0 := by
    obtain ⟨r, hir, hjr⟩ := hcover i j
    fin_cases r
    exact hval 0 i j hir.1 hir.2
  let Bt : Matrix (Fin 1) (Fin 1) Bool := fun _ _ => true
  let Bf : Matrix (Fin 1) (Fin 1) Bool := fun _ _ => false
  have hpt : OMA.S_mo_187525.HasMonochromaticPartition Bt 1 := by
    refine ⟨(fun _ => {0}), (fun _ => {0}), (fun _ => true), ?_, ?_, ?_⟩
    · intro r; simp
    · intro i j
      refine ⟨0, ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp
      · intro r hr; fin_cases r; rfl
    · intro r i j hir hjc; rfl
  have hpf : OMA.S_mo_187525.HasMonochromaticPartition Bf 1 := by
    refine ⟨(fun _ => {0}), (fun _ => {0}), (fun _ => false), ?_, ?_, ?_⟩
    · intro r; simp
    · intro i j
      refine ⟨0, ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp
      · intro r hr; fin_cases r; rfl
    · intro r i j hir hjc; rfl
  obtain ⟨rt, ct, hrt, hct, het⟩ := ha Bt hpt
  obtain ⟨rf, cf, hrf, hcf, hef⟩ := ha Bf hpf
  have et : A (rt 0) (ct 0) = true := by simpa [Bt] using het 0 0
  have ef : A (rf 0) (cf 0) = false := by simpa [Bf] using hef 0 0
  rw [hconst (rt 0) (ct 0)] at et
  rw [hconst (rf 0) (cf 0)] at ef
  cases hc0 : color 0 <;> simp_all
