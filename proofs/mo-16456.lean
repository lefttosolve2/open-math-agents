import OMAStatements.S_mo_16456
import Mathlib
open OMA.S_mo_16456
private lemma evenH (j : ℕ) : H 0 (2*j) = (-1)^j * ((2*j).factorial : ℝ) / j.factorial := by
  induction j with
  | zero => norm_num [H]
  | succ j ih =>
    rw [Nat.mul_succ, H, ih, Nat.factorial_succ (2*j+1), Nat.factorial_succ (2*j), Nat.factorial_succ j, pow_succ]
    push_cast
    field_simp
    ring
private noncomputable def w (n : ℕ) : ℝ := 1 / (n+1 : ℝ) ^ (1/2 + Real.log (n+1)/4)
private noncomputable def q (n : ℕ) : ℝ := Real.log (n+1)^2/4
private noncomputable def b (j n : ℕ) : ℝ := w n * (q n ^ j / j.factorial)
private lemma term (j n : ℕ) : a (2*j) n * H 0 (2*j) / (2*j).factorial = (b j n : ℂ) := by
  rw [evenH]
  unfold a b w q
  push_cast
  have he (x : ℂ) : (-Complex.I*x/2)^2 = -1 * (x^2/4) := by linear_combination (x^2/4)*Complex.I_sq
  have hp : (-Complex.I * (Real.log (↑n + 1) : ℂ) / 2) ^ (2*j) =
      (-1 : ℂ)^j * ((Real.log (↑n + 1) : ℂ)^2 / 4)^j := by
    rw [pow_mul, he, mul_pow]
  rw [hp]
  have hf : ((2*j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp [hf]
  push_cast
  ring_nf
  rw [show (-1 : ℂ)^(j*2) = 1 by rw [Nat.mul_comm, pow_mul]; norm_num, mul_one]
 
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_16456.main) := by
  intro h
  obtain ⟨c,hc,hs⟩ := h 0
  let d := fun j : ℕ => c (2*j) * H 0 (2*j) / (2*j).factorial
  have hd : Summable d := hs.summable.comp_injective (i := fun j : ℕ => 2*j) (by intro i j hij; change 2*i = 2*j at hij; omega)
  have rows (j : ℕ) : HasSum (b j) (d j).re := by
    have ht := ((hc (2*j)).mul_right (H 0 (2*j) : ℂ)).div_const ((2*j).factorial : ℂ)
    simp_rw [term] at ht
    simpa [d] using ((Complex.hasSum_iff _ _).mp ht).1
  have pos (j n : ℕ) : 0 ≤ b j n := by unfold b w q; positivity
  have hp : Summable (fun p : ℕ × ℕ => b p.1 p.2) := by
    apply (summable_prod_of_nonneg (fun p => pos p.1 p.2)).2
    refine ⟨fun j => (rows j).summable, ?_⟩
    simp_rw [(rows _).tsum_eq]
    exact ((Complex.hasSum_iff _ _).mp hd.hasSum).1.summable
  have cols (n : ℕ) : ∑' j, b j n = (n+1 : ℝ)^(-(1/2:ℝ)) := by
    have ht := (NormedSpace.expSeries_div_hasSum_exp (q n)).mul_left (w n)
    rw [← Real.exp_eq_exp_ℝ] at ht
    rw [show (∑' j, b j n) = _ from ht.tsum_eq]
    unfold w q
    rw [Real.rpow_def_of_pos (by positivity : (0:ℝ)<n+1), Real.rpow_def_of_pos (by positivity : (0:ℝ)<n+1)]
    rw [one_div, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have hc' := ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ => b p.2 p.1) (fun p => pos _ _)).1 hp.prod_symm).2
  simp_rw [cols] at hc'
  have bad := (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^(-(1/2:ℝ))) 1).1 (by simpa using hc')
  have := Real.summable_nat_rpow.mp bad
  norm_num at this
