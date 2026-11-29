import OMAStatements.S_mo_335651
import Mathlib

open OMA.S_mo_335651

private lemma point_bounds {n M q : ℕ} (hq : 0 < q) (v : Grid n M q) (i : Fin n) :
    |point v i| ≤ M := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hi : (v i : ℝ) ≤ (2 : ℝ) * M * q := by
    exact_mod_cast (show (v i : ℕ) ≤ 2 * M * q from Nat.lt_succ_iff.mp (v i).isLt)
  rw [abs_le]
  constructor
  · exact sub_le_sub_right (div_nonneg (by positivity) hq'.le) _ |>.trans_eq' (by ring)
  · have h := (div_le_iff₀ hq').mpr hi
    dsimp [point]
    linarith

private lemma fiber_unique {n M : ℕ} {F : (Fin (n + 1) → ℝ) → ℝ}
    (hF : Continuous F)
    (hderiv : ∀ (z : Fin n → ℝ) (t : ℝ), (∀ i, |z i| ≤ M) → |t| < M →
      deriv (fun s => F (Fin.cons s z)) t ≠ 0)
    (z : Fin n → ℝ) (hz : ∀ i, |z i| ≤ M) {a b : ℝ}
    (ha : |a| ≤ M) (hb : |b| ≤ M)
    (heq : F (Fin.cons a z) = F (Fin.cons b z)) : a = b := by
  have hc : Continuous (fun s : ℝ => F (Fin.cons s z)) :=
    hF.comp (continuous_pi fun i => Fin.cases
      (by change Continuous (id : ℝ → ℝ); exact continuous_id)
      (fun j => by simpa only [Fin.cons_succ] using
        (continuous_const : Continuous (fun _ : ℝ => z j))) i)
  have aux (x y : ℝ) (hxy : x < y) (hx : |x| ≤ M) (hy : |y| ≤ M)
      (h : F (Fin.cons x z) = F (Fin.cons y z)) : False := by
    obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_zero hxy hc.continuousOn h
    exact hderiv z t hz (abs_lt.mpr ⟨(abs_le.mp hx).1.trans_lt ht.1,
      ht.2.trans_le (abs_le.mp hy).2⟩) ht'
  rcases lt_trichotomy a b with h | h | h
  · exact (aux _ _ h ha hb heq).elim
  · exact h
  · exact (aux _ _ h hb ha heq.symm).elim

theorem OMA.solution : type_of% @OMA.S_mo_335651.main := by
  intro n M F hF hderiv q hq
  classical
  let drop : Grid (n + 1) M q → Grid n M q := fun v i => v i.succ
  have hcard := Finset.card_le_card_of_injOn (s := zeros F M q) (t := Finset.univ)
    drop (fun _ _ => Finset.mem_univ _) ?_
  · have hb : 2 * M * q + 1 ≤ (2 * M + 1) * q := by
      rw [Nat.add_mul, one_mul]
      omega
    calc
      _ ≤ (2 * M * q + 1)^n := by simpa [Fintype.card_fun, Grid] using hcard
      _ ≤ _ := by simpa [mul_pow] using Nat.pow_le_pow_left hb n
  · intro v hv w hw heq
    have hrootv : F (point v) = 0 := (Finset.mem_filter.mp hv).2
    have hrootw : F (point w) = 0 := (Finset.mem_filter.mp hw).2
    let z := point (drop v)
    have zv : Fin.cons (point v 0) z = point v := by
      funext i
      exact Fin.cases (by simp) (fun j => by simp [z, drop, point]) i
    have zw : Fin.cons (point w 0) z = point w := by
      funext i
      refine Fin.cases (by simp) (fun j => ?_) i
      simp [z, show drop v = drop w from heq, drop, point]
    have hzero := fiber_unique hF hderiv z (point_bounds hq (drop v))
      (point_bounds hq v 0) (point_bounds hq w 0) (by rw [zv, zw, hrootv, hrootw])
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hvw : v 0 = w 0 := by
      change (v 0 : ℝ) / q - M = (w 0 : ℝ) / q - M at hzero
      apply Fin.ext
      have hx : (v 0 : ℝ) / q = (w 0 : ℝ) / q := by linarith
      have he : (v 0 : ℝ) = (w 0 : ℝ) := (div_left_inj' hq'.ne').mp hx
      exact_mod_cast he
    funext i
    exact Fin.cases hvw (fun j => congrFun heq j) i
