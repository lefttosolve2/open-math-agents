import OMAStatements.S_mo_416255

open OMA.S_mo_416255 Finset

namespace OMA.X_mo_416255

private lemma qint_pos {q : ℝ} (hq : 0 < q) (hq' : q < 1) {n : ℕ} (hn : 0 < n) :
    0 < qint q n := by
  unfold qint
  exact div_pos (sub_pos.mpr (pow_lt_one₀ hq.le hq' hn.ne')) (sub_pos.mpr hq')

private lemma qfact_pos {q : ℝ} (hq : 0 < q) (hq' : q < 1) (n : ℕ) :
    0 < qfact q n := by
  apply Finset.prod_pos
  exact fun i hi => qint_pos hq hq' (Finset.mem_Icc.mp hi).1

private lemma phi_pos {q : ℝ} (hq : 0 < q) (hq' : q < 1) (n : ℕ) :
    0 < phi q n := by
  apply Finset.prod_pos
  exact fun i _ => qfact_pos hq hq' i

private lemma fact_succ (q : ℝ) (n : ℕ) :
    qfact q (n+1) = qfact q n * qint q (n+1) :=
  Finset.prod_Icc_succ_top (by omega) _

private lemma phi_succ (q : ℝ) (n : ℕ) :
    phi q (n+1) = phi q n * qfact q n := Finset.prod_range_succ _ _

private lemma telescope (f : ℕ → ℝ) (hf : ∀ n, 0 < n → f n ≠ 0)
    (a t : ℕ) (ha : 0 < a) :
    (∏ k ∈ Icc 1 t, f (a+k) / f (a+k-1)) = f (a+t) / f a := by
  induction t with
  | zero => simp [hf a ha]
  | succ t ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, show a+(t+1)-1 = a+t by omega]
    field_simp [hf a ha, hf (a+t) (by omega)]

private lemma row {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (r j t : ℕ) (hj : 0 < j) :
    (∏ k ∈ Icc 1 t, (1 - q^((r+1)+j+k-1)) / (1 - q^((r+1)+j+k-2))) =
      qint q (r+j+t) / qint q (r+j) := by
  have hn (n : ℕ) (hn : 0 < n) : (1 - q^n) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hq.le hq' hn.ne')).ne'
  calc
    _ = ∏ k ∈ Icc 1 t, (1 - q^(r+j+k)) / (1 - q^(r+j+k-1)) := by
      apply Finset.prod_congr rfl
      intro k _
      rw [show (r+1)+j+k-1 = r+j+k by omega, show (r+1)+j+k-2 = r+j+k-1 by omega]
    _ = (1 - q^(r+j+t)) / (1 - q^(r+j)) :=
      telescope (fun a => 1 - q^a) hn (r+j) t (by omega)
    _ = _ := by
      unfold qint
      field_simp [show (1-q) ≠ 0 by linarith, hn (r+j) (by omega)]

private lemma slab {q : ℝ} (hq : 0 < q) (hq' : q < 1) (r s t : ℕ) :
    (∏ j ∈ Icc 1 s, ∏ k ∈ Icc 1 t,
       (1 - q^((r+1)+j+k-1)) / (1 - q^((r+1)+j+k-2))) =
      qfact q (r+s+t) * qfact q r / (qfact q (r+s) * qfact q (r+t)) := by
  have hf (n : ℕ) : qfact q n ≠ 0 := (qfact_pos hq hq' n).ne'
  induction s with
  | zero => simp [hf, mul_comm]
  | succ s ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, row hq hq' r (s+1) t (by omega)]
    rw [show r+(s+1)+t = (r+s+t)+1 by omega, show r+(s+1) = (r+s)+1 by omega,
      fact_succ q (r+s+t), fact_succ q (r+s)]
    field_simp [hf, (qint_pos hq hq' (show 0 < r+s+1 by omega)).ne']
    <;> ring

end OMA.X_mo_416255

open OMA.X_mo_416255

theorem OMA.solution : type_of% @OMA.S_mo_416255.main := by
  intro q hq hq' r s t
  have hf (n : ℕ) : qfact q n ≠ 0 := (qfact_pos hq hq' n).ne'
  have hp (n : ℕ) : phi q n ≠ 0 := (phi_pos hq hq' n).ne'
  induction r with
  | zero =>
    have hz : phi q 0 = 1 := by simp [phi]
    simp [OMA.S_mo_416255.box, hz]
    field_simp [hp] <;> ring
  | succ r ih =>
    unfold OMA.S_mo_416255.box
    rw [Finset.prod_Icc_succ_top (by omega), slab hq hq' r s t]
    change OMA.S_mo_416255.box q r s t * _ = _
    rw [ih]
    rw [show r+1+s+t = (r+s+t)+1 by omega, show r+1+s = (r+s)+1 by omega,
      show r+1+t = (r+t)+1 by omega,
      phi_succ q (r+s+t), phi_succ q r, phi_succ q (r+s), phi_succ q (r+t)]
    field_simp [hf, hp]
    <;> ring
