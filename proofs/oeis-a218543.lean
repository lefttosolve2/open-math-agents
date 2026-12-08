import OMAStatements.S_oeis_a218543

namespace OMA.X_oeis_a218543

open OMA.S_oeis_a218543

lemma f_eq_factorization (x : ℕ) : f x = (Nat.factorial x).factorization 2 := by
  simpa [f, popcount] using
    (Nat.sub_one_mul_factorization_factorial (n := x) Nat.prime_two).symm

lemma f_mono : Monotone f := by
  intro x y h
  rw [f_eq_factorization, f_eq_factorization]
  exact Nat.factorization_le_factorization_of_dvd_right (Nat.factorial_dvd_factorial h)
    (Nat.factorial_ne_zero x) (Nat.factorial_ne_zero y)

lemma f_lt (x : ℕ) (h : 0 < x) : f x < x := by
  let ds := Nat.digits 2 x
  have hn : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr h.ne'
  have hp : 0 < ds.getLast hn :=
    Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 h.ne')
  have hm : ds.getLast hn ≤ ds.sum := List.le_sum_of_mem (List.getLast_mem hn)
  exact Nat.sub_lt h (hp.trans_le hm)

lemma f_pow (n : ℕ) : f (2 ^ n) = 2 ^ n - 1 := by
  have hd := Nat.digits_base_pow_mul (b := 2) (k := n) (m := 1) (by decide) (by decide)
  rw [mul_one, Nat.digits_of_lt 2 1 (by decide) (by decide)] at hd
  unfold f popcount
  rw [hd]
  simp

lemma hit {N : ℕ} (hN : 0 < N) (hstep : f N = N-1) (x : ℕ) (hx : N ≤ x) :
    ∃ t, 1 ≤ t ∧ f^[t] x = N-1 ∧ ∀ j < t, N ≤ f^[j] x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases h : f x < N
    · have hge := f_mono hx
      rw [hstep] at hge
      refine ⟨1, le_rfl, ?_, ?_⟩
      · rw [Function.iterate_one]
        omega
      · intro j hj
        have hj₀ : j = 0 := by omega
        simpa [hj₀] using hx
    · obtain ⟨t, ht, he, hh⟩ := ih (f x) (f_lt x (hN.trans_le hx)) (by omega)
      refine ⟨t + 1, by omega, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, he]
      · intro j hj
        cases j with
        | zero => exact hx
        | succ j =>
          rw [Function.iterate_succ_apply]
          exact hh j (by omega)

def firstHits : Fin 10 → ℕ := ![1, 1, 2, 3, 5, 9, 17, 30, 54, 98]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma data_checked : ∀ n : Fin 10,
    let t := firstHits n
    1 ≤ t ∧ f^[t] (2 ^ (n.val+1) - 1) = 2^n.val - 1 ∧
      (∀ j : Fin t, 2^n.val ≤ f^[j.val] (2 ^ (n.val+1) - 1)) ∧
      ((Finset.Icc 1 t).filter fun j => Odd (f^[j] (2 ^ (n.val+1) - 1))).card = aData n := by
  decide

end OMA.X_oeis_a218543

open OMA.X_oeis_a218543 OMA.S_oeis_a218543

theorem OMA.solution : type_of% @OMA.S_oeis_a218543.main := by
  refine ⟨?_, ?_⟩
  · intro n
    have hp : 0 < (2 : ℕ)^n := by positivity
    refine hit hp (f_pow n) _ ?_
    rw [pow_succ]
    omega
  · intro n
    obtain ⟨ht, he, hbefore, hcard⟩ := data_checked n
    exact ⟨firstHits n, ht, he, fun j hj => hbefore ⟨j, hj⟩, hcard⟩
