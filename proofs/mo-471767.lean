import OMAStatements.S_mo_471767

open OMA.S_mo_471767

private def seed (j : ℕ) (x : ℤ) : ℤ := (x - 1) ^ j

private def stepMap (s : ℕ) : (ℤ → ℤ) →ₗ[ℤ] (ℤ → ℤ) where
  toFun := step s
  map_add' f g := by
    funext x
    simp only [step, Pi.add_apply]
    ring
  map_smul' c f := by
    funext x
    simp only [step, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

private def rowOp : List ℕ → (ℤ → ℤ) →ₗ[ℤ] (ℤ → ℤ)
  | [] => LinearMap.id
  | s :: rest => (rowOp rest).comp (stepMap s)

private theorem rowOp_apply (l : List ℕ) (f : ℤ → ℤ) :
    rowOp l f = l.foldl (fun g s => step s g) f := by
  induction l generalizing f with
  | nil => rfl
  | cons s rest ih => exact ih (step s f)

private theorem b_eq_rowOp (n : ℕ) :
    b n = rowOp (gaps n) (fun _ => 1) 2 := by
  rw [rowOp_apply, b]

private theorem gaps_zero : gaps 0 = [] := by
  rw [gaps]
  rfl

private theorem gaps_pos {n : ℕ} (hn : n ≠ 0) :
    gaps n = (padicValNat 2 n + 1) :: gaps (n / 2 ^ (padicValNat 2 n + 1)) := by
  rw [gaps]
  simp only [dif_neg hn]

private theorem step_seed (s j : ℕ) :
    step s (seed j) = step (s + j) (fun _ => 1) := by
  funext x
  simp only [step, seed, add_sub_cancel_right, pow_add, mul_one]

private theorem first_expansion (m : ℕ) :
    step (m + 1) (fun _ => 1) =
      ∑ j : Fin (m + 1), (Nat.choose (m + 1) j : ℤ) • seed j := by
  funext x
  simp only [step, mul_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, seed]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (Nat.choose (m + 1) j : ℤ) * (x - 1) ^ j)]
  have hb := add_pow (x - 1) (1 : ℤ) (m + 1)
  simp only [sub_add_cancel, one_pow, mul_one] at hb
  rw [Finset.sum_range_succ] at hb
  rw [hb]
  simp only [Nat.choose_self, Nat.cast_one, mul_one, add_sub_cancel_right]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

private theorem rowOp_seed (k j : ℕ) :
    rowOp (gaps k) (seed j) 2 = b (2 ^ j * k) := by
  rw [b_eq_rowOp]
  by_cases hk : k = 0
  · subst k
    simp [gaps_zero, rowOp, seed]
  have hpow : 0 < (2 : ℕ) ^ j := by positivity
  have hn : 2 ^ j * k ≠ 0 := mul_ne_zero hpow.ne' hk
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : padicValNat 2 (2 ^ j * k) = j + padicValNat 2 k := by
    rw [padicValNat.mul hpow.ne' hk, padicValNat.prime_pow]
  have hs : padicValNat 2 (2 ^ j * k) + 1 = padicValNat 2 k + 1 + j := by omega
  have hdiv : (2 ^ j * k) / 2 ^ (padicValNat 2 (2 ^ j * k) + 1) =
      k / 2 ^ (padicValNat 2 k + 1) := by
    rw [hs, add_comm (padicValNat 2 k + 1) j, pow_add, Nat.mul_div_mul_left _ _ hpow]
  rw [gaps_pos hk, gaps_pos hn, hdiv, hs]
  change rowOp _ (step _ (seed j)) 2 = rowOp _ (step _ (fun _ => 1)) 2
  rw [step_seed]

private theorem b_rec {n : ℕ} (hn : n ≠ 0) :
    b n = ∑ j : Fin (padicValNat 2 n + 1),
      (Nat.choose (padicValNat 2 n + 1) j : ℤ) *
        b (2 ^ (j : ℕ) * (n / 2 ^ (padicValNat 2 n + 1))) := by
  rw [b_eq_rowOp n, gaps_pos hn]
  change rowOp (gaps (n / 2 ^ (padicValNat 2 n + 1)))
      (step (padicValNat 2 n + 1) (fun _ => 1)) 2 = _
  rw [first_expansion, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, rowOp_seed]

theorem OMA.solution : type_of% @OMA.S_mo_471767.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [a, b_eq_rowOp, gaps_zero]
      rfl
    rw [b_rec hn, a]
    simp only [dif_neg hn]
    apply Finset.sum_congr rfl
    intro j _
    have hj : (j : ℕ) ≤ padicValNat 2 n := Nat.le_of_lt_succ j.isLt
    have hlt : 2 ^ (j : ℕ) * (n / 2 ^ (padicValNat 2 n + 1)) < n := by
      calc
        _ ≤ 2 ^ padicValNat 2 n * (n / 2 ^ (padicValNat 2 n + 1)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)
        _ ≤ n / 2 := by
          apply (Nat.le_div_iff_mul_le (by decide)).2
          rw [mul_right_comm, ← pow_succ]
          exact Nat.mul_div_le _ _
        _ < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
    rw [ih _ hlt]

