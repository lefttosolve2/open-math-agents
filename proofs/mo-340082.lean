import OMAStatements.S_mo_340082

/-!
# Proof of MathOverflow 340082

Given positive `m ≠ n` with `max m n ≤ p`, we construct a rainbow-diagonal `m × n` Latin
rectangle over `Fin p` by permuting the columns of the cyclic Latin square `(i + j) % p`:
for odd `p` we use the identity permutation, and for even `p = 2q` we keep `0, …, q - 1` fixed
and cyclically shift `q, …, 2q - 1` by `+1`. On the first `min m n ≤ p - 1` diagonal entries,
the two halves land in distinct parity classes modulo `2`.
-/

-- Credit: @Oceanswave

namespace OMA.P_mo_340082

private lemma mod_eq_ite {x p : ℕ} (hx : x < 2 * p) :
    x % p = if x < p then x else x - p := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hx' : x = (x - p) + p := by omega
    conv_lhs => rw [hx']
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private def colPerm (p j : ℕ) : ℕ :=
  if p % 2 = 1 then j
  else if j < p / 2 then j
  else if j + 1 < p then j + 1
  else p / 2

private lemma colPerm_lt {p j : ℕ} (_hp : 0 < p) (hj : j < p) : colPerm p j < p := by
  unfold colPerm
  split_ifs <;> omega

private lemma colPerm_inj {p j₁ j₂ : ℕ} (hj₁ : j₁ < p) (hj₂ : j₂ < p)
    (h : colPerm p j₁ = colPerm p j₂) : j₁ = j₂ := by
  by_cases hp : p % 2 = 1
  · simp only [colPerm, if_pos hp] at h
    exact h
  · simp only [colPerm, if_neg hp] at h
    split_ifs at h <;> omega

private lemma diag_even_eq {p k : ℕ} (hp : p % 2 ≠ 1) (hk : k + 1 < p) :
    (k + colPerm p k) % p = if k < p / 2 then 2 * k else 2 * k + 1 - p := by
  have hlt : k + colPerm p k < 2 * p := by
    have := colPerm_lt (by omega) (by omega : k < p)
    omega
  rw [mod_eq_ite hlt]
  simp only [colPerm, if_neg hp, if_pos hk]
  split_ifs <;> omega

end OMA.P_mo_340082

theorem OMA.solution : type_of% @OMA.S_mo_340082.main := by
  intro m n p hm hn hne hp
  have hp_pos : 0 < p := by omega
  have hm_le : m ≤ p := by omega
  have hn_le : n ≤ p := by omega
  have hmin_lt : min m n < p := by omega
  let fill : Fin m → Fin n → Fin p := fun i j =>
    ⟨(i.val + OMA.P_mo_340082.colPerm p j.val) % p, Nat.mod_lt _ hp_pos⟩
  refine ⟨fill, ?_, ?_, ?_⟩
  · intro i j₁ j₂ h
    have hval : (i.val + OMA.P_mo_340082.colPerm p j₁.val) % p =
        (i.val + OMA.P_mo_340082.colPerm p j₂.val) % p := congrArg Fin.val h
    have hi : i.val < p := lt_of_lt_of_le i.isLt hm_le
    have h1 := OMA.P_mo_340082.colPerm_lt hp_pos (lt_of_lt_of_le j₁.isLt hn_le)
    have h2 := OMA.P_mo_340082.colPerm_lt hp_pos (lt_of_lt_of_le j₂.isLt hn_le)
    rw [OMA.P_mo_340082.mod_eq_ite (by omega), OMA.P_mo_340082.mod_eq_ite (by omega)] at hval
    have heq : OMA.P_mo_340082.colPerm p j₁.val = OMA.P_mo_340082.colPerm p j₂.val := by
      split_ifs at hval <;> omega
    exact Fin.ext (OMA.P_mo_340082.colPerm_inj (lt_of_lt_of_le j₁.isLt hn_le)
      (lt_of_lt_of_le j₂.isLt hn_le) heq)
  · intro j i₁ i₂ h
    have hval : (i₁.val + OMA.P_mo_340082.colPerm p j.val) % p =
        (i₂.val + OMA.P_mo_340082.colPerm p j.val) % p := congrArg Fin.val h
    have hi₁ : i₁.val < p := lt_of_lt_of_le i₁.isLt hm_le
    have hi₂ : i₂.val < p := lt_of_lt_of_le i₂.isLt hm_le
    have hj := OMA.P_mo_340082.colPerm_lt hp_pos (lt_of_lt_of_le j.isLt hn_le)
    rw [OMA.P_mo_340082.mod_eq_ite (by omega), OMA.P_mo_340082.mod_eq_ite (by omega)] at hval
    exact Fin.ext (by split_ifs at hval <;> omega)
  · intro k₁ k₂ h
    have hval : (k₁.val + OMA.P_mo_340082.colPerm p k₁.val) % p =
        (k₂.val + OMA.P_mo_340082.colPerm p k₂.val) % p := congrArg Fin.val h
    have hk₁ : k₁.val + 1 < p := by have := k₁.isLt; omega
    have hk₂ : k₂.val + 1 < p := by have := k₂.isLt; omega
    by_cases hp2 : p % 2 = 1
    · simp only [OMA.P_mo_340082.colPerm, if_pos hp2] at hval
      rw [OMA.P_mo_340082.mod_eq_ite (by omega), OMA.P_mo_340082.mod_eq_ite (by omega)] at hval
      exact Fin.ext (by split_ifs at hval <;> omega)
    · rw [OMA.P_mo_340082.diag_even_eq hp2 hk₁, OMA.P_mo_340082.diag_even_eq hp2 hk₂] at hval
      exact Fin.ext (by split_ifs at hval <;> omega)
