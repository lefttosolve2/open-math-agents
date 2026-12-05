import OMAStatements.S_mo_340082

/-!
# Proof for MO 340082

For `0 < m`, `0 < n`, `m ≠ n`, and `max m n ≤ p`, we construct a `p`-rainbow
Latin rectangle `fill : Fin m → Fin n → Fin p` of shape `m × n` as
`fill i j = (rowPerm p i + j) mod p`, where `rowPerm p` is the identity on
`Fin p` when `p` is odd, and when `p = 2 * q` is even it shifts indices in
`[q, p - 1]` cyclically to `[q + 1, p - 1] ∪ {q}`:
- `rowPerm p` is a permutation of `{0, ..., p - 1}`, ensuring injectivity along
  every row and every column.
- Since `m ≠ n`, we have `min m n < max m n ≤ p`, so every diagonal index `k`
  satisfies `k + 1 < p`. When `p` is odd, `k ↦ 2 * k mod p` is injective because
  `2` is coprime to `p`; when `p = 2 * q` is even, `(rowPerm p k + k) mod p`
  equals `2 * k` (even) for `k < q` and `2 * k + 1 - p` (odd) for `q ≤ k < p - 1`,
  making the main diagonal injective as well.
-/

private def rowPerm (p x : ℕ) : ℕ :=
  if p % 2 = 1 then x
  else if x < p / 2 then x
  else if x + 1 < p then x + 1
  else p / 2

private lemma rowPerm_lt {p x : ℕ} (hx : x < p) : rowPerm p x < p := by
  unfold rowPerm
  split_ifs <;> omega

private lemma rowPerm_inj {p x₁ x₂ : ℕ} (hx₁ : x₁ < p) (hx₂ : x₂ < p)
    (h : rowPerm p x₁ = rowPerm p x₂) : x₁ = x₂ := by
  unfold rowPerm at h
  split_ifs at h <;> omega

private lemma mod_eq_ite_sub {x p : ℕ} (hx : x < 2 * p) :
    x % p = if x < p then x else x - p := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hsub : x - p < p := by omega
    calc
      x % p = ((x - p) + p) % p := by
        congr 1
        omega
      _ = (x - p) % p := Nat.add_mod_right (x - p) p
      _ = x - p := Nat.mod_eq_of_lt hsub

private lemma mod_eq_sub_of_le {x p : ℕ} (hlo : p ≤ x) (hhi : x < 2 * p) :
    x % p = x - p := by
  rw [mod_eq_ite_sub hhi, if_neg (by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_340082.main := by
  intro m n p hm hn hne hmax
  have hm_le : m ≤ p := (le_max_left m n).trans hmax
  have hn_le : n ≤ p := (le_max_right m n).trans hmax
  have hmin_lt : min m n + 1 ≤ p := by omega
  have hp_pos : 0 < p := by omega
  let fill : Fin m → Fin n → Fin p := fun i j =>
    ⟨(rowPerm p i.val + j.val) % p, Nat.mod_lt _ hp_pos⟩
  refine ⟨fill, ?_, ?_, ?_⟩
  · intro i j₁ j₂ hj
    have hi_lt : rowPerm p i.val < p := rowPerm_lt (lt_of_lt_of_le i.isLt hm_le)
    have hj₁_lt : j₁.val < p := lt_of_lt_of_le j₁.isLt hn_le
    have hj₂_lt : j₂.val < p := lt_of_lt_of_le j₂.isLt hn_le
    have hmod : (rowPerm p i.val + j₁.val) % p = (rowPerm p i.val + j₂.val) % p :=
      congrArg Fin.val hj
    rw [mod_eq_ite_sub (by omega), mod_eq_ite_sub (by omega)] at hmod
    split_ifs at hmod <;> exact Fin.ext (by omega)
  · intro j i₁ i₂ hi
    have hi₁_lt : rowPerm p i₁.val < p := rowPerm_lt (lt_of_lt_of_le i₁.isLt hm_le)
    have hi₂_lt : rowPerm p i₂.val < p := rowPerm_lt (lt_of_lt_of_le i₂.isLt hm_le)
    have hj_lt : j.val < p := lt_of_lt_of_le j.isLt hn_le
    have hmod : (rowPerm p i₁.val + j.val) % p = (rowPerm p i₂.val + j.val) % p :=
      congrArg Fin.val hi
    rw [mod_eq_ite_sub (by omega), mod_eq_ite_sub (by omega)] at hmod
    have hperm : rowPerm p i₁.val = rowPerm p i₂.val := by
      split_ifs at hmod <;> omega
    exact Fin.ext (rowPerm_inj (lt_of_lt_of_le i₁.isLt hm_le)
      (lt_of_lt_of_le i₂.isLt hm_le) hperm)
  · intro k₁ k₂ hk
    have hk₁_lt : k₁.val + 1 < p := lt_of_lt_of_le (Nat.succ_lt_succ k₁.isLt) hmin_lt
    have hk₂_lt : k₂.val + 1 < p := lt_of_lt_of_le (Nat.succ_lt_succ k₂.isLt) hmin_lt
    have hmod : (rowPerm p k₁.val + k₁.val) % p = (rowPerm p k₂.val + k₂.val) % p :=
      congrArg Fin.val hk
    by_cases hp_odd : p % 2 = 1
    · have h₁ : rowPerm p k₁.val = k₁.val := by simp [rowPerm, hp_odd]
      have h₂ : rowPerm p k₂.val = k₂.val := by simp [rowPerm, hp_odd]
      rw [h₁, h₂] at hmod
      rw [mod_eq_ite_sub (by omega), mod_eq_ite_sub (by omega)] at hmod
      split_ifs at hmod <;> exact Fin.ext (by omega)
    · by_cases h₁ : k₁.val < p / 2 <;> by_cases h₂ : k₂.val < p / 2
      · simp [rowPerm, hp_odd, h₁, h₂] at hmod
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        exact Fin.ext (by omega)
      · simp [rowPerm, hp_odd, h₁, h₂, hk₂_lt] at hmod
        rw [Nat.mod_eq_of_lt (by omega), mod_eq_sub_of_le (by omega) (by omega)] at hmod
        exact Fin.ext (by omega)
      · simp [rowPerm, hp_odd, h₁, h₂, hk₁_lt] at hmod
        rw [mod_eq_sub_of_le (by omega) (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        exact Fin.ext (by omega)
      · simp [rowPerm, hp_odd, h₁, h₂, hk₁_lt, hk₂_lt] at hmod
        rw [mod_eq_sub_of_le (by omega) (by omega),
          mod_eq_sub_of_le (by omega) (by omega)] at hmod
        exact Fin.ext (by omega)
