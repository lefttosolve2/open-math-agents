import OMAStatements.S_mo_204519

/-!
# Proof for MO 204519

Write `1` or `-1` as `1 - 2 * indicator (f x)` to split `walsh f γ` into
`∑ x, sign (dot x γ) - 2 * ∑_{f x} sign (dot x γ)`.
1. At `γ = 0`, `sign (dot x 0) = 1` for all `2^n` vectors `x`, giving `2^n - 2 * s`.
2. For `γ ≠ 0`, translating by `Pi.single i₀ 1` at a nonzero coordinate `γ i₀` negates
   `sign (dot x γ)`, so `∑ x, sign (dot x γ) = 0` and `|walsh f γ| ≤ 2 * s`.
3. When `0 < n` and `s ≤ n`: if `s = 0`, any nonzero `γ` gives `|walsh f γ| = 0 = 2 * s`;
   if `s ≥ 1`, pick `x₀` with `f x₀ = true`. Since `|(S.erase x₀) → ZMod 2| = 2^(s - 1) < 2^n`,
   pigeonhole produces distinct `γ₁ ≠ γ₂` giving `γ = γ₁ - γ₂ ≠ 0` orthogonal to `x - x₀` for
   all `x ∈ S`, so `sign (dot x γ)` is constant on `S` and `|walsh f γ| = 2 * s`.
-/

open scoped BigOperators

private lemma dot_add {n : ℕ} (x y γ : Fin n → ZMod 2) :
    OMA.S_mo_204519.dot (x + y) γ =
      OMA.S_mo_204519.dot x γ + OMA.S_mo_204519.dot y γ := by
  simp [OMA.S_mo_204519.dot, add_mul, Finset.sum_add_distrib]

private lemma dot_sub_right {n : ℕ} (x γ₁ γ₂ : Fin n → ZMod 2) :
    OMA.S_mo_204519.dot x (γ₁ - γ₂) =
      OMA.S_mo_204519.dot x γ₁ - OMA.S_mo_204519.dot x γ₂ := by
  simp [OMA.S_mo_204519.dot, mul_sub, Finset.sum_sub_distrib]

private lemma sum_sign_dot_eq_zero {n : ℕ} {γ : Fin n → ZMod 2} (hγ : γ ≠ 0) :
    ∑ x : Fin n → ZMod 2, OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ) = 0 := by
  have hex : ∃ i : Fin n, γ i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hγ (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hi₀_one : γ i₀ = 1 := by
    have h2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    exact h2 (γ i₀) hi₀
  let δ : Fin n → ZMod 2 := Pi.single i₀ 1
  have hdot_δ : OMA.S_mo_204519.dot δ γ = 1 := by
    simp only [OMA.S_mo_204519.dot, δ]
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀_one]
    · intro j _ hj
      simp [hj]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  have hsign_neg : ∀ b : ZMod 2,
      OMA.S_mo_204519.sign (b + 1) = -OMA.S_mo_204519.sign b := by
    decide
  let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) := Equiv.addRight δ
  have hsum_neg :
      (∑ x : Fin n → ZMod 2, OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ)) =
        -(∑ x : Fin n → ZMod 2, OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ)) := by
    calc
      (∑ x : Fin n → ZMod 2, OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ))
          = ∑ x : Fin n → ZMod 2, OMA.S_mo_204519.sign (OMA.S_mo_204519.dot (e x) γ) :=
        (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      _ = ∑ x : Fin n → ZMod 2, -OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp [e]
        rw [dot_add, hdot_δ, hsign_neg]
      _ = -(∑ x : Fin n → ZMod 2, OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ)) := by
        simp [Finset.sum_neg_distrib]
  omega

private lemma walsh_eq_sub {n : ℕ} (f : (Fin n → ZMod 2) → Bool) (γ : Fin n → ZMod 2) :
    OMA.S_mo_204519.walsh f γ =
      (∑ x : Fin n → ZMod 2, OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ)) -
      2 * ∑ x ∈ Finset.univ.filter (fun x => f x = true),
        OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ) := by
  have hterm : ∀ x : Fin n → ZMod 2,
      (if f x then (-1 : ℤ) else 1) * OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ) =
        OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ) -
          2 * (if f x = true then OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ) else 0) := by
    intro x
    cases f x <;> simp <;> ring
  simp only [OMA.S_mo_204519.walsh, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter]

theorem OMA.solution : type_of% @OMA.S_mo_204519.main := by
  intro n f
  dsimp only
  let S : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun x => f x = true)
  have hs0 : OMA.S_mo_204519.walsh f 0 = (2 : ℤ) ^ n - 2 * (S.card : ℤ) := by
    rw [walsh_eq_sub]
    have hdot0 : ∀ x : Fin n → ZMod 2, OMA.S_mo_204519.dot x 0 = 0 := by
      intro x
      simp [OMA.S_mo_204519.dot]
    have hsign0 : ∀ x : Fin n → ZMod 2,
        OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x 0) = 1 := by
      intro x
      rw [hdot0 x]
      rfl
    simp only [hsign0, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    rfl
  have hbound : ∀ γ : Fin n → ZMod 2, γ ≠ 0 →
      |OMA.S_mo_204519.walsh f γ| ≤ 2 * (S.card : ℤ) := by
    intro γ hγ
    rw [walsh_eq_sub, sum_sign_dot_eq_zero hγ, zero_sub, abs_neg, abs_mul]
    have h2 : |(2 : ℤ)| = 2 := by norm_num
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc
      |∑ x ∈ S, OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ)|
          ≤ ∑ x ∈ S, |OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _x ∈ S, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have habs : ∀ b : ZMod 2, |OMA.S_mo_204519.sign b| = 1 := by decide
        exact habs _
      _ = (S.card : ℤ) := by simp
  refine ⟨hs0, hbound, ?_⟩
  intro hn hsn
  by_cases hS_empty : S.card = 0
  · have hn_pos : 0 < n := hn
    let γ : Fin n → ZMod 2 := Pi.single ⟨0, hn_pos⟩ 1
    have hγ : γ ≠ 0 := by
      intro h0
      have h00 := congrFun h0 ⟨0, hn_pos⟩
      simp [γ] at h00
    refine ⟨γ, hγ, ?_⟩
    have hle := hbound γ hγ
    have habs0 : 0 ≤ |OMA.S_mo_204519.walsh f γ| := abs_nonneg _
    rw [hS_empty] at hle ⊢
    omega
  · have hS_nonempty : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hS_empty)
    obtain ⟨x₀, hx₀⟩ := hS_nonempty
    let S' : Finset (Fin n → ZMod 2) := S.erase x₀
    have hS'_card : S'.card < n := by
      have h1 : S'.card + 1 = S.card := Finset.card_erase_add_one hx₀
      change S'.card + 1 = (Finset.univ.filter fun x => f x = true).card at h1
      omega
    let Φ : (Fin n → ZMod 2) → (S' → ZMod 2) :=
      fun γ x => OMA.S_mo_204519.dot (x.1 - x₀) γ
    have hcard_lt : Fintype.card (S' → ZMod 2) < Fintype.card (Fin n → ZMod 2) := by
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe, Fintype.card_fin]
      exact Nat.pow_lt_pow_right (by decide) hS'_card
    obtain ⟨γ₁, γ₂, hne, hΦeq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard_lt
    let γ : Fin n → ZMod 2 := γ₁ - γ₂
    have hγ : γ ≠ 0 := sub_ne_zero.mpr hne
    have hdot_const : ∀ x ∈ S, OMA.S_mo_204519.dot x γ = OMA.S_mo_204519.dot x₀ γ := by
      intro x hx
      by_cases hxx₀ : x = x₀
      · rw [hxx₀]
      · have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hxx₀, hx⟩
        have hdiff0 : OMA.S_mo_204519.dot (x - x₀) γ = 0 := by
          have h12 := congrFun hΦeq ⟨x, hxS'⟩
          dsimp [Φ] at h12
          rw [dot_sub_right, h12, sub_self]
        have heq : x = (x - x₀) + x₀ := (sub_add_cancel x x₀).symm
        calc
          OMA.S_mo_204519.dot x γ
              = OMA.S_mo_204519.dot ((x - x₀) + x₀) γ := by rw [← heq]
          _ = OMA.S_mo_204519.dot (x - x₀) γ + OMA.S_mo_204519.dot x₀ γ :=
            dot_add (x - x₀) x₀ γ
          _ = OMA.S_mo_204519.dot x₀ γ := by rw [hdiff0, zero_add]
    refine ⟨γ, hγ, ?_⟩
    rw [walsh_eq_sub, sum_sign_dot_eq_zero hγ, zero_sub, abs_neg, abs_mul]
    have h2 : |(2 : ℤ)| = 2 := by norm_num
    rw [h2]
    congr 1
    have hsum_eq :
        ∑ x ∈ S, OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ) =
          (S.card : ℤ) * OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x₀ γ) := by
      calc
        ∑ x ∈ S, OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ)
            = ∑ _x ∈ S, OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x₀ γ) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [hdot_const x hx]
        _ = (S.card : ℤ) * OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x₀ γ) := by
          simp
    rw [hsum_eq, abs_mul]
    have habs0 : |OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x₀ γ)| = 1 := by
      have habs : ∀ b : ZMod 2, |OMA.S_mo_204519.sign b| = 1 := by decide
      exact habs _
    rw [habs0, mul_one, abs_of_nonneg (Int.natCast_nonneg _)]
