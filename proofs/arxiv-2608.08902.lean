import OMAStatements.S_arxiv_2608_08902

namespace OMA.S_arxiv_2608_08902

open scoped BigOperators

private lemma inv_apply_eq_apply_inv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {a : ZMod N} (ha : IsUnit a) : χ⁻¹ a = χ a⁻¹ := by
  have h1 : χ⁻¹ a * χ a = 1 := by
    have h := congrArg (fun f : DirichletCharacter ℂ N => f a) (inv_mul_cancel χ)
    rw [MulChar.mul_apply, MulChar.one_apply ha] at h
    exact h
  have h2 : χ a⁻¹ * χ a = 1 := by
    rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit ha a).mpr rfl, map_one]
  have hne : χ a ≠ 0 := right_ne_zero_of_mul_eq_one h1
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

private lemma fourier_inv {N : ℕ} [NeZero N] (ω : ZMod N → ℂ)
    (hω : ∀ a, ¬ IsUnit a → ω a = 0) (b : ZMod N) :
    ω b = (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * χ b := by
  have htot : (N.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))))
  have hsum : ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * χ b = ω b * (N.totient : ℂ) := by
    simp only [coefficient, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have hinner : ∀ a : ZMod N,
        ∑ χ : DirichletCharacter ℂ N, ω a * (χ⁻¹ a * χ b) =
          if a = b then ω a * (N.totient : ℂ) else 0 := fun a => by
      rw [← Finset.mul_sum]
      by_cases ha : IsUnit a
      · have hrew : ∑ χ : DirichletCharacter ℂ N, χ⁻¹ a * χ b =
            ∑ χ : DirichletCharacter ℂ N, χ a⁻¹ * χ b :=
          Finset.sum_congr rfl fun χ _ => by rw [inv_apply_eq_apply_inv χ ha]
        rw [hrew, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b]
        split_ifs <;> simp
      · rw [hω a ha, zero_mul]
        split_ifs <;> simp
    simp_rw [hinner]
    simp
  rw [hsum, mul_comm (ω b), inv_mul_cancel_left₀ htot]

private lemma w_main : ∀ {N : ℕ} [NeZero N] (ω : ZMod N → ℂ) (c : ℕ → ℕ → ℂ) (s : ℂ),
    (∀ a, ¬ IsUnit a → ω a = 0) →
    ((∀ χ : DirichletCharacter ℂ N, Summable (term c s χ)) →
      Summable (term c s ω) ∧
      (∑' m, term c s ω m) =
        (N.totient : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * ∑' m, term c s χ m) ∧
    (∀ χ : DirichletCharacter ℂ N,
      ((Function.Even ω ∧ χ.Odd) ∨ (Function.Odd ω ∧ χ.Even)) →
        coefficient ω χ = 0) := by
  intro N _ ω c s hω
  constructor
  · intro hχ
    have hterm : ∀ m, term c s ω m =
        (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * term c s χ m := by
      intro m
      unfold term
      have h1 : ∀ d ∈ (m + 1).divisors,
          (((m + 1 : ℕ) : ℂ) ^ s)⁻¹ * c d (m + 1) * ω d =
            (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N,
              coefficient ω χ * ((((m + 1 : ℕ) : ℂ) ^ s)⁻¹ * c d (m + 1) * χ d) := fun d _ => by
        rw [fourier_inv ω hω d, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => by ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun χ _ => by rw [← Finset.mul_sum]
    have hfun : term c s ω = fun m =>
        (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * term c s χ m :=
      funext hterm
    have hmul_sum : ∀ χ : DirichletCharacter ℂ N,
        Summable (fun m => coefficient ω χ * term c s χ m) := fun χ => (hχ χ).mul_left _
    have hfin_sum : Summable (fun m => ∑ χ : DirichletCharacter ℂ N,
        coefficient ω χ * term c s χ m) :=
      summable_sum fun χ _ => hmul_sum χ
    refine ⟨?_, ?_⟩
    · rw [hfun]; exact hfin_sum.mul_left _
    · rw [hfun, tsum_mul_left, Summable.tsum_finsetSum (fun χ _ => hmul_sum χ)]
      congr 1
      refine Finset.sum_congr rfl fun χ _ => tsum_mul_left
  · intro χ hpar
    have hneg_inv : ∀ a : ZMod N, χ⁻¹ (-a) = χ⁻¹ (-1) * χ⁻¹ a := fun a => by
      rw [← neg_one_mul a, map_mul]
    have hinv_m1 : χ⁻¹ (-1) * χ (-1) = 1 := by
      have h := congrArg (fun f : DirichletCharacter ℂ N => f (-1)) (inv_mul_cancel χ)
      rw [MulChar.mul_apply, MulChar.one_apply isUnit_one.neg] at h
      exact h
    have hflip : coefficient ω χ = -coefficient ω χ := by
      unfold coefficient
      nth_rw 1 [← Equiv.sum_comp (Equiv.neg (ZMod N))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Equiv.neg_apply]
      rw [hneg_inv a]
      rcases hpar with ⟨heven, hodd⟩ | ⟨hodd, heven⟩
      · have hχm1 : χ (-1) = -1 := hodd
        have hχim1 : χ⁻¹ (-1) = -1 := by
          rw [hχm1] at hinv_m1
          linear_combination -hinv_m1
        rw [heven a, hχim1]
        ring
      · have hχm1 : χ (-1) = 1 := heven
        have hχim1 : χ⁻¹ (-1) = 1 := by
          rw [hχm1, mul_one] at hinv_m1
          exact hinv_m1
        rw [hodd a, hχim1]
        ring
    have h2 : (2 : ℂ) * coefficient ω χ = 0 := by linear_combination hflip
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

end OMA.S_arxiv_2608_08902

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_08902.main := OMA.S_arxiv_2608_08902.w_main
