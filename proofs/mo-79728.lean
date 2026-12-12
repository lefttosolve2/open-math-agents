import OMAStatements.S_mo_79728
import Mathlib
/-- eulerPoly is the finite product; all parts follow from product algebra. -/
theorem OMA.S_mo_79728.eulerPoly_eq {R : Type} [CommRing R] :
    ∀ (n : ℕ) (x : Fin n → R), OMA.S_mo_79728.eulerPoly n x = ∏ i, x i
  | 0, x => by simp [OMA.S_mo_79728.eulerPoly]
  | n + 1, x => by
    rw [OMA.S_mo_79728.eulerPoly, OMA.S_mo_79728.eulerPoly_eq n, Fin.prod_univ_succ]

open OMA.S_mo_79728 in
theorem OMA.solution : type_of% @OMA.S_mo_79728.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _
    refine ⟨fun h2 e he => ?_, fun h2 => ⟨1, one_ne_zero, ?_⟩⟩
    · have : (2 : F) * e = 0 := by rw [two_mul]; nth_rewrite 1 [← he]; ring
      exact (mul_eq_zero.mp this).resolve_left h2
    · have : (1 : F) + 1 = 0 := by rw [← h2]; norm_num
      exact neg_eq_of_add_eq_zero_left this
  · intro R _ n ε x
    simp only [eulerPoly_eq, Finset.prod_mul_distrib]
  · intro R _ n ε x
    simp only [eulerPoly_eq, Finset.prod_mul_distrib]
    constructor
    · intro h; rw [h, one_mul]
    · intro h; rw [h, neg_one_mul]
  · intro R _ n a b x
    have : swapFin a b x = x ∘ Equiv.swap a b := by
      funext i
      simp only [swapFin, Function.comp]
      by_cases ha : i = a
      · subst ha; simp
      · by_cases hb : i = b
        · subst hb; simp [ha]
        · simp [ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]
    rw [this, eulerPoly_eq, eulerPoly_eq]
    exact Equiv.prod_comp (Equiv.swap a b) x
  · intro R _ n x
    simp only [topPontryagin, eulerPoly_eq, Finset.prod_pow]
  · intro R _ n ε x hε
    simp only [topPontryagin, eulerPoly_eq]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rcases hε i with h | h <;> rw [h] <;> ring
  · intro F _ h2 n hn
    refine ⟨fun _ => 1, fun i => if i.val = 0 then -1 else 1, ?_, ?_, ?_⟩
    · simp only [topPontryagin, eulerPoly_eq]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      split_ifs <;> ring
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [eulerPoly_eq, Fin.prod_univ_succ]
      simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [eulerPoly_eq, Fin.prod_univ_succ]
      simp only [Fin.val_zero, if_true, Fin.val_succ, Nat.succ_ne_zero, if_false,
        Finset.prod_const_one, mul_one]
      intro h
      apply h2
      have : (1 : F) + 1 = 0 := by nth_rewrite 2 [h]; ring
      rw [← this]; norm_num
  · intro H_M H_N g t e₁ e₂ hinj h1 h2
    exact hinj (h1.trans h2.symm)
  · intro H_M H_N _ _ g hadd ⟨k, hk, hgk⟩ e
    refine ⟨e + k, ?_, ?_⟩
    · intro h; apply hk; simpa using h
    · rw [hadd, hgk, add_zero]
