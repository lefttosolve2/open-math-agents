import OMAStatements.S_mo_79728

namespace OMA.P_mo_79728

open OMA.S_mo_79728

section Helpers

private theorem mul_pow_two {R : Type} [CommRing R] (a b : R) :
    (a * b) ^ 2 = a ^ 2 * b ^ 2 := by
  rw [sq, sq, sq, mul_assoc a b (a * b), ← mul_assoc b a b, mul_comm b a, mul_assoc a b b, ← mul_assoc a a (b * b)]

private theorem neg_one_sq' {R : Type} [CommRing R] : (-1 : R) ^ 2 = 1 := by
  rw [sq, neg_mul, one_mul, neg_neg]

private theorem eulerPoly_mul {R : Type} [CommRing R] :
    ∀ (n : ℕ) (ε x : Fin n → R),
      eulerPoly n (fun i => ε i * x i) = eulerPoly n ε * eulerPoly n x
  | 0, _, _ => by simp [eulerPoly]
  | n + 1, ε, x => by
      dsimp only [eulerPoly]
      rw [eulerPoly_mul n (fun i => ε i.succ) (fun i => x i.succ)]
      rw [mul_assoc (ε 0) (x 0), ← mul_assoc (x 0), mul_comm (x 0) (eulerPoly n (fun i => ε i.succ)),
        mul_assoc (ε 0), mul_assoc]

private theorem eulerPoly_update {R : Type} [CommRing R] :
    ∀ (n : ℕ) (k : Fin n) (v : R) (y : Fin n → R),
      eulerPoly n (fun i => if i = k then v else y i) * y k = v * eulerPoly n y
  | 0, k, _, _ => Fin.elim0 k
  | n + 1, k, v, y => by
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
      · dsimp only [eulerPoly]
        have h0 : (if (0 : Fin (n + 1)) = 0 then v else y 0) = v := if_pos rfl
        have hs : (fun i : Fin n => if i.succ = 0 then v else y i.succ) = fun i => y i.succ := by
          funext i
          exact if_neg (Fin.succ_ne_zero i)
        rw [h0, hs, mul_assoc, mul_comm (eulerPoly n (fun i => y i.succ)) (y 0), ← mul_assoc]
      · dsimp only [eulerPoly]
        have h0 : (if (0 : Fin (n + 1)) = k'.succ then v else y 0) = y 0 :=
          if_neg (Fin.succ_ne_zero k').symm
        have hs : (fun i : Fin n => if i.succ = k'.succ then v else y i.succ) =
            fun i => if i = k' then v else y i.succ := by
          funext i
          simp only [Fin.succ_inj]
        rw [h0, hs, mul_assoc, eulerPoly_update n k' v (fun i => y i.succ), ← mul_assoc,
          mul_comm (y 0) v, mul_assoc]

private theorem swapFin_comm {R : Type} {n : ℕ} (a b : Fin n) (x : Fin n → R) :
    swapFin a b x = swapFin b a x := by
  funext i
  dsimp only [swapFin]
  by_cases ha : i = a <;> by_cases hb : i = b
  · subst ha; rw [hb]
  · rw [if_pos ha, if_neg hb, if_pos ha]
  · rw [if_neg ha, if_pos hb, if_pos hb]
  · rw [if_neg ha, if_neg hb, if_neg hb, if_neg ha]

private theorem eulerPoly_swap {R : Type} [CommRing R] :
    ∀ (n : ℕ) (a b : Fin n) (x : Fin n → R),
      eulerPoly n (swapFin a b x) = eulerPoly n x
  | 0, a, _, _ => Fin.elim0 a
  | n + 1, a, b, x => by
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · have h : swapFin 0 0 x = x := by
          funext i
          dsimp only [swapFin]
          by_cases hi : i = 0
          · rw [if_pos hi, hi]
          · rw [if_neg hi, if_neg hi]
        rw [h]
      · dsimp only [eulerPoly]
        have h0 : swapFin 0 b'.succ x 0 = x b'.succ := by
          dsimp only [swapFin]
          exact if_pos rfl
        have hs : (fun i : Fin n => swapFin 0 b'.succ x i.succ) =
            fun i => if i = b' then x 0 else x i.succ := by
          funext i
          dsimp only [swapFin]
          rw [if_neg (Fin.succ_ne_zero i)]
          simp only [Fin.succ_inj]
        rw [h0, hs, mul_comm (x b'.succ)]
        exact eulerPoly_update n b' (x 0) (fun i => x i.succ)
      · rw [swapFin_comm]
        dsimp only [eulerPoly]
        have h0 : swapFin 0 a'.succ x 0 = x a'.succ := by
          dsimp only [swapFin]
          exact if_pos rfl
        have hs : (fun i : Fin n => swapFin 0 a'.succ x i.succ) =
            fun i => if i = a' then x 0 else x i.succ := by
          funext i
          dsimp only [swapFin]
          rw [if_neg (Fin.succ_ne_zero i)]
          simp only [Fin.succ_inj]
        rw [h0, hs, mul_comm (x a'.succ)]
        exact eulerPoly_update n a' (x 0) (fun i => x i.succ)
      · dsimp only [eulerPoly]
        have h0 : swapFin a'.succ b'.succ x 0 = x 0 := by
          dsimp only [swapFin]
          rw [if_neg (Fin.succ_ne_zero a').symm, if_neg (Fin.succ_ne_zero b').symm]
        have hs : (fun i : Fin n => swapFin a'.succ b'.succ x i.succ) =
            swapFin a' b' (fun i => x i.succ) := by
          funext i
          dsimp only [swapFin]
          simp only [Fin.succ_inj]
        rw [h0, hs, eulerPoly_swap n a' b' (fun i => x i.succ)]

private theorem topPontryagin_eq_sq {R : Type} [CommRing R] :
    ∀ (n : ℕ) (x : Fin n → R),
      topPontryagin n x = (eulerPoly n x) ^ 2
  | 0, _ => by simp [topPontryagin, eulerPoly]
  | n + 1, x => by
      dsimp only [topPontryagin, eulerPoly]
      have ih := topPontryagin_eq_sq n (fun i => x i.succ)
      dsimp only [topPontryagin] at ih
      rw [ih, mul_pow_two]

private theorem eulerPoly_sign_sq {R : Type} [CommRing R] :
    ∀ (n : ℕ) (ε : Fin n → R),
      (∀ i, ε i = 1 ∨ ε i = -1) → (eulerPoly n ε) ^ 2 = 1
  | 0, _, _ => by simp [eulerPoly]
  | n + 1, ε, hε => by
      dsimp only [eulerPoly]
      rw [mul_pow_two, eulerPoly_sign_sq n (fun i => ε i.succ) (fun i => hε i.succ), mul_one]
      rcases hε 0 with h | h <;> rw [h]
      · exact one_pow 2
      · exact neg_one_sq'

private theorem eulerPoly_ones {F : Type} [Field F] :
    ∀ (n : ℕ), eulerPoly n (fun _ : Fin n => (1 : F)) = 1
  | 0 => rfl
  | n + 1 => by dsimp only [eulerPoly]; rw [eulerPoly_ones n, one_mul]

end Helpers

end OMA.P_mo_79728

theorem OMA.solution : type_of% @OMA.S_mo_79728.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _
    constructor
    · intro h2 e he
      have hadd : (2 : F) * e = 0 := by
        rw [two_mul]
        calc e + e = -e + e := congrArg (· + e) he.symm
          _ = 0 := neg_add_cancel e
      have he0 : e = (2 : F)⁻¹ * ((2 : F) * e) := by
        rw [← mul_assoc, mul_comm (2 : F)⁻¹ 2, DivisionRing.mul_inv_cancel 2 h2, one_mul]
      rw [hadd, mul_zero] at he0
      exact he0
    · intro h20
      have h10 : (1 : F) ≠ 0 := by
        intro h
        rcases exists_pair_ne F with ⟨a, b, hab⟩
        apply hab
        calc a = a * 1 := (mul_one a).symm
          _ = a * 0 := congrArg (a * ·) h
          _ = 0 := mul_zero a
          _ = b * 0 := (mul_zero b).symm
          _ = b * 1 := congrArg (b * ·) h.symm
          _ = b := mul_one b
      refine ⟨(1 : F), h10, ?_⟩
      have hadd : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two]; exact h20
      have hneg : (-1 : F) = (-1 : F) + (1 + 1) := by rw [hadd, add_zero]
      rw [← add_assoc, neg_add_cancel, zero_add] at hneg
      exact hneg
  · intro R _ n ε x
    exact OMA.P_mo_79728.eulerPoly_mul n ε x
  · intro R _ n ε x
    refine ⟨?_, ?_⟩
    · intro h1
      rw [OMA.P_mo_79728.eulerPoly_mul, h1, one_mul]
    · intro hm1
      rw [OMA.P_mo_79728.eulerPoly_mul, hm1, neg_one_mul]
  · intro R _ n a b x
    exact OMA.P_mo_79728.eulerPoly_swap n a b x
  · intro R _ n x
    exact OMA.P_mo_79728.topPontryagin_eq_sq n x
  · intro R _ n ε x hε
    rw [OMA.P_mo_79728.topPontryagin_eq_sq, OMA.P_mo_79728.topPontryagin_eq_sq,
      OMA.P_mo_79728.eulerPoly_mul, OMA.P_mo_79728.mul_pow_two,
      OMA.P_mo_79728.eulerPoly_sign_sq n ε hε, one_mul]
  · intro F _ h2 n hn
    cases n with
    | zero => exact absurd hn (by decide)
    | succ m =>
      let x : Fin (m + 1) → F := fun _ => 1
      let y : Fin (m + 1) → F := fun i => if i = 0 then -1 else 1
      have hx : OMA.S_mo_79728.eulerPoly (m + 1) x = 1 := OMA.P_mo_79728.eulerPoly_ones (m + 1)
      have hy : OMA.S_mo_79728.eulerPoly (m + 1) y = -1 := by
        dsimp only [OMA.S_mo_79728.eulerPoly, y]
        have h0 : (if (0 : Fin (m + 1)) = 0 then (-1 : F) else 1) = -1 := if_pos rfl
        have hs : (fun i : Fin m => if i.succ = 0 then (-1 : F) else 1) = fun _ => 1 := by
          funext i; exact if_neg (Fin.succ_ne_zero i)
        rw [h0, hs, OMA.P_mo_79728.eulerPoly_ones m, mul_one]
      refine ⟨x, y, ?_, ?_, ?_⟩
      · rw [OMA.P_mo_79728.topPontryagin_eq_sq, OMA.P_mo_79728.topPontryagin_eq_sq,
          hx, hy, one_pow, OMA.P_mo_79728.neg_one_sq']
      · rw [hx, hy]
      · rw [hx, hy]
        intro h1m1
        have hadd : (1 : F) + 1 = 0 := by
          have := add_neg_cancel (1 : F)
          rwa [← h1m1] at this
        rw [one_add_one_eq_two] at hadd
        exact h2 hadd
  · intro _ _ gStar _ e₁ e₂ hinj h1 h2
    exact hinj (h1.trans h2.symm)
  · rintro _ _ _ _ gStar hg_add ⟨k, hk0, hgk⟩ e
    refine ⟨e + k, ?_, ?_⟩
    · intro h
      exact hk0 (add_left_cancel (h.trans (add_zero e).symm))
    · rw [hg_add, hgk, add_zero]
