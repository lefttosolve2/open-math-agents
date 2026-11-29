import OMAStatements.S_oeis_a281184

/-!
# Proof of OEIS A281184: Eventual Periodicity Modulo k Dividing φ(k)^2

We prove that for every positive integer `k`, the sequence `a(n) = A(n, 3)` defined by
`A(0, k) = 1`, `A(n + 1, k) = k(k + 3) A(n, k + 6) - k(k + 2) A(n, k + 4)` is eventually
periodic modulo `k` with period dividing `φ(k)^2`.

Proof outline:
1. For `p = 2`: on odd residues in `ZMod (2^e)`, the linear transition operator `T` satisfies
   `(T f)(k) ≡ f(k + 4) (mod 2)`, so `T^(2^(e-1)) = 1 + 2 S`. Raising to the `2^(e-1)`-th power
   via the binomial theorem (`2^e ∣ C(2^(e-1), j) * 2^j`) gives `T^(φ(2^e)^2) = 1`, hence
   `a(n + φ(2^e)^2) ≡ a(n) [ZMOD 2^e]` for all `n ≥ 0`.
2. For odd prime `p`: `A(n, k) mod p^e` depends only on `k mod p^e`, and `3 ≡ 3 + p^e = 2m [MOD p^e]`
   is even. The derivation `D f = (1 + X^2)^2 * f'` on `ℤ[X]` satisfies
   `A(n, 2m) = (D^[2n] ((1 + X^2)^m)).eval 0`, and restricted characteristic-`p` derivation +
   binomial lifting on `ℤ[X] ⧸ Ideal.span {p^e, (1 + X^2)^(p^e) - 1}` yields
   `A(n + φ(p^e)^2, 2m) ≡ A(n, 2m) [ZMOD p^e]` for `n ≥ p^(e - 1)`.
3. Chinese Remainder Theorem combines all prime powers `p^e ∥ k`.
-/

namespace OMA.P_oeis_a281184

open Polynomial Finset OMA.S_oeis_a281184

/-! ### Section 0: Helper divisibility and congruence of `A(n, k)` -/

private lemma padic_val_lt_self {p j : ℕ} (hp : Nat.Prime p) (hj : 1 ≤ j) :
    padicValNat p j < j := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 : p ^ padicValNat p j ≤ j := Nat.le_of_dvd hj pow_padicValNat_dvd
  have h2 : padicValNat p j < 2 ^ padicValNat p j := Nat.lt_two_pow_self
  have h3 : 2 ^ padicValNat p j ≤ p ^ padicValNat p j := Nat.pow_le_pow_left hp.two_le _
  omega

private lemma pow_dvd_choose_mul_pow {p e j : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    (hj1 : 1 ≤ j) (_hj2 : j ≤ p ^ (e - 1)) :
    p ^ e ∣ Nat.choose (p ^ (e - 1)) j * p ^ j := by
  haveI : Fact p.Prime := ⟨hp⟩
  set M := p ^ (e - 1) with hM_def
  have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ hp.pos
  have hmul : j * Nat.choose M j = M * Nat.choose (M - 1) (j - 1) := by
    have := Nat.add_one_mul_choose_eq (M - 1) (j - 1)
    rw [show M - 1 + 1 = M by omega, show j - 1 + 1 = j by omega] at this
    linarith
  have hdvd1 : M ∣ j * Nat.choose M j := ⟨Nat.choose (M - 1) (j - 1), hmul⟩
  set v := padicValNat p j
  have hv_lt : v < j := padic_val_lt_self hp hj1
  have hpv : p ^ v ∣ j := pow_padicValNat_dvd
  set u := j / p ^ v
  have hj_eq : j = p ^ v * u := (Nat.mul_div_cancel' hpv).symm
  have hcop : Nat.Coprime (p ^ e) u := by
    refine Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr ?_)
    intro hpu
    have : p ^ (v + 1) ∣ j := by
      rw [hj_eq, pow_succ]
      exact mul_dvd_mul_left (p ^ v) hpu
    have hle := (padicValNat_dvd_iff_le (by omega : j ≠ 0)).mp this
    omega
  have hdvd_prod : p ^ e ∣ u * (Nat.choose M j * p ^ j) := by
    have h1 : p ^ (e - 1) * p ^ (j - v) ∣ (j * Nat.choose M j) * p ^ (j - v) :=
      mul_dvd_mul_right hdvd1 _
    have h2 : p ^ e ∣ p ^ (e - 1) * p ^ (j - v) := by
      rw [← pow_add]
      exact Nat.pow_dvd_pow p (by omega)
    have h3 : (j * Nat.choose M j) * p ^ (j - v) = u * (Nat.choose M j * p ^ j) := by
      have hpj : p ^ v * p ^ (j - v) = p ^ j := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      calc (j * Nat.choose M j) * p ^ (j - v)
          = (p ^ v * u * Nat.choose M j) * p ^ (j - v) := by rw [← hj_eq]
        _ = u * (Nat.choose M j * (p ^ v * p ^ (j - v))) := by ring
        _ = u * (Nat.choose M j * p ^ j) := by rw [hpj]
    rw [← h3]
    exact dvd_trans h2 h1
  exact hcop.dvd_of_dvd_mul_left hdvd_prod

private lemma A_modEq_of_modEq {m : ℕ} :
    ∀ (n k₁ k₂ : ℕ), k₁ ≡ k₂ [MOD m] → A n k₁ ≡ A n k₂ [ZMOD (m : ℤ)]
  | 0, _, _, _ => Int.ModEq.refl 1
  | n + 1, k₁, k₂, hk => by
    simp only [A]
    have hkZ : (k₁ : ℤ) ≡ (k₂ : ℤ) [ZMOD (m : ℤ)] := by exact_mod_cast hk
    have h6 := A_modEq_of_modEq n (k₁ + 6) (k₂ + 6) (hk.add_right 6)
    have h4 := A_modEq_of_modEq n (k₁ + 4) (k₂ + 4) (hk.add_right 4)
    exact ((hkZ.mul (hkZ.add_right 3)).mul h6).sub ((hkZ.mul (hkZ.add_right 2)).mul h4)

/-! ### Section 1: Powers of 2 via the transition operator on `ZMod (2^e)` -/

private def T2 (m : ℕ) : Module.End ℤ (ZMod m → ZMod m) where
  toFun f k := k * (k + 3) * f (k + 6) - k * (k + 2) * f (k + 4)
  map_add' f g := by ext k; simp only [Pi.add_apply]; ring
  map_smul' r f := by ext k; simp only [Pi.smul_apply, RingHom.id_apply, zsmul_eq_mul]; ring

private lemma T2_pow_one (m : ℕ) :
    ∀ (n k : ℕ), ((T2 m ^ n) (fun _ => (1 : ZMod m))) (k : ZMod m) = (A n k : ZMod m)
  | 0, k => by simp [A]
  | n + 1, k => by
    rw [pow_succ', Module.End.mul_apply]
    change (k : ZMod m) * ((k : ZMod m) + 3) * ((T2 m ^ n) (fun _ => 1)) ((k : ZMod m) + 6) -
      (k : ZMod m) * ((k : ZMod m) + 2) * ((T2 m ^ n) (fun _ => 1)) ((k : ZMod m) + 4) =
      (A (n + 1) k : ZMod m)
    have h6 : ((k : ZMod m) + 6) = ((k + 6 : ℕ) : ZMod m) := by push_cast; rfl
    have h4 : ((k : ZMod m) + 4) = ((k + 4 : ℕ) : ZMod m) := by push_cast; rfl
    rw [h6, h4, T2_pow_one m n (k + 6), T2_pow_one m n (k + 4)]
    simp [A]

private lemma period_two_pow (e : ℕ) (he : 1 ≤ e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      a (n + (Nat.totient (2 ^ e)) ^ 2) ≡ a n [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
  set P := 2 ^ e with hP_def
  set M := 2 ^ (e - 1) with hM_def
  have hφ : Nat.totient P = M := by
    rw [hP_def, hM_def, Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp
  -- Work on the submodule of functions supported on odd residues: `V = {k : ZMod P // Odd k.val} → ZMod P`
  -- Even simpler: define `T_odd` directly on `Fin M → ZMod P` where index `i` represents `2*i + 1 : ZMod P`!
  let valOf : Fin M → ZMod P := fun i => ((2 * i.val + 1 : ℕ) : ZMod P)
  let shift2 : Fin M → Fin M := fun i => ⟨(i.val + 2) % M, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩
  let shift3 : Fin M → Fin M := fun i => ⟨(i.val + 3) % M, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩
  have h2M : 2 * M = P := by rw [hM_def, hP_def, ← pow_succ', Nat.sub_add_cancel he]
  have hval_shift2 : ∀ i : Fin M, valOf (shift2 i) = valOf i + 4 := by
    intro i
    simp only [valOf, shift2]
    have hmod : 2 * ((i.val + 2) % M) + 1 ≡ 2 * i.val + 1 + 4 [MOD P] := by
      have : (i.val + 2) % M ≡ i.val + 2 [MOD M] := Nat.mod_modEq _ _
      have hmul : 2 * ((i.val + 2) % M) ≡ 2 * (i.val + 2) [MOD 2 * M] :=
        Nat.ModEq.mul_left' 2 this
      rw [h2M] at hmul
      simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmul.add_right 1
    have hcast : ((2 * ((i.val + 2) % M) + 1 : ℕ) : ZMod P) = ((2 * i.val + 1 + 4 : ℕ) : ZMod P) :=
      (ZMod.natCast_eq_natCast_iff _ _ P).mpr hmod
    simpa [Nat.cast_add] using hcast
  have hval_shift3 : ∀ i : Fin M, valOf (shift3 i) = valOf i + 6 := by
    intro i
    simp only [valOf, shift3]
    have hmod : 2 * ((i.val + 3) % M) + 1 ≡ 2 * i.val + 1 + 6 [MOD P] := by
      have : (i.val + 3) % M ≡ i.val + 3 [MOD M] := Nat.mod_modEq _ _
      have hmul : 2 * ((i.val + 3) % M) ≡ 2 * (i.val + 3) [MOD 2 * M] :=
        Nat.ModEq.mul_left' 2 this
      rw [h2M] at hmul
      simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmul.add_right 1
    have hcast : ((2 * ((i.val + 3) % M) + 1 : ℕ) : ZMod P) = ((2 * i.val + 1 + 6 : ℕ) : ZMod P) :=
      (ZMod.natCast_eq_natCast_iff _ _ P).mpr hmod
    simpa [Nat.cast_add] using hcast
  let L : Module.End ℤ (Fin M → ZMod P) :=
    { toFun := fun f i =>
        valOf i * (valOf i + 3) * f (shift3 i) - valOf i * (valOf i + 2) * f (shift2 i)
      map_add' := fun f g => by funext i; simp only [Pi.add_apply]; ring
      map_smul' := fun r f => by
        funext i; simp only [Pi.smul_apply, RingHom.id_apply, zsmul_eq_mul]; ring }
  -- L^n (fun _ => 1) i = A n (2*i + 1) in ZMod P
  have hL_pow : ∀ (n : ℕ) (i : Fin M), ((L ^ n) (fun _ => (1 : ZMod P))) i = (A n (2 * i.val + 1) : ZMod P) := by
    intro n
    induction n with
    | zero => intro i; simp [A]
    | succ n ih =>
      intro i
      rw [pow_succ', Module.End.mul_apply]
      change valOf i * (valOf i + 3) * ((L ^ n) (fun _ => 1)) (shift3 i) -
        valOf i * (valOf i + 2) * ((L ^ n) (fun _ => 1)) (shift2 i) =
        (A (n + 1) (2 * i.val + 1) : ZMod P)
      rw [ih (shift3 i), ih (shift2 i)]
      have hmod3 : 2 * (shift3 i).val + 1 ≡ 2 * i.val + 1 + 6 [MOD P] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simpa [valOf, Nat.cast_add] using hval_shift3 i
      have hmod2 : 2 * (shift2 i).val + 1 ≡ 2 * i.val + 1 + 4 [MOD P] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simpa [valOf, Nat.cast_add] using hval_shift2 i
      have hA3 : (A n (2 * (shift3 i).val + 1) : ZMod P) = (A n (2 * i.val + 1 + 6) : ZMod P) :=
        (ZMod.intCast_eq_intCast_iff _ _ P).mpr (A_modEq_of_modEq n _ _ hmod3)
      have hA2 : (A n (2 * (shift2 i).val + 1) : ZMod P) = (A n (2 * i.val + 1 + 4) : ZMod P) :=
        (ZMod.intCast_eq_intCast_iff _ _ P).mpr (A_modEq_of_modEq n _ _ hmod2)
      rw [hA3, hA2]
      simp [A, valOf]
  -- Define shift operator `Sh : Module.End ℤ V` by `(Sh f) i = f (shift2 i)`
  let Sh : Module.End ℤ (Fin M → ZMod P) :=
    { toFun := fun f i => f (shift2 i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Show `(L - Sh) f = 2 • g` for every `f` (in fact `L = Sh + 2 • R` as endomorphisms!)
  let R_op : Module.End ℤ (Fin M → ZMod P) :=
    { toFun := fun f i =>
        (((2 * i.val + 1) * (i.val + 2) : ℤ) : ZMod P) * f (shift3 i) -
        ((((2 * i.val + 1) * (2 * i.val + 3) + 1) / 2 : ℤ) : ZMod P) * f (shift2 i)
      map_add' := fun f g => by funext i; simp only [Pi.add_apply]; ring
      map_smul' := fun r f => by
        funext i; simp only [Pi.smul_apply, RingHom.id_apply, zsmul_eq_mul]; ring }
  have hL_eq : L = Sh + (2 : ℤ) • R_op := by
    apply LinearMap.ext; intro f; funext i
    change valOf i * (valOf i + 3) * f (shift3 i) - valOf i * (valOf i + 2) * f (shift2 i) =
      f (shift2 i) + (2 : ℤ) • ((((2 * i.val + 1) * (i.val + 2) : ℤ) : ZMod P) * f (shift3 i) -
        ((((2 * i.val + 1) * (2 * i.val + 3) + 1) / 2 : ℤ) : ZMod P) * f (shift2 i))
    rw [zsmul_eq_mul]
    simp only [valOf, Int.cast_ofNat]
    have hcoeff1 : ((2 * i.val + 1 : ℕ) : ZMod P) * (((2 * i.val + 1 : ℕ) : ZMod P) + 3) =
        2 * (((2 * i.val + 1) * (i.val + 2) : ℤ) : ZMod P) := by
      push_cast; ring
    have hcoeff2 : -(((2 * i.val + 1 : ℕ) : ZMod P) * (((2 * i.val + 1 : ℕ) : ZMod P) + 2)) =
        1 - 2 * ((((2 * i.val + 1) * (2 * i.val + 3) + 1) / 2 : ℤ) : ZMod P) := by
      have heven : (2 : ℤ) ∣ ((2 * (i.val : ℤ) + 1) * (2 * (i.val : ℤ) + 3) + 1) :=
        ⟨2 * (i.val : ℤ) ^ 2 + 4 * (i.val : ℤ) + 2, by ring⟩
      have hmul : (2 : ℤ) * (((2 * (i.val : ℤ) + 1) * (2 * (i.val : ℤ) + 3) + 1) / 2) =
          (2 * (i.val : ℤ) + 1) * (2 * (i.val : ℤ) + 3) + 1 := Int.mul_ediv_cancel' heven
      have hcast := congrArg (Int.castRingHom (ZMod P)) hmul
      simp only [map_mul, map_add, map_one, map_ofNat, Int.coe_castRingHom] at hcast
      rw [hcast]
      push_cast; ring
    calc ((2 * i.val + 1 : ℕ) : ZMod P) * (((2 * i.val + 1 : ℕ) : ZMod P) + 3) * f (shift3 i) -
          ((2 * i.val + 1 : ℕ) : ZMod P) * (((2 * i.val + 1 : ℕ) : ZMod P) + 2) * f (shift2 i)
        = (2 * (((2 * i.val + 1) * (i.val + 2) : ℤ) : ZMod P)) * f (shift3 i) +
          (1 - 2 * ((((2 * i.val + 1) * (2 * i.val + 3) + 1) / 2 : ℤ) : ZMod P)) * f (shift2 i) := by
          rw [hcoeff1, sub_eq_add_neg, ← neg_mul, hcoeff2]
      _ = f (shift2 i) + 2 * ((((2 * i.val + 1) * (i.val + 2) : ℤ) : ZMod P) * f (shift3 i) -
          ((((2 * i.val + 1) * (2 * i.val + 3) + 1) / 2 : ℤ) : ZMod P) * f (shift2 i)) := by ring
  -- Since Sh^M = 1, L^M = 1 + 2 • S_op for some S_op : Module.End ℤ (Fin M → ZMod P)
  have hSh_pow : Sh ^ M = 1 := by
    have hiter : ∀ (r : ℕ) (f : Fin M → ZMod P) (i : Fin M),
        ((Sh ^ r) f) i = f ⟨(i.val + 2 * r) % M, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩ := by
      intro r
      induction r with
      | zero =>
        intro f i
        simp only [pow_zero, Module.End.one_apply, mul_zero, add_zero]
        congr 1
        exact Fin.ext (Nat.mod_eq_of_lt i.isLt).symm
      | succ r ih =>
        intro f i
        rw [pow_succ', Module.End.mul_apply]
        change ((Sh ^ r) f) (shift2 i) = _
        rw [ih f (shift2 i)]
        congr 1
        apply Fin.ext
        dsimp [shift2]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1
        omega
    apply LinearMap.ext; intro f; funext i
    rw [hiter M f i, Module.End.one_apply]
    congr 1
    apply Fin.ext
    dsimp
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  -- Prove by induction on r: ∃ S_r, L^r = Sh^r + (2 : ℤ) • S_r
  have hL_pow_mod2 : ∀ r : ℕ, ∃ S_r : Module.End ℤ (Fin M → ZMod P), L ^ r = Sh ^ r + (2 : ℤ) • S_r := by
    intro r
    induction r with
    | zero => exact ⟨0, by simp⟩
    | succ r ih =>
      obtain ⟨S_r, hSr⟩ := ih
      refine ⟨Sh ^ r * R_op + S_r * Sh + (2 : ℤ) • (S_r * R_op), ?_⟩
      rw [pow_succ, hSr, hL_eq]
      simp only [add_mul, mul_add, pow_succ, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
      abel
  obtain ⟨S_op, hS_op⟩ := hL_pow_mod2 M
  rw [hSh_pow] at hS_op
  -- Now (L^M)^M = (1 + 2 • S_op)^M = 1 in Module.End ℤ (Fin M → ZMod P)!
  have hP_smul_zero : ∀ x : Module.End ℤ (Fin M → ZMod P), (P : ℤ) • x = 0 := by
    intro x
    apply LinearMap.ext; intro f; funext i
    change (P : ℤ) • (x f i) = 0
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  have hL_M_sq : L ^ (M ^ 2) = 1 := by
    rw [sq, pow_mul, hS_op, add_comm]
    have hcomm' : Commute ((2 : ℤ) • S_op) (1 : Module.End ℤ (Fin M → ZMod P)) := Commute.one_right _
    rw [hcomm'.add_pow]
    have h0_mem : 0 ∈ range (M + 1) := mem_range.mpr (Nat.succ_pos M)
    rw [← add_sum_erase _ _ h0_mem]
    have h0' : ((2 : ℤ) • S_op) ^ 0 * (1 : Module.End ℤ (Fin M → ZMod P)) ^ (M - 0) *
        (M.choose 0 : Module.End ℤ (Fin M → ZMod P)) = 1 := by
      simp
    rw [h0']
    have hrest : ∑ j ∈ (range (M + 1)).erase 0,
        ((2 : ℤ) • S_op) ^ j * (1 : Module.End ℤ (Fin M → ZMod P)) ^ (M - j) *
          (M.choose j : Module.End ℤ (Fin M → ZMod P)) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      rw [mem_erase, mem_range] at hj
      have hj1 : 1 ≤ j := by omega
      have hj2 : j ≤ M := by omega
      rw [smul_pow, one_pow, mul_one,
        show (M.choose j : Module.End ℤ (Fin M → ZMod P)) = (M.choose j : ℤ) • 1 by
          simp [zsmul_eq_mul],
        mul_smul_comm, smul_mul_assoc, mul_one, smul_smul]
      have hnat : P ∣ M.choose j * 2 ^ j := pow_dvd_choose_mul_pow Nat.prime_two he hj1 hj2
      have hint : (P : ℤ) ∣ (M.choose j : ℤ) * (2 : ℤ) ^ j := by exact_mod_cast hnat
      obtain ⟨t, ht⟩ := hint
      rw [ht, mul_comm (P : ℤ) t, mul_smul, hP_smul_zero, zsmul_zero]
    rw [hrest, add_zero]
  -- Evaluate at i = 1 (which represents 2 * 1 + 1 = 3!) for e ≥ 2, and handle e = 1 directly
  refine ⟨0, fun n _ => ?_⟩
  rw [hφ]
  by_cases he1 : e = 1
  · subst he1
    have hP2 : P = 2 := rfl
    have hM1 : M = 1 := rfl
    have hmod2 : ∀ k : ℕ, A k 3 ≡ 1 [ZMOD 2] := by
      intro k
      have h1 := hL_pow k ⟨0, by omega⟩
      have hA31 : A k 3 ≡ A k 1 [ZMOD 2] := A_modEq_of_modEq k 3 1 (by decide)
      have hL1 : L ^ k = 1 := by
        have : L = 1 := by
          have := hL_M_sq
          simpa [hM1] using this
        rw [this, one_pow]
      rw [hL1, Module.End.one_apply] at h1
      have hA1 : A k 1 ≡ 1 [ZMOD 2] := by
        exact (ZMod.intCast_eq_intCast_iff _ _ 2).mp (by simpa [hP2] using h1.symm)
      exact hA31.trans hA1
    exact (hmod2 _).trans (hmod2 _).symm
  · have hM2 : 2 ≤ M := by
      rw [hM_def]
      exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
    let i1 : Fin M := ⟨1, by omega⟩
    have hstep : ((L ^ (n + M ^ 2)) (fun _ => (1 : ZMod P))) i1 =
        ((L ^ n) (fun _ => (1 : ZMod P))) i1 := by
      rw [pow_add, Module.End.mul_apply, hL_M_sq, Module.End.one_apply]
    rw [hL_pow (n + M ^ 2) i1, hL_pow n i1] at hstep
    exact (ZMod.intCast_eq_intCast_iff _ _ P).mp hstep

/-! ### Section 2: The derivation `D f = (1 + X^2)^2 * f'` -/

private noncomputable def D (R : Type*) [CommRing R] : R[X] →ₗ[R] R[X] where
  toFun f := (1 + X ^ 2) ^ 2 * derivative f
  map_add' f g := by rw [derivative_add, mul_add]
  map_smul' r f := by
    simp only [RingHom.id_apply, derivative_smul, mul_smul_comm]

private lemma D_apply {R : Type*} [CommRing R] (f : R[X]) :
    D R f = (1 + X ^ 2) ^ 2 * derivative f := rfl

private lemma D_C {R : Type*} [CommRing R] (c : R) : D R (C c) = 0 := by
  simp [D_apply]

private lemma D_X {R : Type*} [CommRing R] : D R (X : R[X]) = (1 + X ^ 2) ^ 2 := by
  simp [D_apply]

private lemma D_mul {R : Type*} [CommRing R] (f g : R[X]) :
    D R (f * g) = D R f * g + f * D R g := by
  simp only [D_apply, derivative_mul]
  ring

private lemma D_pow {R : Type*} [CommRing R] (f : R[X]) :
    ∀ k : ℕ, D R (f ^ k) = (k : R[X]) * f ^ (k - 1) * D R f
  | 0 => by simp [D_apply]
  | k + 1 => by
    rw [pow_succ, D_mul, D_pow f k]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ f m]
      ring

private lemma D_one_add_X_sq {R : Type*} [CommRing R] :
    D R (1 + X ^ 2 : R[X]) = 2 * X * (1 + X ^ 2) ^ 2 := by
  simp only [D_apply, derivative_add, derivative_one, zero_add, derivative_pow,
    derivative_X, mul_one, Nat.cast_ofNat, map_ofNat]
  ring

private lemma D_map {R : Type*} [CommRing R] (f : ℤ[X]) :
    (D ℤ f).map (Int.castRingHom R) = D R (f.map (Int.castRingHom R)) := by
  simp [D_apply, Polynomial.derivative_map]

private lemma D_iter_map {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (f : ℤ[X]),
      ((D ℤ)^[k] f).map (Int.castRingHom R) = (D R)^[k] (f.map (Int.castRingHom R))
  | 0, _ => rfl
  | k + 1, f => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', D_map, D_iter_map k f]

private lemma D_iter_add {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (f g : R[X]), (D R)^[k] (f + g) = (D R)^[k] f + (D R)^[k] g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      D_iter_add k f g, map_add]

private lemma D_iter_sub {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (f g : R[X]), (D R)^[k] (f - g) = (D R)^[k] f - (D R)^[k] g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      D_iter_sub k f g, map_sub]

private lemma D_iter_smul {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (r : R) (f : R[X]), (D R)^[k] (r • f) = r • (D R)^[k] f
  | 0, _, _ => rfl
  | k + 1, r, f => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', D_iter_smul k r f, map_smul]

private lemma D_sq_one_add_X_sq_pow (m : ℕ) :
    D ℤ (D ℤ ((1 + X ^ 2) ^ m)) =
      (((2 * m : ℕ) : ℤ) * ((2 * m : ℕ) + 3)) • (1 + X ^ 2) ^ (m + 3) -
      (((2 * m : ℕ) : ℤ) * ((2 * m : ℕ) + 2)) • (1 + X ^ 2) ^ (m + 2) := by
  cases m with
  | zero => simp [D_apply]
  | succ m =>
    have h1 : D ℤ ((1 + X ^ 2) ^ (m + 1)) =
        (2 * ((m + 1 : ℕ) : ℤ[X])) * X * (1 + X ^ 2) ^ (m + 2) := by
      rw [D_pow, Nat.add_sub_cancel, D_one_add_X_sq]
      ring
    rw [h1]
    have h2 : D ℤ (2 * ((m + 1 : ℕ) : ℤ[X]) * X * (1 + X ^ 2) ^ (m + 2)) =
        (2 * ((m + 1 : ℕ) : ℤ[X])) * D ℤ (X * (1 + X ^ 2) ^ (m + 2)) := by
      have hc : (2 * ((m + 1 : ℕ) : ℤ[X])) = C (2 * ((m + 1 : ℕ) : ℤ)) := by simp
      rw [mul_assoc, hc, D_mul, D_C, zero_mul, zero_add]
    rw [h2, D_mul, D_X, D_pow, show m + 2 - 1 = m + 1 by omega, D_one_add_X_sq,
      zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring

private lemma eval_zero_D_iter_two_mul :
    ∀ (n m : ℕ), ((D ℤ)^[2 * n] ((1 + X ^ 2) ^ m)).eval 0 = A n (2 * m)
  | 0, m => by simp [A]
  | n + 1, m => by
    have hstep : (D ℤ)^[2 * (n + 1)] ((1 + X ^ 2) ^ m) =
        (D ℤ)^[2 * n] (D ℤ (D ℤ ((1 + X ^ 2) ^ m))) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, Function.iterate_add_apply]
      rfl
    rw [hstep, D_sq_one_add_X_sq_pow, D_iter_sub, D_iter_smul, D_iter_smul,
      eval_sub, zsmul_eq_mul, zsmul_eq_mul, eval_mul, eval_mul, eval_intCast, eval_intCast,
      eval_zero_D_iter_two_mul n (m + 3), eval_zero_D_iter_two_mul n (m + 2)]
    simp only [A]
    have h6 : 2 * (m + 3) = 2 * m + 6 := by omega
    have h4 : 2 * (m + 2) = 2 * m + 4 := by omega
    rw [h6, h4]
    push_cast
    ring

/-! ### Section 3: Restricted derivation `D^[p]` in characteristic `p` -/

private lemma D_iter_mul {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (f g : R[X]),
      (D R)^[k] (f * g) =
        ∑ j ∈ range (k + 1), (Nat.choose k j : R) • ((D R)^[j] f * (D R)^[k - j] g)
  | 0, f, g => by simp
  | k + 1, f, g => by
    rw [Function.iterate_succ_apply', D_iter_mul k f g, map_sum]
    simp_rw [map_smul, D_mul, smul_add, sum_add_distrib]
    have h1 :
        ∑ j ∈ range (k + 1), (Nat.choose k j : R) • (D R ((D R)^[j] f) * (D R)^[k - j] g) =
        ∑ j ∈ Icc 1 (k + 1), (Nat.choose k (j - 1) : R) • ((D R)^[j] f * (D R)^[k + 1 - j] g) := by
      refine sum_nbij (· + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
      · intro a _ b _ h; dsimp at h; omega
      · intro j hj
        simp only [Finset.mem_coe, mem_Icc] at hj
        exact ⟨j - 1, by simp only [Finset.mem_coe, mem_range]; omega, by dsimp; omega⟩
      · intro j hj
        rw [mem_range] at hj
        rw [show j + 1 - 1 = j by omega, show k + 1 - (j + 1) = k - j by omega,
          Function.iterate_succ_apply']
    have h2 :
        ∑ j ∈ range (k + 1), (Nat.choose k j : R) • ((D R)^[j] f * D R ((D R)^[k - j] g)) =
        ∑ j ∈ range (k + 1), (Nat.choose k j : R) • ((D R)^[j] f * (D R)^[k + 1 - j] g) := by
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [show k + 1 - j = (k - j) + 1 by omega, Function.iterate_succ_apply']
    rw [h1, h2]
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hrange : range (k + 1) = insert 0 (Icc 1 k) := by
      ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
    have hrange2 : range (k + 2) = insert 0 (insert (k + 1) (Icc 1 k)) := by
      ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hIcc, sum_insert (by simp), hrange, sum_insert (by simp),
      hrange2, sum_insert (by simp), sum_insert (by simp)]
    simp only [Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, one_smul, Nat.choose_zero_right,
      Nat.sub_zero, Nat.sub_self, Function.iterate_zero_apply]
    have hmid :
        ∑ j ∈ Icc 1 k, (Nat.choose k (j - 1) : R) • ((D R)^[j] f * (D R)^[k + 1 - j] g) +
        ∑ j ∈ Icc 1 k, (Nat.choose k j : R) • ((D R)^[j] f * (D R)^[k + 1 - j] g) =
        ∑ j ∈ Icc 1 k, (Nat.choose (k + 1) j : R) • ((D R)^[j] f * (D R)^[k + 1 - j] g) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_Icc] at hj
      rw [← add_smul, ← Nat.cast_add]
      congr 2
      cases j with
      | zero => omega
      | succ j' => exact (Nat.choose_succ_succ k j').symm
    rw [← hmid]
    abel

private lemma D_iter_prime_mul {p : ℕ} (hp : Nat.Prime p) (f g : (ZMod p)[X]) :
    (D (ZMod p))^[p] (f * g) = (D (ZMod p))^[p] f * g + f * (D (ZMod p))^[p] g := by
  rw [D_iter_mul]
  have hrange : range (p + 1) = insert 0 (insert p (Ioo 0 p)) := by
    ext x; simp only [mem_range, mem_insert, mem_Ioo]; have := hp.pos; omega
  rw [hrange, sum_insert (by simp [hp.ne_zero.symm]), sum_insert (by simp)]
  have hmid : ∑ j ∈ Ioo 0 p, (Nat.choose p j : ZMod p) •
      ((D (ZMod p))^[j] f * (D (ZMod p))^[p - j] g) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [mem_Ioo] at hj
    have hdvd : p ∣ Nat.choose p j := Nat.Prime.dvd_choose_self hp hj.1.ne' hj.2
    rw [(ZMod.natCast_eq_zero_iff (Nat.choose p j) p).mpr hdvd, zero_smul]
  rw [hmid, add_zero]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul,
    Nat.sub_zero, Nat.sub_self, Function.iterate_zero_apply, add_comm]

private lemma D_iter_C {R : Type*} [CommRing R] {k : ℕ} (hk : 0 < k) (c : R) :
    (D R)^[k] (C c) = 0 := by
  cases k with
  | zero => omega
  | succ m =>
    rw [Function.iterate_succ_apply, D_C]
    clear hk
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma D_iter_prime_eq_mul_derivative {p : ℕ} (hp : Nat.Prime p) (f : (ZMod p)[X]) :
    (D (ZMod p))^[p] f = (D (ZMod p))^[p] X * derivative f := by
  have hXpow : ∀ n : ℕ, (D (ZMod p))^[p] (X ^ n) = (D (ZMod p))^[p] X * derivative (X ^ n) := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, show (1 : (ZMod p)[X]) = C 1 from rfl, D_iter_C hp.pos, derivative_C,
        mul_zero]
    | succ n ih =>
      rw [pow_succ, D_iter_prime_mul hp, ih, derivative_mul, derivative_X, mul_one]
      ring
  induction f using Polynomial.induction_on' with
  | add f g ihf ihg =>
    rw [D_iter_add, derivative_add, mul_add, ihf, ihg]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, D_iter_prime_mul hp, D_iter_C hp.pos, zero_mul, zero_add,
      hXpow n, derivative_mul, derivative_C, zero_mul, zero_add]
    ring

private lemma one_add_X_sq_pow_dvd_D_iter_X {R : Type*} [CommRing R] :
    ∀ k : ℕ, 1 ≤ k → (1 + X ^ 2 : R[X]) ^ (k + 1) ∣ (D R)^[k] X
  | 0, hk => by omega
  | 1, _ => by rw [Function.iterate_one, D_X]
  | k + 2, _ => by
    obtain ⟨q, hq⟩ := one_add_X_sq_pow_dvd_D_iter_X (R := R) (k + 1) (by omega)
    rw [Function.iterate_succ_apply', hq, D_mul, D_pow, Nat.add_sub_cancel, D_one_add_X_sq, D_apply]
    refine ⟨((k + 2 : ℕ) : R[X]) * (2 * X) * q + (1 + X ^ 2) * derivative q, ?_⟩
    ring

private lemma natDegree_D_le {R : Type*} [CommRing R] (f : R[X]) :
    (D R f).natDegree ≤ f.natDegree + 3 := by
  rw [D_apply]
  have h1 : ((1 + X ^ 2 : R[X]) ^ 2).natDegree ≤ 4 := by
    calc ((1 + X ^ 2 : R[X]) ^ 2).natDegree
        ≤ 2 * (1 + X ^ 2 : R[X]).natDegree := natDegree_pow_le
      _ ≤ 2 * 2 := by
        gcongr
        calc (1 + X ^ 2 : R[X]).natDegree
            ≤ max (1 : R[X]).natDegree (X ^ 2 : R[X]).natDegree := natDegree_add_le _ _
          _ ≤ max 0 2 := max_le_max (by simp) (natDegree_X_pow_le 2)
          _ = 2 := by norm_num
      _ = 4 := by norm_num
  by_cases hd : derivative f = 0
  · rw [hd, mul_zero, natDegree_zero]; omega
  · have h2 : (derivative f).natDegree ≤ f.natDegree - 1 := natDegree_derivative_le f
    have hpos : 1 ≤ f.natDegree := by
      by_contra h0
      push_neg at h0
      have hf : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
      rw [hf, derivative_C] at hd
      exact hd rfl
    calc ((1 + X ^ 2 : R[X]) ^ 2 * derivative f).natDegree
        ≤ ((1 + X ^ 2 : R[X]) ^ 2).natDegree + (derivative f).natDegree := natDegree_mul_le
      _ ≤ 4 + (f.natDegree - 1) := add_le_add h1 h2
      _ = f.natDegree + 3 := by omega

private lemma natDegree_D_iter_X_le {R : Type*} [CommRing R] :
    ∀ k : ℕ, ((D R)^[k] X).natDegree ≤ 3 * k + 1
  | 0 => by
    rw [Function.iterate_zero_apply]
    exact le_trans (natDegree_X_le (R := R)) (by omega)
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    calc (D R ((D R)^[k] X)).natDegree
        ≤ ((D R)^[k] X).natDegree + 3 := natDegree_D_le _
      _ ≤ 3 * k + 1 + 3 := by linarith [natDegree_D_iter_X_le (R := R) k]
      _ = 3 * (k + 1) + 1 := by omega

private def IsEvenPoly {R : Type*} [CommRing R] (f : R[X]) : Prop :=
  ∀ i : ℕ, Odd i → f.coeff i = 0

private def IsOddPoly {R : Type*} [CommRing R] (f : R[X]) : Prop :=
  ∀ i : ℕ, Even i → f.coeff i = 0

private lemma D_even_of_odd {R : Type*} [CommRing R] {f : R[X]} (hf : IsOddPoly f) :
    IsEvenPoly (D R f) := by
  have h1 : (1 + X ^ 2 : R[X]) ^ 2 = 1 + 2 * X ^ 2 + X ^ 4 := by ring
  rw [D_apply, h1]
  intro i hi
  have hderiv : ∀ j, Odd j → (derivative f).coeff j = 0 := by
    intro j hj
    rw [coeff_derivative, hf (j + 1) (hj.add_one), zero_mul]
  rw [add_mul, add_mul, one_mul, coeff_add, coeff_add, hderiv i hi, zero_add]
  have h2 : (2 * X ^ 2 * derivative f).coeff i = 0 := by
    rw [show (2 : R[X]) * X ^ 2 * derivative f = C 2 * (X ^ 2 * derivative f) by
      rw [mul_assoc, map_ofNat], coeff_C_mul, coeff_X_pow_mul']
    split_ifs with h
    · have hodd' : Odd (i - 2) := by rcases hi with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
      rw [hderiv (i - 2) hodd', mul_zero]
    · rw [mul_zero]
  have h4 : (X ^ 4 * derivative f).coeff i = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs with h
    · have hodd' : Odd (i - 4) := by rcases hi with ⟨m, rfl⟩; exact ⟨m - 2, by omega⟩
      exact hderiv (i - 4) hodd'
    · rfl
  rw [h2, h4, zero_add]

private lemma D_odd_of_even {R : Type*} [CommRing R] {f : R[X]} (hf : IsEvenPoly f) :
    IsOddPoly (D R f) := by
  have h1 : (1 + X ^ 2 : R[X]) ^ 2 = 1 + 2 * X ^ 2 + X ^ 4 := by ring
  rw [D_apply, h1]
  intro i hi
  have hderiv : ∀ j, Even j → (derivative f).coeff j = 0 := by
    intro j hj
    rw [coeff_derivative, hf (j + 1) (hj.add_one), zero_mul]
  rw [add_mul, add_mul, one_mul, coeff_add, coeff_add, hderiv i hi, zero_add]
  have h2 : (2 * X ^ 2 * derivative f).coeff i = 0 := by
    rw [show (2 : R[X]) * X ^ 2 * derivative f = C 2 * (X ^ 2 * derivative f) by
      rw [mul_assoc, map_ofNat], coeff_C_mul, coeff_X_pow_mul']
    split_ifs with h
    · have heven' : Even (i - 2) := by rcases hi with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
      rw [hderiv (i - 2) heven', mul_zero]
    · rw [mul_zero]
  have h4 : (X ^ 4 * derivative f).coeff i = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs with h
    · have heven' : Even (i - 4) := by rcases hi with ⟨m, rfl⟩; exact ⟨m - 2, by omega⟩
      exact hderiv (i - 4) heven'
    · rfl
  rw [h2, h4, zero_add]

private lemma D_iter_X_parity {R : Type*} [CommRing R] :
    ∀ k : ℕ, (Even k → IsOddPoly ((D R)^[k] X)) ∧ (Odd k → IsEvenPoly ((D R)^[k] X))
  | 0 => ⟨fun _ i hi => by
      rw [Function.iterate_zero_apply, coeff_X]
      split_ifs with h
      · subst h; rcases hi with ⟨m, hm⟩; omega
      · rfl,
    fun h => by rcases h with ⟨m, hm⟩; omega⟩
  | k + 1 => by
    obtain ⟨he, ho⟩ := D_iter_X_parity (R := R) k
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · rw [Function.iterate_succ_apply']
      exact D_odd_of_even (ho (by rcases hk with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩))
    · rw [Function.iterate_succ_apply']
      exact D_even_of_odd (he (by rcases hk with ⟨m, hm⟩; exact ⟨m, by omega⟩))

private lemma D_iter_prime_char_p {p : ℕ} (hp : Nat.Prime p) (hodd : p ≠ 2) :
    ∃ a : ZMod p, ∀ f : (ZMod p)[X],
      (D (ZMod p))^[p] f = C a * (1 + X ^ 2) ^ p * D (ZMod p) f := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_odd : Odd p := hp.odd_of_ne_two hodd
  have h1X2_ne : (1 + X ^ 2 : (ZMod p)[X]) ≠ 0 := by
    intro h
    have := congrArg (fun P => P.coeff 0) h
    simp at this
  have h1X2_deg : (1 + X ^ 2 : (ZMod p)[X]).natDegree = 2 := by
    have h2 : (X ^ 2 : (ZMod p)[X]).natDegree = 2 := natDegree_X_pow 2
    have h1 : (1 : (ZMod p)[X]).natDegree = 0 := natDegree_one
    rw [add_comm, natDegree_add_eq_left_of_natDegree_lt (by omega), h2]
  have h1X2_sq_deg : ((1 + X ^ 2 : (ZMod p)[X]) ^ 2).natDegree = 4 := by
    rw [natDegree_pow, h1X2_deg]
  obtain ⟨r, hr⟩ := one_add_X_sq_pow_dvd_D_iter_X (R := ZMod p) p hp.pos
  set q : (ZMod p)[X] := (1 + X ^ 2) ^ (p - 1) * r with hq_def
  have hDpX : (D (ZMod p))^[p] X = (1 + X ^ 2) ^ 2 * q := by
    rw [hr, hq_def, ← mul_assoc, ← pow_add, show 2 + (p - 1) = p + 1 by omega]
  have hcomm : D (ZMod p) ((D (ZMod p))^[p] X) = (D (ZMod p))^[p] (D (ZMod p) X) := by
    rw [← Function.iterate_succ_apply' (D (ZMod p)) p X,
      Function.iterate_succ_apply (D (ZMod p)) p X]
  have hderiv_sq : derivative ((1 + X ^ 2 : (ZMod p)[X]) ^ 2) = 4 * X * (1 + X ^ 2) := by
    simp only [derivative_pow, derivative_add, derivative_one, zero_add, derivative_X,
      mul_one, Nat.cast_ofNat, map_ofNat]
    ring
  have hlhs : D (ZMod p) ((D (ZMod p))^[p] X) =
      (1 + X ^ 2) ^ 2 * (4 * X * (1 + X ^ 2) * q + (1 + X ^ 2) ^ 2 * derivative q) := by
    rw [hDpX, D_apply, derivative_mul, hderiv_sq]
  have hrhs : (D (ZMod p))^[p] (D (ZMod p) X) =
      (1 + X ^ 2) ^ 2 * (4 * X * (1 + X ^ 2) * q) := by
    rw [D_X, D_iter_prime_eq_mul_derivative hp, hDpX, hderiv_sq]
    ring
  have hdq : derivative q = 0 := by
    have h0 : (1 + X ^ 2 : (ZMod p)[X]) ^ 4 * derivative q = 0 := by
      have := hcomm
      rw [hlhs, hrhs] at this
      linear_combination this
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 4 h1X2_ne)
  have hq_coeff : ∀ i : ℕ, ¬ p ∣ i → q.coeff i = 0 := by
    intro i hi
    cases i with
    | zero => exact absurd (dvd_zero p) hi
    | succ j =>
      have h := congrArg (fun P => P.coeff j) hdq
      rw [coeff_derivative, coeff_zero] at h
      have hne : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
        rwa [Ne, ZMod.natCast_eq_zero_iff]
      push_cast at hne
      exact (mul_eq_zero.mp h).resolve_right hne
  have hq_deg : q.natDegree ≤ 3 * p - 3 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have h1 := natDegree_D_iter_X_le (R := ZMod p) p
      rw [hDpX, natDegree_mul (pow_ne_zero 2 h1X2_ne) hq0, h1X2_sq_deg] at h1
      omega
  have hDpX_even : IsEvenPoly ((D (ZMod p))^[p] X) := (D_iter_X_parity p).2 hp_odd
  have hq_even : IsEvenPoly q := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have h0 := hDpX_even i hi
      rw [hDpX, show (1 + X ^ 2 : (ZMod p)[X]) ^ 2 = 1 + 2 * X ^ 2 + X ^ 4 by ring,
        add_mul, add_mul, one_mul, coeff_add, coeff_add] at h0
      have hc2 : (2 * X ^ 2 * q).coeff i = 0 := by
        rw [show (2 : (ZMod p)[X]) * X ^ 2 * q = C 2 * (X ^ 2 * q) by rw [mul_assoc, map_ofNat],
          coeff_C_mul, coeff_X_pow_mul']
        split_ifs with h
        · have hodd' : Odd (i - 2) := by rcases hi with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
          rw [ih (i - 2) (by omega) hodd', mul_zero]
        · rw [mul_zero]
      have hc4 : (X ^ 4 * q).coeff i = 0 := by
        rw [coeff_X_pow_mul']
        split_ifs with h
        · have hodd' : Odd (i - 4) := by rcases hi with ⟨m, rfl⟩; exact ⟨m - 2, by omega⟩
          exact ih (i - 4) (by omega) hodd'
        · rfl
      rw [hc2, hc4, add_zero, add_zero] at h0
      exact h0
  set a0 : ZMod p := q.coeff 0 with ha0_def
  set a2p : ZMod p := q.coeff (2 * p) with ha2p_def
  have hq_form : q = C a0 + C a2p * X ^ (2 * p) := by
    ext i
    rw [coeff_add, coeff_C, coeff_C_mul_X_pow]
    by_cases h0 : i = 0
    · subst h0; simp [hp.ne_zero, ha0_def]
    · by_cases h2p : i = 2 * p
      · subst h2p; simp [hp.ne_zero, ha2p_def]
      · simp only [if_neg h0, if_neg h2p, add_zero]
        by_cases hle : i ≤ q.natDegree
        · by_cases hpi : p ∣ i
          · obtain ⟨t, rfl⟩ := hpi
            have ht_le : t ≤ 2 := by
              have hpt : p * t ≤ 3 * p - 3 := le_trans hle hq_deg
              by_contra hgt
              push_neg at hgt
              have : 3 * p ≤ p * t := by nlinarith
              omega
            have ht0 : t ≠ 0 := fun h => h0 (by simp [h])
            have ht2 : t ≠ 2 := fun h => h2p (by rw [h]; ring)
            have ht : t = 1 := by omega
            subst ht
            rw [mul_one]
            exact hq_even p hp_odd
          · exact hq_coeff i hpi
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hdvd_q : (1 + X ^ 2 : (ZMod p)[X]) ∣ q := by
    rw [hq_def]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) r
  have hfrob : (1 + X ^ 2 : (ZMod p)[X]) ^ p = 1 + X ^ (2 * p) := by
    rw [add_pow_char, one_pow, ← pow_mul]
  have hcoeff_eq : a0 = a2p := by
    have hsub : (1 + X ^ 2 : (ZMod p)[X]) ∣ C (a0 - a2p) := by
      have heq : C (a0 - a2p) = q - C a2p * (1 + X ^ 2) ^ p := by
        rw [hq_form, hfrob, map_sub]; ring
      rw [heq]
      exact dvd_sub hdvd_q (dvd_mul_of_dvd_right (dvd_pow_self _ hp.ne_zero) _)
    by_contra hne
    have hne' : a0 - a2p ≠ 0 := sub_ne_zero.mpr hne
    have hdeg := Polynomial.natDegree_le_of_dvd hsub (C_ne_zero.mpr hne')
    rw [h1X2_deg, natDegree_C] at hdeg
    omega
  refine ⟨a0, fun f => ?_⟩
  have hq_final : q = C a0 * (1 + X ^ 2) ^ p := by
    rw [hq_form, ← hcoeff_eq, hfrob]
    ring
  rw [D_iter_prime_eq_mul_derivative hp, hDpX, hq_final, D_apply]
  ring

/-! ### Section 4: Lifting modulo `p^e` for odd primes `p` -/

private lemma end_binomial_lift {Q : Type*} [AddCommGroup Q] [Module ℤ Q]
    (L : Module.End ℤ Q) {p e M φ : ℕ} {lam : ℤ}
    (hp : Nat.Prime p) (he : 1 ≤ e) (hM : M = p ^ (e - 1))
    (hP0 : ∀ x : Q, ((p ^ e : ℕ) : ℤ) • x = 0)
    (hstep : ∀ x : Q, ∃ y : Q, (L ^ φ - lam • (1 : Module.End ℤ Q)) (L x) = (p : ℤ) • y) :
    ∀ x : Q, (L ^ (M * φ)) ((L ^ M) x) = (lam ^ M) • (L ^ M) x := by
  let S : Module.End ℤ Q := L ^ φ - lam • (1 : Module.End ℤ Q)
  have hS_comm_L : Commute S L := by
    show S * L = L * S
    simp only [S, sub_mul, mul_sub, ← pow_succ, ← pow_succ', smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one]
  have hS_pow_L_pow : ∀ r : ℕ, ∀ x : Q,
      ∃ y : Q, (S ^ r) ((L ^ r) x) = ((p : ℤ) ^ r) • y := by
    intro r
    induction r with
    | zero => intro x; exact ⟨x, by simp⟩
    | succ r ih =>
      intro x
      rw [pow_succ' S r, pow_succ' L r, Module.End.mul_apply, Module.End.mul_apply]
      have hmove : (S ^ r) (L ((L ^ r) x)) = L ((S ^ r) ((L ^ r) x)) :=
        congrArg (fun f => f ((L ^ r) x)) (hS_comm_L.pow_left r)
      rw [hmove]
      obtain ⟨y, hy⟩ := ih x
      rw [hy, map_zsmul, map_zsmul]
      obtain ⟨z, hz⟩ := hstep y
      exact ⟨z, by rw [hz, smul_smul, pow_succ]⟩
  intro x
  have hdecomp : L ^ φ = S + lam • (1 : Module.End ℤ Q) := by simp [S]
  have hcomm_Slam : Commute S (lam • (1 : Module.End ℤ Q)) := by
    show S * (lam • (1 : Module.End ℤ Q)) = (lam • (1 : Module.End ℤ Q)) * S
    ext z; simp [Module.End.mul_apply]
  have hpow : L ^ (M * φ) = (S + lam • (1 : Module.End ℤ Q)) ^ M := by
    rw [mul_comm, pow_mul, hdecomp]
  rw [hpow, hcomm_Slam.add_pow, LinearMap.sum_apply]
  have hM_mem : 0 ∈ range (M + 1) := mem_range.mpr (Nat.succ_pos M)
  rw [← add_sum_erase _ _ hM_mem]
  have h0_term :
      ((S ^ 0 * (lam • (1 : Module.End ℤ Q)) ^ (M - 0) * (M.choose 0 : Module.End ℤ Q)) ((L ^ M) x)) =
      (lam ^ M) • (L ^ M) x := by
    rw [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      smul_pow, one_pow]
    rfl
  rw [h0_term]
  have hrest : ∑ j ∈ (range (M + 1)).erase 0,
      (S ^ j * (lam • (1 : Module.End ℤ Q)) ^ (M - j) * (M.choose j : Module.End ℤ Q)) ((L ^ M) x) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [mem_erase, mem_range] at hj
    have hj1 : 1 ≤ j := by omega
    have hj2 : j ≤ M := by omega
    have hmove : (L ^ M) x = (L ^ j) ((L ^ (M - j)) x) := by
      rw [← Module.End.mul_apply, ← pow_add, Nat.add_sub_of_le hj2]
    have hterm :
        (S ^ j * (lam • (1 : Module.End ℤ Q)) ^ (M - j) * (M.choose j : Module.End ℤ Q)) ((L ^ M) x) =
        ((M.choose j : ℤ) * lam ^ (M - j)) • (S ^ j) ((L ^ j) ((L ^ (M - j)) x)) := by
      rw [hmove, Module.End.mul_apply, Module.End.mul_apply, Module.End.natCast_apply,
        smul_pow, one_pow]
      change (S ^ j) (lam ^ (M - j) • (M.choose j • (L ^ j) ((L ^ (M - j)) x))) = _
      rw [map_zsmul, map_nsmul, ← natCast_zsmul, smul_smul, mul_comm]
    rw [hterm]
    obtain ⟨y, hy⟩ := hS_pow_L_pow j ((L ^ (M - j)) x)
    rw [hy, smul_smul]
    have hdvd : ((p ^ e : ℕ) : ℤ) ∣ (M.choose j : ℤ) * lam ^ (M - j) * (p : ℤ) ^ j := by
      have hnat : p ^ e ∣ M.choose j * p ^ j := by
        rw [hM]; exact pow_dvd_choose_mul_pow hp he hj1 (hM ▸ hj2)
      have hint : ((p ^ e : ℕ) : ℤ) ∣ (M.choose j : ℤ) * (p : ℤ) ^ j := by exact_mod_cast hnat
      rw [mul_assoc, mul_comm (lam ^ (M - j)), ← mul_assoc]
      exact dvd_mul_of_dvd_left hint _
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, mul_comm ((p ^ e : ℕ) : ℤ) t, mul_smul, hP0]
    exact zsmul_zero t
  rw [hrest, add_zero]

private lemma period_odd_prime_pow {p e : ℕ} (hp : Nat.Prime p) (hodd : p ≠ 2) (he : 1 ≤ e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      a (n + (Nat.totient (p ^ e)) ^ 2) ≡ a n [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  haveI : Fact p.Prime := ⟨hp⟩
  set P := p ^ e with hP_def
  set M := p ^ (e - 1) with hM_def
  set φ := Nat.totient P with hφ_def
  have hφ_eq : φ = M * (p - 1) := by
    rw [hφ_def, hP_def, Nat.totient_prime_pow hp (by omega), mul_comm]
  -- Since P = p^e is odd, 3 + P = 2 * m₀ is even and 3 ≡ 2 * m₀ [MOD P]!
  have hP_odd : Odd P := (hp.odd_of_ne_two hodd).pow
  set m₀ : ℕ := (3 + P) / 2 with hm0_def
  have h2m0 : 2 * m₀ = 3 + P := by
    rcases hP_odd with ⟨t, ht⟩
    rw [hm0_def, ht]; omega
  have hA3_mod : ∀ n : ℕ, a n ≡ A n (2 * m₀) [ZMOD (P : ℤ)] := by
    intro n
    exact A_modEq_of_modEq n 3 (2 * m₀) (by rw [h2m0]; change 3 % P = (3 + P) % P; simp)
  set U : ℤ[X] := (1 + X ^ 2) ^ P - 1 with hU_def
  set I : Ideal ℤ[X] := Ideal.span {((P : ℤ) : ℤ[X]), U} with hI_def
  let Q := ℤ[X] ⧸ I
  let mk : ℤ[X] →+* Q := Ideal.Quotient.mk I
  have hD_U : D ℤ U = ((P : ℤ) : ℤ[X]) * (2 * X * (1 + X ^ 2) ^ (P + 1)) := by
    rw [hU_def, map_sub, D_pow, show D ℤ (1 : ℤ[X]) = 0 from D_C 1, sub_zero, D_one_add_X_sq]
    have hP1 : P - 1 + 2 = P + 1 := by
      have : 1 ≤ P := Nat.one_le_pow _ _ hp.pos
      omega
    calc ((P : ℤ[X]) * (1 + X ^ 2) ^ (P - 1)) * (2 * X * (1 + X ^ 2) ^ 2)
        = (P : ℤ[X]) * (2 * X * ((1 + X ^ 2) ^ (P - 1) * (1 + X ^ 2) ^ 2)) := by ring
      _ = ((P : ℤ) : ℤ[X]) * (2 * X * (1 + X ^ 2) ^ (P + 1)) := by rw [← pow_add, hP1]; simp
  have hD_mem_I : ∀ f ∈ I, D ℤ f ∈ I := by
    intro f hf
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy => by rw [map_add]; exact I.add_mem hx hy)
      (fun r x hx_mem hx => ?_) hf
    · intro g hg
      rcases hg with rfl | rfl
      · have h0 : D ℤ ((P : ℤ) : ℤ[X]) = 0 := by
          rw [show ((P : ℤ) : ℤ[X]) = C (P : ℤ) by simp, D_C]
        rw [h0]; exact I.zero_mem
      · rw [hD_U]
        exact I.mul_mem_right _ (Ideal.subset_span (Set.mem_insert _ _))
    · rw [smul_eq_mul, D_mul]
      exact I.add_mem (I.mul_mem_left _ hx_mem) (I.mul_mem_left _ hx)
  let I_sub : Submodule ℤ ℤ[X] := I.restrictScalars ℤ
  have hD_sub : ∀ f ∈ I_sub, D ℤ f ∈ I_sub := hD_mem_I
  let Dbar : Module.End ℤ Q := Submodule.mapQ I_sub I_sub (D ℤ) hD_sub
  have hDbar_mk : ∀ f : ℤ[X], Dbar (mk f) = mk (D ℤ f) := fun _ => rfl
  have hDbar_pow_mk : ∀ (k : ℕ) (f : ℤ[X]), (Dbar ^ k) (mk f) = mk ((D ℤ)^[k] f) := by
    intro k
    induction k with
    | zero => intro f; rfl
    | succ k ih =>
      intro f
      rw [pow_succ', Module.End.mul_apply, ih, hDbar_mk, Function.iterate_succ_apply']
  have hP_smul_zero : ∀ x : Q, (P : ℤ) • x = 0 := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [show (P : ℤ) • mk f = mk (((P : ℤ) : ℤ[X]) * f) by simp [zsmul_eq_mul]]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (I.mul_mem_right f (Ideal.subset_span (Set.mem_insert _ _)))
  have heval_of_mk_eq : ∀ f g : ℤ[X], mk f = mk g → f.eval 0 ≡ g.eval 0 [ZMOD (P : ℤ)] := by
    intro f g hfg
    have hmem : f - g ∈ I := Ideal.Quotient.eq.mp hfg
    rw [Int.modEq_iff_dvd]
    have hdvd : (P : ℤ) ∣ (f - g).eval 0 := by
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy => by rw [eval_add]; exact dvd_add hx hy)
        (fun r x _ hx => by rw [smul_eq_mul, eval_mul]; exact dvd_mul_of_dvd_right hx _) hmem
      intro h hh
      rcases hh with rfl | rfl
      · simp
      · simp [hU_def]
    rw [eval_sub] at hdvd
    simpa [Int.dvd_neg] using hdvd.neg_right
  let u : Q := mk ((1 + X ^ 2) ^ p)
  have hu_pow : u ^ M = 1 := by
    change mk ((1 + X ^ 2) ^ p) ^ M = mk 1
    rw [← map_pow, ← pow_mul, show p * M = P by rw [hM_def, hP_def, ← pow_succ', Nat.sub_add_cancel he]]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hDbar_u_mul : ∀ x : Q, ∃ y : Q, Dbar (u * x) - u * Dbar x = (p : ℤ) • y := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change ∃ y : Q, Dbar (mk ((1 + X ^ 2) ^ p * f)) - mk ((1 + X ^ 2) ^ p) * Dbar (mk f) = (p : ℤ) • y
    rw [hDbar_mk, hDbar_mk, ← map_mul, ← map_sub, D_mul, add_sub_cancel_right, D_pow]
    refine ⟨mk ((1 + X ^ 2) ^ (p - 1) * D ℤ (1 + X ^ 2) * f), ?_⟩
    rw [zsmul_eq_mul]
    simp [mul_assoc]
  obtain ⟨cp, hcp⟩ := D_iter_prime_char_p hp hodd
  by_cases hcp0 : cp = 0
  · have hstep_p : ∀ x : Q, ∃ y : Q, (Dbar ^ p) x = (p : ℤ) • y := by
      intro x
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [hDbar_pow_mk]
      have h0 : ((D ℤ)^[p] f).map (Int.castRingHom (ZMod p)) = 0 := by
        rw [D_iter_map, hcp, hcp0, map_zero, zero_mul, zero_mul]
      have hdiv : ∀ i, (p : ℤ) ∣ ((D ℤ)^[p] f).coeff i := by
        intro i
        have hi := congrArg (fun P => P.coeff i) h0
        rw [coeff_map, coeff_zero, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
        exact hi
      let g : ℤ[X] := ∑ i ∈ ((D ℤ)^[p] f).support, monomial i (((D ℤ)^[p] f).coeff i / (p : ℤ))
      have hfg : (D ℤ)^[p] f = ((p : ℤ) : ℤ[X]) * g := by
        ext i
        rw [show ((p : ℤ) : ℤ[X]) = C (p : ℤ) by simp, coeff_C_mul]
        simp only [g, finset_sum_coeff, coeff_monomial]
        by_cases hi : i ∈ ((D ℤ)^[p] f).support
        · rw [sum_eq_single i]
          · simp [Int.mul_ediv_cancel' (hdiv i)]
          · intro j _ hji; simp [hji]
          · intro h; exact absurd hi h
        · rw [notMem_support_iff.mp hi]
          symm
          rw [mul_eq_zero]
          right
          exact sum_eq_zero fun j hj => if_neg fun hji => by subst hji; exact hi hj
      refine ⟨mk g, ?_⟩
      rw [hfg, map_mul, zsmul_eq_mul]
      simp
    have hstep_r : ∀ r : ℕ, ∀ x : Q, ∃ y : Q, (Dbar ^ (r * p)) x = ((p : ℤ) ^ r) • y := by
      intro r
      induction r with
      | zero => intro x; exact ⟨x, by simp⟩
      | succ r ih =>
        intro x
        rw [Nat.succ_mul, add_comm, pow_add, Module.End.mul_apply]
        obtain ⟨y, hy⟩ := ih x
        rw [hy, map_zsmul]
        obtain ⟨z, hz⟩ := hstep_p y
        exact ⟨z, by rw [hz, smul_smul, pow_succ]⟩
    refine ⟨e * p, fun n hn => ?_⟩
    have hzero : ∀ m : ℕ, e * p ≤ 2 * m → A m (2 * m₀) ≡ 0 [ZMOD (P : ℤ)] := by
      intro m hm
      rw [← eval_zero_D_iter_two_mul]
      have hmk0 : mk ((D ℤ)^[2 * m] ((1 + X ^ 2) ^ m₀)) = mk 0 := by
        rw [← hDbar_pow_mk, show 2 * m = e * p + (2 * m - e * p) by omega,
          pow_add, Module.End.mul_apply]
        obtain ⟨y, hy⟩ := hstep_r e ((Dbar ^ (2 * m - e * p)) (mk ((1 + X ^ 2) ^ m₀)))
        rw [hy, show ((p : ℤ) ^ e) = (P : ℤ) by simp [hP_def], hP_smul_zero, map_zero]
      simpa using heval_of_mk_eq _ 0 hmk0
    exact (hA3_mod _).trans ((hzero _ (by omega)).trans ((hzero _ (by omega)).symm.trans (hA3_mod _).symm))
  · set c : ℤ := (cp.val : ℤ) with hc_def
    have hc_cast : (c : ZMod p) = cp := by simp [hc_def]
    have hcop_c : Nat.Coprime c.natAbs p := by
      have hlt : cp.val < p := cp.val_lt
      have hpos : 0 < cp.val := Nat.pos_of_ne_zero (fun h => hcp0 ((ZMod.val_eq_zero cp).mp h))
      have : Nat.Coprime cp.val p := (hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hpos hlt)).symm
      rw [hc_def, Int.natAbs_natCast]
      exact this
    have hbase_p : ∀ x : Q, ∃ y : Q, (Dbar ^ p) x - c • (u * Dbar x) = (p : ℤ) • y := by
      intro x
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [hDbar_pow_mk, hDbar_mk]
      set diff : ℤ[X] := (D ℤ)^[p] f - C c * (1 + X ^ 2) ^ p * D ℤ f
      have h0 : diff.map (Int.castRingHom (ZMod p)) = 0 := by
        simp only [diff, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, map_C, Int.coe_castRingHom,
          hc_cast, D_iter_map, D_map]
        rw [hcp, sub_self]
      have hdiv : ∀ i, (p : ℤ) ∣ diff.coeff i := by
        intro i
        have hi := congrArg (fun P => P.coeff i) h0
        rw [coeff_map, coeff_zero, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
        exact hi
      let g : ℤ[X] := ∑ i ∈ diff.support, monomial i (diff.coeff i / (p : ℤ))
      have hfg : diff = ((p : ℤ) : ℤ[X]) * g := by
        ext i
        rw [show ((p : ℤ) : ℤ[X]) = C (p : ℤ) by simp, coeff_C_mul]
        simp only [g, finset_sum_coeff, coeff_monomial]
        by_cases hi : i ∈ diff.support
        · rw [sum_eq_single i]
          · simp [Int.mul_ediv_cancel' (hdiv i)]
          · intro j _ hji; simp [hji]
          · intro h; exact absurd hi h
        · rw [notMem_support_iff.mp hi]
          symm
          rw [mul_eq_zero]
          right
          exact sum_eq_zero fun j hj => if_neg fun hji => by subst hji; exact hi hj
      refine ⟨mk g, ?_⟩
      have hmk_diff : mk diff = mk ((D ℤ)^[p] f) - c • (u * mk (D ℤ f)) := by
        simp only [diff, map_sub, map_mul, u, zsmul_eq_mul, mul_assoc]
        simp
      rw [← hmk_diff, hfg, map_mul, zsmul_eq_mul]
      simp
    have hDbar_u_pow : ∀ k : ℕ, ∀ x : Q, ∃ y : Q, Dbar (u ^ k * x) - u ^ k * Dbar x = (p : ℤ) • y := by
      intro k
      induction k with
      | zero => intro x; exact ⟨0, by simp⟩
      | succ k ih =>
        intro x
        rw [pow_succ', mul_assoc]
        obtain ⟨y1, hy1⟩ := hDbar_u_mul (u ^ k * x)
        obtain ⟨y2, hy2⟩ := ih x
        refine ⟨y1 + u * y2, ?_⟩
        rw [mul_assoc u (u ^ k) (Dbar x)]
        calc Dbar (u * (u ^ k * x)) - u * (u ^ k * Dbar x)
            = (Dbar (u * (u ^ k * x)) - u * Dbar (u ^ k * x)) +
              u * (Dbar (u ^ k * x) - u ^ k * Dbar x) := by ring
          _ = (p : ℤ) • y1 + u * ((p : ℤ) • y2) := by rw [hy1, hy2]
          _ = (p : ℤ) • (y1 + u * y2) := by rw [smul_add, mul_smul_comm]
    have hDbar_pow_u_pow : ∀ (m k : ℕ) (x : Q),
        ∃ y : Q, (Dbar ^ m) (u ^ k * x) - u ^ k * (Dbar ^ m) x = (p : ℤ) • y := by
      intro m k
      induction m with
      | zero => intro x; exact ⟨0, by simp⟩
      | succ m ih =>
        intro x
        rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        obtain ⟨y1, hy1⟩ := ih x
        obtain ⟨y2, hy2⟩ := hDbar_u_pow k ((Dbar ^ m) x)
        have hstep : Dbar ((Dbar ^ m) (u ^ k * x)) - Dbar (u ^ k * (Dbar ^ m) x) =
            (p : ℤ) • Dbar y1 := by
          rw [← map_sub, hy1, map_zsmul]
        refine ⟨Dbar y1 + y2, ?_⟩
        rw [smul_add, ← hstep, ← hy2]
        abel
    have hind_k : ∀ k : ℕ, ∀ x : Q,
        ∃ y : Q, (Dbar ^ (k * (p - 1) + 1)) x - (c ^ k) • (u ^ k * Dbar x) = (p : ℤ) • y := by
      intro k
      induction k with
      | zero => intro x; exact ⟨0, by simp⟩
      | succ k ih =>
        intro x
        have hexp : (k + 1) * (p - 1) + 1 = (k * (p - 1) + 1) + (p - 1) := by ring
        rw [hexp, add_comm (k * (p - 1) + 1), pow_add, Module.End.mul_apply]
        obtain ⟨y1, hy1⟩ := ih x
        have h1 : (Dbar ^ (p - 1)) ((Dbar ^ (k * (p - 1) + 1)) x) -
            (c ^ k) • (Dbar ^ (p - 1)) (u ^ k * Dbar x) = (p : ℤ) • (Dbar ^ (p - 1)) y1 := by
          rw [← map_zsmul, ← map_sub, hy1, map_zsmul]
        obtain ⟨y2, hy2⟩ := hDbar_pow_u_pow (p - 1) k (Dbar x)
        have hp1 : (p - 1) + 1 = p := by have := hp.two_le; omega
        have hDp : (Dbar ^ (p - 1)) (Dbar x) = (Dbar ^ p) x := by
          rw [← Module.End.mul_apply, ← pow_succ, hp1]
        obtain ⟨y3, hy3⟩ := hbase_p x
        refine ⟨(Dbar ^ (p - 1)) y1 + (c ^ k) • y2 + (c ^ k) • (u ^ k * y3), ?_⟩
        have hcomb : (Dbar ^ (p - 1)) ((Dbar ^ (k * (p - 1) + 1)) x) -
            (c ^ (k + 1)) • (u ^ (k + 1) * Dbar x) =
            ((Dbar ^ (p - 1)) ((Dbar ^ (k * (p - 1) + 1)) x) -
              (c ^ k) • (Dbar ^ (p - 1)) (u ^ k * Dbar x)) +
            (c ^ k) • ((Dbar ^ (p - 1)) (u ^ k * Dbar x) - u ^ k * (Dbar ^ (p - 1)) (Dbar x)) +
            (c ^ k) • (u ^ k * ((Dbar ^ p) x - c • (u * Dbar x))) := by
          rw [hDp, pow_succ c k, pow_succ u k, mul_sub, mul_smul_comm, smul_sub, smul_sub,
            smul_smul, mul_assoc (u ^ k)]
          abel
        rw [hcomb, h1, hy2, hy3, smul_add, smul_add, smul_comm (c ^ k) (p : ℤ),
          mul_smul_comm, smul_comm (c ^ k) (p : ℤ)]
    set lam : ℤ := c ^ M with hlam_def
    have hS_Dbar : ∀ x : Q, ∃ y : Q, (Dbar ^ φ - lam • (1 : Module.End ℤ Q)) (Dbar x) = (p : ℤ) • y := by
      intro x
      obtain ⟨y, hy⟩ := hind_k M x
      refine ⟨y, ?_⟩
      have h1 : (Dbar ^ (M * (p - 1) + 1)) x = (Dbar ^ φ) (Dbar x) := by
        rw [← hφ_eq, pow_succ, Module.End.mul_apply]
      rw [h1, hu_pow, one_mul, ← hlam_def] at hy
      simpa using hy
    have hDbar_M_phi : ∀ x : Q, (Dbar ^ (M * φ)) ((Dbar ^ M) x) = (lam ^ M) • (Dbar ^ M) x :=
      end_binomial_lift Dbar hp he hM_def hP_smul_zero hS_Dbar
    have hDbar_pow_iter : ∀ r : ℕ, ∀ x : Q,
        (Dbar ^ (r * (M * φ))) ((Dbar ^ M) x) = ((lam ^ M) ^ r) • (Dbar ^ M) x := by
      intro r
      induction r with
      | zero => intro x; simp
      | succ r ih =>
        intro x
        rw [Nat.succ_mul, add_comm, pow_add, Module.End.mul_apply, ih, map_zsmul,
          hDbar_M_phi, smul_smul, pow_succ]
    have heuler : (lam ^ M) ^ (p - 1) ≡ 1 [ZMOD (P : ℤ)] := by
      have h1 : (lam ^ M) ^ (p - 1) = c ^ (M * φ) := by
        rw [hlam_def, ← pow_mul, ← pow_mul, hφ_eq]
      rw [h1, mul_comm, pow_mul]
      have hcop_P : Nat.Coprime c.natAbs P := hcop_c.pow_right e
      have hbase : c ^ φ ≡ 1 [ZMOD (P : ℤ)] := by
        have hc_nonneg : 0 ≤ c := Int.natCast_nonneg cp.val
        have hnat : (c.natAbs) ^ φ ≡ 1 [MOD P] := Nat.ModEq.pow_totient hcop_P
        have hint : ((c.natAbs : ℤ) ^ φ) ≡ (1 : ℤ) [ZMOD (P : ℤ)] := by exact_mod_cast hnat
        simpa [Int.natAbs_of_nonneg hc_nonneg] using hint
      simpa using hbase.pow M
    have hDbar_phi_sq : ∀ x : Q, (Dbar ^ (φ ^ 2)) ((Dbar ^ M) x) = (Dbar ^ M) x := by
      intro x
      have hsq : φ ^ 2 = (p - 1) * (M * φ) := by rw [sq, hφ_eq]; ring
      rw [hsq, hDbar_pow_iter]
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp heuler.symm
      have heq : (lam ^ M) ^ (p - 1) = 1 + (P : ℤ) * t := by linarith
      rw [heq, add_smul, one_smul, mul_comm (P : ℤ) t, mul_smul, hP_smul_zero, zsmul_zero, add_zero]
    refine ⟨M, fun n hn => ?_⟩
    have hmain : A (n + φ ^ 2) (2 * m₀) ≡ A n (2 * m₀) [ZMOD (P : ℤ)] := by
      rw [← eval_zero_D_iter_two_mul, ← eval_zero_D_iter_two_mul]
      apply heval_of_mk_eq
      rw [← hDbar_pow_mk, ← hDbar_pow_mk]
      have h2n : 2 * n = M + (2 * n - M) := by omega
      have h2n' : 2 * (n + φ ^ 2) = φ ^ 2 + (φ ^ 2 + (M + (2 * n - M))) := by omega
      rw [h2n', pow_add, pow_add, pow_add, Module.End.mul_apply, Module.End.mul_apply,
        Module.End.mul_apply, hDbar_phi_sq, hDbar_phi_sq, ← Module.End.mul_apply, ← pow_add, ← h2n]
    exact (hA3_mod _).trans (hmain.trans (hA3_mod _).symm)

/-! ### Section 5: Chinese Remainder Theorem assembly -/

private lemma period_mul_step {m d : ℕ} {N : ℕ}
    (h : ∀ n : ℕ, N ≤ n → a (n + d) ≡ a n [ZMOD (m : ℤ)]) (q : ℕ) :
    ∀ n : ℕ, N ≤ n → a (n + d * q) ≡ a n [ZMOD (m : ℤ)] := by
  induction q with
  | zero => intro n _; simp
  | succ q ih =>
    intro n hn
    rw [Nat.mul_succ, ← add_assoc]
    exact (h (n + d * q) (by omega)).trans (ih n hn)

private lemma period_all (k : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      a (n + (Nat.totient k) ^ 2) ≡ a n [ZMOD (k : ℤ)] := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      exact ⟨0, fun n _ => Int.modEq_one⟩
    · set p := k.minFac with hp_def
      have hp : Nat.Prime p := Nat.minFac_prime hk1
      have hpk : p ∣ k := Nat.minFac_dvd k
      set e := padicValNat p k
      haveI : Fact p.Prime := ⟨hp⟩
      have he : 1 ≤ e := one_le_padicValNat_of_dvd hk.ne' hpk
      set u := p ^ e with hu_def
      set v := k / u
      have hu_dvd : u ∣ k := pow_padicValNat_dvd
      have hkuv : k = u * v := (Nat.mul_div_cancel' hu_dvd).symm
      have hv_pos : 0 < v := Nat.div_pos (Nat.le_of_dvd hk hu_dvd) (Nat.pow_pos hp.pos)
      have hcop : Nat.Coprime u v := by
        refine Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr ?_)
        intro hpv
        have : p ^ (e + 1) ∣ k := by
          rw [hkuv, pow_succ]
          exact mul_dvd_mul_left u hpv
        have hle := (padicValNat_dvd_iff_le hk.ne').mp this
        omega
      obtain ⟨Nu, hNu⟩ : ∃ Nu, ∀ n, Nu ≤ n →
          a (n + (Nat.totient u) ^ 2) ≡ a n [ZMOD (u : ℤ)] := by
        by_cases hp2 : p = 2
        · rw [hu_def, hp2]; exact period_two_pow e he
        · exact period_odd_prime_pow hp hp2 he
      have hv_lt : v < k := by
        have hu2 : 2 ≤ u := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        nlinarith
      obtain ⟨Nv, hNv⟩ := ih v hv_lt hv_pos
      have hφ_mul : Nat.totient k = Nat.totient u * Nat.totient v := by
        rw [hkuv, Nat.totient_mul hcop]
      have hdu : (Nat.totient u) ^ 2 ∣ (Nat.totient k) ^ 2 := by
        rw [hφ_mul, mul_pow]; exact dvd_mul_right _ _
      have hdv : (Nat.totient v) ^ 2 ∣ (Nat.totient k) ^ 2 := by
        rw [hφ_mul, mul_pow]; exact dvd_mul_left _ _
      obtain ⟨qu, hqu⟩ := hdu
      obtain ⟨qv, hqv⟩ := hdv
      refine ⟨max Nu Nv, fun n hn => ?_⟩
      have h1 : a (n + (Nat.totient k) ^ 2) ≡ a n [ZMOD (u : ℤ)] := by
        rw [hqu]; exact period_mul_step hNu qu n (le_trans (le_max_left _ _) hn)
      have h2 : a (n + (Nat.totient k) ^ 2) ≡ a n [ZMOD (v : ℤ)] := by
        rw [hqv]; exact period_mul_step hNv qv n (le_trans (le_max_right _ _) hn)
      have hcopZ : ((u : ℤ).natAbs).Coprime ((v : ℤ).natAbs) := by simpa using hcop
      have hmul := (Int.modEq_and_modEq_iff_modEq_mul hcopZ).mp ⟨h1, h2⟩
      simpa [hkuv] using hmul

end OMA.P_oeis_a281184

theorem OMA.solution : type_of% @OMA.S_oeis_a281184.main :=
  OMA.P_oeis_a281184.period_all
