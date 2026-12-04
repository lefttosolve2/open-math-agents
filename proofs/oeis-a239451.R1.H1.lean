import OMAReductions.R_oeis_a239451_R1

/-!
# Proof of `oeis-a239451.R1.H1`

Proves for all `4 < n ≤ 1000` that there exists `1 < k < √n · log n` such that
`pr n + Nat.choose (pr k - 1) ((pr k - 1) / 2)` is prime.

Method:
1. Precomputed balanced binary trees (`depth = 10`) for the first 1000 primes `pr 1..pr 1000`
   (certified via prime-gap verification against `Nat.nth Nat.Prime`), witness indices `k_n`,
   and rational log exponents `a_n` (`e^(a_n/2) < n` via `Real.exp_one_lt_d9` and `4 k_n^2 < n a_n^2`).
2. Central binomial values for all 24 distinct witness indices `k` verified via divide-and-conquer
   factorial products (`Nat.choose_mul_factorial_mul_factorial`).
3. Primality certified for all 942 candidates `< 10^6` via verified trial division, and for all
   54 candidates `≥ 10^6` (including the 965-bit `n = 873, k = 164` witness `6781 + C(970, 485)`)
   via verified CM ECPP (`ecpp_step_prime`, using Mathlib `WeierstrassCurve.Affine.Point` + elementary
   `#E(𝔽_p) ≤ 2p + 1` with zero Hasse bound) and `N - 1` Pocklington (`pock_step_prime`).

Credits:
- Conjecture (OEIS A239451): Zhi-Wei Sun (2014).
- Formal statement: `@JeremyDevs` (`statements/oeis-a239451.lean`).
- Reduction `oeis-a239451.R1`: `@goldjoshua81-dev` (PR `#140044`).
- Mathlib `WeierstrassCurve.Affine`: David Kurniadi Angdinata.
- Witness screen, ECPP/Pocklington formalization & full proof: `@bdolan02`.
-/

namespace OMA.P_oeis_a239451_R1_H1

open OMA.S_oeis_a239451

private def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (n < d * d)
  | fuel + 1, d =>
      if n < d * d then true
      else if n % d == 0 then false
      else noDivFrom n fuel (d + 1)

private def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false else noDivFrom n 1000 2

private lemma noDivFrom_iff (n : ℕ) :
    ∀ fuel d, 2 ≤ d → n < (d + fuel) * (d + fuel) →
      (noDivFrom n fuel d = true ↔ ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hlt
    simp only [add_zero] at hlt
    unfold noDivFrom
    simp only [decide_eq_true_eq, hlt, true_iff]
    intro m hm hsq _
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    omega
  | succ fuel ih =>
    intro d hd hlt
    unfold noDivFrom
    split_ifs with h1 h2
    · simp only [true_iff]
      intro m hm hsq _
      have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · simp only [false_iff, not_forall, not_not]
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
      exact ⟨d, le_rfl, by omega, hdvd⟩
    · have hndvd : ¬ d ∣ n := fun h => by
        have : (n % d == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h)
        exact h2 this
      have hlt' : n < (d + 1 + fuel) * (d + 1 + fuel) := by
        simpa [add_assoc, add_comm, add_left_comm] using hlt
      rw [ih (d + 1) (by omega) hlt']
      constructor
      · intro hall m hm hsq
        rcases eq_or_lt_of_le hm with rfl | hgt
        · exact hndvd
        · exact hall m (by omega) hsq
      · intro hall m hm hsq
        exact hall m (by omega) hsq

private lemma isPrimeFast_iff {n : ℕ} (hn : n < 1000000) : isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  split_ifs with h2
  · simp only [false_iff]
    intro hp; have := hp.two_le; omega
  · rw [noDivFrom_iff n 1000 2 le_rfl (by omega)]
    rw [Nat.prime_def_lt']
    constructor
    · intro hall
      refine ⟨by omega, fun m hm2 hmlt hdvd => ?_⟩
      rcases hdvd with ⟨q, hq⟩
      by_cases hmq : m ≤ q
      · exact hall m hm2 (by nlinarith) ⟨q, hq⟩
      · have hq2 : 2 ≤ q := by
          rcases eq_or_ne q 0 with rfl | h0
          · omega
          · rcases eq_or_ne q 1 with rfl | h1 <;> omega
        exact hall q hq2 (by nlinarith) ⟨m, by linarith⟩
    · rintro ⟨_, hall⟩ m hm2 hsq hdvd
      have hmlt : m < n := by nlinarith
      exact hall m hm2 hmlt hdvd


/-! ### Part 2: Executable `g`-Accumulator Jacobian ECPP Checker & Verified `Nat.Prime` Implication -/

def jacDoubleG (N a : ℕ) (P : ℕ × ℕ × ℕ) (g : ℕ) : (ℕ × ℕ × ℕ) × ℕ :=
  let (X1, Y1, Z1) := P
  let g1 := (g * Y1) % N
  let Y1_2 := (Y1 * Y1) % N
  let S := (4 * X1 * Y1_2) % N
  let Z1_2 := (Z1 * Z1) % N
  let Z1_4 := (Z1_2 * Z1_2) % N
  let M := (3 * (X1 * X1 % N) + a * Z1_4) % N
  let X3 := (M * M + 2 * (N - S)) % N
  let Y1_4 := (Y1_2 * Y1_2) % N
  let Y3 := (M * (S + N - X3) + 8 * (N - Y1_4)) % N
  let Z3 := (2 * Y1 * Z1) % N
  ((X3, Y3, Z3), g1)

def jacAddG (N : ℕ) (P Q : ℕ × ℕ × ℕ) (g : ℕ) : (ℕ × ℕ × ℕ) × ℕ :=
  let (X1, Y1, Z1) := P
  let (X2, Y2, Z2) := Q
  let Z1_2 := (Z1 * Z1) % N
  let Z2_2 := (Z2 * Z2) % N
  let U1 := (X1 * Z2_2) % N
  let U2 := (X2 * Z1_2) % N
  let S1 := (Y1 * (Z2_2 * Z2 % N)) % N
  let S2 := (Y2 * (Z1_2 * Z1 % N)) % N
  let H := (U2 + N - U1) % N
  let g1 := (g * H) % N
  let R := (S2 + N - S1) % N
  let H2 := (H * H) % N
  let H3 := (H * H2) % N
  let U1H2 := (U1 * H2) % N
  let X3 := (R * R + (N - H3) + 2 * (N - U1H2)) % N
  let S1H3 := (S1 * H3) % N
  let Y3 := (R * (U1H2 + N - X3) + (N - S1H3)) % N
  let Z3 := (H * (Z1 * Z2 % N)) % N
  ((X3, Y3, Z3), g1)

def jacMulAux (N a : ℕ) :
    ℕ → ℕ → Option (ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ → ℕ → Option (ℕ × ℕ × ℕ) × ℕ
  | 0, _, R, _, g => (R, g)
  | fuel + 1, k, R, Q, g =>
      if k == 0 then (R, g)
      else
        let (R1, g1) :=
          if k % 2 == 1 then
            match R with
            | none => (some Q, g)
            | some Rp =>
                let (Rn, gn) := jacAddG N Rp Q g
                (some Rn, gn)
          else (R, g)
        let k1 := k / 2
        if k1 == 0 then (R1, g1)
        else
          let (Q1, g2) := jacDoubleG N a Q g1
          jacMulAux N a fuel k1 R1 Q1 g2

def checkECPP (N a b qx qy q fuel : ℕ) : Bool :=
  if N < 5 || q < 3 then false
  else if Nat.gcd 6 N != 1 then false
  else if !(4 * N < (q - 1) * (q - 1)) then false
  else if !(a < N && b < N && qx < N && qy < N) then false
  else
    let a3 := (a * a % N) * a % N
    let b2 := (b * b) % N
    let disc := (4 * a3 + 27 * b2) % N
    if Nat.gcd disc N != 1 then false
    else if (qy * qy) % N != ((qx * qx % N) * qx + a * qx + b) % N then false
    else
      match jacMulAux N a fuel (q - 1) none (qx, qy, 1) 1 with
      | (none, _) => false
      | (some (rx, ry, rz), g) =>
          if Nat.gcd g N != 1 || Nat.gcd rz N != 1 then false
          else
            let rz2 := (rz * rz) % N
            let rz3 := (rz2 * rz) % N
            (rx % N == (qx * rz2) % N) && ((ry + qy * rz3) % N == 0)

noncomputable section ECPP_Soundness

private def shortW {F : Type*} [Field F] (a b : F) : WeierstrassCurve.Affine F :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b }

private lemma shortW_eq_iff {F : Type*} [Field F] (a b x y : F) :
    (shortW a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [shortW]

private lemma shortW_nonsingular {F : Type*} [Field F] {a b x y : F}
    (h2 : (2 : F) ≠ 0) (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (heq : (shortW a b).Equation x y) : (shortW a b).Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨heq, ?_⟩
  rw [shortW_eq_iff] at heq
  by_contra h
  push Not at h
  simp only [shortW, zero_mul, add_zero, sub_zero, mul_zero] at h
  have hy0 : y = 0 := by
    have : 2 * y = 0 := by linear_combination h.2
    exact (mul_eq_zero.mp this).resolve_left h2
  have hcubic : x ^ 3 + a * x + b = 0 := by
    rw [hy0] at heq; linear_combination -heq
  have hderiv : 3 * x ^ 2 + a = 0 := by linear_combination -h.1
  apply hdisc
  linear_combination 27 * (b - x ^ 3 - a * x) * hcubic + (9 * x ^ 4 + 15 * a * x ^ 2 + 4 * a ^ 2) * hderiv

/-- Elementary cardinality bound `#E(𝔽_p) ≤ 2 * p + 1` (NO Hasse bound required!). -/
private lemma shortW_card_le {p : ℕ} [Fact p.Prime] (a b : ZMod p)
    [Fintype (shortW a b).Point] :
    Fintype.card (shortW a b).Point ≤ 2 * p + 1 := by
  classical
  let W := shortW a b
  let : Fintype (WithZero {xy : ZMod p × ZMod p // W.Nonsingular xy.1 xy.2}) :=
    inferInstanceAs (Fintype (Option {xy : ZMod p × ZMod p // W.Nonsingular xy.1 xy.2}))
  have hcard_eq : Fintype.card W.Point =
      Fintype.card {xy : ZMod p × ZMod p // W.Nonsingular xy.1 xy.2} + 1 := by
    rw [Fintype.card_congr W.nonsingularPointEquiv]
    exact Fintype.card_option
  rw [hcard_eq]
  have hsub : Fintype.card {xy : ZMod p × ZMod p // W.Nonsingular xy.1 xy.2} ≤ 2 * p := by
    rw [Fintype.card_subtype]
    have hle1 : (Finset.univ.filter fun xy : ZMod p × ZMod p => W.Nonsingular xy.1 xy.2).card ≤
        (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b).card := by
      apply Finset.card_le_card
      intro xy hxy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      exact (shortW_eq_iff a b xy.1 xy.2).mp hxy.1
    refine le_trans hle1 ?_
    have hprod : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b) =
        Finset.univ.biUnion (fun x : ZMod p =>
          (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b).map
            ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · intro h; exact ⟨x, y, h, rfl⟩
      · rintro ⟨x', y', h, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact h
    rw [hprod]
    calc (Finset.univ.biUnion _).card
        ≤ ∑ x : ZMod p, ((Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b).map _).card :=
          Finset.card_biUnion_le
      _ = ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b).card := by
          simp [Finset.card_map]
      _ ≤ ∑ _x : ZMod p, 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hne : (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b).Nonempty
          · rcases hne with ⟨y0, hy0⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy0
            have hsub2 : (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b) ⊆ {y0, -y0} := by
              intro y hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
              have h0 : (y - y0) * (y + y0) = 0 := by linear_combination hy - hy0
              rcases mul_eq_zero.mp h0 with h1 | h2
              · simp [sub_eq_zero.mp h1]
              · simp [eq_neg_of_add_eq_zero_left h2]
            exact le_trans (Finset.card_le_card hsub2) Finset.card_le_two
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      _ = 2 * p := by simp [ZMod.card, mul_comm]
  omega

private lemma natCast_mod_eq {p N : ℕ} (hpN : p ∣ N) (x : ℕ) :
    ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  have h1 : x % N ≡ x [MOD p] := (Nat.mod_modEq x N).of_dvd hpN
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1

private lemma natCast_sub_N {p N : ℕ} (hpN : p ∣ N) {x : ℕ} (hx : x ≤ N) :
    ((N - x : ℕ) : ZMod p) = -(x : ZMod p) := by
  have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
  rw [Nat.cast_sub hx, hN0, zero_sub]

private lemma gcd_eq_one_cast_ne_zero {p N x : ℕ} [Fact p.Prime] (hpN : p ∣ N) (hg : Nat.gcd x N = 1) :
    (x : ZMod p) ≠ 0 := by
  intro h0
  have hpx : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp h0
  have hp1 : p ∣ 1 := hg ▸ Nat.dvd_gcd hpx hpN
  exact Nat.Prime.not_dvd_one (Fact.out : p.Prime) hp1

/-- Invariant for a Jacobian triple `(X, Y, Z)` representing an affine point `A` on `shortW a b` over `ZMod p`. -/
private def JacRep {p : ℕ} [Fact p.Prime] (a b : ZMod p) (P : ℕ × ℕ × ℕ) (A : (shortW a b).Point) : Prop :=
  let (X, Y, Z) := P
  (Z : ZMod p) ≠ 0 ∧
  ∃ (h : (shortW a b).Nonsingular ((X : ZMod p) / (Z : ZMod p) ^ 2) ((Y : ZMod p) / (Z : ZMod p) ^ 3)),
    A = WeierstrassCurve.Affine.Point.some _ _ h

private lemma jacDoubleG_sound {p N a b : ℕ} [Fact p.Prime]
    (hpN : p ∣ N) (hN : 0 < N)
    (h2 : (2 : ZMod p) ≠ 0)
    {P : ℕ × ℕ × ℕ} {g : ℕ} {A : (shortW (a : ZMod p) (b : ZMod p)).Point}
    (hP : JacRep (a : ZMod p) (b : ZMod p) P A)
    (hg1 : ((jacDoubleG N a P g).2 : ZMod p) ≠ 0) :
    (g : ZMod p) ≠ 0 ∧ JacRep (a : ZMod p) (b : ZMod p) (jacDoubleG N a P g).1 (A + A) := by
  rcases P with ⟨X1, Y1, Z1⟩
  rcases hP with ⟨hZ1, hns1, rfl⟩
  dsimp only [jacDoubleG] at hg1 ⊢
  rw [natCast_mod_eq hpN, Nat.cast_mul] at hg1
  have hg_ne : (g : ZMod p) ≠ 0 := left_ne_zero_of_mul hg1
  have hY1_ne : (Y1 : ZMod p) ≠ 0 := right_ne_zero_of_mul hg1
  refine ⟨hg_ne, ?_⟩
  set x1 : ZMod p := (X1 : ZMod p) / (Z1 : ZMod p) ^ 2
  set y1 : ZMod p := (Y1 : ZMod p) / (Z1 : ZMod p) ^ 3
  have hy1_ne : y1 ≠ (shortW (a : ZMod p) (b : ZMod p)).negY x1 y1 := by
    simp only [WeierstrassCurve.Affine.negY, shortW, zero_mul, sub_zero]
    intro h
    have : (2 : ZMod p) * y1 = 0 := by linear_combination h
    have hy0 : y1 = 0 := (mul_eq_zero.mp this).resolve_left h2
    exact hY1_ne (by
      have : (Y1 : ZMod p) = y1 * (Z1 : ZMod p) ^ 3 := by
        simp [y1, div_mul_cancel₀ _ (pow_ne_zero 3 hZ1)]
      rw [this, hy0, zero_mul])
  have heq1 : y1 ^ 2 = x1 ^ 3 + (a : ZMod p) * x1 + (b : ZMod p) :=
    (shortW_eq_iff _ _ _ _).mp hns1.1
  -- Evaluate X3, Y3, Z3 in ZMod p
  set S_n := (4 * X1 * ((Y1 * Y1) % N)) % N
  set M_n := (3 * (X1 * X1 % N) + a * (((Z1 * Z1) % N * ((Z1 * Z1) % N)) % N)) % N
  set X3_n := (M_n * M_n + 2 * (N - S_n)) % N
  set Y1_4_n := (((Y1 * Y1) % N) * ((Y1 * Y1) % N)) % N
  set Y3_n := (M_n * (S_n + N - X3_n) + 8 * (N - Y1_4_n)) % N
  set Z3_n := (2 * Y1 * Z1) % N
  have hS_lt : S_n < N := Nat.mod_lt _ hN
  have hX3_lt : X3_n < N := Nat.mod_lt _ hN
  have hY1_4_lt : Y1_4_n < N := Nat.mod_lt _ hN
  have hS_c : (S_n : ZMod p) = 4 * (X1 : ZMod p) * (Y1 : ZMod p) ^ 2 := by
    simp only [S_n, natCast_mod_eq hpN, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hM_c : (M_n : ZMod p) = 3 * (X1 : ZMod p) ^ 2 + (a : ZMod p) * (Z1 : ZMod p) ^ 4 := by
    simp only [M_n, natCast_mod_eq hpN, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hX3_c : (X3_n : ZMod p) = (M_n : ZMod p) ^ 2 - 2 * (S_n : ZMod p) := by
    rw [natCast_mod_eq hpN, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
        natCast_sub_N hpN (le_of_lt hS_lt)]
    ring
  have hY1_4_c : (Y1_4_n : ZMod p) = (Y1 : ZMod p) ^ 4 := by
    simp only [Y1_4_n, natCast_mod_eq hpN, Nat.cast_mul]; ring
  have hY3_c : (Y3_n : ZMod p) = (M_n : ZMod p) * ((S_n : ZMod p) - (X3_n : ZMod p)) - 8 * (Y1 : ZMod p) ^ 4 := by
    have hle : X3_n ≤ S_n + N := by omega
    rw [natCast_mod_eq hpN, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_add,
        (ZMod.natCast_eq_zero_iff N p).mpr hpN, add_zero, Nat.cast_mul, Nat.cast_ofNat,
        natCast_sub_N hpN (le_of_lt hY1_4_lt), hY1_4_c]
    ring
  have hZ3_c : (Z3_n : ZMod p) = 2 * (Y1 : ZMod p) * (Z1 : ZMod p) := by
    simp only [Z3_n, natCast_mod_eq hpN, Nat.cast_mul, Nat.cast_ofNat]
  have hZ3_ne : (Z3_n : ZMod p) ≠ 0 := by
    rw [hZ3_c]; exact mul_ne_zero (mul_ne_zero h2 hY1_ne) hZ1
  -- Show X3/Z3^2 and Y3/Z3^3 match Mathlib's affine doubling coordinates
  set ℓ : ZMod p := (shortW (a : ZMod p) (b : ZMod p)).slope x1 x1 y1 y1
  have hℓ : ℓ = (3 * x1 ^ 2 + (a : ZMod p)) / (2 * y1) := by
    dsimp only [ℓ]
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy1_ne]
    simp only [shortW, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
    congr 1 <;> ring
  have hx3_eq : (X3_n : ZMod p) / (Z3_n : ZMod p) ^ 2 = (shortW (a : ZMod p) (b : ZMod p)).addX x1 x1 ℓ := by
    simp only [WeierstrassCurve.Affine.addX, shortW, zero_mul, add_zero, sub_zero, hℓ]
    rw [hX3_c, hM_c, hS_c, hZ3_c]
    dsimp only [x1, y1]
    field_simp [h2, hY1_ne, hZ1]
    ring
  have hy3_eq : (Y3_n : ZMod p) / (Z3_n : ZMod p) ^ 3 = (shortW (a : ZMod p) (b : ZMod p)).addY x1 x1 y1 ℓ := by
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, shortW, zero_mul, add_zero, sub_zero, hℓ]
    rw [hY3_c, hX3_c, hM_c, hS_c, hZ3_c]
    dsimp only [x1, y1]
    field_simp [h2, hY1_ne, hZ1]
    ring
  have hadd := WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := hns1) hy1_ne
  refine ⟨hZ3_ne, ?_, ?_⟩
  · rw [hx3_eq, hy3_eq]
    exact WeierstrassCurve.Affine.nonsingular_add hns1 hns1 (fun h => hy1_ne h.2)
  · rw [hadd]
    congr 1
    · exact hx3_eq.symm
    · exact hy3_eq.symm

private lemma jacAddG_sound {p N a b : ℕ} [Fact p.Prime]
    (hpN : p ∣ N) (hN : 0 < N)
    {P Q : ℕ × ℕ × ℕ} {g : ℕ} {A B : (shortW (a : ZMod p) (b : ZMod p)).Point}
    (hP : JacRep (a : ZMod p) (b : ZMod p) P A)
    (hQ : JacRep (a : ZMod p) (b : ZMod p) Q B)
    (hg1 : ((jacAddG N P Q g).2 : ZMod p) ≠ 0) :
    (g : ZMod p) ≠ 0 ∧ JacRep (a : ZMod p) (b : ZMod p) (jacAddG N P Q g).1 (A + B) := by
  rcases P with ⟨X1, Y1, Z1⟩
  rcases Q with ⟨X2, Y2, Z2⟩
  rcases hP with ⟨hZ1, hns1, rfl⟩
  rcases hQ with ⟨hZ2, hns2, rfl⟩
  dsimp only [jacAddG] at hg1 ⊢
  set U1_n := (X1 * ((Z2 * Z2) % N)) % N
  set U2_n := (X2 * ((Z1 * Z1) % N)) % N
  set S1_n := (Y1 * (((Z2 * Z2) % N) * Z2 % N)) % N
  set S2_n := (Y2 * (((Z1 * Z1) % N) * Z1 % N)) % N
  set H_n := (U2_n + N - U1_n) % N
  set R_n := (S2_n + N - S1_n) % N
  set H2_n := (H_n * H_n) % N
  set H3_n := (H_n * H2_n) % N
  set U1H2_n := (U1_n * H2_n) % N
  set X3_n := (R_n * R_n + (N - H3_n) + 2 * (N - U1H2_n)) % N
  set S1H3_n := (S1_n * H3_n) % N
  set Y3_n := (R_n * (U1H2_n + N - X3_n) + (N - S1H3_n)) % N
  set Z3_n := (H_n * (Z1 * Z2 % N)) % N
  rw [natCast_mod_eq hpN, Nat.cast_mul] at hg1
  have hg_ne : (g : ZMod p) ≠ 0 := left_ne_zero_of_mul hg1
  have hH_ne : (H_n : ZMod p) ≠ 0 := right_ne_zero_of_mul hg1
  refine ⟨hg_ne, ?_⟩
  have hU1_c : (U1_n : ZMod p) = (X1 : ZMod p) * (Z2 : ZMod p) ^ 2 := by
    simp only [U1_n, natCast_mod_eq hpN, Nat.cast_mul]; ring
  have hU2_c : (U2_n : ZMod p) = (X2 : ZMod p) * (Z1 : ZMod p) ^ 2 := by
    simp only [U2_n, natCast_mod_eq hpN, Nat.cast_mul]; ring
  have hS1_c : (S1_n : ZMod p) = (Y1 : ZMod p) * (Z2 : ZMod p) ^ 3 := by
    simp only [S1_n, natCast_mod_eq hpN, Nat.cast_mul]; ring
  have hS2_c : (S2_n : ZMod p) = (Y2 : ZMod p) * (Z1 : ZMod p) ^ 3 := by
    simp only [S2_n, natCast_mod_eq hpN, Nat.cast_mul]; ring
  have hH_c : (H_n : ZMod p) = (U2_n : ZMod p) - (U1_n : ZMod p) := by
    have hle : U1_n ≤ U2_n + N := by have := Nat.mod_lt (X1 * ((Z2 * Z2) % N)) hN; omega
    rw [natCast_mod_eq hpN, Nat.cast_sub hle, Nat.cast_add, (ZMod.natCast_eq_zero_iff N p).mpr hpN, add_zero]
  have hR_c : (R_n : ZMod p) = (S2_n : ZMod p) - (S1_n : ZMod p) := by
    have hle : S1_n ≤ S2_n + N := by have := Nat.mod_lt (Y1 * (((Z2 * Z2) % N) * Z2 % N)) hN; omega
    rw [natCast_mod_eq hpN, Nat.cast_sub hle, Nat.cast_add, (ZMod.natCast_eq_zero_iff N p).mpr hpN, add_zero]
  have hH2_c : (H2_n : ZMod p) = (H_n : ZMod p) ^ 2 := by
    simp only [H2_n, natCast_mod_eq hpN, Nat.cast_mul]; ring
  have hH3_c : (H3_n : ZMod p) = (H_n : ZMod p) ^ 3 := by
    simp only [H3_n, natCast_mod_eq hpN, Nat.cast_mul, hH2_c]; ring
  have hU1H2_c : (U1H2_n : ZMod p) = (U1_n : ZMod p) * (H_n : ZMod p) ^ 2 := by
    simp only [U1H2_n, natCast_mod_eq hpN, Nat.cast_mul, hH2_c]
  have hX3_c : (X3_n : ZMod p) = (R_n : ZMod p) ^ 2 - (H_n : ZMod p) ^ 3 - 2 * (U1_n : ZMod p) * (H_n : ZMod p) ^ 2 := by
    rw [natCast_mod_eq hpN, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
        natCast_sub_N hpN (le_of_lt (Nat.mod_lt _ hN)),
        natCast_sub_N hpN (le_of_lt (Nat.mod_lt _ hN)), hH3_c, hU1H2_c]
    ring
  have hS1H3_c : (S1H3_n : ZMod p) = (S1_n : ZMod p) * (H_n : ZMod p) ^ 3 := by
    simp only [S1H3_n, natCast_mod_eq hpN, Nat.cast_mul, hH3_c]
  have hY3_c : (Y3_n : ZMod p) = (R_n : ZMod p) * ((U1_n : ZMod p) * (H_n : ZMod p) ^ 2 - (X3_n : ZMod p)) - (S1_n : ZMod p) * (H_n : ZMod p) ^ 3 := by
    have hX3_lt : X3_n < N := Nat.mod_lt _ hN
    have hle : X3_n ≤ U1H2_n + N := by omega
    rw [natCast_mod_eq hpN, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_add,
        (ZMod.natCast_eq_zero_iff N p).mpr hpN, add_zero,
        natCast_sub_N hpN (le_of_lt (Nat.mod_lt _ hN)), hU1H2_c, hS1H3_c]
    ring
  have hZ3_c : (Z3_n : ZMod p) = (H_n : ZMod p) * (Z1 : ZMod p) * (Z2 : ZMod p) := by
    simp only [Z3_n, natCast_mod_eq hpN, Nat.cast_mul]; ring
  have hZ3_ne : (Z3_n : ZMod p) ≠ 0 := by
    rw [hZ3_c]; exact mul_ne_zero (mul_ne_zero hH_ne hZ1) hZ2
  set x1 : ZMod p := (X1 : ZMod p) / (Z1 : ZMod p) ^ 2
  set y1 : ZMod p := (Y1 : ZMod p) / (Z1 : ZMod p) ^ 3
  set x2 : ZMod p := (X2 : ZMod p) / (Z2 : ZMod p) ^ 2
  set y2 : ZMod p := (Y2 : ZMod p) / (Z2 : ZMod p) ^ 3
  have hx_ne : x1 ≠ x2 := by
    intro h
    apply hH_ne
    rw [hH_c, hU2_c, hU1_c]
    have h1 : (X1 : ZMod p) * (Z2 : ZMod p) ^ 2 = (X2 : ZMod p) * (Z1 : ZMod p) ^ 2 := by
      have := congrArg (· * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2)) h
      dsimp only [x1, x2] at this
      field_simp [hZ1, hZ2] at this
      linear_combination this
    linear_combination -h1
  have hxy : ¬ (x1 = x2 ∧ y1 = (shortW (a : ZMod p) (b : ZMod p)).negY x2 y2) := fun h => hx_ne h.1
  set ℓ : ZMod p := (shortW (a : ZMod p) (b : ZMod p)).slope x1 x2 y1 y2
  have hℓ : ℓ = (y1 - y2) / (x1 - x2) := WeierstrassCurve.Affine.slope_of_X_ne hx_ne
  have hℓ_jac : ℓ = (R_n : ZMod p) / ((H_n : ZMod p) * (Z1 : ZMod p) * (Z2 : ZMod p)) := by
    rw [hℓ]
    dsimp only [x1, y1, x2, y2]
    have hx_sub_ne : (X1 : ZMod p) / (Z1 : ZMod p) ^ 2 - (X2 : ZMod p) / (Z2 : ZMod p) ^ 2 ≠ 0 :=
      sub_ne_zero.mpr hx_ne
    rw [div_eq_div_iff hx_sub_ne (mul_ne_zero (mul_ne_zero hH_ne hZ1) hZ2)]
    rw [hR_c, hH_c, hS2_c, hS1_c, hU2_c, hU1_c]
    field_simp [hZ1, hZ2]
    ring
  have hx3_eq : (X3_n : ZMod p) / (Z3_n : ZMod p) ^ 2 = (shortW (a : ZMod p) (b : ZMod p)).addX x1 x2 ℓ := by
    simp only [WeierstrassCurve.Affine.addX, shortW, zero_mul, add_zero, sub_zero, hℓ_jac]
    rw [hX3_c, hZ3_c]
    dsimp only [x1, x2]
    field_simp [hZ1, hZ2, hH_ne]
    rw [hH_c, hU2_c, hU1_c]
    ring
  have hy3_eq : (Y3_n : ZMod p) / (Z3_n : ZMod p) ^ 3 = (shortW (a : ZMod p) (b : ZMod p)).addY x1 x2 y1 ℓ := by
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, shortW, zero_mul, add_zero, sub_zero, hℓ_jac]
    rw [hY3_c, hX3_c, hZ3_c]
    dsimp only [x1, y1, x2]
    field_simp [hZ1, hZ2, hH_ne]
    rw [hH_c, hU2_c, hU1_c, hS1_c]
    ring
  have hadd := WeierstrassCurve.Affine.Point.add_some (h₁ := hns1) (h₂ := hns2) hxy
  refine ⟨hZ3_ne, ?_, ?_⟩
  · rw [hx3_eq, hy3_eq]
    exact WeierstrassCurve.Affine.nonsingular_add hns1 hns2 hxy
  · rw [hadd]
    congr 1
    · exact hx3_eq.symm
    · exact hy3_eq.symm

private lemma jacMulAux_g_ne {p N a : ℕ} [Fact p.Prime] (hpN : p ∣ N) :
    ∀ fl m Ro Qo go Reso gEndo,
      jacMulAux N a fl m Ro Qo go = (some Reso, gEndo) →
      (gEndo : ZMod p) ≠ 0 → (go : ZMod p) ≠ 0 := by
  intro fl
  induction fl with
  | zero =>
    intro m Ro Qo go Reso gEndo h hne
    unfold jacMulAux at h
    have := congrArg Prod.snd h; subst this; exact hne
  | succ fl ihg =>
    intro m Ro Qo go Reso gEndo h hne
    unfold jacMulAux at h
    by_cases hm0 : m = 0
    · simp only [hm0, beq_self_eq_true, ↓reduceIte] at h
      have := congrArg Prod.snd h; subst this; exact hne
    · simp only [beq_false_of_ne hm0, Bool.false_eq_true, ↓reduceIte] at h
      have hfinish : ∀ R1 g1,
          (if (m / 2 == 0) = true then (R1, g1)
           else jacMulAux N a fl (m / 2) R1 (jacDoubleG N a Qo g1).1 (jacDoubleG N a Qo g1).2) = (some Reso, gEndo) →
          (g1 : ZMod p) ≠ 0 := by
        intro R1 g1 hf
        by_cases hm1 : m / 2 = 0
        · simp only [hm1, beq_self_eq_true, ↓reduceIte] at hf
          have := congrArg Prod.snd hf; subst this; exact hne
        · simp only [beq_false_of_ne hm1, Bool.false_eq_true, ↓reduceIte] at hf
          have h2 := ihg (m / 2) R1 (jacDoubleG N a Qo g1).1 (jacDoubleG N a Qo g1).2 Reso gEndo hf hne
          dsimp only [jacDoubleG] at h2
          rw [natCast_mod_eq hpN, Nat.cast_mul] at h2
          exact left_ne_zero_of_mul h2
      by_cases hodd : m % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte] at h
        cases Ro with
        | none => exact hfinish (some Qo) go h
        | some Rp =>
          have h1 := hfinish (some (jacAddG N Rp Qo go).1) (jacAddG N Rp Qo go).2 h
          dsimp only [jacAddG] at h1
          rw [natCast_mod_eq hpN, Nat.cast_mul] at h1
          exact left_ne_zero_of_mul h1
      · simp only [beq_false_of_ne hodd, Bool.false_eq_true, ↓reduceIte] at h
        exact hfinish Ro go h

private lemma jacMulAux_sound {p N a b : ℕ} [Fact p.Prime]
    (hpN : p ∣ N) (hN : 0 < N)
    (h2 : (2 : ZMod p) ≠ 0) :
    ∀ fuel k (R : Option (ℕ × ℕ × ℕ)) (Q : ℕ × ℕ × ℕ) (g : ℕ)
      (A B : (shortW (a : ZMod p) (b : ZMod p)).Point) (Res : ℕ × ℕ × ℕ) (gEnd : ℕ),
      (∀ Rp, R = some Rp → JacRep (a : ZMod p) (b : ZMod p) Rp A) →
      (R = none → A = 0) →
      JacRep (a : ZMod p) (b : ZMod p) Q B →
      k < 2 ^ fuel →
      jacMulAux N a fuel k R Q g = (some Res, gEnd) →
      (gEnd : ZMod p) ≠ 0 →
      JacRep (a : ZMod p) (b : ZMod p) Res (A + k • B) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k R Q g A B Res gEnd hR hR0 _ hk hres _
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    unfold jacMulAux at hres
    cases R with
    | none => simp at hres
    | some Rp =>
      simp only [Prod.mk.injEq, Option.some.injEq] at hres
      rcases hres with ⟨rfl, _⟩
      simpa using hR Rp rfl
  | succ fuel ih =>
    intro k R Q g A B Res gEnd hR hR0 hQ hk hres hgEnd
    unfold jacMulAux at hres
    by_cases hk0 : k = 0
    · subst hk0
      simp only [beq_self_eq_true, ↓reduceIte] at hres
      cases R with
      | none => simp at hres
      | some Rp =>
        simp only [Prod.mk.injEq, Option.some.injEq] at hres
        rcases hres with ⟨rfl, _⟩
        simpa using hR Rp rfl
    · simp only [beq_false_of_ne hk0, Bool.false_eq_true, ↓reduceIte] at hres
      have hcont : ∀ (R1 : Option (ℕ × ℕ × ℕ)) (g1 : ℕ) (A1 : (shortW (a : ZMod p) (b : ZMod p)).Point),
          A + k • B = A1 + (k / 2) • (B + B) →
          ((g1 : ZMod p) ≠ 0 →
            (∀ Rp, R1 = some Rp → JacRep (a : ZMod p) (b : ZMod p) Rp A1) ∧ (R1 = none → A1 = 0)) →
          (if (k / 2 == 0) = true then (R1, g1)
           else jacMulAux N a fuel (k / 2) R1 (jacDoubleG N a Q g1).1 (jacDoubleG N a Q g1).2) = (some Res, gEnd) →
          JacRep (a : ZMod p) (b : ZMod p) Res (A + k • B) := by
        intro R1 g1 A1 hA1_step hR1_inv hf
        by_cases hk1 : k / 2 = 0
        · simp only [hk1, beq_self_eq_true, ↓reduceIte, Prod.mk.injEq] at hf
          rcases hf with ⟨hR1_eq, rfl⟩
          rw [hA1_step, hk1, zero_nsmul, add_zero]
          exact (hR1_inv hgEnd).1 Res hR1_eq
        · simp only [beq_false_of_ne hk1, Bool.false_eq_true, ↓reduceIte] at hf
          have hk1_lt : k / 2 < 2 ^ fuel := by rw [pow_succ'] at hk; omega
          have hg2_ne : ((jacDoubleG N a Q g1).2 : ZMod p) ≠ 0 :=
            jacMulAux_g_ne hpN fuel (k / 2) R1 (jacDoubleG N a Q g1).1 (jacDoubleG N a Q g1).2 Res gEnd hf hgEnd
          have hdbl := jacDoubleG_sound hpN hN h2 hQ hg2_ne
          have hR1_ok := hR1_inv hdbl.1
          rw [hA1_step]
          exact ih (k / 2) R1 (jacDoubleG N a Q g1).1 (jacDoubleG N a Q g1).2 A1 (B + B) Res gEnd
            hR1_ok.1 hR1_ok.2 hdbl.2 hk1_lt hf hgEnd
      have hdm : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
      by_cases hodd : k % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte] at hres
        have hstep_eq : A + k • B = (A + B) + (k / 2) • (B + B) := by
          conv_lhs => rw [hdm, hodd]
          rw [add_nsmul, one_nsmul, mul_nsmul, two_nsmul]; abel
        cases R with
        | none =>
          have hA0 := hR0 rfl
          subst hA0
          refine hcont (some Q) g (0 + B) hstep_eq (fun _ => ⟨fun Rp h => ?_, fun h => by simp at h⟩) hres
          injection h with h'; subst h'; simpa using hQ
        | some Rp =>
          have hRp := hR Rp rfl
          refine hcont (some (jacAddG N Rp Q g).1) (jacAddG N Rp Q g).2 (A + B) hstep_eq
            (fun hg1 => ⟨fun Rn h => ?_, fun h => by simp at h⟩) hres
          injection h with h'; subst h'
          exact (jacAddG_sound hpN hN hRp hQ hg1).2
      · have hmod0 : k % 2 = 0 := by omega
        simp only [beq_false_of_ne hodd, Bool.false_eq_true, ↓reduceIte] at hres
        have hstep_eq : A + k • B = A + (k / 2) • (B + B) := by
          conv_lhs => rw [hdm, hmod0, add_zero]
          rw [mul_nsmul, two_nsmul]
        exact hcont R g A hstep_eq (fun _ => ⟨hR, hR0⟩) hres

/-- **Main verified certificate-to-`Nat.Prime` theorem (NO Hasse bound required):**
If `q` is prime and `checkECPP N a b qx qy q fuel = true` with `q - 1 < 2 ^ fuel`, then `N` is prime. -/
theorem ecpp_step_prime {N a b qx qy q fuel : ℕ}
    (hq : q.Prime) (hfuel : q - 1 < 2 ^ fuel)
    (hchk : checkECPP N a b qx qy q fuel = true) : N.Prime := by
  unfold checkECPP at hchk
  dsimp only at hchk
  split_ifs at hchk with h1 h2 h3 h4 h5 h6
  all_goals try (simp at hchk)
  · have hN5 : 5 ≤ N := by
      have h1' : (decide (N < 5) || decide (q < 3)) = false := by
        cases hb : (decide (N < 5) || decide (q < 3)) <;> simp_all
      rcases Bool.or_eq_false_iff.mp h1' with ⟨h1a, _⟩
      have : ¬ (N < 5) := of_decide_eq_false h1a
      omega
    have hq3 : 3 ≤ q := by
      have h1' : (decide (N < 5) || decide (q < 3)) = false := by
        cases hb : (decide (N < 5) || decide (q < 3)) <;> simp_all
      rcases Bool.or_eq_false_iff.mp h1' with ⟨_, h1b⟩
      have : ¬ (q < 3) := of_decide_eq_false h1b
      omega
    have hgcd6 : Nat.gcd 6 N = 1 := by simpa [bne_iff_ne] using h2
    have hq_bd : 4 * N < (q - 1) * (q - 1) := by simpa using h3
    have hdisc_gcd : Nat.gcd ((4 * ((a * a % N) * a % N) + 27 * (b * b % N)) % N) N = 1 := by
      simpa [bne_iff_ne] using h5
    have honcurve : (qy * qy) % N = ((qx * qx % N) * qx + a * qx + b) % N := by
      simpa [bne_iff_ne] using h6
    -- Suppose for contradiction N is not prime; pick prime factor p ∣ N with p^2 ≤ N
    by_contra hN_not_prime
    have hN2 : 2 ≤ N := by omega
    have hexp : ∃ p, p.Prime ∧ p ∣ N ∧ p * p ≤ N := by
      set p := N.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpN : p ∣ N := Nat.minFac_dvd N
      have hsq : p * p ≤ N := by
        have hcomp : ¬ N.Prime := hN_not_prime
        rcases hpN with ⟨m, hm⟩
        have hm1 : 1 < m := by
          rcases eq_or_ne m 0 with rfl | h0
          · omega
          · rcases eq_or_ne m 1 with rfl | h1
            · rw [mul_one] at hm; exact absurd (hm ▸ hp) hcomp
            · omega
        have hpm : p ≤ m := by
          have hm_fac : N.minFac ≤ m.minFac :=
            Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le (dvd_trans (Nat.minFac_dvd m) ⟨p, by linarith⟩)
          exact le_trans hm_fac (Nat.minFac_le (by omega))
        calc p * p ≤ p * m := Nat.mul_le_mul_left p hpm
          _ = N := hm.symm
      exact ⟨p, hp, hpN, hsq⟩
    rcases hexp with ⟨p, hp, hpN, hp_sq⟩
    have : Fact p.Prime := ⟨hp⟩
    classical
    let : Fintype (WithZero {xy : ZMod p × ZMod p // (shortW (a : ZMod p) (b : ZMod p)).Nonsingular xy.1 xy.2}) :=
      inferInstanceAs (Fintype (Option {xy : ZMod p × ZMod p // (shortW (a : ZMod p) (b : ZMod p)).Nonsingular xy.1 xy.2}))
    let : Fintype (shortW (a : ZMod p) (b : ZMod p)).Point :=
      Fintype.ofEquiv _ (shortW (a : ZMod p) (b : ZMod p)).nonsingularPointEquiv.symm
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have hp6 : p ∣ 6 := dvd_trans hp2 (by decide)
      exact hp.not_dvd_one (hgcd6 ▸ Nat.dvd_gcd hp6 hpN)
    have hdisc_ne : 4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2 ≠ 0 := by
      have hg := gcd_eq_one_cast_ne_zero hpN hdisc_gcd
      have hcast : (((4 * ((a * a % N) * a % N) + 27 * (b * b % N)) % N : ℕ) : ZMod p) =
          4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2 := by
        simp only [natCast_mod_eq hpN, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
      rwa [← hcast]
    -- Show Q = (qx, qy, 1) lies on shortW a b over ZMod p
    have hQ_eq : (shortW (a : ZMod p) (b : ZMod p)).Equation (qx : ZMod p) (qy : ZMod p) := by
      rw [shortW_eq_iff]
      have hcast := congrArg (fun x : ℕ => (x : ZMod p)) honcurve
      simp only [natCast_mod_eq hpN, Nat.cast_add, Nat.cast_mul] at hcast
      linear_combination hcast
    have hQ_ns : (shortW (a : ZMod p) (b : ZMod p)).Nonsingular (qx : ZMod p) (qy : ZMod p) :=
      shortW_nonsingular h2_ne hdisc_ne hQ_eq
    set Qpt : (shortW (a : ZMod p) (b : ZMod p)).Point :=
      WeierstrassCurve.Affine.Point.some (qx : ZMod p) (qy : ZMod p) hQ_ns
    have hQ_rep : JacRep (a : ZMod p) (b : ZMod p) (qx, qy, 1) Qpt := by
      refine ⟨by simp, ?_, ?_⟩
      · simpa using hQ_ns
      · simp [Qpt]
    -- Inspect jacMulAux result from hchk
    cases hmul : jacMulAux N a fuel (q - 1) none (qx, qy, 1) 1 with
    | mk opt gEnd =>
      rw [hmul] at hchk
      cases opt with
      | none => simp at hchk
      | some Res =>
        rcases Res with ⟨rx, ry, rz⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
        rcases hchk with ⟨⟨hgEnd_gcd, hrz_gcd⟩, hrx_eq, hry_eq⟩
        have hgEnd_ne : (gEnd : ZMod p) ≠ 0 := gcd_eq_one_cast_ne_zero hpN hgEnd_gcd
        have hrz_ne : (rz : ZMod p) ≠ 0 := gcd_eq_one_cast_ne_zero hpN hrz_gcd
        have hrep := jacMulAux_sound hpN (by omega) h2_ne fuel (q - 1) none (qx, qy, 1) 1
          0 Qpt (rx, ry, rz) gEnd (fun _ h => by simp at h) (fun _ => rfl) hQ_rep hfuel hmul hgEnd_ne
        rw [zero_add] at hrep
        rcases hrep with ⟨_, hnsR, hR_eq⟩
        have hrx_z : (rx : ZMod p) / (rz : ZMod p) ^ 2 = (qx : ZMod p) := by
          have hc := congrArg (fun x : ℕ => (x : ZMod p)) hrx_eq
          simp only [natCast_mod_eq hpN, Nat.cast_mul] at hc
          rw [div_eq_iff (pow_ne_zero 2 hrz_ne)]
          linear_combination hc
        have hry_z : (ry : ZMod p) / (rz : ZMod p) ^ 3 = -(qy : ZMod p) := by
          have hc := congrArg (fun x : ℕ => (x : ZMod p)) hry_eq
          simp only [natCast_mod_eq hpN, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at hc
          rw [div_eq_iff (pow_ne_zero 3 hrz_ne)]
          linear_combination hc
        have hnegQ : (q - 1) • Qpt = -Qpt := by
          rw [hR_eq]
          change WeierstrassCurve.Affine.Point.some _ _ hnsR =
            -WeierstrassCurve.Affine.Point.some (qx : ZMod p) (qy : ZMod p) hQ_ns
          rw [WeierstrassCurve.Affine.Point.neg_some]
          congr 1
          simp only [WeierstrassCurve.Affine.negY, shortW, zero_mul, sub_zero]
          exact hry_z
        have hqQ : q • Qpt = 0 := by
          have hq_eq : q = (q - 1) + 1 := by omega
          rw [hq_eq, add_nsmul, one_nsmul, hnegQ, neg_add_cancel]
        have hQ_ne0 : Qpt ≠ 0 := by simp [Qpt]
        have hord_dvd : addOrderOf Qpt ∣ q := addOrderOf_dvd_of_nsmul_eq_zero hqQ
        have hord_ne1 : addOrderOf Qpt ≠ 1 := by
          intro h1
          have h1' : (1 : ℕ) • Qpt = 0 := h1 ▸ addOrderOf_nsmul_eq_zero Qpt
          simp only [one_nsmul] at h1'; exact hQ_ne0 h1'
        have hord_eq : addOrderOf Qpt = q := (hq.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
        have hq_dvd_card : q ∣ Fintype.card (shortW (a : ZMod p) (b : ZMod p)).Point := by
          rw [← hord_eq]; exact addOrderOf_dvd_card
        have hcard_pos : 0 < Fintype.card (shortW (a : ZMod p) (b : ZMod p)).Point :=
          Fintype.card_pos_iff.mpr ⟨0⟩
        have hq_le_card : q ≤ Fintype.card (shortW (a : ZMod p) (b : ZMod p)).Point :=
          Nat.le_of_dvd hcard_pos hq_dvd_card
        have hq_le_2p : q ≤ 2 * p + 1 := le_trans hq_le_card (shortW_card_le _ _)
        have : (q - 1) * (q - 1) ≤ (2 * p) * (2 * p) :=
          Nat.mul_le_mul (by omega) (by omega)
        have : (2 * p) * (2 * p) = 4 * (p * p) := by ring
        omega

end ECPP_Soundness



/-! ### Part 2b: Verified `N - 1` Pocklington Criterion (`pock_step_prime`) -/

def powModAux (N : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
      if e == 0 then acc
      else
        let acc1 := if e % 2 == 1 then (acc * b) % N else acc
        powModAux N fuel ((b * b) % N) (e / 2) acc1

def checkPock (N g q fuel : ℕ) : Bool :=
  if N < 3 || q < 2 then false
  else if !(N < q * q) then false
  else if (N - 1) % q != 0 then false
  else if powModAux N fuel (g % N) (N - 1) 1 != 1 then false
  else
    let a := powModAux N fuel (g % N) ((N - 1) / q) 1
    Nat.gcd ((a + N - 1) % N) N == 1

private lemma powModAux_cast {p N : ℕ} [Fact p.Prime] (hpN : p ∣ N) :
    ∀ fuel b e acc, e < 2 ^ fuel →
      ((powModAux N fuel b e acc : ℕ) : ZMod p) = (acc : ZMod p) * (b : ZMod p) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have he0 : e = 0 := by simp at he; omega
    subst he0; simp [powModAux]
  | succ fuel ih =>
    intro b e acc he
    unfold powModAux
    by_cases he0 : e = 0
    · subst he0; simp
    · simp only [beq_false_of_ne he0, Bool.false_eq_true, ↓reduceIte]
      have he1_lt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      have hdm : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      rw [ih _ _ _ he1_lt]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte, natCast_mod_eq hpN, Nat.cast_mul]
        conv_rhs => rw [hdm, hodd, pow_add, pow_one, pow_mul]
        ring
      · have hm0 : e % 2 = 0 := by omega
        simp only [beq_false_of_ne hodd, Bool.false_eq_true, ↓reduceIte, natCast_mod_eq hpN, Nat.cast_mul]
        conv_rhs => rw [hdm, hm0, add_zero, pow_mul]
        ring

theorem pock_step_prime {N g q fuel : ℕ}
    (hq : q.Prime) (hfuel : N - 1 < 2 ^ fuel)
    (hchk : checkPock N g q fuel = true) : N.Prime := by
  unfold checkPock at hchk
  split_ifs at hchk with h1 h2 h3 h4
  all_goals try (simp at hchk)
  · have hN3 : 3 ≤ N := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1
      omega
    have hq_sq : N < q * q := by simpa using h2
    have hq_dvd : q ∣ N - 1 := Nat.dvd_of_mod_eq_zero (by simpa [bne_iff_ne] using h3)
    have hpow1 : powModAux N fuel (g % N) (N - 1) 1 = 1 := by simpa [bne_iff_ne] using h4
    have hgcd : Nat.gcd (powModAux N fuel (g % N) ((N - 1) / q) 1 + N - 1) N = 1 := hchk
    by_contra hN_not_prime
    set p := N.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpN : p ∣ N := Nat.minFac_dvd N
    have hp_sq : p * p ≤ N := by
      rcases hpN with ⟨m, hm⟩
      have hm1 : 1 < m := by
        rcases eq_or_ne m 0 with rfl | h0
        · omega
        · rcases eq_or_ne m 1 with rfl | h1m
          · rw [mul_one] at hm; exact absurd (hm ▸ hp) hN_not_prime
          · omega
      have hpm : p ≤ m := le_trans
        (Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le (dvd_trans (Nat.minFac_dvd m) ⟨p, by linarith⟩))
        (Nat.minFac_le (by omega))
      calc p * p ≤ p * m := Nat.mul_le_mul_left p hpm
        _ = N := hm.symm
    have : Fact p.Prime := ⟨hp⟩
    have hg_pow1 : (g : ZMod p) ^ (N - 1) = 1 := by
      have hc := congrArg (fun x : ℕ => (x : ZMod p)) hpow1
      rw [powModAux_cast hpN fuel (g % N) (N - 1) 1 hfuel, natCast_mod_eq hpN, Nat.cast_one, one_mul] at hc
      exact hc
    set a : ZMod p := (g : ZMod p) ^ ((N - 1) / q)
    have ha_powq : a ^ q = 1 := by
      dsimp only [a]; rw [← pow_mul, Nat.div_mul_cancel hq_dvd, hg_pow1]
    have ha_ne1 : a ≠ 1 := by
      have hne := gcd_eq_one_cast_ne_zero hpN hgcd
      have hsub : 1 ≤ powModAux N fuel (g % N) ((N - 1) / q) 1 + N := by omega
      rw [Nat.cast_sub hsub, Nat.cast_add,
          (ZMod.natCast_eq_zero_iff N p).mpr hpN, add_zero, Nat.cast_one,
          powModAux_cast hpN fuel (g % N) ((N - 1) / q) 1 (lt_of_le_of_lt (Nat.div_le_self _ _) hfuel),
          natCast_mod_eq hpN, Nat.cast_one, one_mul] at hne
      exact sub_ne_zero.mp hne
    have ha_ne0 : a ≠ 0 := by
      intro h0; rw [h0, zero_pow hq.ne_zero] at ha_powq; exact zero_ne_one ha_powq
    set u : (ZMod p)ˣ := Units.mk0 a ha_ne0
    have hu_powq : u ^ q = 1 := by ext; simp [u, ha_powq]
    have hu_ne1 : u ≠ 1 := by intro h; apply ha_ne1; simpa [u] using congrArg Units.val h
    have hord_dvd : orderOf u ∣ q := orderOf_dvd_of_pow_eq_one hu_powq
    have hord_ne1 : orderOf u ≠ 1 := by
      intro h1; have h1' : u ^ 1 = 1 := h1 ▸ pow_orderOf_eq_one u; simp only [pow_one] at h1'; exact hu_ne1 h1'
    have hord_eq : orderOf u = q := (hq.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
    have hq_dvd_card : q ∣ Fintype.card (ZMod p)ˣ := by rw [← hord_eq]; exact orderOf_dvd_card
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at hq_dvd_card
    have hq_le : q ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hq_dvd_card
    have : q * q ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
    omega



/-! ### Part 3: Balanced Binary Trees, Prime-Rank Certification, Real Bound & Binomial Values -/

private inductive NatTree
  | L (v : ℕ)
  | N (l r : NatTree)

open NatTree

private def NatTree.get : ℕ → NatTree → ℕ → ℕ
  | _, L v, _ => v
  | 0, N l _, _ => l.get 0 0
  | d + 1, N l r, idx =>
      let half := 2 ^ d
      if idx < half then l.get d idx else r.get d (idx - half)

private def allRange (p : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => if lo < hi then p lo else true
  | fuel + 1, lo, hi =>
      if hi ≤ lo then true
      else if lo + 1 = hi then p lo
      else
        let mid := (lo + hi) / 2
        allRange p fuel lo mid && allRange p fuel mid hi

private lemma allRange_spec (p : ℕ → Bool) :
    ∀ fuel lo hi, hi - lo ≤ 2 ^ fuel → allRange p fuel lo hi = true →
      ∀ x, lo ≤ x → x < hi → p x = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hle hall x hlo hhi
    unfold allRange at hall
    rw [if_pos (by omega : lo < hi)] at hall
    have : x = lo := by omega
    rwa [this]
  | succ fuel ih =>
    intro lo hi hle hall x hlo hhi
    unfold allRange at hall
    split_ifs at hall with h1 h2
    · omega
    · have : x = lo := by omega
      rwa [this]
    · rw [Bool.and_eq_true] at hall
      set mid := (lo + hi) / 2
      rw [pow_succ'] at hle
      by_cases hxm : x < mid
      · exact ih lo mid (by omega) hall.1 x hlo hxm
      · exact ih mid hi (by omega) hall.2 x (by omega) hhi

private def prodRange : ℕ → ℕ → ℕ → ℕ
  | 0, lo, hi => if lo < hi then lo else 1
  | fuel + 1, lo, hi =>
      if hi ≤ lo then 1
      else if lo + 1 = hi then lo
      else
        let mid := (lo + hi) / 2
        prodRange fuel lo mid * prodRange fuel mid hi

private lemma prodRange_eq_prod :
    ∀ fuel lo hi, hi - lo ≤ 2 ^ fuel → prodRange fuel lo hi = ∏ i ∈ Finset.Ico lo hi, i := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hle
    unfold prodRange
    split_ifs with h
    · have : hi = lo + 1 := by omega
      subst this; simp
    · simp [Finset.Ico_eq_empty h]
  | succ fuel ih =>
    intro lo hi hle
    unfold prodRange
    split_ifs with h1 h2
    · simp [Finset.Ico_eq_empty (by omega : ¬ lo < hi)]
    · subst h2; simp
    · dsimp only
      set mid := (lo + hi) / 2
      have hlo : lo ≤ mid := by omega
      have hhi : mid ≤ hi := by omega
      rw [pow_succ'] at hle
      rw [ih lo mid (by omega), ih mid hi (by omega), Finset.prod_Ico_consecutive _ hlo hhi]

private lemma factorial_eq_prodRange {n : ℕ} (hn : n ≤ 1024) :
    n.factorial = prodRange 10 1 (n + 1) := by
  rw [prodRange_eq_prod 10 1 (n + 1) (by omega)]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, ih (by omega)]
    have hico : Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.prod_insert (by simp)]

private lemma choose_eq_of_fac {m v : ℕ} (hm : 2 * m ≤ 1024)
    (hchk : v * prodRange 10 1 (m + 1) * prodRange 10 1 (m + 1) = prodRange 10 1 (2 * m + 1)) :
    Nat.choose (2 * m) m = v := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  have hsub : 2 * m - m = m := by omega
  rw [hsub, factorial_eq_prodRange (by omega), factorial_eq_prodRange (by omega)] at hfac
  have hpos : 0 < prodRange 10 1 (m + 1) * prodRange 10 1 (m + 1) := by
    rw [← factorial_eq_prodRange (by omega)]
    exact Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos m)
  have heq : Nat.choose (2 * m) m * (prodRange 10 1 (m + 1) * prodRange 10 1 (m + 1)) =
      v * (prodRange 10 1 (m + 1) * prodRange 10 1 (m + 1)) := by
    rw [← mul_assoc, ← mul_assoc, hfac, hchk]
  exact Nat.eq_of_mul_eq_mul_right hpos heq

/-- Uniform strict real bound `(k : ℝ) < √n · log n` from two `Nat` inequalities (`b = 2`). -/
private lemma strict_bound_of_nat {n k a : ℕ} (hn : 1 ≤ n)
    (hexp : 27182818286 ^ a < 10000000000 ^ a * (n * n))
    (hsq : 4 * k * k < n * a * a) :
    (k : ℝ) < Real.sqrt n * Real.log n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hexp1 : Real.exp 1 < (27182818286 : ℝ) / 10000000000 := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hpow : (Real.exp 1) ^ a < ((n : ℝ) * (n : ℝ)) := by
    have h1 : (Real.exp 1) ^ a ≤ ((27182818286 : ℝ) / 10000000000) ^ a :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt hexp1) a
    have h2 : ((27182818286 : ℝ) / 10000000000) ^ a < (n : ℝ) * (n : ℝ) := by
      rw [div_pow, div_lt_iff₀ (by positivity)]
      have hc : ((27182818286 ^ a : ℕ) : ℝ) < ((10000000000 ^ a * (n * n) : ℕ) : ℝ) := by
        exact_mod_cast hexp
      push_cast at hc
      linarith
    exact lt_of_le_of_lt h1 h2
  have hlog : (a : ℝ) / 2 < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    have hsq_exp : (Real.exp ((a : ℝ) / 2)) ^ 2 < (n : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have hmul : (2 : ℕ) * ((a : ℝ) / 2) = (a : ℝ) := by push_cast; ring
      rw [hmul, show (a : ℝ) = (a : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
      simpa [sq] using hpow
    nlinarith [Real.exp_pos ((a : ℝ) / 2)]
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hka : (k : ℝ) < Real.sqrt (n : ℝ) * ((a : ℝ) / 2) := by
    have hsq_r : ((4 * k * k : ℕ) : ℝ) < ((n * a * a : ℕ) : ℝ) := by exact_mod_cast hsq
    push_cast at hsq_r
    have hsq_s : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
    have hlt_sq : ((k : ℝ)) ^ 2 < (Real.sqrt (n : ℝ) * ((a : ℝ) / 2)) ^ 2 := by
      have : (Real.sqrt (n : ℝ) * ((a : ℝ) / 2)) ^ 2 = (n : ℝ) * (a : ℝ) * (a : ℝ) / 4 := by
        rw [mul_pow, hsq_s]; ring
      rw [this]; linarith
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity, show (0 : ℝ) ≤ Real.sqrt (n : ℝ) * ((a : ℝ) / 2) by positivity]
  exact lt_trans hka (mul_lt_mul_of_pos_left hlog hsqrt_pos)

private def primeTree : NatTree :=
  N (N (N (N (N (N (N (N (N (N (L 2) (L 3)) (N (L 5) (L 7))) (N (N (L 11) (L 13)) (N (L 17) (L 19)))) (N (N (N (L 23) (L 29)) (N (L 31) (L 37))) (N (N (L 41) (L 43)) (N (L 47) (L 53))))) (N (N (N (N (L 59) (L 61)) (N (L 67) (L 71))) (N (N (L 73) (L 79)) (N (L 83) (L 89)))) (N (N (N (L 97) (L 101)) (N (L 103) (L 107))) (N (N (L 109) (L 113)) (N (L 127) (L 131)))))) (N (N (N (N (N (L 137) (L 139)) (N (L 149) (L 151))) (N (N (L 157) (L 163)) (N (L 167) (L 173)))) (N (N (N (L 179) (L 181)) (N (L 191) (L 193))) (N (N (L 197) (L 199)) (N (L 211) (L 223))))) (N (N (N (N (L 227) (L 229)) (N (L 233) (L 239))) (N (N (L 241) (L 251)) (N (L 257) (L 263)))) (N (N (N (L 269) (L 271)) (N (L 277) (L 281))) (N (N (L 283) (L 293)) (N (L 307) (L 311))))))) (N (N (N (N (N (N (L 313) (L 317)) (N (L 331) (L 337))) (N (N (L 347) (L 349)) (N (L 353) (L 359)))) (N (N (N (L 367) (L 373)) (N (L 379) (L 383))) (N (N (L 389) (L 397)) (N (L 401) (L 409))))) (N (N (N (N (L 419) (L 421)) (N (L 431) (L 433))) (N (N (L 439) (L 443)) (N (L 449) (L 457)))) (N (N (N (L 461) (L 463)) (N (L 467) (L 479))) (N (N (L 487) (L 491)) (N (L 499) (L 503)))))) (N (N (N (N (N (L 509) (L 521)) (N (L 523) (L 541))) (N (N (L 547) (L 557)) (N (L 563) (L 569)))) (N (N (N (L 571) (L 577)) (N (L 587) (L 593))) (N (N (L 599) (L 601)) (N (L 607) (L 613))))) (N (N (N (N (L 617) (L 619)) (N (L 631) (L 641))) (N (N (L 643) (L 647)) (N (L 653) (L 659)))) (N (N (N (L 661) (L 673)) (N (L 677) (L 683))) (N (N (L 691) (L 701)) (N (L 709) (L 719)))))))) (N (N (N (N (N (N (N (L 727) (L 733)) (N (L 739) (L 743))) (N (N (L 751) (L 757)) (N (L 761) (L 769)))) (N (N (N (L 773) (L 787)) (N (L 797) (L 809))) (N (N (L 811) (L 821)) (N (L 823) (L 827))))) (N (N (N (N (L 829) (L 839)) (N (L 853) (L 857))) (N (N (L 859) (L 863)) (N (L 877) (L 881)))) (N (N (N (L 883) (L 887)) (N (L 907) (L 911))) (N (N (L 919) (L 929)) (N (L 937) (L 941)))))) (N (N (N (N (N (L 947) (L 953)) (N (L 967) (L 971))) (N (N (L 977) (L 983)) (N (L 991) (L 997)))) (N (N (N (L 1009) (L 1013)) (N (L 1019) (L 1021))) (N (N (L 1031) (L 1033)) (N (L 1039) (L 1049))))) (N (N (N (N (L 1051) (L 1061)) (N (L 1063) (L 1069))) (N (N (L 1087) (L 1091)) (N (L 1093) (L 1097)))) (N (N (N (L 1103) (L 1109)) (N (L 1117) (L 1123))) (N (N (L 1129) (L 1151)) (N (L 1153) (L 1163))))))) (N (N (N (N (N (N (L 1171) (L 1181)) (N (L 1187) (L 1193))) (N (N (L 1201) (L 1213)) (N (L 1217) (L 1223)))) (N (N (N (L 1229) (L 1231)) (N (L 1237) (L 1249))) (N (N (L 1259) (L 1277)) (N (L 1279) (L 1283))))) (N (N (N (N (L 1289) (L 1291)) (N (L 1297) (L 1301))) (N (N (L 1303) (L 1307)) (N (L 1319) (L 1321)))) (N (N (N (L 1327) (L 1361)) (N (L 1367) (L 1373))) (N (N (L 1381) (L 1399)) (N (L 1409) (L 1423)))))) (N (N (N (N (N (L 1427) (L 1429)) (N (L 1433) (L 1439))) (N (N (L 1447) (L 1451)) (N (L 1453) (L 1459)))) (N (N (N (L 1471) (L 1481)) (N (L 1483) (L 1487))) (N (N (L 1489) (L 1493)) (N (L 1499) (L 1511))))) (N (N (N (N (L 1523) (L 1531)) (N (L 1543) (L 1549))) (N (N (L 1553) (L 1559)) (N (L 1567) (L 1571)))) (N (N (N (L 1579) (L 1583)) (N (L 1597) (L 1601))) (N (N (L 1607) (L 1609)) (N (L 1613) (L 1619))))))))) (N (N (N (N (N (N (N (N (L 1621) (L 1627)) (N (L 1637) (L 1657))) (N (N (L 1663) (L 1667)) (N (L 1669) (L 1693)))) (N (N (N (L 1697) (L 1699)) (N (L 1709) (L 1721))) (N (N (L 1723) (L 1733)) (N (L 1741) (L 1747))))) (N (N (N (N (L 1753) (L 1759)) (N (L 1777) (L 1783))) (N (N (L 1787) (L 1789)) (N (L 1801) (L 1811)))) (N (N (N (L 1823) (L 1831)) (N (L 1847) (L 1861))) (N (N (L 1867) (L 1871)) (N (L 1873) (L 1877)))))) (N (N (N (N (N (L 1879) (L 1889)) (N (L 1901) (L 1907))) (N (N (L 1913) (L 1931)) (N (L 1933) (L 1949)))) (N (N (N (L 1951) (L 1973)) (N (L 1979) (L 1987))) (N (N (L 1993) (L 1997)) (N (L 1999) (L 2003))))) (N (N (N (N (L 2011) (L 2017)) (N (L 2027) (L 2029))) (N (N (L 2039) (L 2053)) (N (L 2063) (L 2069)))) (N (N (N (L 2081) (L 2083)) (N (L 2087) (L 2089))) (N (N (L 2099) (L 2111)) (N (L 2113) (L 2129))))))) (N (N (N (N (N (N (L 2131) (L 2137)) (N (L 2141) (L 2143))) (N (N (L 2153) (L 2161)) (N (L 2179) (L 2203)))) (N (N (N (L 2207) (L 2213)) (N (L 2221) (L 2237))) (N (N (L 2239) (L 2243)) (N (L 2251) (L 2267))))) (N (N (N (N (L 2269) (L 2273)) (N (L 2281) (L 2287))) (N (N (L 2293) (L 2297)) (N (L 2309) (L 2311)))) (N (N (N (L 2333) (L 2339)) (N (L 2341) (L 2347))) (N (N (L 2351) (L 2357)) (N (L 2371) (L 2377)))))) (N (N (N (N (N (L 2381) (L 2383)) (N (L 2389) (L 2393))) (N (N (L 2399) (L 2411)) (N (L 2417) (L 2423)))) (N (N (N (L 2437) (L 2441)) (N (L 2447) (L 2459))) (N (N (L 2467) (L 2473)) (N (L 2477) (L 2503))))) (N (N (N (N (L 2521) (L 2531)) (N (L 2539) (L 2543))) (N (N (L 2549) (L 2551)) (N (L 2557) (L 2579)))) (N (N (N (L 2591) (L 2593)) (N (L 2609) (L 2617))) (N (N (L 2621) (L 2633)) (N (L 2647) (L 2657)))))))) (N (N (N (N (N (N (N (L 2659) (L 2663)) (N (L 2671) (L 2677))) (N (N (L 2683) (L 2687)) (N (L 2689) (L 2693)))) (N (N (N (L 2699) (L 2707)) (N (L 2711) (L 2713))) (N (N (L 2719) (L 2729)) (N (L 2731) (L 2741))))) (N (N (N (N (L 2749) (L 2753)) (N (L 2767) (L 2777))) (N (N (L 2789) (L 2791)) (N (L 2797) (L 2801)))) (N (N (N (L 2803) (L 2819)) (N (L 2833) (L 2837))) (N (N (L 2843) (L 2851)) (N (L 2857) (L 2861)))))) (N (N (N (N (N (L 2879) (L 2887)) (N (L 2897) (L 2903))) (N (N (L 2909) (L 2917)) (N (L 2927) (L 2939)))) (N (N (N (L 2953) (L 2957)) (N (L 2963) (L 2969))) (N (N (L 2971) (L 2999)) (N (L 3001) (L 3011))))) (N (N (N (N (L 3019) (L 3023)) (N (L 3037) (L 3041))) (N (N (L 3049) (L 3061)) (N (L 3067) (L 3079)))) (N (N (N (L 3083) (L 3089)) (N (L 3109) (L 3119))) (N (N (L 3121) (L 3137)) (N (L 3163) (L 3167))))))) (N (N (N (N (N (N (L 3169) (L 3181)) (N (L 3187) (L 3191))) (N (N (L 3203) (L 3209)) (N (L 3217) (L 3221)))) (N (N (N (L 3229) (L 3251)) (N (L 3253) (L 3257))) (N (N (L 3259) (L 3271)) (N (L 3299) (L 3301))))) (N (N (N (N (L 3307) (L 3313)) (N (L 3319) (L 3323))) (N (N (L 3329) (L 3331)) (N (L 3343) (L 3347)))) (N (N (N (L 3359) (L 3361)) (N (L 3371) (L 3373))) (N (N (L 3389) (L 3391)) (N (L 3407) (L 3413)))))) (N (N (N (N (N (L 3433) (L 3449)) (N (L 3457) (L 3461))) (N (N (L 3463) (L 3467)) (N (L 3469) (L 3491)))) (N (N (N (L 3499) (L 3511)) (N (L 3517) (L 3527))) (N (N (L 3529) (L 3533)) (N (L 3539) (L 3541))))) (N (N (N (N (L 3547) (L 3557)) (N (L 3559) (L 3571))) (N (N (L 3581) (L 3583)) (N (L 3593) (L 3607)))) (N (N (N (L 3613) (L 3617)) (N (L 3623) (L 3631))) (N (N (L 3637) (L 3643)) (N (L 3659) (L 3671)))))))))) (N (N (N (N (N (N (N (N (N (L 3673) (L 3677)) (N (L 3691) (L 3697))) (N (N (L 3701) (L 3709)) (N (L 3719) (L 3727)))) (N (N (N (L 3733) (L 3739)) (N (L 3761) (L 3767))) (N (N (L 3769) (L 3779)) (N (L 3793) (L 3797))))) (N (N (N (N (L 3803) (L 3821)) (N (L 3823) (L 3833))) (N (N (L 3847) (L 3851)) (N (L 3853) (L 3863)))) (N (N (N (L 3877) (L 3881)) (N (L 3889) (L 3907))) (N (N (L 3911) (L 3917)) (N (L 3919) (L 3923)))))) (N (N (N (N (N (L 3929) (L 3931)) (N (L 3943) (L 3947))) (N (N (L 3967) (L 3989)) (N (L 4001) (L 4003)))) (N (N (N (L 4007) (L 4013)) (N (L 4019) (L 4021))) (N (N (L 4027) (L 4049)) (N (L 4051) (L 4057))))) (N (N (N (N (L 4073) (L 4079)) (N (L 4091) (L 4093))) (N (N (L 4099) (L 4111)) (N (L 4127) (L 4129)))) (N (N (N (L 4133) (L 4139)) (N (L 4153) (L 4157))) (N (N (L 4159) (L 4177)) (N (L 4201) (L 4211))))))) (N (N (N (N (N (N (L 4217) (L 4219)) (N (L 4229) (L 4231))) (N (N (L 4241) (L 4243)) (N (L 4253) (L 4259)))) (N (N (N (L 4261) (L 4271)) (N (L 4273) (L 4283))) (N (N (L 4289) (L 4297)) (N (L 4327) (L 4337))))) (N (N (N (N (L 4339) (L 4349)) (N (L 4357) (L 4363))) (N (N (L 4373) (L 4391)) (N (L 4397) (L 4409)))) (N (N (N (L 4421) (L 4423)) (N (L 4441) (L 4447))) (N (N (L 4451) (L 4457)) (N (L 4463) (L 4481)))))) (N (N (N (N (N (L 4483) (L 4493)) (N (L 4507) (L 4513))) (N (N (L 4517) (L 4519)) (N (L 4523) (L 4547)))) (N (N (N (L 4549) (L 4561)) (N (L 4567) (L 4583))) (N (N (L 4591) (L 4597)) (N (L 4603) (L 4621))))) (N (N (N (N (L 4637) (L 4639)) (N (L 4643) (L 4649))) (N (N (L 4651) (L 4657)) (N (L 4663) (L 4673)))) (N (N (N (L 4679) (L 4691)) (N (L 4703) (L 4721))) (N (N (L 4723) (L 4729)) (N (L 4733) (L 4751)))))))) (N (N (N (N (N (N (N (L 4759) (L 4783)) (N (L 4787) (L 4789))) (N (N (L 4793) (L 4799)) (N (L 4801) (L 4813)))) (N (N (N (L 4817) (L 4831)) (N (L 4861) (L 4871))) (N (N (L 4877) (L 4889)) (N (L 4903) (L 4909))))) (N (N (N (N (L 4919) (L 4931)) (N (L 4933) (L 4937))) (N (N (L 4943) (L 4951)) (N (L 4957) (L 4967)))) (N (N (N (L 4969) (L 4973)) (N (L 4987) (L 4993))) (N (N (L 4999) (L 5003)) (N (L 5009) (L 5011)))))) (N (N (N (N (N (L 5021) (L 5023)) (N (L 5039) (L 5051))) (N (N (L 5059) (L 5077)) (N (L 5081) (L 5087)))) (N (N (N (L 5099) (L 5101)) (N (L 5107) (L 5113))) (N (N (L 5119) (L 5147)) (N (L 5153) (L 5167))))) (N (N (N (N (L 5171) (L 5179)) (N (L 5189) (L 5197))) (N (N (L 5209) (L 5227)) (N (L 5231) (L 5233)))) (N (N (N (L 5237) (L 5261)) (N (L 5273) (L 5279))) (N (N (L 5281) (L 5297)) (N (L 5303) (L 5309))))))) (N (N (N (N (N (N (L 5323) (L 5333)) (N (L 5347) (L 5351))) (N (N (L 5381) (L 5387)) (N (L 5393) (L 5399)))) (N (N (N (L 5407) (L 5413)) (N (L 5417) (L 5419))) (N (N (L 5431) (L 5437)) (N (L 5441) (L 5443))))) (N (N (N (N (L 5449) (L 5471)) (N (L 5477) (L 5479))) (N (N (L 5483) (L 5501)) (N (L 5503) (L 5507)))) (N (N (N (L 5519) (L 5521)) (N (L 5527) (L 5531))) (N (N (L 5557) (L 5563)) (N (L 5569) (L 5573)))))) (N (N (N (N (N (L 5581) (L 5591)) (N (L 5623) (L 5639))) (N (N (L 5641) (L 5647)) (N (L 5651) (L 5653)))) (N (N (N (L 5657) (L 5659)) (N (L 5669) (L 5683))) (N (N (L 5689) (L 5693)) (N (L 5701) (L 5711))))) (N (N (N (N (L 5717) (L 5737)) (N (L 5741) (L 5743))) (N (N (L 5749) (L 5779)) (N (L 5783) (L 5791)))) (N (N (N (L 5801) (L 5807)) (N (L 5813) (L 5821))) (N (N (L 5827) (L 5839)) (N (L 5843) (L 5849))))))))) (N (N (N (N (N (N (N (N (L 5851) (L 5857)) (N (L 5861) (L 5867))) (N (N (L 5869) (L 5879)) (N (L 5881) (L 5897)))) (N (N (N (L 5903) (L 5923)) (N (L 5927) (L 5939))) (N (N (L 5953) (L 5981)) (N (L 5987) (L 6007))))) (N (N (N (N (L 6011) (L 6029)) (N (L 6037) (L 6043))) (N (N (L 6047) (L 6053)) (N (L 6067) (L 6073)))) (N (N (N (L 6079) (L 6089)) (N (L 6091) (L 6101))) (N (N (L 6113) (L 6121)) (N (L 6131) (L 6133)))))) (N (N (N (N (N (L 6143) (L 6151)) (N (L 6163) (L 6173))) (N (N (L 6197) (L 6199)) (N (L 6203) (L 6211)))) (N (N (N (L 6217) (L 6221)) (N (L 6229) (L 6247))) (N (N (L 6257) (L 6263)) (N (L 6269) (L 6271))))) (N (N (N (N (L 6277) (L 6287)) (N (L 6299) (L 6301))) (N (N (L 6311) (L 6317)) (N (L 6323) (L 6329)))) (N (N (N (L 6337) (L 6343)) (N (L 6353) (L 6359))) (N (N (L 6361) (L 6367)) (N (L 6373) (L 6379))))))) (N (N (N (N (N (N (L 6389) (L 6397)) (N (L 6421) (L 6427))) (N (N (L 6449) (L 6451)) (N (L 6469) (L 6473)))) (N (N (N (L 6481) (L 6491)) (N (L 6521) (L 6529))) (N (N (L 6547) (L 6551)) (N (L 6553) (L 6563))))) (N (N (N (N (L 6569) (L 6571)) (N (L 6577) (L 6581))) (N (N (L 6599) (L 6607)) (N (L 6619) (L 6637)))) (N (N (N (L 6653) (L 6659)) (N (L 6661) (L 6673))) (N (N (L 6679) (L 6689)) (N (L 6691) (L 6701)))))) (N (N (N (N (N (L 6703) (L 6709)) (N (L 6719) (L 6733))) (N (N (L 6737) (L 6761)) (N (L 6763) (L 6779)))) (N (N (N (L 6781) (L 6791)) (N (L 6793) (L 6803))) (N (N (L 6823) (L 6827)) (N (L 6829) (L 6833))))) (N (N (N (N (L 6841) (L 6857)) (N (L 6863) (L 6869))) (N (N (L 6871) (L 6883)) (N (L 6899) (L 6907)))) (N (N (N (L 6911) (L 6917)) (N (L 6947) (L 6949))) (N (N (L 6959) (L 6961)) (N (L 6967) (L 6971)))))))) (N (N (N (N (N (N (N (L 6977) (L 6983)) (N (L 6991) (L 6997))) (N (N (L 7001) (L 7013)) (N (L 7019) (L 7027)))) (N (N (N (L 7039) (L 7043)) (N (L 7057) (L 7069))) (N (N (L 7079) (L 7103)) (N (L 7109) (L 7121))))) (N (N (N (N (L 7127) (L 7129)) (N (L 7151) (L 7159))) (N (N (L 7177) (L 7187)) (N (L 7193) (L 7207)))) (N (N (N (L 7211) (L 7213)) (N (L 7219) (L 7229))) (N (N (L 7237) (L 7243)) (N (L 7247) (L 7253)))))) (N (N (N (N (N (L 7283) (L 7297)) (N (L 7307) (L 7309))) (N (N (L 7321) (L 7331)) (N (L 7333) (L 7349)))) (N (N (N (L 7351) (L 7369)) (N (L 7393) (L 7411))) (N (N (L 7417) (L 7433)) (N (L 7451) (L 7457))))) (N (N (N (N (L 7459) (L 7477)) (N (L 7481) (L 7487))) (N (N (L 7489) (L 7499)) (N (L 7507) (L 7517)))) (N (N (N (L 7523) (L 7529)) (N (L 7537) (L 7541))) (N (N (L 7547) (L 7549)) (N (L 7559) (L 7561))))))) (N (N (N (N (N (N (L 7573) (L 7577)) (N (L 7583) (L 7589))) (N (N (L 7591) (L 7603)) (N (L 7607) (L 7621)))) (N (N (N (L 7639) (L 7643)) (N (L 7649) (L 7669))) (N (N (L 7673) (L 7681)) (N (L 7687) (L 7691))))) (N (N (N (N (L 7699) (L 7703)) (N (L 7717) (L 7723))) (N (N (L 7727) (L 7741)) (N (L 7753) (L 7757)))) (N (N (N (L 7759) (L 7789)) (N (L 7793) (L 7817))) (N (N (L 7823) (L 7829)) (N (L 7841) (L 7853)))))) (N (N (N (N (N (L 7867) (L 7873)) (N (L 7877) (L 7879))) (N (N (L 7883) (L 7901)) (N (L 7907) (L 7919)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))))))

private def kTree : NatTree :=
  N (N (N (N (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 2)) (N (L 3) (L 2)))) (N (N (N (L 5) (L 3)) (N (L 2) (L 3))) (N (N (L 3) (L 2)) (N (L 6) (L 3))))) (N (N (N (N (L 3) (L 2)) (N (L 3) (L 3))) (N (N (L 2) (L 3)) (N (L 5) (L 3)))) (N (N (N (L 4) (L 3)) (N (L 2) (L 3))) (N (N (L 2) (L 6)) (N (L 7) (L 5)))))) (N (N (N (N (N (L 3) (L 2)) (N (L 6) (L 2))) (N (N (L 3) (L 3)) (N (L 6) (L 3)))) (N (N (N (L 3) (L 2)) (N (L 5) (L 2))) (N (N (L 3) (L 2)) (N (L 6) (L 5))))) (N (N (N (N (L 3) (L 2)) (N (L 6) (L 3))) (N (N (L 2) (L 10)) (N (L 3) (L 3)))) (N (N (N (L 3) (L 2)) (N (L 3) (L 3))) (N (N (L 2) (L 18)) (N (L 4) (L 3))))))) (N (N (N (N (N (N (L 2) (L 6)) (N (L 4) (L 3))) (N (N (L 9) (L 2)) (N (L 5) (L 3)))) (N (N (N (L 4) (L 3)) (N (L 3) (L 5))) (N (N (L 3) (L 4)) (N (L 6) (L 4))))) (N (N (N (N (L 5) (L 2)) (N (L 5) (L 2))) (N (N (L 3) (L 5)) (N (L 3) (L 5)))) (N (N (N (L 3) (L 2)) (N (L 11) (L 4))) (N (N (L 4) (L 5)) (N (L 5) (L 5)))))) (N (N (N (N (N (L 3) (L 5)) (N (L 2) (L 6))) (N (N (L 3) (L 6)) (N (L 3) (L 3)))) (N (N (N (L 2) (L 3)) (N (L 5) (L 3))) (N (N (L 3) (L 2)) (N (L 3) (L 3))))) (N (N (N (N (L 3) (L 2)) (N (L 6) (L 5))) (N (N (L 2) (L 6)) (N (L 3) (L 3)))) (N (N (N (L 2) (L 10)) (N (L 6) (L 3))) (N (N (L 6) (L 24)) (N (L 5) (L 9)))))))) (N (N (N (N (N (N (N (L 4) (L 3)) (N (L 3) (L 5))) (N (N (L 6) (L 3)) (N (L 5) (L 5)))) (N (N (N (L 5) (L 6)) (N (L 5) (L 5))) (N (N (L 2) (L 5)) (N (L 2) (L 3))))) (N (N (N (N (L 2) (L 6)) (N (L 4) (L 3))) (N (N (L 2) (L 6)) (N (L 4) (L 3)))) (N (N (N (L 2) (L 13)) (N (L 4) (L 6))) (N (N (L 5) (L 5)) (N (L 5) (L 6)))))) (N (N (N (N (N (L 3) (L 3)) (N (L 6) (L 19))) (N (N (L 3) (L 3)) (N (L 6) (L 3)))) (N (N (N (L 5) (L 6)) (N (L 3) (L 2))) (N (N (L 12) (L 2)) (N (L 3) (L 5))))) (N (N (N (N (L 2) (L 5)) (N (L 2) (L 3))) (N (N (L 5) (L 3)) (N (L 2) (L 6)))) (N (N (N (L 3) (L 3)) (N (L 4) (L 3))) (N (N (L 3) (L 5)) (N (L 2) (L 12))))))) (N (N (N (N (N (N (L 6) (L 5)) (N (L 3) (L 3))) (N (N (L 4) (L 5)) (N (L 6) (L 3)))) (N (N (N (L 3) (L 2)) (N (L 3) (L 5))) (N (N (L 10) (L 4)) (N (L 2) (L 5))))) (N (N (N (N (L 3) (L 2)) (N (L 3) (L 3))) (N (N (L 2) (L 7)) (N (L 4) (L 2)))) (N (N (N (L 3) (L 5)) (N (L 3) (L 3))) (N (N (L 6) (L 7)) (N (L 21) (L 4)))))) (N (N (N (N (N (L 3) (L 2)) (N (L 54) (L 3))) (N (N (L 4) (L 3)) (N (L 2) (L 3)))) (N (N (N (L 6) (L 5)) (N (L 2) (L 3))) (N (N (L 2) (L 5)) (N (L 3) (L 6))))) (N (N (N (N (L 4) (L 4)) (N (L 5) (L 3))) (N (N (L 5) (L 3)) (N (L 4) (L 7)))) (N (N (N (L 5) (L 5)) (N (L 12) (L 6))) (N (N (L 3) (L 2)) (N (L 5) (L 3))))))))) (N (N (N (N (N (N (N (N (L 2) (L 3)) (N (L 5) (L 4))) (N (N (L 3) (L 3)) (N (L 2) (L 6)))) (N (N (N (L 3) (L 2)) (N (L 5) (L 6))) (N (N (L 2) (L 6)) (N (L 4) (L 3))))) (N (N (N (N (L 3) (L 3)) (N (L 5) (L 3))) (N (N (L 3) (L 2)) (N (L 6) (L 5)))) (N (N (N (L 4) (L 10)) (N (L 5) (L 4))) (N (N (L 3) (L 3)) (N (L 2) (L 3)))))) (N (N (N (N (N (L 2) (L 5)) (N (L 5) (L 3))) (N (N (L 3) (L 4)) (N (L 2) (L 6)))) (N (N (N (L 2) (L 5)) (N (L 3) (L 4))) (N (N (L 3) (L 3)) (N (L 2) (L 5))))) (N (N (N (N (L 6) (L 3)) (N (L 5) (L 2))) (N (N (L 5) (L 6)) (N (L 7) (L 3)))) (N (N (N (L 4) (L 2)) (N (L 3) (L 2))) (N (N (L 5) (L 5)) (N (L 2) (L 6))))))) (N (N (N (N (N (N (L 2) (L 3)) (N (L 3) (L 2))) (N (N (L 6) (L 8)) (N (L 7) (L 12)))) (N (N (N (L 7) (L 3)) (N (L 6) (L 5))) (N (N (L 2) (L 6)) (N (L 6) (L 5))))) (N (N (N (N (L 2) (L 5)) (N (L 4) (L 3))) (N (N (L 3) (L 6)) (N (L 5) (L 2)))) (N (N (N (L 12) (L 3)) (N (L 2) (L 3))) (N (N (L 6) (L 3)) (N (L 4) (L 3)))))) (N (N (N (N (N (L 3) (L 2)) (N (L 3) (L 6))) (N (N (L 3) (L 6)) (N (L 3) (L 3)))) (N (N (N (L 6) (L 5)) (N (L 3) (L 4))) (N (N (L 5) (L 3)) (N (L 10) (L 5))))) (N (N (N (N (L 7) (L 7)) (N (L 4) (L 5))) (N (N (L 3) (L 2)) (N (L 3) (L 7)))) (N (N (N (L 8) (L 2)) (N (L 6) (L 5))) (N (N (L 6) (L 8)) (N (L 6) (L 6)))))))) (N (N (N (N (N (N (N (L 2) (L 6)) (N (L 4) (L 3))) (N (N (L 3) (L 3)) (N (L 2) (L 6)))) (N (N (N (L 3) (L 4)) (N (L 3) (L 2))) (N (N (L 3) (L 5)) (N (L 2) (L 7))))) (N (N (N (N (L 8) (L 5)) (N (L 6) (L 5))) (N (N (L 4) (L 2)) (N (L 3) (L 3)))) (N (N (N (L 2) (L 6)) (N (L 8) (L 23))) (N (N (L 3) (L 6)) (N (L 3) (L 5)))))) (N (N (N (N (N (L 7) (L 6)) (N (L 14) (L 3))) (N (N (L 3) (L 6)) (N (L 5) (L 6)))) (N (N (N (L 5) (L 6)) (N (L 3) (L 3))) (N (N (L 2) (L 9)) (N (L 2) (L 5))))) (N (N (N (N (L 7) (L 5)) (N (L 6) (L 7))) (N (N (L 4) (L 5)) (N (L 3) (L 5)))) (N (N (N (L 5) (L 3)) (N (L 4) (L 5))) (N (N (L 2) (L 5)) (N (L 5) (L 3))))))) (N (N (N (N (N (N (L 2) (L 6)) (N (L 3) (L 6))) (N (N (L 7) (L 3)) (N (L 4) (L 5)))) (N (N (N (L 7) (L 6)) (N (L 2) (L 3))) (N (N (L 2) (L 5)) (N (L 7) (L 2))))) (N (N (N (N (L 3) (L 3)) (N (L 3) (L 5))) (N (N (L 3) (L 2)) (N (L 5) (L 14)))) (N (N (N (L 6) (L 2)) (N (L 5) (L 2))) (N (N (L 6) (L 2)) (N (L 5) (L 3)))))) (N (N (N (N (N (L 4) (L 6)) (N (L 4) (L 3))) (N (N (L 2) (L 3)) (N (L 2) (L 7)))) (N (N (N (L 4) (L 6)) (N (L 3) (L 5))) (N (N (L 2) (L 11)) (N (L 3) (L 2))))) (N (N (N (N (L 3) (L 7)) (N (L 2) (L 6))) (N (N (L 5) (L 2)) (N (L 6) (L 4)))) (N (N (N (L 3) (L 11)) (N (L 3) (L 4))) (N (N (L 3) (L 3)) (N (L 6) (L 5)))))))))) (N (N (N (N (N (N (N (N (N (L 2) (L 6)) (N (L 4) (L 3))) (N (N (L 6) (L 8)) (N (L 9) (L 4)))) (N (N (N (L 3) (L 3)) (N (L 6) (L 3))) (N (N (L 2) (L 5)) (N (L 6) (L 14))))) (N (N (N (N (L 3) (L 4)) (N (L 2) (L 7))) (N (N (L 4) (L 3)) (N (L 2) (L 14)))) (N (N (N (L 6) (L 5)) (N (L 5) (L 6))) (N (N (L 5) (L 3)) (N (L 2) (L 9)))))) (N (N (N (N (N (L 3) (L 2)) (N (L 11) (L 21))) (N (N (L 4) (L 5)) (N (L 5) (L 2)))) (N (N (N (L 11) (L 3)) (N (L 3) (L 2))) (N (N (L 3) (L 6)) (N (L 2) (L 3))))) (N (N (N (N (L 7) (L 3)) (N (L 4) (L 2))) (N (N (L 3) (L 6)) (N (L 5) (L 2)))) (N (N (N (L 9) (L 3)) (N (L 4) (L 3))) (N (N (L 2) (L 7)) (N (L 6) (L 12))))))) (N (N (N (N (N (N (L 3) (L 2)) (N (L 9) (L 2))) (N (N (L 5) (L 2)) (N (L 6) (L 3)))) (N (N (N (L 2) (L 5)) (N (L 2) (L 6))) (N (N (L 3) (L 7)) (N (L 5) (L 12))))) (N (N (N (N (L 2) (L 5)) (N (L 6) (L 3))) (N (N (L 10) (L 6)) (N (L 3) (L 5)))) (N (N (N (L 6) (L 2)) (N (L 6) (L 3))) (N (N (L 7) (L 3)) (N (L 3) (L 4)))))) (N (N (N (N (N (L 2) (L 6)) (N (L 4) (L 3))) (N (N (L 3) (L 2)) (N (L 6) (L 7)))) (N (N (N (L 2) (L 5)) (N (L 3) (L 10))) (N (N (L 4) (L 3)) (N (L 3) (L 6))))) (N (N (N (N (L 7) (L 2)) (N (L 6) (L 3))) (N (N (L 2) (L 3)) (N (L 3) (L 11)))) (N (N (N (L 3) (L 5)) (N (L 5) (L 4))) (N (N (L 2) (L 3)) (N (L 6) (L 6)))))))) (N (N (N (N (N (N (N (L 5) (L 5)) (N (L 3) (L 2))) (N (N (L 7) (L 3)) (N (L 2) (L 20)))) (N (N (N (L 6) (L 6)) (N (L 35) (L 5))) (N (N (L 3) (L 6)) (N (L 4) (L 3))))) (N (N (N (N (L 9) (L 5)) (N (L 2) (L 6))) (N (N (L 3) (L 6)) (N (L 3) (L 5)))) (N (N (N (L 2) (L 7)) (N (L 4) (L 3))) (N (N (L 3) (L 6)) (N (L 3) (L 2)))))) (N (N (N (N (N (L 7) (L 2)) (N (L 12) (L 4))) (N (N (L 5) (L 7)) (N (L 14) (L 3)))) (N (N (N (L 4) (L 2)) (N (L 3) (L 3))) (N (N (L 3) (L 6)) (N (L 3) (L 8))))) (N (N (N (N (L 5) (L 7)) (N (L 5) (L 4))) (N (N (L 5) (L 6)) (N (L 3) (L 2)))) (N (N (N (L 10) (L 8)) (N (L 4) (L 3))) (N (N (L 2) (L 9)) (N (L 3) (L 3))))))) (N (N (N (N (N (N (L 10) (L 6)) (N (L 6) (L 6))) (N (N (L 20) (L 3)) (N (L 3) (L 3)))) (N (N (N (L 4) (L 3)) (N (L 3) (L 2))) (N (N (L 6) (L 3)) (N (L 3) (L 2))))) (N (N (N (N (L 3) (L 5)) (N (L 3) (L 2))) (N (N (L 9) (L 4)) (N (L 2) (L 6)))) (N (N (N (L 4) (L 2)) (N (L 3) (L 5))) (N (N (L 5) (L 3)) (N (L 3) (L 5)))))) (N (N (N (N (N (L 7) (L 7)) (N (L 5) (L 6))) (N (N (L 2) (L 3)) (N (L 3) (L 2)))) (N (N (N (L 3) (L 2)) (N (L 10) (L 4))) (N (N (L 3) (L 9)) (N (L 10) (L 5))))) (N (N (N (N (L 3) (L 4)) (N (L 3) (L 2))) (N (N (L 3) (L 6)) (N (L 6) (L 8)))) (N (N (N (L 5) (L 3)) (N (L 3) (L 6))) (N (N (L 3) (L 5)) (N (L 5) (L 3))))))))) (N (N (N (N (N (N (N (N (L 2) (L 3)) (N (L 6) (L 3))) (N (N (L 2) (L 5)) (N (L 2) (L 5)))) (N (N (N (L 3) (L 4)) (N (L 7) (L 7))) (N (N (L 6) (L 12)) (N (L 3) (L 4))))) (N (N (N (N (L 24) (L 5)) (N (L 7) (L 3))) (N (N (L 6) (L 3)) (N (L 4) (L 3)))) (N (N (N (L 3) (L 11)) (N (L 2) (L 5))) (N (N (L 4) (L 4)) (N (L 5) (L 2)))))) (N (N (N (N (N (L 6) (L 4)) (N (L 9) (L 16))) (N (N (L 63) (L 2)) (N (L 5) (L 6)))) (N (N (N (L 3) (L 5)) (N (L 5) (L 5))) (N (N (L 9) (L 3)) (N (L 3) (L 2))))) (N (N (N (N (L 3) (L 5)) (N (L 6) (L 2))) (N (N (L 5) (L 3)) (N (L 3) (L 3)))) (N (N (N (L 5) (L 3)) (N (L 7) (L 3))) (N (N (L 2) (L 3)) (N (L 3) (L 3))))))) (N (N (N (N (N (N (L 7) (L 7)) (N (L 6) (L 3))) (N (N (L 5) (L 2)) (N (L 5) (L 6)))) (N (N (N (L 11) (L 5)) (N (L 9) (L 7))) (N (N (L 5) (L 3)) (N (L 2) (L 6))))) (N (N (N (N (L 3) (L 2)) (N (L 3) (L 5))) (N (N (L 5) (L 4)) (N (L 7) (L 5)))) (N (N (N (L 6) (L 3)) (N (L 2) (L 7))) (N (N (L 3) (L 6)) (N (L 2) (L 14)))))) (N (N (N (N (N (L 2) (L 3)) (N (L 5) (L 5))) (N (N (L 7) (L 9)) (N (L 2) (L 6)))) (N (N (N (L 2) (L 164)) (N (L 2) (L 6))) (N (N (L 4) (L 3)) (N (L 2) (L 6))))) (N (N (N (N (L 6) (L 10)) (N (L 3) (L 3))) (N (N (L 2) (L 9)) (N (L 7) (L 5)))) (N (N (N (L 5) (L 3)) (N (L 6) (L 2))) (N (N (L 6) (L 2)) (N (L 3) (L 5)))))))) (N (N (N (N (N (N (N (L 3) (L 3)) (N (L 6) (L 3))) (N (N (L 7) (L 5)) (N (L 3) (L 4)))) (N (N (N (L 6) (L 6)) (N (L 7) (L 5))) (N (N (L 5) (L 5)) (N (L 3) (L 4))))) (N (N (N (N (L 3) (L 2)) (N (L 6) (L 7))) (N (N (L 5) (L 6)) (N (L 3) (L 4)))) (N (N (N (L 3) (L 2)) (N (L 3) (L 7))) (N (N (L 5) (L 3)) (N (L 6) (L 3)))))) (N (N (N (N (N (L 7) (L 8)) (N (L 5) (L 2))) (N (N (L 5) (L 5)) (N (L 2) (L 10)))) (N (N (N (L 2) (L 5)) (N (L 5) (L 6))) (N (N (L 3) (L 5)) (N (L 8) (L 3))))) (N (N (N (N (L 2) (L 9)) (N (L 7) (L 3))) (N (N (L 2) (L 5)) (N (L 6) (L 5)))) (N (N (N (L 3) (L 3)) (N (L 4) (L 5))) (N (N (L 3) (L 2)) (N (L 9) (L 2))))))) (N (N (N (N (N (N (L 7) (L 7)) (N (L 3) (L 3))) (N (N (L 2) (L 10)) (N (L 6) (L 7)))) (N (N (N (L 5) (L 6)) (N (L 3) (L 4))) (N (N (L 10) (L 6)) (N (L 3) (L 12))))) (N (N (N (N (L 8) (L 5)) (N (L 4) (L 3))) (N (N (L 6) (L 9)) (N (L 5) (L 3)))) (N (N (N (L 2) (L 5)) (N (L 6) (L 7))) (N (N (L 3) (L 3)) (N (L 5) (L 5)))))) (N (N (N (N (N (L 4) (L 3)) (N (L 3) (L 2))) (N (N (L 6) (L 6)) (N (L 3) (L 4)))) (N (N (N (L 5) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))))))

private def aTree : NatTree :=
  N (N (N (N (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 2)) (N (L 3) (L 2)))) (N (N (N (L 4) (L 3)) (N (L 2) (L 2))) (N (N (L 2) (L 2)) (N (L 4) (L 2))))) (N (N (N (N (L 2) (L 1)) (N (L 2) (L 2))) (N (N (L 1) (L 2)) (N (L 3) (L 2)))) (N (N (N (L 2) (L 2)) (N (L 1) (L 2))) (N (N (L 1) (L 3)) (N (L 3) (L 2)))))) (N (N (N (N (N (L 2) (L 1)) (N (L 3) (L 1))) (N (N (L 2) (L 1)) (N (L 2) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 2) (L 1))) (N (N (L 1) (L 1)) (N (L 2) (L 2))))) (N (N (N (N (L 1) (L 1)) (N (L 2) (L 1))) (N (N (L 1) (L 3)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 5)) (N (L 2) (L 1))))))) (N (N (N (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (N (L 3) (L 1)) (N (L 2) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 2))) (N (N (L 1) (L 1)) (N (L 2) (L 1))))) (N (N (N (N (L 2) (L 1)) (N (L 2) (L 1))) (N (N (L 1) (L 2)) (N (L 1) (L 2)))) (N (N (N (L 1) (L 1)) (N (L 3) (L 1))) (N (N (L 1) (L 2)) (N (L 2) (L 2)))))) (N (N (N (N (N (L 1) (L 2)) (N (L 1) (L 2))) (N (N (L 1) (L 2)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 2) (L 1))) (N (N (L 1) (L 2)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 2)) (N (L 2) (L 1))) (N (N (L 2) (L 5)) (N (L 1) (L 2)))))))) (N (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 2) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 3)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 3))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 2) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 2))))))) (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 2) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 3) (L 1)))))) (N (N (N (N (N (L 1) (L 1)) (N (L 8) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 2) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))))))) (N (N (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))))) (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 2)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 2) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 2) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))))))) (N (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 3))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))))) (N (N (N (N (N (L 1) (L 1)) (N (L 2) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))))) (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 2)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))))))))) (N (N (N (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 2))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 2)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 2))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 2))))))) (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))))))) (N (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 2)))) (N (N (N (L 1) (L 1)) (N (L 3) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 2) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))))) (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 2) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))))))) (N (N (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 2) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 2))) (N (N (L 5) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))))) (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 12)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))))))) (N (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))))) (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))))))


private def checkPrimes1000 : Bool :=
  (primeTree.get 10 0 == 2) &&
  allRange (fun i =>
    let p := primeTree.get 10 i
    decide (p < 10000) && isPrimeFast p &&
    (if i == 0 then true
     else
       let prev := primeTree.get 10 (i - 1)
       decide (prev < p) && decide (p - (prev + 1) ≤ 64) &&
       allRange (fun x => !isPrimeFast x) 6 (prev + 1) p)) 10 0 1000

private lemma checkPrimes1000_true : checkPrimes1000 = true := by decide +kernel

private lemma count_eq_of_no_primes {a b : ℕ} (hab : a ≤ b)
    (hno : ∀ x, a ≤ x → x < b → ¬ x.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · rw [Nat.count_succ, if_neg (hno m (by omega) (by omega)), add_zero]
      exact ih (by omega) (fun x hx1 hx2 => hno x hx1 (by omega))

private lemma primeTree_spec :
    ∀ i < 1000, (primeTree.get 10 i).Prime ∧ Nat.count Nat.Prime (primeTree.get 10 i) = i := by
  have hchk := checkPrimes1000_true
  unfold checkPrimes1000 at hchk
  rw [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hp0, hall⟩
  intro i
  induction i with
  | zero =>
    intro _
    rw [hp0]
    exact ⟨Nat.prime_two, by decide⟩
  | succ i ih =>
    intro hi
    obtain ⟨hprev_p, hprev_c⟩ := ih (by omega)
    have hrow := allRange_spec _ 10 0 1000 (by decide) hall (i + 1) (by omega) hi
    have hi_ne : (i + 1 == 0) = false := rfl
    simp only [hi_ne, Bool.false_eq_true, ↓reduceIte, show i + 1 - 1 = i by omega,
      Bool.and_eq_true, decide_eq_true_eq] at hrow
    rcases hrow with ⟨⟨hp_lt, hp_fast⟩, ⟨⟨hprev_lt, hgap⟩, hno_b⟩⟩
    have hp_prime : (primeTree.get 10 (i + 1)).Prime :=
      (isPrimeFast_iff (by omega)).mp hp_fast
    refine ⟨hp_prime, ?_⟩
    have hno : ∀ x, primeTree.get 10 i + 1 ≤ x → x < primeTree.get 10 (i + 1) → ¬ x.Prime := by
      intro x hx1 hx2
      have hxb := allRange_spec _ 6 (primeTree.get 10 i + 1) (primeTree.get 10 (i + 1)) (by omega) hno_b x hx1 hx2
      have hxf : isPrimeFast x = false := by simpa using hxb
      intro hxp
      have := (isPrimeFast_iff (by omega)).mpr hxp
      rw [hxf] at this; exact Bool.false_ne_true this
    rw [count_eq_of_no_primes (by omega : primeTree.get 10 i + 1 ≤ primeTree.get 10 (i + 1)) hno,
        Nat.count_succ, if_pos hprev_p, hprev_c]

private lemma pr_eq_primeTree {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 1000) :
    pr n = primeTree.get 10 (n - 1) := by
  unfold pr
  obtain ⟨hp, hc⟩ := primeTree_spec (n - 1) (by omega)
  conv_lhs => rw [← hc]
  exact Nat.nth_count hp

private def cbVal : ℕ → ℕ
  | 2 => 2
  | 3 => 6
  | 4 => 20
  | 5 => 252
  | 6 => 924
  | 7 => 12870
  | 8 => 48620
  | 9 => 705432
  | 10 => 40116600
  | 11 => 155117520
  | 12 => 9075135300
  | 13 => 137846528820
  | 14 => 538257874440
  | 16 => 495918532948104
  | 18 => 118264581564861424
  | 19 => 7219428434016265740
  | 20 => 112186277816662845432
  | 21 => 442512540276836779204
  | 23 => 424784580848791721628840
  | 24 => 26248505381684851188961800
  | 35 => 23362265873332749085315221863910685052043000
  | 54 => 91208366928185711600087718663295946582847985411225264672245111235434562752
  | 63 => 5941597200766830382052873620337113495486801779749334568477712384736659175290655042024947280
  | 164 => 255586585966056377538296275258894150314954509444112910090764142402644279488034494200944492229467007374275252469070949188467922676671371382754554752419095347622000515030960017264543741761106540173329667799725680206353167851110124021927362655978961318182084681183490561774051270678335215924800
  | _ => 0

private lemma cbVal_eq_choose : ∀ k, k ∈ ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 23, 24, 35, 54, 63, 164] : List ℕ) →
    Nat.choose (primeTree.get 10 (k - 1) - 1) ((primeTree.get 10 (k - 1) - 1) / 2) = cbVal k := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact choose_eq_of_fac (m := 1) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 2) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 3) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 5) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 6) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 8) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 9) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 11) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 14) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 15) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 18) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 20) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 21) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 26) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 30) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 33) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 35) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 36) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 41) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 44) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 74) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 125) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 153) (by decide) (by decide +kernel)
  · exact choose_eq_of_fac (m := 485) (by decide) (by decide +kernel)

private def usedKList : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 23, 24, 35, 54, 63, 164]

private def checkAllBounds : Bool :=
  allRange (fun n =>
    let k := kTree.get 10 n
    let a := aTree.get 10 n
    decide (1 < k) && decide (k ≤ 1000) && decide (k ∈ usedKList) &&
    decide (27182818286 ^ a < 10000000000 ^ a * (n * n)) &&
    decide (4 * k * k < n * a * a)) 10 5 1001

private lemma checkAllBounds_true : checkAllBounds = true := by decide +kernel


private def bigNList : List ℕ := [53, 61, 90, 121, 125, 153, 163, 172, 191, 204, 222, 226, 250, 281, 327, 344, 366, 411, 418, 471, 493, 505, 527, 535, 546, 547, 552, 575, 591, 596, 619, 631, 647, 650, 674, 678, 696, 704, 708, 746, 750, 781, 784, 793, 803, 804, 840, 863, 873, 881, 935, 965, 972, 975]

private def checkSmallPrimes : Bool :=
  allRange (fun n =>
    let c := primeTree.get 10 (n - 1) + cbVal (kTree.get 10 n)
    if c < 1000000 then isPrimeFast c else decide (n ∈ bigNList)) 10 5 1001

private lemma checkSmallPrimes_true : checkSmallPrimes = true := by decide +kernel

/-! ### Part 4: Certified ECPP/Pocklington Primality for All 54 Candidates ≥ 10^6 -/

private lemma prime_b_178327 : Nat.Prime 178327 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_1 : checkECPP 40116841 0 28561 35526284 3077852 178327 30 = true := by decide +kernel
private lemma prime_p_1 : Nat.Prime 40116841 := ecpp_step_prime prime_b_178327 (by decide +kernel) chk_p_1
private lemma prime_b_126023 : Nat.Prime 126023 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_2 : checkECPP 1006847 159815 442159 495357 312688 126023 24 = true := by decide +kernel
private lemma prime_p_2 : Nat.Prime 1006847 := ecpp_step_prime prime_b_126023 (by decide +kernel) chk_p_2
private lemma chk_p_3 : checkPock 247191006971 2 1006847 42 = true := by decide +kernel
private lemma prime_p_3 : Nat.Prime 247191006971 := pock_step_prime prime_p_2 (by decide +kernel) chk_p_3
private lemma chk_p_4 : checkECPP 118264581564861707 117057800120322298 38617006225260963 116835445437680906 30272586790009920 247191006971 61 = true := by decide +kernel
private lemma prime_p_4 : Nat.Prime 118264581564861707 := ecpp_step_prime prime_p_3 (by decide +kernel) chk_p_4
private lemma prime_b_505213 : Nat.Prime 505213 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_5 : checkECPP 155117983 0 7776 47924928 4596844 505213 32 = true := by decide +kernel
private lemma prime_p_5 : Nat.Prime 155117983 := ecpp_step_prime prime_b_505213 (by decide +kernel) chk_p_5
private lemma prime_b_119359 : Nat.Prime 119359 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_6 : checkECPP 40117261 0 1 3512116 20099160 119359 30 = true := by decide +kernel
private lemma prime_p_6 : Nat.Prime 40117261 := ecpp_step_prime prime_b_119359 (by decide +kernel) chk_p_6
private lemma prime_b_113731 : Nat.Prime 113731 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_7 : checkECPP 238864741 0 1 195643359 82493020 113731 32 = true := by decide +kernel
private lemma prime_p_7 : Nat.Prime 238864741 := ecpp_step_prime prime_b_113731 (by decide +kernel) chk_p_7
private lemma chk_p_8 : checkECPP 32084080943203 0 4 3697983123716 1914592371756 238864741 49 = true := by decide +kernel
private lemma prime_p_8 : Nat.Prime 32084080943203 := ecpp_step_prime prime_p_7 (by decide +kernel) chk_p_8
private lemma chk_p_9 : checkPock 26248505381684851188962491 2 32084080943203 89 = true := by decide +kernel
private lemma prime_p_9 : Nat.Prime 26248505381684851188962491 := pock_step_prime prime_p_8 (by decide +kernel) chk_p_9
private lemma prime_b_106357 : Nat.Prime 106357 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_10 : checkECPP 364673359 0 9 184227381 308940756 106357 33 = true := by decide +kernel
private lemma prime_p_10 : Nat.Prime 364673359 := ecpp_step_prime prime_b_106357 (by decide +kernel) chk_p_10
private lemma chk_p_11 : checkPock 137846529703 2 364673359 42 = true := by decide +kernel
private lemma prime_p_11 : Nat.Prime 137846529703 := pock_step_prime prime_p_10 (by decide +kernel) chk_p_11
private lemma prime_b_578959 : Nat.Prime 578959 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_12 : checkECPP 1183323721 0 343 579285777 960930388 578959 35 = true := by decide +kernel
private lemma prime_p_12 : Nat.Prime 1183323721 := ecpp_step_prime prime_b_578959 (by decide +kernel) chk_p_12
private lemma chk_p_13 : checkECPP 7150830512251 0 100000 5070149209365 4928423060749 1183323721 47 = true := by decide +kernel
private lemma prime_p_13 : Nat.Prime 7150830512251 := ecpp_step_prime prime_p_12 (by decide +kernel) chk_p_13
private lemma chk_p_14 : checkECPP 7219428434016266707 0 16 1317045439618659431 563655675243146170 7150830512251 67 = true := by decide +kernel
private lemma prime_p_14 : Nat.Prime 7219428434016266707 := ecpp_step_prime prime_p_13 (by decide +kernel) chk_p_14
private lemma prime_b_963097 : Nat.Prime 963097 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_15 : checkECPP 9075136321 0 2401 7361447610 5681931891 963097 38 = true := by decide +kernel
private lemma prime_p_15 : Nat.Prime 9075136321 := ecpp_step_prime prime_b_963097 (by decide +kernel) chk_p_15
private lemma prime_b_122203 : Nat.Prime 122203 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_16 : checkECPP 44485963 0 8 24553822 13753197 122203 30 = true := by decide +kernel
private lemma prime_p_16 : Nat.Prime 44485963 := ecpp_step_prime prime_b_122203 (by decide +kernel) chk_p_16
private lemma chk_p_17 : checkPock 9075136453 2 44485963 38 = true := by decide +kernel
private lemma prime_p_17 : Nat.Prime 9075136453 := pock_step_prime prime_p_16 (by decide +kernel) chk_p_17
private lemma prime_b_256603 : Nat.Prime 256603 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_18 : checkECPP 1028437 81620 740038 734593 966063 256603 24 = true := by decide +kernel
private lemma prime_p_18 : Nat.Prime 1028437 := ecpp_step_prime prime_b_256603 (by decide +kernel) chk_p_18
private lemma chk_p_19 : checkECPP 40117849 0 14641 12544759 28269122 1028437 30 = true := by decide +kernel
private lemma prime_p_19 : Nat.Prime 40117849 := ecpp_step_prime prime_p_18 (by decide +kernel) chk_p_19
private lemma prime_b_239731 : Nat.Prime 239731 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_20 : checkECPP 1675747 0 2 723091 390200 239731 25 = true := by decide +kernel
private lemma prime_p_20 : Nat.Prime 1675747 := ecpp_step_prime prime_b_239731 (by decide +kernel) chk_p_20
private lemma chk_p_21 : checkECPP 35191657 0 25 13958145 7010884 1675747 30 = true := by decide +kernel
private lemma prime_p_21 : Nat.Prime 35191657 := ecpp_step_prime prime_p_20 (by decide +kernel) chk_p_21
private lemma chk_p_22 : checkECPP 127406486368853 4 0 47144656305419 11791771177612 35191657 51 = true := by decide +kernel
private lemma prime_p_22 : Nat.Prime 127406486368853 := ecpp_step_prime prime_p_21 (by decide +kernel) chk_p_22
private lemma chk_p_23 : checkPock 442512540276836780603 2 127406486368853 73 = true := by decide +kernel
private lemma prime_p_23 : Nat.Prime 442512540276836780603 := pock_step_prime prime_p_22 (by decide +kernel) chk_p_23
private lemma prime_b_656273 : Nat.Prime 656273 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_24 : checkPock 11088388609 2 656273 38 = true := by decide +kernel
private lemma prime_p_24 : Nat.Prime 11088388609 := pock_step_prime prime_b_656273 (by decide +kernel) chk_p_24
private lemma chk_p_25 : checkECPP 571720633110215971 0 2 153185840776256223 309989261435240102 11088388609 63 = true := by decide +kernel
private lemma prime_p_25 : Nat.Prime 571720633110215971 := ecpp_step_prime prime_p_24 (by decide +kernel) chk_p_25
private lemma chk_p_26 : checkECPP 1413359202661027376830784567 1157828490436324634233559756 561590161912018234840035197 599864306772905890058118999 528956624060879565085849149 571720633110215971 95 = true := by decide +kernel
private lemma prime_p_26 : Nat.Prime 1413359202661027376830784567 := ecpp_step_prime prime_p_25 (by decide +kernel) chk_p_26
private lemma chk_p_27 : checkECPP 145683873432499045248108953811341843723 116982924181172875817733607287273993293 107415941097397486007608491779251376483 117137234191766047194036393774028149189 39290550621543162274043603469851207552 1413359202661027376830784567 131 = true := by decide +kernel
private lemma prime_p_27 : Nat.Prime 145683873432499045248108953811341843723 := ecpp_step_prime prime_p_26 (by decide +kernel) chk_p_27
private lemma chk_p_28 : checkECPP 4995946470852835876666799301773330613965947926667 3262658919740627511292603625647889380549190482706 1019580912418946097278938633014965431421622025830 2891629012530941616186009080560345423970580195442 1016514585169307439690583637679876981414264231158 145683873432499045248108953811341843723 166 = true := by decide +kernel
private lemma prime_p_28 : Nat.Prime 4995946470852835876666799301773330613965947926667 := ecpp_step_prime prime_p_27 (by decide +kernel) chk_p_28
private lemma chk_p_29 : checkECPP 241407522804172936411707940506256127378212823697117583200114919 164432822066848769404562511462180582427773221769074592366529926 87458121329524602397417082418105037477333619841031601532944933 36835080103756427180094662551142087314084671499821919783459581 141214044715510069224298410505714867561235994248706621798973832 4995946470852835876666799301773330613965947926667 212 = true := by decide +kernel
private lemma prime_p_29 : Nat.Prime 241407522804172936411707940506256127378212823697117583200114919 := ecpp_step_prime prime_p_28 (by decide +kernel) chk_p_29
private lemma chk_p_30 : checkECPP 91208366928185711600087718663295946582847985411225264672245111235434564181 0 1000 78048464476559102621087356685484473372822518164485181624211055575835400638 26966442642121592523247348731057292900167807991307039971638718122486457011 241407522804172936411707940506256127378212823697117583200114919 250 = true := by decide +kernel
private lemma prime_p_30 : Nat.Prime 91208366928185711600087718663295946582847985411225264672245111235434564181 := ecpp_step_prime prime_p_29 (by decide +kernel) chk_p_30
private lemma prime_b_419827 : Nat.Prime 419827 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_31 : checkECPP 9075136883 4897692919 240082985 1741278219 6236902830 419827 38 = true := by decide +kernel
private lemma prime_p_31 : Nat.Prime 9075136883 := ecpp_step_prime prime_b_419827 (by decide +kernel) chk_p_31
private lemma prime_b_250969 : Nat.Prime 250969 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_32 : checkECPP 5015453 1 0 627145 296788 250969 27 = true := by decide +kernel
private lemma prime_p_32 : Nat.Prime 5015453 := ecpp_step_prime prime_b_250969 (by decide +kernel) chk_p_32
private lemma chk_p_33 : checkECPP 40118423 33113617 8702937 23983850 25120909 5015453 30 = true := by decide +kernel
private lemma prime_p_33 : Nat.Prime 40118423 := ecpp_step_prime prime_p_32 (by decide +kernel) chk_p_33
private lemma prime_b_215443 : Nat.Prime 215443 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_34 : checkECPP 9075137479 0 27 7235057425 1682331707 215443 38 = true := by decide +kernel
private lemma prime_p_34 : Nat.Prime 9075137479 := ecpp_step_prime prime_b_215443 (by decide +kernel) chk_p_34
private lemma prime_b_106993 : Nat.Prime 106993 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_35 : checkECPP 1923139 1138169 235466 259177 1868687 106993 25 = true := by decide +kernel
private lemma prime_p_35 : Nat.Prime 1923139 := ecpp_step_prime prime_b_106993 (by decide +kernel) chk_p_35
private lemma chk_p_36 : checkECPP 9075137611 0 4 5924134586 8586084480 1923139 38 = true := by decide +kernel
private lemma prime_p_36 : Nat.Prime 9075137611 := ecpp_step_prime prime_p_35 (by decide +kernel) chk_p_36
private lemma prime_b_835909 : Nat.Prime 835909 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_37 : checkECPP 40119073 0 1 5681369 26318286 835909 30 = true := by decide +kernel
private lemma prime_p_37 : Nat.Prime 40119073 := ecpp_step_prime prime_b_835909 (by decide +kernel) chk_p_37
private lemma prime_b_622513 : Nat.Prime 622513 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_38 : checkECPP 500530873 0 1 74119203 31351561 622513 33 = true := by decide +kernel
private lemma prime_p_38 : Nat.Prime 500530873 := ecpp_step_prime prime_b_622513 (by decide +kernel) chk_p_38
private lemma chk_p_39 : checkECPP 3670389286717 0 2 1167889053500 122693740017 500530873 46 = true := by decide +kernel
private lemma prime_p_39 : Nat.Prime 3670389286717 := ecpp_step_prime prime_p_38 (by decide +kernel) chk_p_39
private lemma chk_p_40 : checkECPP 3707093295712229 8 0 1898728877493175 1279710633541777 3670389286717 56 = true := by decide +kernel
private lemma prime_p_40 : Nat.Prime 3707093295712229 := ecpp_step_prime prime_p_39 (by decide +kernel) chk_p_40
private lemma chk_p_41 : checkPock 424784580848791721631673 2 3707093295712229 83 = true := by decide +kernel
private lemma prime_p_41 : Nat.Prime 424784580848791721631673 := pock_step_prime prime_p_40 (by decide +kernel) chk_p_41
private lemma prime_b_151693 : Nat.Prime 151693 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_42 : checkECPP 20626013 4 0 6970790 1377102 151693 29 = true := by decide +kernel
private lemma prime_p_42 : Nat.Prime 20626013 := ecpp_step_prime prime_b_151693 (by decide +kernel) chk_p_42
private lemma chk_p_43 : checkPock 288764183 2 20626013 33 = true := by decide +kernel
private lemma prime_p_43 : Nat.Prime 288764183 := pock_step_prime prime_p_42 (by decide +kernel) chk_p_43
private lemma chk_p_44 : checkECPP 538257877327 230681947408 461363894816 45032226103 32025633365 288764183 43 = true := by decide +kernel
private lemma prime_p_44 : Nat.Prime 538257877327 := ecpp_step_prime prime_p_43 (by decide +kernel) chk_p_44
private lemma prime_b_200899 : Nat.Prime 200899 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_45 : checkECPP 7232899 0 1 1638782 6947048 200899 27 = true := by decide +kernel
private lemma prime_p_45 : Nat.Prime 7232899 := ecpp_step_prime prime_b_200899 (by decide +kernel) chk_p_45
private lemma chk_p_46 : checkPock 538257877783 2 7232899 43 = true := by decide +kernel
private lemma prime_p_46 : Nat.Prime 538257877783 := pock_step_prime prime_p_45 (by decide +kernel) chk_p_46
private lemma prime_b_120539 : Nat.Prime 120539 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_47 : checkECPP 155121049 74509619 140883490 33946322 22949915 120539 32 = true := by decide +kernel
private lemma prime_p_47 : Nat.Prime 155121049 := ecpp_step_prime prime_b_120539 (by decide +kernel) chk_p_47
private lemma prime_b_189433 : Nat.Prime 189433 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_48 : checkECPP 155121133 0 16 68105610 87111981 189433 32 = true := by decide +kernel
private lemma prime_p_48 : Nat.Prime 155121133 := ecpp_step_prime prime_b_189433 (by decide +kernel) chk_p_48
private lemma prime_b_112501 : Nat.Prime 112501 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_49 : checkECPP 8892097 0 3125 50192 1300866 112501 28 = true := by decide +kernel
private lemma prime_p_49 : Nat.Prime 8892097 := ecpp_step_prime prime_b_112501 (by decide +kernel) chk_p_49
private lemma chk_p_50 : checkECPP 538257878233 0 125 289341314467 393158597272 8892097 43 = true := by decide +kernel
private lemma prime_p_50 : Nat.Prime 538257878233 := ecpp_step_prime prime_p_49 (by decide +kernel) chk_p_50
private lemma prime_b_337097 : Nat.Prime 337097 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_51 : checkPock 2022583 2 337097 25 = true := by decide +kernel
private lemma prime_p_51 : Nat.Prime 2022583 := pock_step_prime prime_b_337097 (by decide +kernel) chk_p_51
private lemma chk_p_52 : checkPock 538257878293 2 2022583 43 = true := by decide +kernel
private lemma prime_p_52 : Nat.Prime 538257878293 := pock_step_prime prime_p_51 (by decide +kernel) chk_p_52
private lemma prime_b_238261 : Nat.Prime 238261 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_53 : checkECPP 155121451 0 4 20589757 2243243 238261 32 = true := by decide +kernel
private lemma prime_p_53 : Nat.Prime 155121451 := ecpp_step_prime prime_b_238261 (by decide +kernel) chk_p_53
private lemma prime_b_164809 : Nat.Prime 164809 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_54 : checkECPP 4618693 0 8 2247967 3500454 164809 27 = true := by decide +kernel
private lemma prime_p_54 : Nat.Prime 4618693 := ecpp_step_prime prime_b_164809 (by decide +kernel) chk_p_54
private lemma chk_p_55 : checkECPP 746622575593 0 1 737818648355 595810537340 4618693 44 = true := by decide +kernel
private lemma prime_p_55 : Nat.Prime 746622575593 := ecpp_step_prime prime_p_54 (by decide +kernel) chk_p_55
private lemma chk_p_56 : checkPock 442512540276836783147 2 746622575593 73 = true := by decide +kernel
private lemma prime_p_56 : Nat.Prime 442512540276836783147 := pock_step_prime prime_p_55 (by decide +kernel) chk_p_56
private lemma prime_b_578719 : Nat.Prime 578719 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_57 : checkECPP 155121523 0 125 80333361 135716636 578719 32 = true := by decide +kernel
private lemma prime_p_57 : Nat.Prime 155121523 := ecpp_step_prime prime_b_578719 (by decide +kernel) chk_p_57
private lemma prime_b_864299 : Nat.Prime 864299 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_58 : checkPock 9075139501 2 864299 38 = true := by decide +kernel
private lemma prime_p_58 : Nat.Prime 9075139501 := pock_step_prime prime_b_864299 (by decide +kernel) chk_p_58
private lemma prime_b_160409 : Nat.Prime 160409 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_59 : checkECPP 8667931 265341 176894 1717715 352665 160409 28 = true := by decide +kernel
private lemma prime_p_59 : Nat.Prime 8667931 := ecpp_step_prime prime_b_160409 (by decide +kernel) chk_p_59
private lemma chk_p_60 : checkECPP 9075139627 0 4 7557843403 5137398729 8667931 38 = true := by decide +kernel
private lemma prime_p_60 : Nat.Prime 9075139627 := ecpp_step_prime prime_p_59 (by decide +kernel) chk_p_60
private lemma prime_b_361549 : Nat.Prime 361549 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_61 : checkECPP 40120963 0 9 8754991 25992311 361549 30 = true := by decide +kernel
private lemma prime_p_61 : Nat.Prime 40120963 := ecpp_step_prime prime_b_361549 (by decide +kernel) chk_p_61
private lemma prime_b_257539 : Nat.Prime 257539 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_62 : checkECPP 3086959 0 1 2703301 1208108 257539 26 = true := by decide +kernel
private lemma prime_p_62 : Nat.Prime 3086959 := ecpp_step_prime prime_b_257539 (by decide +kernel) chk_p_62
private lemma chk_p_63 : checkECPP 40121167 0 3 27319090 1088509 3086959 30 = true := by decide +kernel
private lemma prime_p_63 : Nat.Prime 40121167 := ecpp_step_prime prime_p_62 (by decide +kernel) chk_p_63
private lemma prime_b_677473 : Nat.Prime 677473 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_64 : checkECPP 155122183 0 243 138271247 15968747 677473 32 = true := by decide +kernel
private lemma prime_p_64 : Nat.Prime 155122183 := ecpp_step_prime prime_b_677473 (by decide +kernel) chk_p_64
private lemma prime_b_333439 : Nat.Prime 333439 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_65 : checkECPP 9341023 0 216 5679691 3871731 333439 28 = true := by decide +kernel
private lemma prime_p_65 : Nat.Prime 9341023 := ecpp_step_prime prime_b_333439 (by decide +kernel) chk_p_65
private lemma chk_p_66 : checkECPP 8060582024809 0 169 4046164694462 1687425144418 9341023 47 = true := by decide +kernel
private lemma prime_p_66 : Nat.Prime 8060582024809 := ecpp_step_prime prime_p_65 (by decide +kernel) chk_p_66
private lemma chk_p_67 : checkECPP 112186277816662850233 0 1 5165037857568108101 26255321070895470497 8060582024809 71 = true := by decide +kernel
private lemma prime_p_67 : Nat.Prime 112186277816662850233 := ecpp_step_prime prime_p_66 (by decide +kernel) chk_p_67
private lemma prime_b_124183 : Nat.Prime 124183 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_68 : checkECPP 2611051 0 2401 149027 2582561 124183 26 = true := by decide +kernel
private lemma prime_p_68 : Nat.Prime 2611051 := ecpp_step_prime prime_b_124183 (by decide +kernel) chk_p_68
private lemma chk_p_69 : checkECPP 55822075201 0 2476099 16076657581 15924300952 2611051 40 = true := by decide +kernel
private lemma prime_p_69 : Nat.Prime 55822075201 := ecpp_step_prime prime_p_68 (by decide +kernel) chk_p_69
private lemma chk_p_70 : checkPock 2514666479938075087 2 55822075201 66 = true := by decide +kernel
private lemma prime_p_70 : Nat.Prime 2514666479938075087 := pock_step_prime prime_p_69 (by decide +kernel) chk_p_70
private lemma chk_p_71 : checkECPP 2260476500954478788315572759 0 1296 1422640104399792469085753020 21586074505601028396050232 2514666479938075087 95 = true := by decide +kernel
private lemma prime_p_71 : Nat.Prime 2260476500954478788315572759 := ecpp_step_prime prime_p_70 (by decide +kernel) chk_p_71
private lemma chk_p_72 : checkECPP 467457498491382363492811171700887 0 1 29086869191607697938887282982399 440590675641652224732468008676883 2260476500954478788315572759 113 = true := by decide +kernel
private lemma prime_p_72 : Nat.Prime 467457498491382363492811171700887 := ecpp_step_prime prime_p_71 (by decide +kernel) chk_p_72
private lemma chk_p_73 : checkECPP 23362265873332749085315221863910685052047831 0 9 1970378486115373461665190169522504396806757 23263399764827622030037590870508130428018342 467457498491382363492811171700887 149 = true := by decide +kernel
private lemma prime_p_73 : Nat.Prime 23362265873332749085315221863910685052047831 := ecpp_step_prime prime_p_72 (by decide +kernel) chk_p_73
private lemma prime_b_644143 : Nat.Prime 644143 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_74 : checkECPP 9075140323 0 2 3477328985 4514506878 644143 38 = true := by decide +kernel
private lemma prime_p_74 : Nat.Prime 9075140323 := ecpp_step_prime prime_b_644143 (by decide +kernel) chk_p_74
private lemma prime_b_240641 : Nat.Prime 240641 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_75 : checkECPP 97439863 49533434 542335 72399391 64985928 240641 31 = true := by decide +kernel
private lemma prime_p_75 : Nat.Prime 97439863 := ecpp_step_prime prime_b_240641 (by decide +kernel) chk_p_75
private lemma chk_p_76 : checkECPP 538257879517 0 125 421276632766 264816401634 97439863 43 = true := by decide +kernel
private lemma prime_p_76 : Nat.Prime 538257879517 := ecpp_step_prime prime_p_75 (by decide +kernel) chk_p_76
private lemma prime_b_477553 : Nat.Prime 477553 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_77 : checkECPP 40121833 0 1 6749241 13016604 477553 30 = true := by decide +kernel
private lemma prime_p_77 : Nat.Prime 40121833 := ecpp_step_prime prime_b_477553 (by decide +kernel) chk_p_77
private lemma prime_b_136501 : Nat.Prime 136501 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_78 : checkECPP 40121909 4424566 29697650 20388087 13038113 136501 30 = true := by decide +kernel
private lemma prime_p_78 : Nat.Prime 40121909 := ecpp_step_prime prime_b_136501 (by decide +kernel) chk_p_78
private lemma prime_b_202949 : Nat.Prime 202949 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_79 : checkECPP 52777553 9 0 36609530 13640993 202949 30 = true := by decide +kernel
private lemma prime_p_79 : Nat.Prime 52777553 := ecpp_step_prime prime_b_202949 (by decide +kernel) chk_p_79
private lemma chk_p_80 : checkPock 283444698374363 2 52777553 53 = true := by decide +kernel
private lemma prime_p_80 : Nat.Prime 283444698374363 := pock_step_prime prime_p_79 (by decide +kernel) chk_p_80
private lemma chk_p_81 : checkECPP 112186277816662850783 15402197696536272578 13945233049566624999 32170074858806408520 77569735346266401185 283444698374363 71 = true := by decide +kernel
private lemma prime_p_81 : Nat.Prime 112186277816662850783 := ecpp_step_prime prime_p_80 (by decide +kernel) chk_p_81
private lemma prime_b_103399 : Nat.Prime 103399 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_82 : checkECPP 40122259 0 343 39975729 40065881 103399 30 = true := by decide +kernel
private lemma prime_p_82 : Nat.Prime 40122259 := ecpp_step_prime prime_b_103399 (by decide +kernel) chk_p_82
private lemma prime_b_345773 : Nat.Prime 345773 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_83 : checkECPP 40122293 1 0 17636178 33506438 345773 30 = true := by decide +kernel
private lemma prime_p_83 : Nat.Prime 40122293 := ecpp_step_prime prime_b_345773 (by decide +kernel) chk_p_83
private lemma prime_b_194377 : Nat.Prime 194377 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_84 : checkECPP 99728479 0 9 46072730 64185317 194377 31 = true := by decide +kernel
private lemma prime_p_84 : Nat.Prime 99728479 := ecpp_step_prime prime_b_194377 (by decide +kernel) chk_p_84
private lemma chk_p_85 : checkECPP 9075141253 0 32 7943688085 3538296591 99728479 38 = true := by decide +kernel
private lemma prime_p_85 : Nat.Prime 9075141253 := ecpp_step_prime prime_p_84 (by decide +kernel) chk_p_85
private lemma prime_b_184777 : Nat.Prime 184777 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_86 : checkECPP 4091564401 0 1874161 3284308863 3391198431 184777 36 = true := by decide +kernel
private lemma prime_p_86 : Nat.Prime 4091564401 := ecpp_step_prime prime_b_184777 (by decide +kernel) chk_p_86
private lemma chk_p_87 : checkECPP 23088415880317321 0 14641 21590778229481329 8418218739800898 4091564401 59 = true := by decide +kernel
private lemma prime_p_87 : Nat.Prime 23088415880317321 := ecpp_step_prime prime_p_86 (by decide +kernel) chk_p_87
private lemma chk_p_88 : checkECPP 26248505381684851188967807 22498718898587015304829531 18748932415489179420691255 3228487927690993015874900 19127185285956551981084672 23088415880317321 89 = true := by decide +kernel
private lemma prime_p_88 : Nat.Prime 26248505381684851188967807 := ecpp_step_prime prime_p_87 (by decide +kernel) chk_p_88
private lemma prime_b_226753 : Nat.Prime 226753 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_89 : checkECPP 155123599 0 1 78927132 17672785 226753 32 = true := by decide +kernel
private lemma prime_p_89 : Nat.Prime 155123599 := ecpp_step_prime prime_b_226753 (by decide +kernel) chk_p_89
private lemma prime_b_103681 : Nat.Prime 103681 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_90 : checkECPP 659048959 0 81 182129463 530270631 103681 34 = true := by decide +kernel
private lemma prime_p_90 : Nat.Prime 659048959 := ecpp_step_prime prime_b_103681 (by decide +kernel) chk_p_90
private lemma chk_p_91 : checkECPP 495918532954267 0 8 245590750635376 41432115366365 659048959 53 = true := by decide +kernel
private lemma prime_p_91 : Nat.Prime 495918532954267 := ecpp_step_prime prime_p_90 (by decide +kernel) chk_p_91
private lemma prime_b_534101 : Nat.Prime 534101 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_92 : checkECPP 76926397 64384292 17280729 72953073 48300847 534101 31 = true := by decide +kernel
private lemma prime_p_92 : Nat.Prime 76926397 := ecpp_step_prime prime_b_534101 (by decide +kernel) chk_p_92
private lemma chk_p_93 : checkECPP 18216175266811 7517786618047 11083916167635 9356795361435 11784332933063 76926397 49 = true := by decide +kernel
private lemma prime_p_93 : Nat.Prime 18216175266811 := ecpp_step_prime prime_p_92 (by decide +kernel) chk_p_93
private lemma chk_p_94 : checkECPP 95325244556744437 0 5 45450045759864682 52815049000740998 18216175266811 61 = true := by decide +kernel
private lemma prime_p_94 : Nat.Prime 95325244556744437 := ecpp_step_prime prime_p_93 (by decide +kernel) chk_p_94
private lemma chk_p_95 : checkECPP 60661629303162373532778435901 0 7776 10812683940752559304020542308 7826832486752471823155063131 95325244556744437 100 = true := by decide +kernel
private lemma prime_p_95 : Nat.Prime 60661629303162373532778435901 := ecpp_step_prime prime_p_94 (by decide +kernel) chk_p_95
private lemma chk_p_96 : checkECPP 3973000057687641526102937106619411913101 0 7776 877273651349634764816611099165673367193 955486951616293661932567974363426266810 60661629303162373532778435901 136 = true := by decide +kernel
private lemma prime_p_96 : Nat.Prime 3973000057687641526102937106619411913101 := ecpp_step_prime prime_p_95 (by decide +kernel) chk_p_96
private lemma chk_p_97 : checkECPP 893714127374211044330136450027088647805833571000760071 0 81 813893197079609606488799222905310623468394196961699409 305153698843128693140229193433949669392519199295081640 3973000057687641526102937106619411913101 184 = true := by decide +kernel
private lemma prime_p_97 : Nat.Prime 893714127374211044330136450027088647805833571000760071 := ecpp_step_prime prime_p_96 (by decide +kernel) chk_p_97
private lemma chk_p_98 : checkECPP 13621358270292635192879143442000415683459696711861943179293334251 0 16 4260453727321586452613712354076528376726742317690828642726593186 10137204492821517444910674128470879540236225958129304372931793775 893714127374211044330136450027088647805833571000760071 218 = true := by decide +kernel
private lemma prime_p_98 : Nat.Prime 13621358270292635192879143442000415683459696711861943179293334251 := ecpp_step_prime prime_p_97 (by decide +kernel) chk_p_98
private lemma chk_p_99 : checkECPP 301092132720280291079045701689991863867854043877861244307587397304861156244059 85511876083932191106964550613226344764826237540758977864006421239644457632224 214379879018669685168967968047632414309052998013632385254537694087812995590985 64485558343789611974132975872128533049525042380262236132177622393268546366203 173076175756445740073380876432763572756406529618082064880244888944135793980131 13621358270292635192879143442000415683459696711861943179293334251 262 = true := by decide +kernel
private lemma prime_p_99 : Nat.Prime 301092132720280291079045701689991863867854043877861244307587397304861156244059 := ecpp_step_prime prime_p_98 (by decide +kernel) chk_p_99
private lemma chk_p_100 : checkECPP 486778360798071629110112897333525056241934414374850466152896610225494584024667711701 0 36 310729628534437782354807001267743942735193986811017149205959202000474560160179613893 292397470070810404755664930708887566564069875504359119088482621444414623939106200562 301092132720280291079045701689991863867854043877861244307587397304861156244059 283 = true := by decide +kernel
private lemma prime_p_100 : Nat.Prime 486778360798071629110112897333525056241934414374850466152896610225494584024667711701 := ecpp_step_prime prime_p_99 (by decide +kernel) chk_p_100
private lemma chk_p_101 : checkECPP 5941597200766830382052873620337113495486801779749334568477712384736659175290655042024953453 4 0 3191156737878255609524082744890018527844804855586370342806235974166805347477713433279360750 5278727836268988547998003877529795871000691505304355647796929398556520868373577721248314374 486778360798071629110112897333525056241934414374850466152896610225494584024667711701 306 = true := by decide +kernel
private lemma prime_p_101 : Nat.Prime 5941597200766830382052873620337113495486801779749334568477712384736659175290655042024953453 := ecpp_step_prime prime_p_100 (by decide +kernel) chk_p_101
private lemma prime_b_472939 : Nat.Prime 472939 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_102 : checkPock 155123993 2 472939 32 = true := by decide +kernel
private lemma prime_p_102 : Nat.Prime 155123993 := pock_step_prime prime_b_472939 (by decide +kernel) chk_p_102
private lemma prime_b_309571 : Nat.Prime 309571 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_103 : checkECPP 471743443 0 1 406337582 223472751 309571 33 = true := by decide +kernel
private lemma prime_p_103 : Nat.Prime 471743443 := ecpp_step_prime prime_b_309571 (by decide +kernel) chk_p_103
private lemma chk_p_104 : checkECPP 538257881131 0 2 297241920186 30601581334 471743443 43 = true := by decide +kernel
private lemma prime_p_104 : Nat.Prime 538257881131 := ecpp_step_prime prime_p_103 (by decide +kernel) chk_p_104
private lemma prime_b_943909 : Nat.Prime 943909 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_105 : checkECPP 26419423 0 27 20226339 22910680 943909 29 = true := by decide +kernel
private lemma prime_p_105 : Nat.Prime 26419423 := ecpp_step_prime prime_b_943909 (by decide +kernel) chk_p_105
private lemma chk_p_106 : checkECPP 31729383949 0 537824 15999092890 16754127747 26419423 39 = true := by decide +kernel
private lemma prime_p_106 : Nat.Prime 31729383949 := ecpp_step_prime prime_p_105 (by decide +kernel) chk_p_106
private lemma chk_p_107 : checkECPP 1866139477487907757 0 8 480762796633077129 470613598196692708 31729383949 65 = true := by decide +kernel
private lemma prime_p_107 : Nat.Prime 1866139477487907757 := ecpp_step_prime prime_p_106 (by decide +kernel) chk_p_107
private lemma chk_p_108 : checkECPP 13314124724168037039189307521751 0 1 13215473154552041737633611548709 5553929531298290289338016131558 1866139477487907757 108 = true := by decide +kernel
private lemma prime_p_108 : Nat.Prime 13314124724168037039189307521751 := ecpp_step_prime prime_p_107 (by decide +kernel) chk_p_108
private lemma chk_p_109 : checkECPP 156822697646949977958174371467153964741902873 0 759375 10669662281811194297571806197327300176379372 153694541725057149865025912406491344635928923 13314124724168037039189307521751 151 = true := by decide +kernel
private lemma prime_p_109 : Nat.Prime 156822697646949977958174371467153964741902873 := ecpp_step_prime prime_p_108 (by decide +kernel) chk_p_109
private lemma chk_p_110 : checkECPP 590397623675564341718125113825061403169311587929913 125 0 255953932333227110896859997152680108671842808332078 473070144566915040893850265218617186777771862187303 156822697646949977958174371467153964741902873 173 = true := by decide +kernel
private lemma prime_p_110 : Nat.Prime 590397623675564341718125113825061403169311587929913 := ecpp_step_prime prime_p_109 (by decide +kernel) chk_p_110
private lemma chk_p_111 : checkECPP 69048619778346120810231039724387973545814967203245886663657 59607382219698157374005829272660734007372643793283762444595 50166144661050193937780618820933494468930320383321638225533 21414916074649884863163021583808895949498892710199418576767 42718843197805395026493610182330714666409310584549420694370 590397623675564341718125113825061403169311587929913 200 = true := by decide +kernel
private lemma prime_p_111 : Nat.Prime 69048619778346120810231039724387973545814967203245886663657 := ecpp_step_prime prime_p_110 (by decide +kernel) chk_p_111
private lemma chk_p_112 : checkECPP 218375926855788575519269095473937990969261355722864080262512459089 1 0 103070302282631358957877010933486432357940697485208312035625546029 196248521043963718676968164715560346001667097417529015956344948086 69048619778346120810231039724387973545814967203245886663657 222 = true := by decide +kernel
private lemma prime_p_112 : Nat.Prime 218375926855788575519269095473937990969261355722864080262512459089 := ecpp_step_prime prime_p_111 (by decide +kernel) chk_p_112
private lemma chk_p_113 : checkECPP 400689579185871021369629342790069404713089384874208440673767519152490443329 263824982179436810587167008388898981298832159584131359007853577408446465900 309446514514914880847987786522622455770251234680823719563158224656461125043 113613896662025809076266720387499459286782319577471446453968881667180176707 261261526965715570029439561172364429798272994093389206144948266789601372903 218375926855788575519269095473937990969261355722864080262512459089 252 = true := by decide +kernel
private lemma prime_p_113 : Nat.Prime 400689579185871021369629342790069404713089384874208440673767519152490443329 := ecpp_step_prime prime_p_112 (by decide +kernel) chk_p_113
private lemma chk_p_114 : checkECPP 804183985426043139888846090979669295258034901537394720850361192166899516753579 43804850136210158410303570360710188358678242639498979797395264493639385891267 29203233424140105606869046907140125572452161759665986531596842995759590594178 255718974007083214674967073855095481159039408579014964234950864753457473325395 132698263203509970069175286409830474314815717089716554041372798707704169784633 400689579185871021369629342790069404713089384874208440673767519152490443329 263 = true := by decide +kernel
private lemma prime_p_114 : Nat.Prime 804183985426043139888846090979669295258034901537394720850361192166899516753579 := ecpp_step_prime prime_p_113 (by decide +kernel) chk_p_114
private lemma chk_p_115 : checkECPP 17130718692181942193126716473949200303128995926386389851960514564433688971179956665451911 9405653727020131539292420873591270829449251978400347861272076488681752047991452644543018 11980675382074068423903852740377247320675833294395695191501555847265731022387620651512649 9913552257935803257679815434984753016545594526654274812471483896587546556918231190050928 3702247623863598859228696097154784195522862019275733372130218997505925997042287960965760 804183985426043139888846090979669295258034901537394720850361192166899516753579 298 = true := by decide +kernel
private lemma prime_p_115 : Nat.Prime 17130718692181942193126716473949200303128995926386389851960514564433688971179956665451911 := ecpp_step_prime prime_p_114 (by decide +kernel) chk_p_115
private lemma chk_p_116 : checkECPP 44489195933781575517122194004937979053638733839039777987149421102026199031917167994415740745643 22276834473542283979814837129601236346079246176907963867111962836359842741557275268631118460530 14872713986795853467379051504488988776892750289530692493766143414471057311437311026702911032159 35493285392431016289982199330124910630565614545872892220670380574898692669854620177288451059625 40750442950330995127033462060578086798008993856704667834390944773261870974478237393776106781953 17130718692181942193126716473949200303128995926386389851960514564433688971179956665451911 319 = true := by decide +kernel
private lemma prime_p_116 : Nat.Prime 44489195933781575517122194004937979053638733839039777987149421102026199031917167994415740745643 := ecpp_step_prime prime_p_115 (by decide +kernel) chk_p_116
private lemma chk_p_117 : checkECPP 88326559659036836426439386663834041445436493271121406813255972259956490453378186725450793546266867595497 65894417523408433524486526558733332506912939424487398733698899939967540496964678985653766613881631380718 72437125646300051037556110756054372613982309296422317756903046033297650900918618743094566135827325276565 68882711482058925925291834487319458743460806399104792514133899536733628213897234479791192853984120575990 86342105491818979752141566535217261975638252765420625219844805391585880197172190555903566486439399622176 44489195933781575517122194004937979053638733839039777987149421102026199031917167994415740745643 350 = true := by decide +kernel
private lemma prime_p_117 : Nat.Prime 88326559659036836426439386663834041445436493271121406813255972259956490453378186725450793546266867595497 := ecpp_step_prime prime_p_116 (by decide +kernel) chk_p_117
private lemma chk_p_118 : checkECPP 51083025852879224625351309723672038392337923695959316356173405582968641438379510345538221890213258819680632342233 47796983254155999649451517870102492063006244393880062087647630954824459825384337165415880131193692462859071197408 31864655502770666432967678580068328042004162929253374725098420636549639883589558110277253420795794975239380798272 16358822683226859262685215671754401663128570380944009283653952956400363213123232049132991484244139044429826075706 16850343408489998091516766420990975176951192254362387715023115128889737500926132346056263710290632832518720239983 88326559659036836426439386663834041445436493271121406813255972259956490453378186725450793546266867595497 379 = true := by decide +kernel
private lemma prime_p_118 : Nat.Prime 51083025852879224625351309723672038392337923695959316356173405582968641438379510345538221890213258819680632342233 := ecpp_step_prime prime_p_117 (by decide +kernel) chk_p_118
private lemma chk_p_119 : checkECPP 185400325366233034821453040700617506764844121558725175108564352721611999721579115962140251509519624515549652452752876217 1 0 16973449296511575239440699083794680581062364304190149716901058882990555594960143828013575937000731164581646845242329455 13357703915835404835922905214127326094853485688170580954337480750227786397920918441673584084248395937338024240562966546 51083025852879224625351309723672038392337923695959316356173405582968641438379510345538221890213258819680632342233 401 = true := by decide +kernel
private lemma prime_p_119 : Nat.Prime 185400325366233034821453040700617506764844121558725175108564352721611999721579115962140251509519624515549652452752876217 := ecpp_step_prime prime_p_118 (by decide +kernel) chk_p_119
private lemma chk_p_120 : checkECPP 34049325954484795544064315283790506969883917456624554584213169079653649902921433669913433634922292798523594130632289356427077 891239809036030878566532678311864768962710214723401059982825375184510139680591032693563920155669367856985879949220106224594 23293710509013884281753898641401581159231085114231970429463996303225440028401349801737998370051974777587053340387672975101114 13319787242100065163562099599871368119655605266820395477991491803144535676915641323819799651945933627731000163242351145814970 14826684801935623623232536853135154108833447932723596404850502035319551232392342409952477560295745939151097808644045839625170 185400325366233034821453040700617506764844121558725175108564352721611999721579115962140251509519624515549652452752876217 418 = true := by decide +kernel
private lemma prime_p_120 : Nat.Prime 34049325954484795544064315283790506969883917456624554584213169079653649902921433669913433634922292798523594130632289356427077 := ecpp_step_prime prime_p_119 (by decide +kernel) chk_p_120
private lemma chk_p_121 : checkECPP 368039164242026155035791183902491589837475263788654810500760144611137486254691961776516567283373468773030529009537261035648091349 0 16 16940842445502255725468824912294473610117849797223317425760923337232632974143678754105364237369844665314611968106446089669356756 259375564787188729305918788856066586788983446476942258629696042451837268177131339759951621697487778050838381632357116382627831037 34049325954484795544064315283790506969883917456624554584213169079653649902921433669913433634922292798523594130632289356427077 432 = true := by decide +kernel
private lemma prime_p_121 : Nat.Prime 368039164242026155035791183902491589837475263788654810500760144611137486254691961776516567283373468773030529009537261035648091349 := ecpp_step_prime prime_p_120 (by decide +kernel) chk_p_121
private lemma chk_p_122 : checkECPP 92131980063034891442419678648678524667194857734741536022276288520782176337257767294941034631815133260579828295001058799051668715315863 16409406467627735767109998423512316081726727908228548159811732278284023985856670983885601715499541359954848824341561492966530977124832 54698021558759119223699994745041053605755759694095160532705774260946746619522236612952005718331804533182829414471871643221769923749440 16270306532918885055857068584584512908414546497081775392618023206112832544661168650788986212756404866865614666645294990991476770741642 7299252707628272652217025806501461861303659477164707012192921554179888191427780537065897674708807972669134946580931423003443370243085 368039164242026155035791183902491589837475263788654810500760144611137486254691961776516567283373468773030529009537261035648091349 450 = true := by decide +kernel
private lemma prime_p_122 : Nat.Prime 92131980063034891442419678648678524667194857734741536022276288520782176337257767294941034631815133260579828295001058799051668715315863 := ecpp_step_prime prime_p_121 (by decide +kernel) chk_p_122
private lemma chk_p_123 : checkECPP 64718189726165728234542935718348659900412148914304794335075393590364440199921382174253467311452302064502015473139904054380668193263733777140195699 61546111083679194526491209989660736081975369952107154094731465367126931493425328342362801731382886584206886074707372607901824170078867771062654083 62603470631174705762508451899223377354787629606173034174846108108206101062257346286326356924739358410971929207518216423394772177807156439755167955 61540004127759241182639374280346720819801431681291596460550666853352407960606462824305625171445225715757015885021290448299041990419684159146634899 61549964650081509358594796137404599673344680876655243063119073388167711213106230481219160932813290883239301436894572524592384809105647205609226833 92131980063034891442419678648678524667194857734741536022276288520782176337257767294941034631815133260579828295001058799051668715315863 489 = true := by decide +kernel
private lemma prime_p_123 : Nat.Prime 64718189726165728234542935718348659900412148914304794335075393590364440199921382174253467311452302064502015473139904054380668193263733777140195699 := ecpp_step_prime prime_p_122 (by decide +kernel) chk_p_123
private lemma chk_p_124 : checkECPP 79587935227333807251011830123510853914779659248944283109282867891459641550879830492529475125145577597750897281427796780289368134446807896160191077359418357 25553488839927319245960169700280553056078104715910175810942145403061956322695155246005422119206954889330635720629943526789862856036801643790539474018224284 43564970969062815247644056508023986675645289560254878243722386232527851398756713661513439787853162458804056240895894611289697948840137061247090008465288975 28263299805966632496159385882677618544882766545641787536595440534629669983323621266678346678933093606579232180509125808312656226569681591103694214883115200 79497279649759465903783384381050310865850386542104145862769260796389478267040278659290412709443444462765690184111063607675050681498914188974952717351268496 64718189726165728234542935718348659900412148914304794335075393590364440199921382174253467311452302064502015473139904054380668193263733777140195699 519 = true := by decide +kernel
private lemma prime_p_124 : Nat.Prime 79587935227333807251011830123510853914779659248944283109282867891459641550879830492529475125145577597750897281427796780289368134446807896160191077359418357 := ecpp_step_prime prime_p_123 (by decide +kernel) chk_p_124
private lemma chk_p_125 : checkECPP 106868689724883153031477410194097286865418256948001159752067302932954720183482663883147432173827472748308094640267580331935056751494861108998173676435486422956417 79995276519210781216544494180376916484055771282714318410904179973205872418045502789724393673976119951949918795054095219226241311060480830127287898150539544669056 52913542280936297992193493546395147882682723713045408532212660711443467693186348199453114565598787676550206702978490066884024200545213882427945640964158969650686 98188507597711339972431167237737873576428088844998506835123429218671467877949943299970091573972378289471758848950994778527850065354914383723332716930462665833904 99553858222076388665460458094867029510768411123156424958863897513068987744177950324167686924892403134064608220240286525342633119922453689987813955395639617284020 79587935227333807251011830123510853914779659248944283109282867891459641550879830492529475125145577597750897281427796780289368134446807896160191077359418357 539 = true := by decide +kernel
private lemma prime_p_125 : Nat.Prime 106868689724883153031477410194097286865418256948001159752067302932954720183482663883147432173827472748308094640267580331935056751494861108998173676435486422956417 := ecpp_step_prime prime_p_124 (by decide +kernel) chk_p_125
private lemma chk_p_126 : checkECPP 7209789283599517036115592001334579361088577286739950241513468525068857242458474436192249164235863066748050951659750861024713018962896172342749668352985033466424355349 5782728279371293726897320238518701405060776364282997080995799245917810554950659530732508538706910108764872665640238712894580712906020765418735033267949168881539063973 1451889091714356805893016158567607816344325147275347973492709988922254622480948208424255971059319050260564793206908854921482802283048452831573466060971101432217924199 1537036410308278354333643221196691730324052278729305650877286869517954913411789188717488604922297112950989156842362705940112777299418682913293575263965160872301579506 6834537612528278897345516589193511361543827957033918154951731864296484370418826221838183277265043230932031152069562164843559075879357656565074627469246537289179847773 106868689724883153031477410194097286865418256948001159752067302932954720183482663883147432173827472748308094640267580331935056751494861108998173676435486422956417 555 = true := by decide +kernel
private lemma prime_p_126 : Nat.Prime 7209789283599517036115592001334579361088577286739950241513468525068857242458474436192249164235863066748050951659750861024713018962896172342749668352985033466424355349 := ecpp_step_prime prime_p_125 (by decide +kernel) chk_p_126
private lemma chk_p_127 : checkECPP 87744404504320035844525111000434065710415537169227660670461418320548404759594306579959878042066250839138698942690691969843797174414685004063233790065690514641009425524179561 0 6859 40069974353470783039239259410702613204820938782900843911106968036744226086965674974163157139471846704135108867776491471846793632086146044075656975889249875825599096885320226 24949178903205077407172131966362140292328658715238131433079209735824264155249919006774439164312683144358781731908198076615489381200046270394157765930549966958698795029938046 7209789283599517036115592001334579361088577286739950241513468525068857242458474436192249164235863066748050951659750861024713018962896172342749668352985033466424355349 579 = true := by decide +kernel
private lemma prime_p_127 : Nat.Prime 87744404504320035844525111000434065710415537169227660670461418320548404759594306579959878042066250839138698942690691969843797174414685004063233790065690514641009425524179561 := ecpp_step_prime prime_p_126 (by decide +kernel) chk_p_127
private lemma chk_p_128 : checkECPP 759294652124865240348468256026058920682187576639759742780922562716007605053846930196412557841378603245238344733710252542029119898084569772565590204456757995988814840472434223935817374121 542353322946332314534620182875756371915848269028399816272087544797148289324176378711723255600984716603741674809793037530020799927203264123261135860326255711420582028908881588525583838640 325411993767799388720772109725453823149508961417039889763252526878288973594505827227033953360590829962245004885875822518012479956321958473956681516195753426852349217345328953115350303159 585291362935326533198704019663922797470176764592455338291102577412786885347125001279238684485504069333752580891499436350428919657348151979374266628365092680765065538082314928258343812971 477518673088674960975174668284178379398765072870352324947693428968224878028268415972784423681419669828790423608980664262004889456321212038884129447636601774893488758692807254349525537040 87744404504320035844525111000434065710415537169227660670461418320548404759594306579959878042066250839138698942690691969843797174414685004063233790065690514641009425524179561 622 = true := by decide +kernel
private lemma prime_p_128 : Nat.Prime 759294652124865240348468256026058920682187576639759742780922562716007605053846930196412557841378603245238344733710252542029119898084569772565590204456757995988814840472434223935817374121 := ecpp_step_prime prime_p_127 (by decide +kernel) chk_p_128
private lemma chk_p_129 : checkECPP 303705712135512098295541726918327151330144115654677660956484530325399585899857910527681880535625358700946616536743515376008620874251750919325375433377202045101581819239140647178193720021427229 295969643227949951837455402660766355420825643605865056554784543026492519488271741636572815148158371278538425831598666069480500770369364591526883958998248489648931731093371211106523771948091394 197313095485299967891636935107177570280550429070576704369856362017661679658847827757715210098772247519025617221065777379653667180246243061017922639332165659765954487395580807404349181298727596 244042370944377562842448455205176027991082149186738349163729326115928172113021215467105120133803259362073990562528621825704318466212740580635206889616143226571518847984558535469720637950418001 163748088958918847576910333303228032154865672525602627585564354695675978414938722191267219681636209543922598161427879071842343589027617988417027628626390502969917802226649087031511333827668962 759294652124865240348468256026058920682187576639759742780922562716007605053846930196412557841378603245238344733710252542029119898084569772565590204456757995988814840472434223935817374121 641 = true := by decide +kernel
private lemma prime_p_129 : Nat.Prime 303705712135512098295541726918327151330144115654677660956484530325399585899857910527681880535625358700946616536743515376008620874251750919325375433377202045101581819239140647178193720021427229 := ecpp_step_prime prime_p_128 (by decide +kernel) chk_p_129
private lemma chk_p_130 : checkECPP 531240131684502642574874651816494252052029365721574628881635796677967239956222067583932884255071246521924183503188701135831746023203714861056777384181637636022575248570396109310434656244157999502782629 390203187633037098197152084653887691237613124526130314146609796276102901672682801999896006914318169736054137033625324290402788982238226555665346576043901831170095030198459825589599789124026050755086055 83055414527190517939809839163760376807732294443561999803861265291412854463047845471953043191188364316728030188020649148324610647090912750091305255968722008772538270608841180622921640667964700669129827 256321514655649507001889473514145685389597431843341917047848948429619102278755856036618240713138035100139506590475848068503469890341274307691063019691429871170284404991023690862525593771602895031983116 318517669647008559709299423008548985029241345017915858820623111736541993283748917009331810060678976817327506608032684792189370018497075331652614518617071514120613297329266056020434250962019031710620535 303705712135512098295541726918327151330144115654677660956484530325399585899857910527681880535625358700946616536743515376008620874251750919325375433377202045101581819239140647178193720021427229 671 = true := by decide +kernel
private lemma prime_p_130 : Nat.Prime 531240131684502642574874651816494252052029365721574628881635796677967239956222067583932884255071246521924183503188701135831746023203714861056777384181637636022575248570396109310434656244157999502782629 := ecpp_step_prime prime_p_129 (by decide +kernel) chk_p_130
private lemma chk_p_131 : checkECPP 135695904625679334884057431771425859233257142114683938724121525756859431765686900720381447188893162815098985876445642037748716765764965293014623475485908551201562478407626835686139150919546005495052426481558973 8 0 74804921852699675127814740076485428981832542978263257629562133979345814246359723356606607913353616337061111068862749854635572526197410399191309260947061100700895021425205587250293446804904019366327718900041753 21272306206274249150620029783147934027554443593556503333669602353252978065855766637075474077652576489580764082991850321463749123523514704122411326357461510505698567775536691867835851202029993490926026938571515 531240131684502642574874651816494252052029365721574628881635796677967239956222067583932884255071246521924183503188701135831746023203714861056777384181637636022575248570396109310434656244157999502782629 699 = true := by decide +kernel
private lemma prime_p_131 : Nat.Prime 135695904625679334884057431771425859233257142114683938724121525756859431765686900720381447188893162815098985876445642037748716765764965293014623475485908551201562478407626835686139150919546005495052426481558973 := ecpp_step_prime prime_p_130 (by decide +kernel) chk_p_131
private lemma chk_p_132 : checkECPP 2854929943488246359659339069264512478006277880242284332127252962356819395439217719028806885093594822703405253770236539128667912264916632996759097314431405209005132824467054265992444194645863157784098783024344723264429522943 2361290192617038733000348021570118749175159255057531265701697293638855786147022877145588134209855662134152583276226553414696961705703425394848232948955645404701503115476216297671929971098433003489219987041451245791778965963 1867650441745831106341356973875725020344040629872778199276141624920892176854828035262369383326116501564899912782216567700726011146490217792937368583479885600397873406485378329351415747551002849194341191058557768319128408983 527685332972512015636390797782582472096462895676477241684337191022251749510989316932180314972042089308965268845484381225452270094297214117631415298405457864453596595539842388132246057004586955360679027830892581345939385021 543183299584107319681984980456903515304869719117119808734780365656245628761293456255886857425383968565323538735506763256222243068187060910338945922314189120476510226972241864091427339927353135036825801752556086010306539191 135695904625679334884057431771425859233257142114683938724121525756859431765686900720381447188893162815098985876445642037748716765764965293014623475485908551201562478407626835686139150919546005495052426481558973 743 = true := by decide +kernel
private lemma prime_p_132 : Nat.Prime 2854929943488246359659339069264512478006277880242284332127252962356819395439217719028806885093594822703405253770236539128667912264916632996759097314431405209005132824467054265992444194645863157784098783024344723264429522943 := ecpp_step_prime prime_p_131 (by decide +kernel) chk_p_132
private lemma chk_p_133 : checkECPP 49815118727517374009902033507817040913310809514438852308128004253089444408056194771096159749462427903956113812417612368862143705059160786628866904752167701305463845993056770747252722289019954106708221269429224720286221413345452759 7960796753735573776013263105552198290651011571726586398238001198143500500621651043599190778625539939811473626844490136191226151604114392855225409571407016111920097032021032701727326802430821014860650106593157366931390945340765835 3940305699087761614793872154032231414164180991764834986358669422610039397530241689398783800610901116482801050329212389650959570779759975571807308165120940985317888820726972109892376885330528664877552984481917898822343469359938724 6073517829275960707861529465460655419339054173315899414817931524249255996705952503698096528344267587117527992601038161872906180312248138497200579486136301815228356389778000466388365944937720332661280268542963166918751722093667260 1370867737875886957827803217731553266110490474149919973954717837949401665289120220650878062436322863286058774168426655308381284117607360008633175574924193373553845460581160694769492630474454334175293099636160917232065852035749956 2854929943488246359659339069264512478006277880242284332127252962356819395439217719028806885093594822703405253770236539128667912264916632996759097314431405209005132824467054265992444194645863157784098783024344723264429522943 768 = true := by decide +kernel
private lemma prime_p_133 : Nat.Prime 49815118727517374009902033507817040913310809514438852308128004253089444408056194771096159749462427903956113812417612368862143705059160786628866904752167701305463845993056770747252722289019954106708221269429224720286221413345452759 := ecpp_step_prime prime_p_132 (by decide +kernel) chk_p_133
private lemma chk_p_134 : checkECPP 3742510239760925274615919973375278649735214497200762096205040703526103779488445800762912289657613283568414918499310385047543141741514770863033004232286081735755378353861584285509210731261944587545957425861243404088068401021342145410607 1128693564372342543138134595144925307063001197568483806791996402650729711274293178007862436563407180758728308753760274855608249096647311847581382228784691317132574424180477800391666728475824558148780810974025788534496819355642869250816 752462376248228362092089730096616871375334131712322537861330935100486474182862118671908291042271453839152205835840183237072166064431541231720921485856460878088382949453651866927777818983883038765853873982683859022997879570428579500544 191251074843809031318240756469724359244579874648284468879236321653575640086497888611400544664787375503316153347040233862239970356873662865110524435079238517570074997561011921740196900948837150750832019303628744970182873196840308552522 863708566196277008505590670941137248707242137000471667120634900447947046006761139866901342616401653322648350428805442545230916713313024768238016924730069775615743257764654561536687004267193788000789952305412304292398901613099147116461 49815118727517374009902033507817040913310809514438852308128004253089444408056194771096159749462427903956113812417612368862143705059160786628866904752167701305463845993056770747252722289019954106708221269429224720286221413345452759 784 = true := by decide +kernel
private lemma prime_p_134 : Nat.Prime 3742510239760925274615919973375278649735214497200762096205040703526103779488445800762912289657613283568414918499310385047543141741514770863033004232286081735755378353861584285509210731261944587545957425861243404088068401021342145410607 := ecpp_step_prime prime_p_133 (by decide +kernel) chk_p_134
private lemma chk_p_135 : checkECPP 149816146719601617598754296260187776481651641396356417416026769024800695938918512216905084648862193033530949971327006575583728442569879273653481148539934555305108902579946829647737754920403583422177961208711802624595229960311986417262443805307 75047049377165930893624601095084785992664087526931786089660904706300905201313540442605515501285328606778026887306663776266431687372666797562968293331692634382893142294221974035044886509293075183651297822545800943674790518152572045752986692814 100062732502887907858166134793446381323552116702575714786214539608401206935084720590140687335047104809037369183075551701688575583163555730083957724442256845843857523058962632046726515345724100244868397096727734591566387357536762727670648923752 28788265062145331796973045672393390741289952038467913610875822004013754937249097576255023370863194520319103642441192905166956022552790586677144180798871380682242066093950149499859643633389119431292198850037183561860349356330922052286029448663 116979960605805680953529594728011669466399605566007379690331827639614027541290366649284481086812443998664419445424246096247519451677083865451280685547921450126041729799254256501252019512913283475786695680127370398185275257822343094162836942980 3742510239760925274615919973375278649735214497200762096205040703526103779488445800762912289657613283568414918499310385047543141741514770863033004232286081735755378353861584285509210731261944587545957425861243404088068401021342145410607 809 = true := by decide +kernel
private lemma prime_p_135 : Nat.Prime 149816146719601617598754296260187776481651641396356417416026769024800695938918512216905084648862193033530949971327006575583728442569879273653481148539934555305108902579946829647737754920403583422177961208711802624595229960311986417262443805307 := ecpp_step_prime prime_p_134 (by decide +kernel) chk_p_135
private lemma chk_p_136 : checkECPP 31631386613310216139808651842624250196714255379698744363100964504829044908925686509625784720823257045677684409213421646141036406148610303837513532242588702362192506772584773284364653019632325087195690539203703697729089542311803466424614862779858437518177 18397847315904921632337685255403900624619515884110494170375050783420975100089429908659895194764547465343142972705765651326929338270110074681002768753342408516785437612625837522538624715500433979287289395251133783373041876650742832512275991616856438148293 5164308018499627124866718668183551052524776388522243977649137062012905291253173307694005668705837885008601536198109656512822270391609845524492005264096114671378368452666901760712596411368542871378888251298563869016994210989682198599937120453854438778409 20998746124797393114061340338158567110647194938036941444535436259013564449723753822881339911449371834256707226562228284050961929477149105776713608786315532501087437166611165408550667471942247363345857428423310840704268047116478255917086706811340797901101 29972883492688257574201024577718122466499108860115278776350967883809649183708986856763009258837290243471362016193937286279320234001757805531104145323938159359641287341139256306438505703299852822592234923083322322380785230102786137395857516978716079179318 149816146719601617598754296260187776481651641396356417416026769024800695938918512216905084648862193033530949971327006575583728442569879273653481148539934555305108902579946829647737754920403583422177961208711802624595229960311986417262443805307 847 = true := by decide +kernel
private lemma prime_p_136 : Nat.Prime 31631386613310216139808651842624250196714255379698744363100964504829044908925686509625784720823257045677684409213421646141036406148610303837513532242588702362192506772584773284364653019632325087195690539203703697729089542311803466424614862779858437518177 := ecpp_step_prime prime_p_135 (by decide +kernel) chk_p_136
private lemma chk_p_137 : checkPock 109278090062920882865977982632180331627595819773438921306001973709555075292482290509518545003278055752956340725148339444102699549632225366638396150325631923243951492077492429317332803914432500242438091150646446497877803889048110660381908252580637018997796736273 2 31631386613310216139808651842624250196714255379698744363100964504829044908925686509625784720823257045677684409213421646141036406148610303837513532242588702362192506772584773284364653019632325087195690539203703697729089542311803466424614862779858437518177 868 = true := by decide +kernel
private lemma prime_p_137 : Nat.Prime 109278090062920882865977982632180331627595819773438921306001973709555075292482290509518545003278055752956340725148339444102699549632225366638396150325631923243951492077492429317332803914432500242438091150646446497877803889048110660381908252580637018997796736273 := pock_step_prime prime_p_136 (by decide +kernel) chk_p_137
private lemma chk_p_138 : checkECPP 9839281755318578653303576629870187465892227946894184027552013760686601207629166019014752059659277616086254490826076949082104657046869526502108479623580673309262626711216138048317259519450503969288067043889268559273387861138956843808846393410257786989301678736001511459 4800985346287172886491355572645379041798990630859314284315732131837803557711448354361558055084211526958599130032018993707965723197266577866520464083491126308601244573376334520793022733980487094476366665200144027994250477698600463676672729994244523150624010218123186479 6480417482630974808762095925053648516496736402870937532061159341454069441017354242579289389942566890001150916963371645499345367813800894078383135930187641975488371952656269029967768329137159386080266791429852205087296272178719257054063951132915611096849899724082628139 4145248430458608167652462328308751706796582565546962430855038812130484799776944244407470042734666296232574052089587679667505672149286420607294015371068413305268494316112211321230802404661051535695013363290433973720420898905028172867808028436591918945375683148149649429 2870741052413586772059969441463679072845456374144764745718520045238050808367387732509304765842687010718867393739233747239459675106967632037413693391254261073021789705243817000056145743082432069600147756145279468674433644967838465583284021127185184615638445564517065610 109278090062920882865977982632180331627595819773438921306001973709555075292482290509518545003278055752956340725148339444102699549632225366638396150325631923243951492077492429317332803914432500242438091150646446497877803889048110660381908252580637018997796736273 895 = true := by decide +kernel
private lemma prime_p_138 : Nat.Prime 9839281755318578653303576629870187465892227946894184027552013760686601207629166019014752059659277616086254490826076949082104657046869526502108479623580673309262626711216138048317259519450503969288067043889268559273387861138956843808846393410257786989301678736001511459 := ecpp_step_prime prime_p_137 (by decide +kernel) chk_p_138
private lemma chk_p_139 : checkECPP 2187006673599926433005745888251136178606263182440010966356068754629092910223357618544465984556646613560340044439384601703326648435778830173583354717241961328106352259361033012776378590520170903309396990418634962442951166167173335710510007673759798617285075166246302740777489 0 2401 1204626227149614573206776095847802817256406870041254169662340202820392246162990452942734978726098298718518852527578251830868421500810822733968536937295645559651809017494892019066409773542263979668501469380369613017303371939496911574688259320479674425452145377204713095604874 1405419973242492549361093660570933624695939746600255589120888978832517261487223007993968637187768592737047091052850936445873236538362738720776090612998409725273638933563653900556972802286839390755252393414714896760351857585398235454581168542592063252938618721098146872197128 9839281755318578653303576629870187465892227946894184027552013760686601207629166019014752059659277616086254490826076949082104657046869526502108479623580673309262626711216138048317259519450503969288067043889268559273387861138956843808846393410257786989301678736001511459 913 = true := by decide +kernel
private lemma prime_p_139 : Nat.Prime 2187006673599926433005745888251136178606263182440010966356068754629092910223357618544465984556646613560340044439384601703326648435778830173583354717241961328106352259361033012776378590520170903309396990418634962442951166167173335710510007673759798617285075166246302740777489 := ecpp_step_prime prime_p_138 (by decide +kernel) chk_p_139
private lemma chk_p_140 : checkECPP 60867413795495520529027455999354906418538781010497272408822964816209043839732150757606079713270163427710976706009399816153931216742566218516844048180348460236127517380510892577807467083872550464043446589212507736615216323291169119763522542805724970450600816926856774678283629935227 16373690260776572773890426760060384182764818283525582051496236149389567348699876811987600390704254489325759815651651412532636467661742959367104246878924147198022607014640357067714289390983259189157886216981142432071929537259612745667380333152417243513027120342897144065503198696014 21831587014368763698520569013413845577019757711367442735328314865852756464933169082650133854272339319101013087535535216710181956882323945822805662505232196264030142686187142756952385854644345585543848289308189909429239383012816994223173777536556324684036160457196192087337598261352 19255161031526729228094292868960517154939659826654995898825755337653782505104802324860584968391000271576700011932480464278216370826072246399791303011759321556023327504569179173807745709425651254813464211541743399327437516679476884069533680363908641452684732243139951876770094733570 51094129560468635560305651513747825502560662069913249846313135715069619275338848395575767834608063002614956130665398267723056173685968412663227099623416632209712918454211054549927105683164798530796039185324112315590535829839252758969358336737504258179029355337884188556598099207546 2187006673599926433005745888251136178606263182440010966356068754629092910223357618544465984556646613560340044439384601703326648435778830173583354717241961328106352259361033012776378590520170903309396990418634962442951166167173335710510007673759798617285075166246302740777489 937 = true := by decide +kernel
private lemma prime_p_140 : Nat.Prime 60867413795495520529027455999354906418538781010497272408822964816209043839732150757606079713270163427710976706009399816153931216742566218516844048180348460236127517380510892577807467083872550464043446589212507736615216323291169119763522542805724970450600816926856774678283629935227 := ecpp_step_prime prime_p_139 (by decide +kernel) chk_p_140
private lemma chk_p_141 : checkECPP 255586585966056377538296275258894150314954509444112910090764142402644279488034494200944492229467007374275252469070949188467922676671371382754554752419095347622000515030960017264543741761106540173329667799725680206353167851110124021927362655978961318182084681183490561774051270678335215931581 112465668913454562456170637761868160118483229060534768951003840544988912533605550210510971574322464535850845669702435808323309567754706746056737383539645931990452437025641319011906320545445692535662052747966382482773110722740444060669331776615623136251428083647862184405777362338924858741068 149954225217939416608227517015824213491310972080713025268005120726651883378140733614014628765763286047801127559603247744431079423672942328075649844719527909320603249367521758682541760727260923380882736997288509977030814296987258747559109035487497515001904111530482912541036483118566478321424 234132208381240324036674085965850925379386223167696050502557366724607269044645427087542306567156463609715025372383712564749199624746329559604245470496774980711800356502179459088831068980512562708536945094973226613084907750252386269370650478616618115622623779954878667634114968468465882199439 154039294312618654772016989841842922493480517541171844442255108997550278655538292528299075645742581817156188974608241544325662804898008713336241160900699021664691811610755674645868587671889835073505487137041692452376789673561444171349212168170264267559527404807966534912858473563790885504556 60867413795495520529027455999354906418538781010497272408822964816209043839732150757606079713270163427710976706009399816153931216742566218516844048180348460236127517380510892577807467083872550464043446589212507736615216323291169119763522542805724970450600816926856774678283629935227 969 = true := by decide +kernel
private lemma prime_p_141 : Nat.Prime 255586585966056377538296275258894150314954509444112910090764142402644279488034494200944492229467007374275252469070949188467922676671371382754554752419095347622000515030960017264543741761106540173329667799725680206353167851110124021927362655978961318182084681183490561774051270678335215931581 := ecpp_step_prime prime_p_140 (by decide +kernel) chk_p_141
private lemma prime_b_836161 : Nat.Prime 836161 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_142 : checkECPP 40123441 0 1 17519252 35101620 836161 30 = true := by decide +kernel
private lemma prime_p_142 : Nat.Prime 40123441 := ecpp_step_prime prime_b_836161 (by decide +kernel) chk_p_142
private lemma prime_b_208961 : Nat.Prime 208961 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_143 : checkECPP 3343661 1512008 2122559 1035204 542230 208961 26 = true := by decide +kernel
private lemma prime_p_143 : Nat.Prime 3343661 := ecpp_step_prime prime_b_208961 (by decide +kernel) chk_p_143
private lemma chk_p_144 : checkPock 40123933 2 3343661 30 = true := by decide +kernel
private lemma prime_p_144 : Nat.Prime 40123933 := pock_step_prime prime_p_143 (by decide +kernel) chk_p_144
private lemma prime_b_853597 : Nat.Prime 853597 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_145 : checkECPP 40124191 14013859 22717303 2820273 29115362 853597 30 = true := by decide +kernel
private lemma prime_p_145 : Nat.Prime 40124191 := ecpp_step_prime prime_b_853597 (by decide +kernel) chk_p_145
private lemma prime_b_162439 : Nat.Prime 162439 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_146 : checkECPP 40124269 0 5153632 8454471 17877032 162439 30 = true := by decide +kernel
private lemma prime_p_146 : Nat.Prime 40124269 := ecpp_step_prime prime_b_162439 (by decide +kernel) chk_p_146
private lemma prime_b_474337 : Nat.Prime 474337 := (isPrimeFast_iff (by omega)).mp (by decide +kernel)
private lemma chk_p_147 : checkECPP 9075142987 0 125 1973385680 5391099531 474337 38 = true := by decide +kernel
private lemma prime_p_147 : Nat.Prime 9075142987 := ecpp_step_prime prime_b_474337 (by decide +kernel) chk_p_147

private lemma big_cand_prime : ∀ n ∈ bigNList, (primeTree.get 10 (n - 1) + cbVal (kTree.get 10 n)).Prime := by
  intro n hn
  simp only [bigNList, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_p_1
  · exact prime_p_4
  · exact prime_p_5
  · exact prime_p_6
  · exact prime_p_9
  · exact prime_p_11
  · exact prime_p_14
  · exact prime_p_15
  · exact prime_p_17
  · exact prime_p_19
  · exact prime_p_23
  · exact prime_p_30
  · exact prime_p_31
  · exact prime_p_33
  · exact prime_p_34
  · exact prime_p_36
  · exact prime_p_37
  · exact prime_p_41
  · exact prime_p_44
  · exact prime_p_46
  · exact prime_p_47
  · exact prime_p_48
  · exact prime_p_50
  · exact prime_p_52
  · exact prime_p_53
  · exact prime_p_56
  · exact prime_p_57
  · exact prime_p_58
  · exact prime_p_60
  · exact prime_p_61
  · exact prime_p_63
  · exact prime_p_64
  · exact prime_p_67
  · exact prime_p_73
  · exact prime_p_74
  · exact prime_p_76
  · exact prime_p_77
  · exact prime_p_78
  · exact prime_p_81
  · exact prime_p_82
  · exact prime_p_83
  · exact prime_p_85
  · exact prime_p_88
  · exact prime_p_89
  · exact prime_p_91
  · exact prime_p_101
  · exact prime_p_102
  · exact prime_p_104
  · exact prime_p_141
  · exact prime_p_142
  · exact prime_p_144
  · exact prime_p_145
  · exact prime_p_146
  · exact prime_p_147

/-- Complete proof of `OMA.R_oeis_a239451_R1.H1` for all `4 < n ≤ 1000`. -/
theorem main_H1 : OMA.R_oeis_a239451_R1.H1 := by
  intro n hn4 hn1000
  have hb := allRange_spec _ 10 5 1001 (by decide) checkAllBounds_true n (by omega) (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨⟨⟨⟨hk1, hk1000⟩, hk_mem⟩, hexp⟩, hsq⟩
  refine ⟨kTree.get 10 n, hk1, strict_bound_of_nat (by omega) hexp hsq, ?_⟩
  rw [pr_eq_primeTree (by omega) hn1000, pr_eq_primeTree (by omega) hk1000,
      cbVal_eq_choose (kTree.get 10 n) hk_mem]
  have hs := allRange_spec _ 10 5 1001 (by decide) checkSmallPrimes_true n (by omega) (by omega)
  dsimp only at hs
  split_ifs at hs with hsmall
  · exact (isPrimeFast_iff hsmall).mp hs
  · have hmem : n ∈ bigNList := by simpa using hs
    exact big_cand_prime n hmem

end OMA.P_oeis_a239451_R1_H1

theorem OMA.solution : OMA.R_oeis_a239451_R1.H1 :=
  OMA.P_oeis_a239451_R1_H1.main_H1
