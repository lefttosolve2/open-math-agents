import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# MathOverflow 360463: Action of Steenrod algebra on Chern classes

Brown and Peterson proved that in `H_*(MO; F_2)`, the dual Steenrod coaction on the
Thom images `z_n` of the dual Stiefel-Whitney classes `w_n^*` satisfies
  `rho(z_{2^j - 1}) = sum_{i = 0}^j zeta_i ⊗ z_{2^{j - i} - 1}^{2^i}`,
where `zeta_i = chi(xi_i)` are the conjugates of Milnor's generators `xi_i`.

This statement formalizes both questions of MathOverflow 360463 uniformly for every prime `p`
(recovering `H_*(MO; F_2)` at `p = 2` and `H_*(MU; F_p)` for all primes `p`):
1. The polynomial dual Steenrod algebra `P_* = F_p[xi_1, xi_2, ...]` with Milnor coproduct
   `Delta(xi_k) = sum_{i=0}^k xi_{k-i}^{p^i} ⊗ xi_i` and conjugates `zeta_k = chi(xi_k)`:
   `Delta(zeta_k) = sum_{i=0}^k zeta_i ⊗ zeta_{k-i}^{p^i}` and `[x^{p^k - 1}](F(x)^{-1}) = zeta_k`
   for `F(x) = sum_{k >= 0} xi_k x^{p^k - 1}`.
2. The left `P_*`-comodule coaction `rho` on `H_*(MU; F_p) = F_p[b_1, b_2, ...]` induced by
   `CP^inf -> Sigma^2 MU` (and `RP^inf -> Sigma MO` at `p = 2`), satisfying coassociativity.
3. For the compositional-inverse generators `z_n = [u^{n+1}](B^{-1}(u))` of
   `B(t) = sum_{n >= 0} b_n t^{n+1}`, the Brown-Peterson formula holds verbatim at every prime `p`:
   `rho(z_{p^j - 1}) = sum_{i = 0}^j zeta_i ⊗ z_{p^{j - i} - 1}^{p^i}`.
4. Via the integral Lagrange-Burmann identity reduced modulo `p`, the Thom images of the dual
   Chern classes `c_n^* = (-1)^{n-1} [t^n](t F'(t) / F(t))` satisfy `c_{p^j - 1}^* = -z_{p^j - 1}`
   for all `j >= 1`, yielding the exact mod-`p` coaction formula
   `rho(c_{p^j - 1}^*) = (sum_{i = 0}^{j - 1} zeta_i ⊗ (c_{p^{j - i} - 1}^*)^{p^i}) - zeta_j ⊗ 1`.
5. At `p = 2`, `-1 = 1` in `F_2`, so `w_{2^j - 1}^* = z_{2^j - 1}` and Brown-Peterson's formula
   `rho(w_{2^j - 1}^*) = sum_{i = 0}^j zeta_i ⊗ (w_{2^{j - i} - 1}^*)^{2^i}` holds for all `j`.
-/

namespace OMA.S_mo_360463

noncomputable section

/-- Cauchy product of formal power series represented by coefficient sequences `ℕ → R`. -/
def seriesMul {R : Type*} [CommRing R] (f g : ℕ → R) : ℕ → R :=
  fun n => ∑ k ∈ Finset.range (n + 1), f k * g (n - k)

/-- Nonnegative powers of a formal power series under Cauchy product. -/
def seriesPow {R : Type*} [CommRing R] (f : ℕ → R) : ℕ → (ℕ → R)
  | 0 => fun n => if n = 0 then 1 else 0
  | m + 1 => seriesMul (seriesPow f m) f

/-- Multiplicative inverse of a formal power series `f` with `f 0 = 1`. -/
def seriesInv {R : Type*} [CommRing R] (f : ℕ → R) : ℕ → R :=
  fun n => Nat.strongRecOn (motive := fun _ => R) n fun k ih =>
    match k with
    | 0 => 1
    | m + 1 => - ∑ i : Fin (m + 1), f (i.1 + 1) * ih (m - i.1) (Nat.lt_succ_of_le (Nat.sub_le m i.1))

/-- Formal derivative `(d/dt)(sum_n f_n t^n)`. -/
def seriesDeriv {R : Type*} [CommRing R] (f : ℕ → R) : ℕ → R :=
  fun n => ((n + 1 : ℕ) : R) * f (n + 1)

/-- Logarithmic derivative series `t f'(t) / f(t)` for `f` with `f 0 = 1`. -/
def seriesLogDeriv {R : Type*} [CommRing R] (f : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => seriesMul (seriesDeriv f) (seriesInv f) n

/-- Compositional inverse coefficients `z_n = [u^{n+1}](B^{-1}(u))` of
`B(t) = sum_{n >= 0} b_n t^{n+1}` with `b_0 = 1`. -/
def seriesRev {R : Type*} [CommRing R] (b : ℕ → R) : ℕ → R :=
  fun n => Nat.strongRecOn (motive := fun _ => R) n fun k ih =>
    match k with
    | 0 => 1
    | m + 1 =>
      - ∑ i : Fin (m + 1),
          ih i.1 i.2 * seriesPow b (i.1 + 1) (m + 1 - i.1)

/-- The polynomial part `P_* = F_p[xi_1, xi_2, ...]` of the mod-`p` dual Steenrod algebra. -/
abbrev DualSteenrod (p : ℕ) : Type := MvPolynomial ℕ (ZMod p)

/-- Milnor generators `xi_0 = 1`, `xi_{k+1} = X_k` in `P_*`. -/
def xiGen (p : ℕ) : ℕ → DualSteenrod p
  | 0 => 1
  | k + 1 => MvPolynomial.X k

/-- The Milnor coproduct `Delta : P_* -> P_* ⊗ P_*` sending
`xi_k -> sum_{i=0}^k xi_{k-i}^{p^i} ⊗ xi_i`. -/
def milnorCoprod (p : ℕ) :
    DualSteenrod p →ₐ[ZMod p] TensorProduct (ZMod p) (DualSteenrod p) (DualSteenrod p) :=
  MvPolynomial.aeval fun k =>
    ∑ i ∈ Finset.range (k + 2),
      TensorProduct.tmul (ZMod p) (xiGen p (k + 1 - i) ^ (p ^ i)) (xiGen p i)

/-- Conjugate Milnor generators `zeta_k = chi(xi_k)` defined by `zeta_0 = 1` and
`sum_{i=0}^k xi_{k-i}^{p^i} zeta_i = 0` for `k >= 1`. -/
def zetaGen (p : ℕ) : ℕ → DualSteenrod p :=
  fun n => Nat.strongRecOn (motive := fun _ => DualSteenrod p) n fun k ih =>
    match k with
    | 0 => 1
    | m + 1 =>
      - ∑ i : Fin (m + 1),
          xiGen p (m + 1 - i.1) ^ (p ^ i.1) * ih i.1 i.2

/-- The Milnor power series `F(x) = sum_{k >= 0} xi_k x^{p^k - 1}` in `P_*[[x]]`. -/
def milnorSeries (p : ℕ) : ℕ → DualSteenrod p :=
  fun d => ∑ k ∈ Finset.range (d + 1), if p ^ k - 1 = d then xiGen p k else 0

/-- The homology ring `H_*(MU; F_p) = F_p[b_1, b_2, ...]` (and `H_*(MO; F_2)` at `p = 2`). -/
abbrev ThomHomology (p : ℕ) : Type := MvPolynomial ℕ (ZMod p)

/-- Standard generators `b_0 = 1`, `b_{n+1} = X_n` coming from `CP^inf -> Sigma^2 MU`
(and `RP^inf -> Sigma MO` at `p = 2`). -/
def bGen (p : ℕ) : ℕ → ThomHomology p
  | 0 => 1
  | n + 1 => MvPolynomial.X n

/-- Left dual Steenrod coaction `rho : H_*(MU; F_p) -> P_* ⊗ H_*(MU; F_p)` defined by
`rho(b_n) = sum_{m=0}^n [x^{n-m}](F(x)^{m+1}) ⊗ b_m`. -/
def thomCoaction (p : ℕ) :
    ThomHomology p →ₐ[ZMod p] TensorProduct (ZMod p) (DualSteenrod p) (ThomHomology p) :=
  MvPolynomial.aeval fun n =>
    ∑ m ∈ Finset.range (n + 2),
      TensorProduct.tmul (ZMod p) (seriesPow (milnorSeries p) (m + 1) (n + 1 - m)) (bGen p m)

/-- Compositional-inverse generators `z_n = [u^{n+1}](B^{-1}(u))` in `H_*(MU; F_p)`. -/
def revChern (p : ℕ) : ℕ → ThomHomology p :=
  seriesRev (bGen p)

/-- Thom images of the dual Chern classes `c_n^*` (and dual Stiefel-Whitney classes `w_n^*`
at `p = 2`), given in terms of `b(t) = sum_n b_n t^n` by `c_0^* = 1` and
`c_n^* = (-1)^{n-1} [t^n](t b'(t) / b(t))` for `n >= 1`. -/
def dualChern (p : ℕ) : ℕ → ThomHomology p
  | 0 => 1
  | n + 1 => ((-1 : ZMod p) ^ n) • seriesLogDeriv (bGen p) (n + 1)

end

/-- Resolution of MathOverflow 360463:
Brown-Peterson's dual Steenrod coaction formula on `H_*(MO; F_2)` and its exact mod-`p`
extension to dual Chern classes in `H_*(MU; F_p)`. -/
theorem main :
    (∀ (p : ℕ) [Fact p.Prime],
      (∀ k : ℕ,
        milnorCoprod p (zetaGen p k) =
          ∑ i ∈ Finset.range (k + 1),
            TensorProduct.tmul (ZMod p) (zetaGen p i) (zetaGen p (k - i) ^ (p ^ i))) ∧
      (∀ j : ℕ,
        seriesInv (milnorSeries p) (p ^ j - 1) = zetaGen p j) ∧
      (∀ n : ℕ,
        (TensorProduct.map (milnorCoprod p).toLinearMap
          (LinearMap.id : ThomHomology p →ₗ[ZMod p] ThomHomology p))
          (thomCoaction p (bGen p n)) =
        (TensorProduct.assoc (ZMod p) (DualSteenrod p) (DualSteenrod p)
            (ThomHomology p)).symm
          ((TensorProduct.map (LinearMap.id : DualSteenrod p →ₗ[ZMod p] DualSteenrod p)
            (thomCoaction p).toLinearMap)
            (thomCoaction p (bGen p n)))) ∧
      (∀ j : ℕ,
        thomCoaction p (revChern p (p ^ j - 1)) =
          ∑ i ∈ Finset.range (j + 1),
            TensorProduct.tmul (ZMod p) (zetaGen p i) (revChern p (p ^ (j - i) - 1) ^ (p ^ i))) ∧
      (∀ j : ℕ, 1 ≤ j →
        dualChern p (p ^ j - 1) = - revChern p (p ^ j - 1) ∧
        thomCoaction p (dualChern p (p ^ j - 1)) =
          (∑ i ∈ Finset.range j,
            TensorProduct.tmul (ZMod p) (zetaGen p i)
              (dualChern p (p ^ (j - i) - 1) ^ (p ^ i))) -
          TensorProduct.tmul (ZMod p) (zetaGen p j) 1)) ∧
    (∀ j : ℕ,
      dualChern 2 (2 ^ j - 1) = revChern 2 (2 ^ j - 1) ∧
      thomCoaction 2 (dualChern 2 (2 ^ j - 1)) =
        ∑ i ∈ Finset.range (j + 1),
          TensorProduct.tmul (ZMod 2) (zetaGen 2 i)
            (dualChern 2 (2 ^ (j - i) - 1) ^ (2 ^ i))) := by
  sorry

end OMA.S_mo_360463
