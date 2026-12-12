import OMAStatements.S_mo_423536
import Mathlib

namespace OMA.Sol423536
open OMA.S_mo_423536

instance hdec : DecidableEq Hurwitz := fun a b =>
  decidable_of_iff (a.x0 = b.x0 ∧ a.x1 = b.x1 ∧ a.x2 = b.x2 ∧ a.x3 = b.x3)
    (by cases a; cases b; simp)

theorem hassoc (p q r : Hurwitz) : hmul (hmul p q) r = hmul p (hmul q r) := by
  cases p; cases q; cases r; simp only [hmul, Hurwitz.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem hone (q : Hurwitz) : hmul hOne q = q ∧ hmul q hOne = q := by
  cases q; simp only [hmul, hOne, Hurwitz.mk.injEq]; refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> ring

theorem hconjL (q : Hurwitz) :
    hmul q (hconj q) = ⟨nrd q, 0, 0, 0⟩ ∧ hmul (hconj q) q = ⟨nrd q, 0, 0, 0⟩ := by
  cases q; simp only [hmul, hconj, nrd, Hurwitz.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> ring

theorem hnrd (p q : Hurwitz) : nrd (hmul p q) = nrd p * nrd q := by
  cases p; cases q; simp only [hmul, nrd]; ring

theorem four (q : Hurwitz) : 4 * nrd q = (2 * q.x0 + q.x3) ^ 2 + (2 * q.x1 + q.x3) ^ 2 +
    (2 * q.x2 + q.x3) ^ 2 + q.x3 ^ 2 := by
  simp only [nrd]; ring

theorem rmulN (u : Hurwitz) (n : ℤ) : hmul u ⟨n, 0, 0, 0⟩ = ⟨u.x0 * n, u.x1 * n, u.x2 * n, u.x3 * n⟩ := by
  cases u; simp only [hmul, Hurwitz.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem unitsBox : ∀ a b c d : Fin 5,
    nrd ⟨((a : ℕ) : ℤ) - 2, ((b : ℕ) : ℤ) - 2, ((c : ℕ) : ℤ) - 2, ((d : ℕ) : ℤ) - 2⟩ = 1 →
    (⟨((a : ℕ) : ℤ) - 2, ((b : ℕ) : ℤ) - 2, ((c : ℕ) : ℤ) - 2, ((d : ℕ) : ℤ) - 2⟩ : Hurwitz)
      ∈ hurwitzUnits := by decide +kernel

theorem n3Box : ∀ a b c d : Fin 7,
    nrd ⟨((a : ℕ) : ℤ) - 3, ((b : ℕ) : ℤ) - 3, ((c : ℕ) : ℤ) - 3, ((d : ℕ) : ℤ) - 3⟩ = 3 →
    ∃ u ∈ hurwitzUnits, ∃ r ∈ norm3Reps,
      (⟨((a : ℕ) : ℤ) - 3, ((b : ℕ) : ℤ) - 3, ((c : ℕ) : ℤ) - 3, ((d : ℕ) : ℤ) - 3⟩ : Hurwitz)
        = hmul u r := by decide +kernel

theorem uniqBox : ∀ u₁ ∈ hurwitzUnits, ∀ u₂ ∈ hurwitzUnits, ∀ r₁ ∈ norm3Reps, ∀ r₂ ∈ norm3Reps,
    hmul u₁ r₁ = hmul u₂ r₂ → u₁ = u₂ ∧ r₁ = r₂ := by decide +kernel

theorem unitsN : ∀ u ∈ hurwitzUnits, nrd u = 1 := by decide +kernel
theorem repsN : ∀ r ∈ norm3Reps, nrd r = 3 := by decide +kernel

theorem conv5 (z : ℤ) (h1 : -2 ≤ z) (h2 : z ≤ 2) : ∃ a : Fin 5, ((a : ℕ) : ℤ) - 2 = z :=
  ⟨⟨(z + 2).toNat, by omega⟩, by show ((z + 2).toNat : ℤ) - 2 = z; omega⟩

theorem conv7 (z : ℤ) (h1 : -3 ≤ z) (h2 : z ≤ 3) : ∃ a : Fin 7, ((a : ℕ) : ℤ) - 3 = z :=
  ⟨⟨(z + 3).toNat, by omega⟩, by show ((z + 3).toNat : ℤ) - 3 = z; omega⟩

theorem sdAux (n : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    sumDivsAux n f k = ∑ d ∈ Finset.Ioc 0 k, if n % d = 0 then f d else 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.sum_Ioc_succ_top (by omega), ← ih]; rfl

theorem sd (n : ℕ) (f : ℕ → ℕ) (hn : 1 ≤ n) : sumDivs n f = ∑ d ∈ n.divisors, f d := by
  unfold sumDivs; rw [sdAux, ← Finset.sum_filter]; congr 1; ext d
  simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨Nat.dvd_of_mod_eq_zero h3, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (by omega), Nat.le_of_dvd (by omega) h1⟩, Nat.mod_eq_zero_of_dvd h1⟩

theorem so (n : ℕ) (hn : 1 ≤ n) : sigma1Odd n = ∑ d ∈ n.divisors, if d % 2 = 1 then d else 0 :=
  sd n _ hn

theorem ss (n : ℕ) (hn : 1 ≤ n) : sigma1 n = ∑ d ∈ n.divisors, d := sd n _ hn

theorem so2 (m : ℕ) (hm : 1 ≤ m) : sigma1Odd (2 * m) = sigma1Odd m := by
  rw [so _ (by omega), so _ hm, ← Finset.sum_filter, ← Finset.sum_filter]
  congr 1; ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩
    have hc : Nat.Coprime d 2 := Nat.coprime_comm.mp
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
    exact ⟨⟨hc.dvd_of_dvd_mul_left h1, by omega⟩, h3⟩
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨⟨Dvd.dvd.mul_left h1 2, by omega⟩, h3⟩

end OMA.Sol423536

/-- Hurwitz-order identities by `ring`; finite unit / norm-3 classifications by bounding the
coordinates (via `4·nrd` as a sum of squares) and a kernel `decide` over the box; evenness of the
norm via a mod-2 computation; divisor-sum facts via `Nat.divisors` and multiplicativity of the
odd-part divisor sum as a Dirichlet product with `ζ`. -/
theorem OMA.solution : type_of% @OMA.S_mo_423536.main := by
  open OMA.S_mo_423536 OMA.Sol423536 in
  have nn : ∀ q : Hurwitz, 0 ≤ nrd q := fun q => by
    have := four q; nlinarith [sq_nonneg (2 * q.x0 + q.x3), sq_nonneg (2 * q.x1 + q.x3), sq_nonneg (2 * q.x2 + q.x3), sq_nonneg q.x3]
  refine ⟨hassoc, hone, hconjL, hnrd, fun q => ⟨nn q, ?_⟩, ?_, ⟨by decide, by decide +kernel, ?_⟩,
    ⟨by decide, ?_⟩, ⟨by decide, ?_, fun u₁ u₂ r₁ r₂ h1 h2 h3 h4 h => uniqBox u₁ h1 u₂ h2 r₁ h3 r₂ h4 h⟩,
    so2, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have e := four q
      rw [h] at e
      have a3 : q.x3 = 0 := by nlinarith [sq_nonneg (2 * q.x0 + q.x3), sq_nonneg (2 * q.x1 + q.x3), sq_nonneg (2 * q.x2 + q.x3), sq_nonneg q.x3]
      rw [a3] at e
      have a0 : q.x0 = 0 := by nlinarith [sq_nonneg q.x0, sq_nonneg q.x1, sq_nonneg q.x2]
      have a1 : q.x1 = 0 := by nlinarith [sq_nonneg q.x0, sq_nonneg q.x1, sq_nonneg q.x2]
      have a2 : q.x2 = 0 := by nlinarith [sq_nonneg q.x0, sq_nonneg q.x1, sq_nonneg q.x2]
      obtain ⟨x0, x1, x2, x3⟩ := q; dsimp only at a0 a1 a2 a3; subst a0 a1 a2 a3; rfl
    · rintro rfl; rfl
  · intro q u v hq h
    have h2 := congrArg (fun w => hmul w (hconj q)) h
    rw [hassoc, hassoc, (hconjL q).1, rmulN, rmulN] at h2
    have hne : nrd q ≠ 0 := hq.ne'
    simp only [Hurwitz.mk.injEq] at h2
    obtain ⟨e0, e1, e2, e3⟩ := h2
    cases u; cases v
    simp only [Hurwitz.mk.injEq]
    exact ⟨mul_right_cancel₀ hne e0, mul_right_cancel₀ hne e1, mul_right_cancel₀ hne e2,
      mul_right_cancel₀ hne e3⟩
  · intro q
    constructor
    · intro h
      have e := four q
      rw [h] at e
      have b3 : q.x3 ≤ 2 := by nlinarith [sq_nonneg (2 * q.x0 + q.x3), sq_nonneg (2 * q.x1 + q.x3), sq_nonneg (2 * q.x2 + q.x3), sq_nonneg q.x3]
      have b3' : -2 ≤ q.x3 := by nlinarith [sq_nonneg (2 * q.x0 + q.x3), sq_nonneg (2 * q.x1 + q.x3), sq_nonneg (2 * q.x2 + q.x3), sq_nonneg q.x3]
      have c0 : 2 * q.x0 + q.x3 ≤ 2 ∧ -2 ≤ 2 * q.x0 + q.x3 := by
        constructor <;> nlinarith [sq_nonneg (2 * q.x0 + q.x3), sq_nonneg (2 * q.x1 + q.x3), sq_nonneg (2 * q.x2 + q.x3), sq_nonneg q.x3]
      have c1 : 2 * q.x1 + q.x3 ≤ 2 ∧ -2 ≤ 2 * q.x1 + q.x3 := by
        constructor <;> nlinarith [sq_nonneg (2 * q.x0 + q.x3), sq_nonneg (2 * q.x1 + q.x3), sq_nonneg (2 * q.x2 + q.x3), sq_nonneg q.x3]
      have c2 : 2 * q.x2 + q.x3 ≤ 2 ∧ -2 ≤ 2 * q.x2 + q.x3 := by
        constructor <;> nlinarith [sq_nonneg (2 * q.x0 + q.x3), sq_nonneg (2 * q.x1 + q.x3), sq_nonneg (2 * q.x2 + q.x3), sq_nonneg q.x3]
      obtain ⟨a, ha⟩ := conv5 q.x0 (by omega) (by omega)
      obtain ⟨b, hb⟩ := conv5 q.x1 (by omega) (by omega)
      obtain ⟨c, hc⟩ := conv5 q.x2 (by omega) (by omega)
      obtain ⟨d, hd⟩ := conv5 q.x3 (by omega) (by omega)
      obtain ⟨x0, x1, x2, x3⟩ := q
      simp only at ha hb hc hd h
      subst ha hb hc hd
      exact unitsBox a b c d h
    · intro h; exact unitsN q h
  · intro q
    constructor
    · intro h
      have hd : (2 : ℤ) ∣ nrd q := Int.dvd_of_emod_eq_zero h
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (nrd q) 2).mpr hd
      simp only [nrd] at hz
      push_cast at hz
      have key : ∀ a b c d : ZMod 2, a * a + b * b + c * c + d * d + (a + b + c) * d = 0 →
          d = 0 ∧ a + b + c = 0 := by decide
      obtain ⟨k3, k0⟩ := key _ _ _ _ hz
      have d3 : (2 : ℤ) ∣ q.x3 := (ZMod.intCast_zmod_eq_zero_iff_dvd q.x3 2).mp k3
      have d0 : (2 : ℤ) ∣ q.x0 + q.x1 + q.x2 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; exact k0)
      refine ⟨⟨(q.x0 + q.x1 - q.x2) / 2, (-q.x0 + q.x1 - q.x2 - q.x3) / 2, -q.x3 / 2, q.x2 + q.x3⟩, ?_⟩
      obtain ⟨x0, x1, x2, x3⟩ := q
      simp only at d0 d3
      simp only [hmul, hPi, Hurwitz.mk.injEq, mul_one, mul_zero, sub_zero, add_zero, zero_add]
      omega
    · rintro ⟨q', rfl⟩
      rw [hnrd, show nrd hPi = 2 by decide]; omega
  · intro q
    constructor
    · intro h
      have e := four q
      rw [h] at e
      have b3 : q.x3 ≤ 3 := by nlinarith [sq_nonneg (2 * q.x0 + q.x3), sq_nonneg (2 * q.x1 + q.x3), sq_nonneg (2 * q.x2 + q.x3), sq_nonneg q.x3]
      have b3' : -3 ≤ q.x3 := by nlinarith [sq_nonneg (2 * q.x0 + q.x3), sq_nonneg (2 * q.x1 + q.x3), sq_nonneg (2 * q.x2 + q.x3), sq_nonneg q.x3]
      have c0 : 2 * q.x0 + q.x3 ≤ 3 ∧ -3 ≤ 2 * q.x0 + q.x3 := by
        constructor <;> nlinarith [sq_nonneg (2 * q.x0 + q.x3), sq_nonneg (2 * q.x1 + q.x3), sq_nonneg (2 * q.x2 + q.x3), sq_nonneg q.x3]
      have c1 : 2 * q.x1 + q.x3 ≤ 3 ∧ -3 ≤ 2 * q.x1 + q.x3 := by
        constructor <;> nlinarith [sq_nonneg (2 * q.x0 + q.x3), sq_nonneg (2 * q.x1 + q.x3), sq_nonneg (2 * q.x2 + q.x3), sq_nonneg q.x3]
      have c2 : 2 * q.x2 + q.x3 ≤ 3 ∧ -3 ≤ 2 * q.x2 + q.x3 := by
        constructor <;> nlinarith [sq_nonneg (2 * q.x0 + q.x3), sq_nonneg (2 * q.x1 + q.x3), sq_nonneg (2 * q.x2 + q.x3), sq_nonneg q.x3]
      obtain ⟨a, ha⟩ := conv7 q.x0 (by omega) (by omega)
      obtain ⟨b, hb⟩ := conv7 q.x1 (by omega) (by omega)
      obtain ⟨c, hc⟩ := conv7 q.x2 (by omega) (by omega)
      obtain ⟨d, hd⟩ := conv7 q.x3 (by omega) (by omega)
      obtain ⟨x0, x1, x2, x3⟩ := q
      simp only at ha hb hc hd h
      subst ha hb hc hd
      obtain ⟨u, hu, r, hr, e⟩ := n3Box a b c d h
      exact ⟨u, hu, r, hr, e⟩
    · rintro ⟨u, hu, r, hr, rfl⟩
      rw [hnrd, unitsN u hu, repsN r hr]; rfl
  · intro n hn
    rw [so _ (by omega), ss _ (by omega)]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [if_pos]
    obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors hd
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · exfalso
      have := Nat.mul_mod d k 2
      rw [h] at this; simp at this; omega
    · exact h
  · intro m hm
    rw [so _ (by omega), ss _ hm, ss _ (by omega), ← Finset.sum_filter,
      ← Finset.sum_filter_add_sum_filter_not (2 * m).divisors (fun d => d % 2 = 1) (fun d => d)]
    congr 1
    have : Finset.filter (fun d => ¬ d % 2 = 1) (2 * m).divisors =
        m.divisors.image (fun e => 2 * e) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨d / 2, ⟨?_, by omega⟩, by omega⟩
        have : d = 2 * (d / 2) := by omega
        rw [this] at h1
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
      · rintro ⟨e, ⟨h1, h2⟩, rfl⟩
        exact ⟨⟨mul_dvd_mul_left 2 h1, by omega⟩, by omega⟩
    rw [this, Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
  · intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ', so2 _ (Nat.one_le_two_pow), ih]
  · intro m n hm hn hmn
    let g : ArithmeticFunction ℕ := ⟨fun d => if d % 2 = 1 then d else 0, by decide⟩
    have hg : g.IsMultiplicative := by
      refine ⟨rfl, fun {a b} _ => ?_⟩
      show (if a * b % 2 = 1 then a * b else 0) = (if a % 2 = 1 then a else 0) * (if b % 2 = 1 then b else 0)
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [Nat.mul_mod, ha, hb]
    have hG := hg.mul (ArithmeticFunction.isMultiplicative_zeta.natCast (R := ℕ))
    have key := hG.map_mul_of_coprime hmn
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.coe_mul_zeta_apply] at key
    rw [so _ (Nat.one_le_iff_ne_zero.mpr (by positivity)), so _ hm, so _ hn]
    exact key
