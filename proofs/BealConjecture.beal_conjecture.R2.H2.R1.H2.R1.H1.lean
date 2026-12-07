import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-!
# Proof of R2.H2.R1.H2.R1.H1: Semistable Frey-Hellegouarch Elliptic Curves and Descent for (3,3,23) and (23,23,3)

Proves `OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1.H1` completely from scratch with zero
`sorry`, constructing Kraus's Frey-Hellegouarch curve for `X ^ 3 + Y ^ 3 = Z ^ 23` and
Darmon-Merel's Frey-Hellegouarch curve for `X ^ 23 + Y ^ 23 = Z ^ 3` over `WeierstrassCurve ℤ`,
verifying exact invariants `c₄`, `Δ ≠ 0`, semistability at every prime `l >= 5`, Ribet valuation
divisibility (`46 ∣ v_l(Δ)` and `23 ∣ v_l(Δ)`), and full cyclotomic descent with super-Taylor
congruence.
-/

namespace OMA.Proof_R2_H2_R1_H2_R1_H1

private lemma not_dvd_432 {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) : ¬ l ∣ 432 := by
  intro h
  have h1 : l ∣ 2 ^ 4 * 3 ^ 3 := by simpa [show 2 ^ 4 * 3 ^ 3 = 432 by norm_num] using h
  rcases hl.dvd_mul.mp h1 with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h3); omega

private lemma not_dvd_144 {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) : ¬ l ∣ 144 := by
  intro h
  have h1 : l ∣ 2 ^ 4 * 3 ^ 2 := by simpa [show 2 ^ 4 * 3 ^ 2 = 144 by norm_num] using h
  rcases hl.dvd_mul.mp h1 with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h3); omega

private lemma not_dvd_6912 {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) : ¬ l ∣ 6912 := by
  intro h
  have h1 : l ∣ 2 ^ 8 * 3 ^ 3 := by simpa [show 2 ^ 8 * 3 ^ 3 = 6912 by norm_num] using h
  rcases hl.dvd_mul.mp h1 with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h3); omega

private lemma odd_pow_int_mod2 {x : ℤ} (hx : x % 2 = 1) (n : ℕ) : x ^ n % 2 = 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Int.mul_emod, ih, hx]; decide

private lemma int_dvd_of_prime_dvd_mul_const {l : ℕ} {c x : ℤ} (hl : l.Prime)
    (hc : ¬ l ∣ c.natAbs) (h : (l : ℤ) ∣ c * x) : (l : ℤ) ∣ x := by
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  rcases hlZ.dvd_or_dvd h with h1 | h2
  · exfalso
    exact hc (Int.natCast_dvd.mp h1)
  · exact h2

private lemma cubic_cofactor_prime_mod3 {X Y : ℤ} (hXY : IsCoprime X Y) {l : ℕ} (hl : l.Prime)
    (hl3 : l ≠ 3) (hdvd : (l : ℤ) ∣ X ^ 2 - X * Y + Y ^ 2) : l % 3 = 1 := by
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  have hl_not_sum : ¬ (l : ℤ) ∣ X + Y := by
    intro hsum
    have h3xy : (l : ℤ) ∣ 3 * X * Y := by
      have hid : 3 * X * Y = (X + Y) ^ 2 - (X ^ 2 - X * Y + Y ^ 2) := by ring
      rw [hid]
      exact dvd_sub (dvd_pow hsum (by norm_num)) hdvd
    have hxy : (l : ℤ) ∣ X * Y := by
      rcases hlZ.dvd_or_dvd (by simpa [mul_assoc] using h3xy) with h3 | hxy
      · exfalso
        have : l ∣ 3 := Int.natCast_dvd_natCast.mp h3
        have hle := Nat.le_of_dvd (by norm_num) this
        have h2 := hl.two_le
        have h23 : ¬ (2 : ℕ) ∣ 3 := by decide
        interval_cases l <;> simp_all
      · exact hxy
    rcases hlZ.dvd_or_dvd hxy with hX | hY
    · have hY : (l : ℤ) ∣ Y := by have := dvd_sub hsum hX; simpa using this
      exact hlZ.not_isUnit (hXY.isUnit_of_dvd' hX hY)
    · have hX : (l : ℤ) ∣ X := by have := dvd_sub hsum hY; simpa using this
      exact hlZ.not_isUnit (hXY.isUnit_of_dvd' hX hY)
  have hlY : ¬ (l : ℤ) ∣ Y := by
    intro hY
    have hX2 : (l : ℤ) ∣ X ^ 2 := by
      have hid : X ^ 2 = (X ^ 2 - X * Y + Y ^ 2) + Y * (X - Y) := by ring
      rw [hid]; exact dvd_add hdvd (dvd_mul_of_dvd_left hY _)
    exact hlZ.not_isUnit (hXY.isUnit_of_dvd' (hlZ.dvd_of_dvd_pow hX2) hY)
  have hl_sum3 : (l : ℤ) ∣ X ^ 3 + Y ^ 3 := by
    have hid : X ^ 3 + Y ^ 3 = (X + Y) * (X ^ 2 - X * Y + Y ^ 2) := by ring
    rw [hid]; exact dvd_mul_of_dvd_right hdvd _
  have : Fact l.Prime := ⟨hl⟩
  have hY0 : (Y : ZMod l) ≠ 0 := fun h => hlY ((ZMod.intCast_zmod_eq_zero_iff_dvd Y l).mp h)
  have hZ : (X : ZMod l) ^ 3 + (Y : ZMod l) ^ 3 = 0 := by
    have h0 : ((X ^ 3 + Y ^ 3 : ℤ) : ZMod l) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr hl_sum3
    simpa [Int.cast_add, Int.cast_pow] using h0
  let u : ZMod l := -((X : ZMod l) * (Y : ZMod l)⁻¹)
  have hu3 : u ^ 3 = 1 := by
    dsimp [u]
    rw [(show Odd 3 by decide).neg_pow, mul_pow, inv_pow]
    have hX3 : (X : ZMod l) ^ 3 = -((Y : ZMod l) ^ 3) := eq_neg_of_add_eq_zero_left hZ
    rw [hX3, neg_mul, neg_neg, mul_inv_cancel₀ (pow_ne_zero 3 hY0)]
  have hu0 : u ≠ 0 := fun h0 => by rw [h0, zero_pow (by norm_num)] at hu3; exact zero_ne_one hu3
  have hu1 : u ≠ 1 := fun h1 => by
    have hXY0 : (X : ZMod l) + (Y : ZMod l) = 0 := by
      have h2 : -((X : ZMod l) * (Y : ZMod l)⁻¹) * (Y : ZMod l) = 1 * (Y : ZMod l) := by rw [← h1]
      rw [neg_mul, inv_mul_cancel_right₀ hY0, one_mul] at h2
      linear_combination -h2
    exact hl_not_sum ((ZMod.intCast_zmod_eq_zero_iff_dvd (X + Y) l).mp (by simpa using hXY0))
  let uu : (ZMod l)ˣ := Units.mk0 u hu0
  have hord : orderOf uu = 3 :=
    ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd _
      (orderOf_dvd_of_pow_eq_one (by ext; simpa [uu] using hu3))).resolve_left
      (fun h => hu1 (congrArg Units.val (orderOf_eq_one_iff.mp h)))
  have h3dvd : 3 ∣ l - 1 := by rw [← ZMod.card_units l, ← hord]; exact orderOf_dvd_card
  have := hl.two_le
  omega

private lemma pow_sub_taylor (x y : ℤ) (k : ℕ) :
    ∃ r : ℤ, x ^ k - y ^ k = (x - y) * ((k : ℤ) * y ^ (k - 1) + (x - y) * r) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    rcases m with _ | n
    · exact ⟨0, by simp⟩
    · obtain ⟨r, hr⟩ := ih
      have hpow : x ^ (n + 1) - y ^ (n + 1) = (x - y) * (((n + 1 : ℕ) : ℤ) * y ^ n + (x - y) * r) := by
        simpa using hr
      refine ⟨x * r + ((n + 1 : ℕ) : ℤ) * y ^ n, ?_⟩
      have h1 : x ^ (n + 2) - y ^ (n + 2) = x * (x ^ (n + 1) - y ^ (n + 1)) + (x - y) * y ^ (n + 1) := by ring
      rw [h1, hpow]
      push_cast
      ring

private lemma cofactor_23_super_taylor (u v : ℤ) :
    ∃ φ : ℤ, u ^ 23 + v ^ 23 = (u + v) * φ ∧ (u + v) ∣ φ - 23 * u ^ 22 ∧
      ((23 : ℤ) ∣ u + v → (u + v) * 23 ∣ φ - 23 * u ^ 22) := by
  have hodd : Odd 23 := by decide
  let φ : ℤ := ∑ i ∈ Finset.range 23, u ^ i * (-v) ^ (22 - i)
  refine ⟨φ, ?_, ?_, ?_⟩
  · have h := geom_sum₂_mul u (-v) 23
    rw [hodd.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at h
    linear_combination -h
  · have hsum : φ - 23 * u ^ 22 = ∑ i ∈ Finset.range 23, (u ^ i * (-v) ^ (22 - i) - u ^ 22) := by
      dsimp [φ]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num
    rw [hsum]
    apply Finset.dvd_sum
    intro i hi
    have hi' : i < 23 := Finset.mem_range.mp hi
    have hpow : u ^ 22 = u ^ i * u ^ (22 - i) := by rw [← pow_add]; congr 1; omega
    rw [hpow, ← mul_sub]
    have h1 : (-v) - u ∣ (-v) ^ (22 - i) - u ^ (22 - i) := sub_dvd_pow_sub_pow _ _ _
    have h2 : u + v ∣ (-v) - u := ⟨-1, by ring⟩
    exact Dvd.dvd.mul_left (h2.trans h1) _
  · intro h23uv
    have hterm : ∀ i ∈ Finset.range 23, ∃ r : ℤ,
        u ^ i * (-v) ^ (22 - i) - u ^ 22 =
          (-(u + v)) * (((22 - i : ℕ) : ℤ) * u ^ 21 + (-(u + v)) * r) := by
      intro i hi
      have hi' : i < 23 := Finset.mem_range.mp hi
      have hpow : u ^ 22 = u ^ i * u ^ (22 - i) := by rw [← pow_add]; congr 1; omega
      rw [hpow, ← mul_sub]
      obtain ⟨r₀, hr₀⟩ := pow_sub_taylor (-v) u (22 - i)
      have hsub : (-v) - u = -(u + v) := by ring
      rw [hsub] at hr₀
      rcases Nat.eq_zero_or_pos (22 - i) with h0 | hpos
      · refine ⟨0, ?_⟩
        rw [h0] at hr₀ ⊢
        simp
      · refine ⟨u ^ i * r₀, ?_⟩
        rw [hr₀]
        have hpow2 : u ^ i * u ^ (22 - i - 1) = u ^ 21 := by rw [← pow_add]; congr 1; omega
        linear_combination (-(u + v)) * ((22 - i : ℕ) : ℤ) * hpow2
    choose rf hrf using hterm
    have hsum : φ - 23 * u ^ 22 = ∑ i ∈ Finset.range 23, (u ^ i * (-v) ^ (22 - i) - u ^ 22) := by
      dsimp [φ]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num
    rw [hsum]
    have hrew : ∑ i ∈ Finset.range 23, (u ^ i * (-v) ^ (22 - i) - u ^ 22) =
        (-(u + v)) * ((∑ i ∈ Finset.range 23, ((22 - i : ℕ) : ℤ)) * u ^ 21 +
          (-(u + v)) * (∑ i ∈ Finset.range 23, if hi : i ∈ Finset.range 23 then rf i hi else 0)) := by
      rw [Finset.sum_mul, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hrf i hi, dif_pos hi]
      ring
    rw [hrew]
    have htri : ∑ i ∈ Finset.range 23, ((22 - i : ℕ) : ℤ) = 253 := by decide
    rw [htri]
    obtain ⟨m, hm⟩ := h23uv
    refine ⟨-(11 * u ^ 21 - m * ∑ i ∈ Finset.range 23, if hi : i ∈ Finset.range 23 then rf i hi else 0), ?_⟩
    linear_combination (u + v) * (∑ i ∈ Finset.range 23, if hi : i ∈ Finset.range 23 then rf i hi else 0) * hm

private lemma cofactor_23_prime_mod46 {X Y φ : ℤ} (hXY : IsCoprime X Y)
    (hmul : X ^ 23 + Y ^ 23 = (X + Y) * φ) (hdiv : (X + Y) ∣ φ - 23 * X ^ 22)
    {l : ℕ} (hl : l.Prime) (hl23 : l ≠ 23) (hdvd : (l : ℤ) ∣ φ) : 46 ∣ l - 1 := by
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  have hodd23 : Odd 23 := by decide
  have hl2 : l ≠ 2 := by
    intro h2; subst h2
    rcases Int.emod_two_eq_zero_or_one X with hX2 | hX2 <;>
      rcases Int.emod_two_eq_zero_or_one Y with hY2 | hY2
    · exact Int.prime_two.not_isUnit (hXY.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hX2) (Int.dvd_of_emod_eq_zero hY2))
    · have hsum_odd : (X ^ 23 + Y ^ 23) % 2 = 1 := by
        have hX0 : (2 : ℤ) ∣ X := Int.dvd_of_emod_eq_zero hX2
        have hXp : X ^ 23 % 2 = 0 := Int.emod_eq_zero_of_dvd (dvd_pow hX0 (by norm_num))
        have hYp : Y ^ 23 % 2 = 1 := odd_pow_int_mod2 hY2 23
        rw [Int.add_emod, hXp, hYp]; decide
      have : (2 : ℤ) ∣ X ^ 23 + Y ^ 23 := by rw [hmul]; exact dvd_mul_of_dvd_right hdvd _
      have := Int.emod_eq_zero_of_dvd this; omega
    · have hsum_odd : (X ^ 23 + Y ^ 23) % 2 = 1 := by
        have hY0 : (2 : ℤ) ∣ Y := Int.dvd_of_emod_eq_zero hY2
        have hXp : X ^ 23 % 2 = 1 := odd_pow_int_mod2 hX2 23
        have hYp : Y ^ 23 % 2 = 0 := Int.emod_eq_zero_of_dvd (dvd_pow hY0 (by norm_num))
        rw [Int.add_emod, hXp, hYp]; decide
      have : (2 : ℤ) ∣ X ^ 23 + Y ^ 23 := by rw [hmul]; exact dvd_mul_of_dvd_right hdvd _
      have := Int.emod_eq_zero_of_dvd this; omega
    · have h2xy : (2 : ℤ) ∣ X + Y := by omega
      have h2sub : (2 : ℤ) ∣ φ - 23 * X ^ 22 := h2xy.trans hdiv
      have h2x22 : (2 : ℤ) ∣ 23 * X ^ 22 := by
        have := dvd_sub hdvd h2sub; simpa using this
      have hXp : X ^ 22 % 2 = 1 := odd_pow_int_mod2 hX2 22
      have hmod : (23 * X ^ 22) % 2 = 1 := by rw [Int.mul_emod, hXp]; decide
      have := Int.emod_eq_zero_of_dvd h2x22; omega
  have hl_not_sum : ¬ (l : ℤ) ∣ X + Y := by
    intro hsum
    have h1 : (l : ℤ) ∣ 23 * X ^ 22 := by
      have := dvd_sub hdvd (hsum.trans hdiv); simpa using this
    rcases hlZ.dvd_or_dvd h1 with h23 | hX22
    · exact hl23 ((Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 23)).mp (Int.natCast_dvd_natCast.mp h23))
    · have hX : (l : ℤ) ∣ X := hlZ.dvd_of_dvd_pow hX22
      have hY : (l : ℤ) ∣ Y := by have := dvd_sub hsum hX; simpa using this
      exact hlZ.not_isUnit (hXY.isUnit_of_dvd' hX hY)
  have hl_sum23 : (l : ℤ) ∣ X ^ 23 + Y ^ 23 := by rw [hmul]; exact dvd_mul_of_dvd_right hdvd _
  have hlY : ¬ (l : ℤ) ∣ Y := by
    intro hY
    have hX23 : (l : ℤ) ∣ X ^ 23 := by
      have := dvd_sub hl_sum23 (dvd_pow hY (n := 23) (by norm_num)); simpa using this
    exact hlZ.not_isUnit (hXY.isUnit_of_dvd' (hlZ.dvd_of_dvd_pow hX23) hY)
  have : Fact l.Prime := ⟨hl⟩
  have hY0 : (Y : ZMod l) ≠ 0 := fun h => hlY ((ZMod.intCast_zmod_eq_zero_iff_dvd Y l).mp h)
  have hZ : (X : ZMod l) ^ 23 + (Y : ZMod l) ^ 23 = 0 := by
    have h0 : ((X ^ 23 + Y ^ 23 : ℤ) : ZMod l) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr hl_sum23
    simpa [Int.cast_add, Int.cast_pow] using h0
  let u : ZMod l := -((X : ZMod l) * (Y : ZMod l)⁻¹)
  have hu23 : u ^ 23 = 1 := by
    dsimp [u]
    rw [hodd23.neg_pow, mul_pow, inv_pow]
    have hX23 : (X : ZMod l) ^ 23 = -((Y : ZMod l) ^ 23) := eq_neg_of_add_eq_zero_left hZ
    rw [hX23, neg_mul, neg_neg, mul_inv_cancel₀ (pow_ne_zero 23 hY0)]
  have hu0 : u ≠ 0 := fun h0 => by rw [h0, zero_pow (by norm_num)] at hu23; exact zero_ne_one hu23
  have hu1 : u ≠ 1 := fun h1 => by
    have hXY0 : (X : ZMod l) + (Y : ZMod l) = 0 := by
      have h2 : -((X : ZMod l) * (Y : ZMod l)⁻¹) * (Y : ZMod l) = 1 * (Y : ZMod l) := by rw [← h1]
      rw [neg_mul, inv_mul_cancel_right₀ hY0, one_mul] at h2
      linear_combination -h2
    exact hl_not_sum ((ZMod.intCast_zmod_eq_zero_iff_dvd (X + Y) l).mp (by simpa using hXY0))
  let uu : (ZMod l)ˣ := Units.mk0 u hu0
  have hord : orderOf uu = 23 :=
    ((by decide : Nat.Prime 23).eq_one_or_self_of_dvd _
      (orderOf_dvd_of_pow_eq_one (by ext; simpa [uu] using hu23))).resolve_left
      (fun h => hu1 (congrArg Units.val (orderOf_eq_one_iff.mp h)))
  have h23dvd : 23 ∣ l - 1 := by rw [← ZMod.card_units l, ← hord]; exact orderOf_dvd_card
  have h2dvd : 2 ∣ l - 1 := by
    have := Nat.odd_iff.mp (hl.odd_of_ne_two hl2); have := hl.two_le; omega
  exact (by decide : Nat.Coprime 2 23).mul_dvd_of_dvd_of_dvd h2dvd h23dvd

lemma part_3_3_23 {X Y Z : ℤ} (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (hXY : IsCoprime X Y) (heq : X ^ 3 + Y ^ 3 = Z ^ 23) :
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = -144 * X * Y ∧ E.Δ = -432 * Z ^ 46 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 46 ∣ E.Δ.natAbs.factorization l)) ∧
    ((¬ (3 : ℤ) ∣ Z ∧ ∃ s t : ℤ, X + Y = s ^ 23 ∧ X ^ 2 - X * Y + Y ^ 2 = t ^ 23 ∧ 0 < t ∧
        ∀ l : ℕ, l.Prime → (l : ℤ) ∣ t → l % 3 = 1) ∨
     ((3 : ℤ) ∣ Z ∧ ∃ s t : ℤ, 3 * (X + Y) = s ^ 23 ∧ X ^ 2 - X * Y + Y ^ 2 = 3 * t ^ 23 ∧
        0 < t ∧ ¬ (3 : ℤ) ∣ t ∧ ∀ l : ℕ, l.Prime → (l : ℤ) ∣ t → l % 3 = 1)) := by
  refine ⟨?_, ?_⟩
  · let E : WeierstrassCurve ℤ :=
      { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 3 * X * Y, a₆ := X ^ 3 - Y ^ 3 }
    have hc4 : E.c₄ = -144 * X * Y := by
      simp only [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      ring
    have hΔ : E.Δ = -432 * Z ^ 46 := by
      simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      linear_combination -432 * (X ^ 3 + Y ^ 3 + Z ^ 23) * heq
    have hΔ0 : E.Δ ≠ 0 := by
      rw [hΔ]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 46 hZ)
    refine ⟨E, hΔ0, hc4, hΔ, ?_, ?_⟩
    · intro l hl h5 hlΔ hlc4
      have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
      rw [hΔ] at hlΔ
      rw [hc4] at hlc4
      have hZ46 : (l : ℤ) ∣ Z ^ 46 :=
        int_dvd_of_prime_dvd_mul_const hl (by simpa using not_dvd_432 hl h5) hlΔ
      have hlZ' : (l : ℤ) ∣ Z := hlZ.dvd_of_dvd_pow hZ46
      have hXYl : (l : ℤ) ∣ X * Y :=
        int_dvd_of_prime_dvd_mul_const (c := -144) hl (by simpa using not_dvd_144 hl h5)
          (by simpa [mul_assoc] using hlc4)
      have hl_sum : (l : ℤ) ∣ X ^ 3 + Y ^ 3 := by rw [heq]; exact dvd_pow hlZ' (n := 23) (by norm_num)
      rcases hlZ.dvd_or_dvd hXYl with hlX | hlY
      · have hlY3 : (l : ℤ) ∣ Y ^ 3 := by
          have := dvd_sub hl_sum (dvd_pow hlX (n := 3) (by norm_num)); simpa using this
        exact hlZ.not_isUnit (hXY.isUnit_of_dvd' hlX (hlZ.dvd_of_dvd_pow hlY3))
      · have hlX3 : (l : ℤ) ∣ X ^ 3 := by
          have := dvd_sub hl_sum (dvd_pow hlY (n := 3) (by norm_num)); simpa using this
        exact hlZ.not_isUnit (hXY.isUnit_of_dvd' (hlZ.dvd_of_dvd_pow hlX3) hlY)
    · intro l hl h5
      have hnat : E.Δ.natAbs = 432 * Z.natAbs ^ 46 := by
        rw [hΔ, Int.natAbs_mul, Int.natAbs_pow]
        norm_num
      rw [hnat, Nat.factorization_mul (by norm_num) (pow_ne_zero 46 (Int.natAbs_ne_zero.mpr hZ)),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (not_dvd_432 hl h5), zero_add,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_right 46 _
  · have hprod : (X + Y) * (X ^ 2 - X * Y + Y ^ 2) = Z ^ 23 := by linear_combination heq
    have hcof_pos : 0 < X ^ 2 - X * Y + Y ^ 2 := by
      have h4 : 4 * (X ^ 2 - X * Y + Y ^ 2) = (2 * X - Y) ^ 2 + 3 * Y ^ 2 := by ring
      have hY2 : 0 < Y ^ 2 := sq_pos_of_ne_zero hY
      nlinarith [sq_nonneg (2 * X - Y)]
    have hodd23 : Odd 23 := by decide
    by_cases h3Z : (3 : ℤ) ∣ Z
    · right
      refine ⟨h3Z, ?_⟩
      have h3sum : (3 : ℤ) ∣ X + Y := by
        have h3_cube : (3 : ℤ) ∣ X ^ 3 + Y ^ 3 := by rw [heq]; exact dvd_pow h3Z (by norm_num)
        have : Fact (Nat.Prime 3) := ⟨by decide⟩
        have h0 : ((X ^ 3 + Y ^ 3 : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h3_cube
        rw [Int.cast_add, Int.cast_pow, Int.cast_pow, ZMod.pow_card, ZMod.pow_card] at h0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (X + Y) 3).mp (by simpa using h0)
      have h3cof : (3 : ℤ) ∣ X ^ 2 - X * Y + Y ^ 2 := by
        have hid : X ^ 2 - X * Y + Y ^ 2 = (X + Y) ^ 2 - 3 * X * Y := by ring
        rw [hid]
        exact dvd_sub (dvd_pow h3sum (by norm_num)) ⟨X * Y, by ring⟩
      obtain ⟨B, hB⟩ := h3cof
      have hB_not3 : ¬ (3 : ℤ) ∣ B := by
        intro h3B
        have h9cof : (9 : ℤ) ∣ X ^ 2 - X * Y + Y ^ 2 := by
          rw [hB]; obtain ⟨k, rfl⟩ := h3B; exact ⟨k, by ring⟩
        have h9sum : (9 : ℤ) ∣ (X + Y) ^ 2 := by
          obtain ⟨m, hm⟩ := h3sum; rw [hm]; exact ⟨m ^ 2, by ring⟩
        have h9xy : (9 : ℤ) ∣ 3 * X * Y := by
          have hid : 3 * X * Y = (X + Y) ^ 2 - (X ^ 2 - X * Y + Y ^ 2) := by ring
          rw [hid]; exact dvd_sub h9sum h9cof
        obtain ⟨k, hk⟩ := h9xy
        have h3xy : (3 : ℤ) ∣ X * Y := ⟨k, by linarith⟩
        rcases Int.prime_three.dvd_or_dvd h3xy with h3X | h3Y
        · have h3Y : (3 : ℤ) ∣ Y := by have := dvd_sub h3sum h3X; simpa using this
          exact Int.prime_three.not_isUnit (hXY.isUnit_of_dvd' h3X h3Y)
        · have h3X : (3 : ℤ) ∣ X := by have := dvd_sub h3sum h3Y; simpa using this
          exact Int.prime_three.not_isUnit (hXY.isUnit_of_dvd' h3X h3Y)
      have hmul' : (3 * (X + Y)) * B = Z ^ 23 := by rw [hB] at hprod; linear_combination hprod
      have hcop' : IsCoprime (3 * (X + Y)) B := by
        apply isCoprime_of_prime_dvd
        · rintro ⟨h1, _⟩; exact pow_ne_zero 23 hZ (by rw [← hmul', h1, zero_mul])
        · intro q hq hq1 hqB
          have hq3 : ¬ q ∣ (3 : ℤ) := fun h => by
            have hassoc := (hq.dvd_prime_iff_associated Int.prime_three).mp h
            exact hB_not3 (hassoc.dvd_iff_dvd_left.mp hqB)
          have hqsum : q ∣ X + Y := (hq.dvd_or_dvd hq1).resolve_left hq3
          have hqcof : q ∣ X ^ 2 - X * Y + Y ^ 2 := by rw [hB]; exact dvd_mul_of_dvd_right hqB 3
          have hq3xy : q ∣ 3 * (X * Y) := by
            have hid : 3 * (X * Y) = (X + Y) ^ 2 - (X ^ 2 - X * Y + Y ^ 2) := by ring
            rw [hid]; exact dvd_sub (dvd_pow hqsum (by norm_num)) hqcof
          have hqxy : q ∣ X * Y := (hq.dvd_or_dvd hq3xy).resolve_left hq3
          rcases hq.dvd_or_dvd hqxy with hqX | hqY
          · exact hq.not_isUnit (hXY.isUnit_of_dvd' hqX (by have := dvd_sub hqsum hqX; simpa using this))
          · exact hq.not_isUnit (hXY.isUnit_of_dvd' (by have := dvd_sub hqsum hqY; simpa using this) hqY)
      obtain ⟨s, hs⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop' hodd23 hmul'
      obtain ⟨t, ht⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop' hodd23 hmul'
      have ht_pos : 0 < t := by
        by_contra hle; push Not at hle
        have ht23 : t ^ 23 ≤ 0 := by
          have : t ^ 23 = t * (t ^ 11) ^ 2 := by ring
          rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)
        rw [← ht] at ht23; linarith
      have ht_not3 : ¬ (3 : ℤ) ∣ t := fun h => hB_not3 (by rw [ht]; exact dvd_pow h (by norm_num))
      refine ⟨s, t, hs, by rw [hB, ht], ht_pos, ht_not3, ?_⟩
      intro l hl hlt
      have hl3 : l ≠ 3 := by intro h; subst h; exact ht_not3 hlt
      exact cubic_cofactor_prime_mod3 hXY hl hl3 (by rw [hB, ht]; exact dvd_mul_of_dvd_right (dvd_pow hlt (by norm_num)) 3)
    · left
      refine ⟨h3Z, ?_⟩
      have hcop : IsCoprime (X + Y) (X ^ 2 - X * Y + Y ^ 2) := by
        apply isCoprime_of_prime_dvd
        · rintro ⟨h1, _⟩; exact pow_ne_zero 23 hZ (by rw [← hprod, h1, zero_mul])
        · intro q hq hqsum hqcof
          have hq3xy : q ∣ 3 * (X * Y) := by
            have hid : 3 * (X * Y) = (X + Y) ^ 2 - (X ^ 2 - X * Y + Y ^ 2) := by ring
            rw [hid]; exact dvd_sub (dvd_pow hqsum (by norm_num)) hqcof
          rcases hq.dvd_or_dvd hq3xy with hq3 | hqxy
          · have hassoc := (hq.dvd_prime_iff_associated Int.prime_three).mp hq3
            have h3sum : (3 : ℤ) ∣ X + Y := hassoc.dvd_iff_dvd_left.mp hqsum
            have h3Z23 : (3 : ℤ) ∣ Z ^ 23 := by rw [← hprod]; exact dvd_mul_of_dvd_left h3sum _
            exact h3Z (Int.prime_three.dvd_of_dvd_pow h3Z23)
          · rcases hq.dvd_or_dvd hqxy with hqX | hqY
            · exact hq.not_isUnit (hXY.isUnit_of_dvd' hqX (by have := dvd_sub hqsum hqX; simpa using this))
            · exact hq.not_isUnit (hXY.isUnit_of_dvd' (by have := dvd_sub hqsum hqY; simpa using this) hqY)
      obtain ⟨s, hs⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop hodd23 hprod
      obtain ⟨t, ht⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop hodd23 hprod
      have ht_pos : 0 < t := by
        by_contra hle; push Not at hle
        have ht23 : t ^ 23 ≤ 0 := by
          have : t ^ 23 = t * (t ^ 11) ^ 2 := by ring
          rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)
        rw [← ht] at ht23; linarith
      refine ⟨s, t, hs, ht, ht_pos, ?_⟩
      intro l hl hlt
      have hl3 : l ≠ 3 := by
        intro h; subst h
        have h3Z23 : (3 : ℤ) ∣ Z ^ 23 := by
          rw [← hprod, ht]; exact dvd_mul_of_dvd_right (dvd_pow hlt (by norm_num)) _
        exact h3Z (Int.prime_three.dvd_of_dvd_pow h3Z23)
      exact cubic_cofactor_prime_mod3 hXY hl hl3 (by rw [ht]; exact dvd_pow hlt (by norm_num))

lemma part_23_23_3 {X Y Z : ℤ} (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (hXY : IsCoprime X Y) (heq : X ^ 23 + Y ^ 23 = Z ^ 3) :
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * Z ^ 2 ∧ E.Δ = 6912 * X ^ 23 * Y ^ 23 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 23 ∣ E.Δ.natAbs.factorization l)) ∧
    ((¬ (23 : ℤ) ∣ Z ∧ ∃ s t : ℤ, X + Y = s ^ 3 ∧ (X + Y) * t ^ 3 = Z ^ 3 ∧
        (X + Y) ∣ t ^ 3 - 23 * X ^ 22 ∧ ∀ l : ℕ, l.Prime → (l : ℤ) ∣ t → 46 ∣ l - 1) ∨
     ((23 : ℤ) ∣ Z ∧ ∃ s t : ℤ, 23 * (X + Y) = s ^ 3 ∧ (X + Y) * (23 * t ^ 3) = Z ^ 3 ∧
        ¬ (23 : ℤ) ∣ t ∧ (X + Y) ∣ t ^ 3 - X ^ 22 ∧
        ∀ l : ℕ, l.Prime → (l : ℤ) ∣ t → 46 ∣ l - 1)) := by
  refine ⟨?_, ?_⟩
  · let E : WeierstrassCurve ℤ :=
      { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -3 * Z ^ 2, a₆ := 2 * (X ^ 23 - Y ^ 23) }
    have hc4 : E.c₄ = 144 * Z ^ 2 := by
      simp only [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      ring
    have hΔ : E.Δ = 6912 * X ^ 23 * Y ^ 23 := by
      simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      linear_combination 1728 * (Z ^ 3 + X ^ 23 + Y ^ 23) * heq.symm
    have hΔ0 : E.Δ ≠ 0 := by
      rw [hΔ]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 23 hX)) (pow_ne_zero 23 hY)
    refine ⟨E, hΔ0, hc4, hΔ, ?_, ?_⟩
    · intro l hl h5 hlΔ hlc4
      have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
      rw [hΔ] at hlΔ
      rw [hc4] at hlc4
      have hZ2 : (l : ℤ) ∣ Z ^ 2 :=
        int_dvd_of_prime_dvd_mul_const hl (by simpa using not_dvd_144 hl h5) hlc4
      have hlZ' : (l : ℤ) ∣ Z := hlZ.dvd_of_dvd_pow hZ2
      have hXY23 : (l : ℤ) ∣ X ^ 23 * Y ^ 23 :=
        int_dvd_of_prime_dvd_mul_const (c := 6912) hl (by simpa using not_dvd_6912 hl h5)
          (by simpa [mul_assoc] using hlΔ)
      have hl_sum : (l : ℤ) ∣ X ^ 23 + Y ^ 23 := by rw [heq]; exact dvd_pow hlZ' (n := 3) (by norm_num)
      rcases hlZ.dvd_or_dvd hXY23 with hlX23 | hlY23
      · have hlX : (l : ℤ) ∣ X := hlZ.dvd_of_dvd_pow hlX23
        have hlY23' : (l : ℤ) ∣ Y ^ 23 := by
          have := dvd_sub hl_sum (dvd_pow hlX (n := 23) (by norm_num)); simpa using this
        exact hlZ.not_isUnit (hXY.isUnit_of_dvd' hlX (hlZ.dvd_of_dvd_pow hlY23'))
      · have hlY : (l : ℤ) ∣ Y := hlZ.dvd_of_dvd_pow hlY23
        have hlX23' : (l : ℤ) ∣ X ^ 23 := by
          have := dvd_sub hl_sum (dvd_pow hlY (n := 23) (by norm_num)); simpa using this
        exact hlZ.not_isUnit (hXY.isUnit_of_dvd' (hlZ.dvd_of_dvd_pow hlX23') hlY)
    · intro l hl h5
      have hnat : E.Δ.natAbs = 6912 * (X.natAbs * Y.natAbs) ^ 23 := by
        rw [hΔ, mul_assoc, ← mul_pow, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul]
        norm_num
      have hXYne : (X.natAbs * Y.natAbs) ^ 23 ≠ 0 :=
        pow_ne_zero 23 (mul_ne_zero (Int.natAbs_ne_zero.mpr hX) (Int.natAbs_ne_zero.mpr hY))
      rw [hnat, Nat.factorization_mul (by norm_num) hXYne, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (not_dvd_6912 hl h5), zero_add,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_right 23 _
  · obtain ⟨φ, hmul, hdiv1, hdiv2⟩ := cofactor_23_super_taylor X Y
    have hprod : (X + Y) * φ = Z ^ 3 := by linear_combination hmul.symm.trans heq
    have hodd3 : Odd 3 := by decide
    have h23Z_prime : Prime (23 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 23)
    by_cases h23Z : (23 : ℤ) ∣ Z
    · right
      refine ⟨h23Z, ?_⟩
      have h23sum : (23 : ℤ) ∣ X + Y := by
        have h23_pow : (23 : ℤ) ∣ X ^ 23 + Y ^ 23 := by rw [heq]; exact dvd_pow h23Z (by norm_num)
        have : Fact (Nat.Prime 23) := ⟨by decide⟩
        have h0 : ((X ^ 23 + Y ^ 23 : ℤ) : ZMod 23) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mpr h23_pow
        rw [Int.cast_add, Int.cast_pow, Int.cast_pow, ZMod.pow_card, ZMod.pow_card] at h0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (X + Y) 23).mp (by simpa using h0)
      have h23_not_X : ¬ (23 : ℤ) ∣ X := fun hX23 =>
        h23Z_prime.not_isUnit (hXY.isUnit_of_dvd' hX23 (by have := dvd_sub h23sum hX23; simpa using this))
      have h23φ : (23 : ℤ) ∣ φ := by
        have := dvd_add (h23sum.trans hdiv1) ⟨X ^ 22, rfl⟩; simpa using this
      obtain ⟨B, hB⟩ := h23φ
      have hB_not23 : ¬ (23 : ℤ) ∣ B := by
        intro h23B
        have h23sq_φ : (23 : ℤ) ^ 2 ∣ φ := by rw [hB]; obtain ⟨k, rfl⟩ := h23B; exact ⟨k, by ring⟩
        have h23sq_sub : (23 : ℤ) ^ 2 ∣ φ - 23 * X ^ 22 := by
          have ⟨m, hm⟩ := h23sum
          have hmul23 : (23 : ℤ) ^ 2 ∣ (X + Y) * 23 := ⟨m, by rw [hm]; ring⟩
          exact hmul23.trans (hdiv2 h23sum)
        obtain ⟨k, hk⟩ : (23 : ℤ) ^ 2 ∣ 23 * X ^ 22 := by
          have := dvd_sub h23sq_φ h23sq_sub; simpa using this
        have h23X22 : (23 : ℤ) ∣ X ^ 22 := ⟨k, by linarith⟩
        exact h23_not_X (h23Z_prime.dvd_of_dvd_pow h23X22)
      have hmul' : (23 * (X + Y)) * B = Z ^ 3 := by rw [hB] at hprod; linear_combination hprod
      have hcop' : IsCoprime (23 * (X + Y)) B := by
        apply isCoprime_of_prime_dvd
        · rintro ⟨h1, _⟩; exact pow_ne_zero 3 hZ (by rw [← hmul', h1, zero_mul])
        · intro q hq hq1 hqB
          have hq23 : ¬ q ∣ (23 : ℤ) := fun h => by
            have hassoc := (hq.dvd_prime_iff_associated h23Z_prime).mp h
            exact hB_not23 (hassoc.dvd_iff_dvd_left.mp hqB)
          have hqsum : q ∣ X + Y := (hq.dvd_or_dvd hq1).resolve_left hq23
          have hqφ : q ∣ φ := by rw [hB]; exact dvd_mul_of_dvd_right hqB 23
          have hq23X : q ∣ 23 * X ^ 22 := by
            have := dvd_sub hqφ (hqsum.trans hdiv1); simpa using this
          have hqX22 : q ∣ X ^ 22 := (hq.dvd_or_dvd hq23X).resolve_left hq23
          have hqX : q ∣ X := hq.dvd_of_dvd_pow hqX22
          exact hq.not_isUnit (hXY.isUnit_of_dvd' hqX (by have := dvd_sub hqsum hqX; simpa using this))
      obtain ⟨s, hs⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop' hodd3 hmul'
      obtain ⟨t, ht⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop' hodd3 hmul'
      have ht_not23 : ¬ (23 : ℤ) ∣ t := fun h => hB_not23 (by rw [ht]; exact dvd_pow h (by norm_num))
      have hsuper : (X + Y) ∣ t ^ 3 - X ^ 22 := by
        obtain ⟨k, hk⟩ := hdiv2 h23sum
        rw [hB, ht] at hk
        exact ⟨k, by linarith⟩
      refine ⟨s, t, hs, by rw [← hprod, hB, ht], ht_not23, hsuper, ?_⟩
      intro l hl hlt
      have hl23 : l ≠ 23 := by intro h; subst h; exact ht_not23 hlt
      exact cofactor_23_prime_mod46 hXY hmul hdiv1 hl hl23
        (by rw [hB, ht]; exact dvd_mul_of_dvd_right (dvd_pow hlt (by norm_num)) 23)
    · left
      refine ⟨h23Z, ?_⟩
      have hcop : IsCoprime (X + Y) φ := by
        apply isCoprime_of_prime_dvd
        · rintro ⟨h1, _⟩; exact pow_ne_zero 3 hZ (by rw [← hprod, h1, zero_mul])
        · intro q hq hqsum hqφ
          have hq23X : q ∣ 23 * X ^ 22 := by
            have := dvd_sub hqφ (hqsum.trans hdiv1); simpa using this
          rcases hq.dvd_or_dvd hq23X with hq23 | hqX22
          · have hassoc := (hq.dvd_prime_iff_associated h23Z_prime).mp hq23
            have h23sum : (23 : ℤ) ∣ X + Y := hassoc.dvd_iff_dvd_left.mp hqsum
            have h23Z3 : (23 : ℤ) ∣ Z ^ 3 := by rw [← hprod]; exact dvd_mul_of_dvd_left h23sum _
            exact h23Z (h23Z_prime.dvd_of_dvd_pow h23Z3)
          · have hqX : q ∣ X := hq.dvd_of_dvd_pow hqX22
            exact hq.not_isUnit (hXY.isUnit_of_dvd' hqX (by have := dvd_sub hqsum hqX; simpa using this))
      obtain ⟨s, hs⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop hodd3 hprod
      obtain ⟨t, ht⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop hodd3 hprod
      refine ⟨s, t, hs, by rw [← ht]; exact hprod, by rw [← ht]; exact hdiv1, ?_⟩
      intro l hl hlt
      have hl23 : l ≠ 23 := by
        intro h; subst h
        have h23Z3 : (23 : ℤ) ∣ Z ^ 3 := by
          rw [← hprod, ht]; exact dvd_mul_of_dvd_right (dvd_pow hlt (by norm_num)) _
        exact h23Z (h23Z_prime.dvd_of_dvd_pow h23Z3)
      exact cofactor_23_prime_mod46 hXY hmul hdiv1 hl hl23 (by rw [ht]; exact dvd_pow hlt (by norm_num))

end OMA.Proof_R2_H2_R1_H2_R1_H1

open OMA.Proof_R2_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1.H1 :=
  ⟨fun hX hY hZ hXY heq => part_3_3_23 hX hY hZ hXY heq,
   fun hX hY hZ hXY heq => part_23_23_3 hX hY hZ hXY heq⟩
