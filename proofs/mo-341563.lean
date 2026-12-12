import OMAStatements.S_mo_341563
import Mathlib

/-!
# A major-arc lower bound by weighted distinct-prime moments

The prime Ramanujan sum detects the centered divisibility indicator.
We take ordered products without replacement, control the error caused
by repeated indices, and then extract a single squarefree denominator.
-/

namespace MajorArc
open OMA.S_mo_341563

-- Credit: @shubhamphal, PR #219554. Root-of-unity and Ramanujan lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8aa9847cd2b227e01b3bb51b51386bf8c594d983/proofs/oeis-a228885.lean
/-- Primitive `n`-th root of unity `ζ_n = exp(2πi / n)`. -/
private noncomputable def zeta (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

private lemma zeta_pow (n k : ℕ) : zeta n ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) := by
  dsimp [zeta]
  rw [← Complex.exp_nat_mul]
  congr 1; ring

private lemma zeta_pow_n (n : ℕ) (hn : 1 ≤ n) : zeta n ^ n = 1 := by
  rw [zeta_pow]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : 2 * Real.pi * Complex.I * (n : ℂ) / (n : ℂ) = (1 : ℤ) * (2 * Real.pi * Complex.I) := by
    field_simp [hn0]; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma zeta_pow_mod (n a : ℕ) (hn : 1 ≤ n) : zeta n ^ (a % n) = zeta n ^ a := by
  have hdiv : a = n * (a / n) + a % n := (Nat.div_add_mod a n).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, zeta_pow_n n hn, one_pow, one_mul]

private lemma zeta_pow_eq_one_iff (n k : ℕ) (hn : 1 ≤ n) : zeta n ^ k = 1 ↔ n ∣ k := by
  rw [zeta_pow, Complex.exp_eq_one_iff]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rintro ⟨m, hm⟩
    have hm' : (k : ℂ) = (m : ℂ) * (n : ℂ) := by
      have h1 : 2 * Real.pi * Complex.I * (k : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) * (n : ℂ) := by
        have := congr_arg (fun z => z * (n : ℂ)) hm
        rwa [div_mul_cancel₀ _ hn0] at this
      have h2 : 2 * Real.pi * Complex.I * ((k : ℂ) - (m : ℂ) * (n : ℂ)) = 0 := by linear_combination h1
      have h3 := (mul_eq_zero.mp h2).resolve_left hpi
      linear_combination h3
    have hint : (k : ℤ) = m * (n : ℤ) := by exact_mod_cast hm'
    have hdvd : (n : ℤ) ∣ (k : ℤ) := ⟨m, by linarith⟩
    exact_mod_cast hdvd
  · rintro ⟨m, rfl⟩
    refine ⟨(m : ℤ), ?_⟩
    push_cast
    field_simp [hn0]

/-- Geometric sum over `Fin n`: `∑ j : Fin n, (zeta n ^ k) ^ j.val = if n ∣ k then n else 0`. -/
private lemma sum_zeta_pow (n k : ℕ) (hn : 1 ≤ n) :
    ∑ j : Fin n, zeta n ^ (k * j.val) = if n ∣ k then (n : ℂ) else 0 := by
  have hpow : ∑ j : Fin n, zeta n ^ (k * j.val) = ∑ j ∈ Finset.range n, (zeta n ^ k) ^ j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => zeta n ^ (k * j))]
    refine Finset.sum_congr rfl (fun j _ => by rw [pow_mul])
  rw [hpow]
  by_cases hnk : n ∣ k
  · rw [if_pos hnk]
    have h1 : zeta n ^ k = 1 := (zeta_pow_eq_one_iff n k hn).mpr hnk
    simp [h1]
  · rw [if_neg hnk]
    have hne : zeta n ^ k ≠ 1 := fun h => hnk ((zeta_pow_eq_one_iff n k hn).mp h)
    have hgeom := geom_sum_mul (zeta n ^ k) n
    have hpow_n : (zeta n ^ k) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, zeta_pow_n n hn, one_pow]
    rw [hpow_n, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)

/-- Ramanujan sum `c_n(k) = ∑_{r ∈ (ZMod n)ˣ} ζ_n^{k * r}`. -/
private noncomputable def ramanujan (n k : ℕ) : ℂ :=
  ∑ r ∈ (Finset.range n).filter (fun r => Nat.Coprime r n), zeta n ^ (k * r)

private lemma ramanujan_prime (p : ℕ) (hp : p.Prime) (k : ℕ) :
    ramanujan p k = if p ∣ k then ((p - 1 : ℕ) : ℂ) else -1 := by
  have hp1 : 1 ≤ p := hp.one_le
  have hfilt : (Finset.range p).filter (fun r => Nat.Coprime r p) = (Finset.range p).erase 0 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hrp, hcop⟩
      refine ⟨?_, hrp⟩
      rintro rfl
      rw [Nat.coprime_zero_left] at hcop
      exact hp.ne_one hcop
    · rintro ⟨hr0, hrp⟩
      refine ⟨hrp, (hp.coprime_iff_not_dvd.mpr ?_).symm⟩
      intro hd
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hd
      omega
  dsimp [ramanujan]
  rw [hfilt]
  have hsum : ∑ r ∈ Finset.range p, zeta p ^ (k * r) =
      zeta p ^ (k * 0) + ∑ r ∈ (Finset.range p).erase 0, zeta p ^ (k * r) :=
    (Finset.add_sum_erase (Finset.range p) (fun r => zeta p ^ (k * r)) (Finset.mem_range.mpr hp.pos)).symm
  have hfull : ∑ r ∈ Finset.range p, zeta p ^ (k * r) = if p ∣ k then (p : ℂ) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun r => zeta p ^ (k * r))]
    exact sum_zeta_pow p k hp1
  rw [mul_zero, pow_zero] at hsum
  by_cases hpk : p ∣ k
  · rw [if_pos hpk] at hfull ⊢
    have hp_cast : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
      have : (p - 1 : ℕ) + 1 = p := Nat.sub_add_cancel hp1
      have h' : ((p - 1 : ℕ) : ℂ) + 1 = (p : ℂ) := by exact_mod_cast this
      linear_combination h'
    rw [hp_cast]
    linear_combination hfull - hsum
  · rw [if_neg hpk] at hfull ⊢
    linear_combination hfull - hsum

/-- Multiplicativity of Ramanujan sums on coprime moduli `a, b`. -/
private lemma ramanujan_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) (k : ℕ) :
    ramanujan (a * b) k = ramanujan a k * ramanujan b k := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have : NeZero (a * b) := ⟨by positivity⟩
  have hab : 1 ≤ a * b := by nlinarith
  -- Use `r = (b * r₁ + a * r₂) % (a * b)` as `(r₁, r₂)` runs over coprime residues mod `a` and `b`!
  -- Notice `ζ_{ab}^{k*(b*r₁ + a*r₂)} = ζ_a^{k*r₁} * ζ_b^{k*r₂}`!
  have hzeta_split : ∀ r₁ r₂ : ℕ,
      zeta (a * b) ^ (k * (b * r₁ + a * r₂)) = zeta a ^ (k * r₁) * zeta b ^ (k * r₂) := by
    intro r₁ r₂
    rw [zeta_pow, zeta_pow, zeta_pow, ← Complex.exp_add]
    congr 1
    have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [ha0, hb0]
  dsimp [ramanujan]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  set SA := (Finset.range a).filter (fun r => Nat.Coprime r a)
  set SB := (Finset.range b).filter (fun r => Nat.Coprime r b)
  set SAB := (Finset.range (a * b)).filter (fun r => Nat.Coprime r (a * b))
  refine (Finset.sum_bij (fun x : ℕ × ℕ => fun _ => (b * x.1 + a * x.2) % (a * b)) ?_ ?_ ?_ ?_).symm
  · rintro ⟨r₁, r₂⟩ hx
    simp only [Finset.mem_product, SA, SB, SAB, Finset.mem_filter, Finset.mem_range] at hx ⊢
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    have hcop_mod : Nat.Coprime ((b * r₁ + a * r₂) % (a * b)) (a * b) ↔ Nat.Coprime (b * r₁ + a * r₂) (a * b) := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one]
      conv_rhs => rw [Nat.gcd_comm, Nat.gcd_rec]
    rw [hcop_mod, Nat.coprime_mul_iff_right]
    constructor
    · have h1 : Nat.gcd (b * r₁ + a * r₂) a = Nat.gcd (b * r₁) a := by
        rw [Nat.gcd_add_mul_left_left]
      rw [Nat.coprime_iff_gcd_eq_one, h1]
      exact (hcop.symm.mul_left hx.1.2)
    · have h2 : Nat.gcd (b * r₁ + a * r₂) b = Nat.gcd (a * r₂) b := by
        rw [add_comm, Nat.gcd_add_mul_left_left]
      rw [Nat.coprime_iff_gcd_eq_one, h2]
      exact (hcop.mul_left hx.2.2)
  · rintro ⟨r₁, r₂⟩ h1 ⟨s₁, s₂⟩ h2 heq
    simp only [Finset.mem_product, SA, SB, Finset.mem_filter, Finset.mem_range] at h1 h2
    have hmoda : (b * r₁ + a * r₂) % a = (b * s₁ + a * s₂) % a := by
      have h := congr_arg (· % a) heq
      rwa [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod] at h
    have hmodb : (b * r₁ + a * r₂) % b = (b * s₁ + a * s₂) % b := by
      have h := congr_arg (· % b) heq
      rwa [Nat.mod_mul_left_mod, Nat.mod_mul_left_mod] at h
    have hr1s1 : r₁ = s₁ := by
      have hza : ((b : ZMod a) * (r₁ : ZMod a)) = (b : ZMod a) * (s₁ : ZMod a) := by
        have h1' : (b * r₁) % a = (b * s₁) % a := by simpa [Nat.add_mul_mod_self_left] using hmoda
        have h2' := (ZMod.natCast_eq_natCast_iff' (b * r₁) (b * s₁) a).mpr h1'
        simpa using h2'
      have hb_u : IsUnit (b : ZMod a) := (ZMod.isUnit_iff_coprime b a).mpr hcop.symm
      have heq_z : (r₁ : ZMod a) = (s₁ : ZMod a) := hb_u.mul_left_cancel hza
      have hval := congr_arg ZMod.val heq_z
      rwa [ZMod.val_natCast_of_lt h1.1.1, ZMod.val_natCast_of_lt h2.1.1] at hval
    have hr2s2 : r₂ = s₂ := by
      have hzb : ((a : ZMod b) * (r₂ : ZMod b)) = (a : ZMod b) * (s₂ : ZMod b) := by
        have h1' : (a * r₂) % b = (a * s₂) % b := by
          simpa [add_comm, Nat.add_mul_mod_self_left] using hmodb
        have h2' := (ZMod.natCast_eq_natCast_iff' (a * r₂) (a * s₂) b).mpr h1'
        simpa using h2'
      have ha_u : IsUnit (a : ZMod b) := (ZMod.isUnit_iff_coprime a b).mpr hcop
      have heq_z : (r₂ : ZMod b) = (s₂ : ZMod b) := ha_u.mul_left_cancel hzb
      have hval := congr_arg ZMod.val heq_z
      rwa [ZMod.val_natCast_of_lt h1.2.1, ZMod.val_natCast_of_lt h2.2.1] at hval
    exact Prod.ext hr1s1 hr2s2
  · intro r hr
    simp only [SAB, Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨hrlt, hrcop⟩ := hr
    have hb_u : IsUnit (b : ZMod a) := (ZMod.isUnit_iff_coprime b a).mpr hcop.symm
    have ha_u : IsUnit (a : ZMod b) := (ZMod.isUnit_iff_coprime a b).mpr hcop
    set r₁ := (hb_u.unit⁻¹.val * (r : ZMod a)).val
    set r₂ := (ha_u.unit⁻¹.val * (r : ZMod b)).val
    have hr1_lt : r₁ < a := ZMod.val_lt _
    have hr2_lt : r₂ < b := ZMod.val_lt _
    have hbr1 : (b : ZMod a) * (r₁ : ZMod a) = (r : ZMod a) := by
      dsimp [r₁]; rw [ZMod.natCast_zmod_val, ← mul_assoc]
      have h1 : (b : ZMod a) * ↑(hb_u.unit⁻¹) = 1 := by
        calc (b : ZMod a) * ↑(hb_u.unit⁻¹) = ↑hb_u.unit * ↑(hb_u.unit⁻¹) := by rw [hb_u.unit_spec]
          _ = 1 := Units.mul_inv _
      rw [h1, one_mul]
    have har2 : (a : ZMod b) * (r₂ : ZMod b) = (r : ZMod b) := by
      dsimp [r₂]; rw [ZMod.natCast_zmod_val, ← mul_assoc]
      have h1 : (a : ZMod b) * ↑(ha_u.unit⁻¹) = 1 := by
        calc (a : ZMod b) * ↑(ha_u.unit⁻¹) = ↑ha_u.unit * ↑(ha_u.unit⁻¹) := by rw [ha_u.unit_spec]
          _ = 1 := Units.mul_inv _
      rw [h1, one_mul]
    have hr1_cop : Nat.Coprime r₁ a := by
      have hu : IsUnit (r : ZMod a) := (ZMod.isUnit_iff_coprime r a).mpr (Nat.coprime_mul_iff_right.mp hrcop).1
      have hprod : IsUnit ((b : ZMod a) * (r₁ : ZMod a)) := by rw [hbr1]; exact hu
      exact (ZMod.isUnit_iff_coprime r₁ a).mp (isUnit_of_mul_isUnit_right hprod)
    have hr2_cop : Nat.Coprime r₂ b := by
      have hu : IsUnit (r : ZMod b) := (ZMod.isUnit_iff_coprime r b).mpr (Nat.coprime_mul_iff_right.mp hrcop).2
      have hprod : IsUnit ((a : ZMod b) * (r₂ : ZMod b)) := by rw [har2]; exact hu
      exact (ZMod.isUnit_iff_coprime r₂ b).mp (isUnit_of_mul_isUnit_right hprod)
    refine ⟨(r₁, r₂), ?_, ?_⟩
    · simp only [Finset.mem_product, SA, SB, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨hr1_lt, hr1_cop⟩, ⟨hr2_lt, hr2_cop⟩⟩
    · have hma : b * r₁ + a * r₂ ≡ r [MOD a] := by
        rw [← ZMod.natCast_eq_natCast_iff]; push_cast; simp [hbr1]
      have hmb : b * r₁ + a * r₂ ≡ r [MOD b] := by
        rw [← ZMod.natCast_eq_natCast_iff]; push_cast; simp [har2]
      have hmab : b * r₁ + a * r₂ ≡ r [MOD a * b] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hma, hmb⟩
      change (b * r₁ + a * r₂) % (a * b) = r
      rw [hmab, Nat.mod_eq_of_lt hrlt]
  · rintro ⟨r₁, r₂⟩ _
    rw [← zeta_pow_mod (a * b) (k * ((b * r₁ + a * r₂) % (a * b))) hab]
    have hmod_mul : (k * ((b * r₁ + a * r₂) % (a * b))) % (a * b) = (k * (b * r₁ + a * r₂)) % (a * b) := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hmod_mul, zeta_pow_mod (a * b) _ hab, hzeta_split]

open Finset
noncomputable section

private def hit (p n : ℕ) : ℝ := if p ∣ n then (p:ℝ)-1 else -1

private lemma denom_pos {Q : Finset ℕ} (h : primes Q) : 0 < denominator Q :=
  Finset.prod_pos fun p hp => (h p hp).pos

private lemma ram_prod {Q : Finset ℕ} (hq : primes Q) (n : ℕ) :
    ramanujan (denominator Q) n = ↑(∏ p ∈ Q, hit p n) := by
  induction Q using Finset.induction_on with
  | empty => simp [denominator,ramanujan]
  | @insert p Q hp ih =>
    have prime := hq p (mem_insert_self ..)
    have h : primes Q := fun x hx => hq _ (mem_insert_of_mem hx)
    have cop : Nat.Coprime p (denominator Q) := by
      apply Nat.Coprime.prod_right
      intro q hq'
      exact (Nat.coprime_primes prime (h q hq')).mpr (by rintro rfl; contradiction)
    rw [show denominator (insert p Q) = p*denominator Q from prod_insert hp,
      ramanujan_mul prime.one_le (denom_pos h) cop,ih h,prod_insert hp,Complex.ofReal_mul,
      ramanujan_prime p prime]
    by_cases e : p ∣ n
    · simp [hit,e,Nat.cast_sub prime.one_le]
    · simp [hit,e]

private lemma exact_sum (Y Q : Finset ℕ) (hq : primes Q) :
    let q := denominator Q
    (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), peak Y ((a:ℝ) / q)) =
      ∑ n ∈ Y, ∏ p ∈ Q, hit p n := by
  dsimp only [peak]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  have e := congrArg Complex.re (ram_prod hq n)
  rw [ramanujan,Complex.re_sum,Complex.ofReal_re] at e
  apply Eq.trans _ e
  refine sum_congr rfl fun a _ => ?_
  rw [zeta_pow,← Complex.exp_ofReal_mul_I_re]
  push_cast
  congr 2
  ring

/-- Sum of products on ordered k-tuples with no repeated prime. -/
private def moment (b : ℕ → ℝ) : ℕ → Finset ℕ → ℝ
  | 0, _ => 1
  | k+1, S => ∑ p ∈ S, b p * moment b k (S.erase p)

private lemma stepM (b : ℕ → ℝ) (k : ℕ) (S : Finset ℕ) :
    moment b (k+1) S = ∑ p ∈ S, b p * moment b k (S.erase p) := by rw [moment]

/-- Remove one index by sorting the tuples according to which of their
k+1 positions, if any, contains it. -/
private lemma deletion (b : ℕ → ℝ) (k : ℕ) {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) :
    moment b (k+1) S = moment b (k+1) (S.erase p) +
      (k+1:ℝ)*b p*moment b k (S.erase p) := by
  induction k generalizing S with
  | zero =>
    simp only [moment,Nat.cast_zero,zero_add,mul_one,one_mul]
    rw [sum_erase_eq_sub hp];ring
  | succ k ih =>
    have e : ∑ j ∈ S.erase p, b j * moment b (k+1) (S.erase j) =
        moment b (k+2) (S.erase p) + (k+1:ℝ)*b p * moment b (k+1) (S.erase p) := by
      rw [stepM b (k+1) (S.erase p),stepM b k (S.erase p),mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      obtain ⟨ne,mem⟩ := mem_erase.mp hj
      rw [ih (mem_erase.mpr ⟨ne.symm,hp⟩),erase_right_comm (a := j) (b := p)]
      ring
    rw [stepM b (k+1) S,←add_sum_erase _ _ hp,e,Nat.cast_succ]
    ring

private lemma recurrence (b : ℕ → ℝ) (k : ℕ) (S : Finset ℕ) :
    moment b (k+2) S = (∑ i ∈ S, b i) * moment b (k+1) S -
      (k+1:ℝ) * ∑ i ∈ S, b i ^ 2 * moment b k (S.erase i) := by
  rw [stepM b (k+1) S,sum_mul,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [deletion b k hp]
  ring

private lemma grow (b : ℕ → ℝ) (S : Finset ℕ) (L : ℝ) (pos : 0 < L)
    (total : ∑ i ∈ S, b i = L) (small : ∀ i ∈ S, |b i| ≤ 1)
    (k : ℕ) (len : 4*(k:ℝ) ≤ L) (budget : 8*(k:ℝ)*(∑ i ∈ S, b i^2) ≤ L^2) :
    (L/2)^k ≤ moment b k S ∧
      (L/2)*moment b k S ≤ moment b (k+1) S ∧
      ∀ p ∈ S, |moment b k (S.erase p)| ≤ 2*moment b k S := by
  induction k with
  | zero =>
    simp only [moment,mul_one,pow_zero,total,le_refl]
    refine ⟨trivial,by linarith,fun _ _ => ?_⟩
    norm_num
  | succ k ih =>
    rw [Nat.cast_succ] at len budget
    have nn : 0 ≤ ∑ i ∈ S, b i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    obtain ⟨low,ratio,away⟩ := ih (by linarith) (by nlinarith)
    have non : 0 ≤ moment b k S := le_trans (by positivity) low
    have non' : 0 ≤ moment b (k+1) S := le_trans (by positivity) ratio
    refine ⟨?_,?_,?_⟩
    · rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left low (by positivity)).trans ratio
    · have sub : (∑ i ∈ S, b i ^ 2 * moment b k (S.erase i)) ≤
          (∑ i ∈ S, b i^2) * (2 * moment b k S) := by
        rw [sum_mul]
        exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (away i hi)) (sq_nonneg _)
      rw [recurrence,total]
      have mul := mul_le_mul_of_nonneg_left sub (show (0:ℝ) ≤ k+1 by positivity)
      have high := mul_le_mul_of_nonneg_right budget non
      have bound := mul_le_mul_of_nonneg_left ratio pos.le
      linarith
    · intro p hp
      have e : moment b (k+1) (S.erase p) =
          moment b (k+1) S - (k+1:ℝ)*b p*moment b k (S.erase p) := by
        rw [deletion b k hp];ring
      rw [e]
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg non',abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+1)]
      have q := mul_le_mul (mul_le_mul_of_nonneg_left (small p hp)
        (show (0:ℝ) ≤ k+1 by positivity)) (away p hp) (abs_nonneg _) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right len non]

private def centered (n p : ℕ) : ℝ := (p:ℝ)⁻¹ * hit p n

private lemma center_eq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    centered n p = (if p ∣ n then 1 else 0) - (p:ℝ)⁻¹ := by
  unfold centered hit
  have nz : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  split <;> field_simp; ring

private lemma center_sum {S : Finset ℕ} (hs : primes S) (n : ℕ) :
    ∑ p ∈ S, centered n p = (hits S n:ℝ) - OMA.S_mo_341563.harmonic S := by
  have eq := sum_congr (s₁ := S) (s₂ := S) rfl (fun p hp => center_eq (hs p hp) n)
  rw [eq,sum_sub_distrib,←sum_filter]
  simp [hits,OMA.S_mo_341563.harmonic]

private lemma center_abs {p : ℕ} (hp : p.Prime) (n : ℕ) : |centered n p| ≤ 1 := by
  have le : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le)
  have nn : 0 ≤ (p:ℝ)⁻¹ := by positivity
  rw [center_eq hp,abs_le]
  split <;> constructor <;> linarith

private lemma center_sq {S : Finset ℕ} (hs : primes S) (n : ℕ) :
    ∑ p ∈ S, centered n p ^ 2 ≤ (hits S n:ℝ) + OMA.S_mo_341563.harmonic S := by
  calc
    _ ≤ ∑ p ∈ S, ((if p ∣ n then (1:ℝ) else 0)+(p:ℝ)⁻¹) := by
      refine sum_le_sum fun p hp => ?_
      have sq : centered n p ^ 2 ≤ |centered n p| := by
        nlinarith [sq_abs (centered n p),center_abs (hs p hp) n,abs_nonneg (centered n p)]
      apply sq.trans
      rw [center_eq (hs p hp)]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (p:ℝ)⁻¹)]
      split <;> simp
    _ = _ := by rw [sum_add_distrib,←sum_filter]; simp [hits,OMA.S_mo_341563.harmonic]

private lemma pointwise {S : Finset ℕ} (hs : primes S) (n h k : ℕ) (enough : h ≤ hits S n)
    (pos : 0 < OMA.S_mo_341563.harmonic S) (rich : OMA.S_mo_341563.harmonic S < h)
    (room : 8*(k:ℝ)*(h+OMA.S_mo_341563.harmonic S) ≤ ((h:ℝ)-OMA.S_mo_341563.harmonic S)^2) :
    (((h:ℝ) - OMA.S_mo_341563.harmonic S) / 2)^k ≤ moment (centered n) k S := by
  let m : ℝ := hits S n
  let H := OMA.S_mo_341563.harmonic S
  have le : (h:ℝ) ≤ m := Nat.cast_le.mpr enough
  change 0 < H at pos
  change H < (h:ℝ) at rich
  change 8*(k:ℝ)*(h+H) ≤ ((h:ℝ)-H)^2 at room
  have cost : 8*(k:ℝ) ≤ (h:ℝ) - H := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr rich)
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have rg : 8*(k:ℝ)*(m+H) ≤ (m-H)^2 := by
    have gap := mul_le_mul_of_nonneg_right cost (sub_nonneg.mpr le)
    nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_pos.mpr rich).le,sq_nonneg (m-h)]
  have sq := (mul_le_mul_of_nonneg_left (center_sq hs n) (show 0 ≤ 8*(k:ℝ) by positivity)).trans rg
  have u := grow (centered n) S (m-H) (by linarith) (center_sum hs n)
    (fun i hi => center_abs (hs i hi) n) k (by linarith) sq
  exact le_trans (pow_le_pow_left₀ (by dsimp [H] at *; linarith)
    (by change ((h:ℝ)-H)/2 ≤ (m-H)/2; linarith) k) u.1

private lemma retain {N B r h n : ℕ} {P : Finset ℕ} (hp : primes P)
    (hn : n ∈ Ioc N (2*N)) (many : h+r ≤ hits P n) (limit : 2*N < (B+1)^(r+1)) :
    h ≤ hits (P.filter fun p => p ≤ B) n := by
  let U := P.filter fun p => p ∣ n
  let T := U.filter fun p => ¬p ≤ B
  have pn : 0 < n := (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1
  have sub : T ⊆ U := filter_subset _ _
  have div := Finset.prod_primes_dvd (s := T) n
    (fun p h => (hp p (mem_filter.mp (sub h)).1).prime)
    (fun _ h => (mem_filter.mp (sub h)).2)
  have le : (B+1)^T.card ≤ n := by
    rw [←prod_const]
    exact le_trans (prod_le_prod (by intros; omega)
      (fun p h => Nat.lt_of_not_ge (mem_filter.mp h).2)) (Nat.le_of_dvd pn div)
  have size : T.card ≤ r := by
    by_contra! fail
    exact (not_lt.mpr ((Nat.pow_le_pow_right (Nat.succ_pos B) fail).trans
      (le.trans (mem_Ioc.mp hn).2))) limit
  have eq : hits (P.filter fun p => p ≤ B) n + T.card = hits P n := by
    have s := card_filter_add_card_filter_not (s := U) (fun p => p ≤ B)
    simpa only [hits,T,U,filter_filter,and_comm] using s
  omega

private abbrev weightSum := OMA.S_mo_341563.harmonic

private lemma harmonic_nn (S : Finset ℕ) : 0 ≤ weightSum S :=
  sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)

private lemma harmonic_mono {S T : Finset ℕ} (h : S ⊆ T) : weightSum S ≤ weightSum T :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)

/-- Weighted averaging over the next prime works even when the earlier
choices have given signed weights to the integers in Y. -/
private lemma extract (Y : Finset ℕ) (L : ℝ) (hL : 0 ≤ L)
    (k : ℕ) (S : Finset ℕ) (hs : primes S) (hk : k ≤ S.card) (c : ℕ → ℝ)
    (large : L * (weightSum S)^k ≤ ∑ n ∈ Y, c n * moment (centered n) k S) :
    ∃ Q ⊆ S, Q.card = k ∧ L ≤ ∑ n ∈ Y, c n * ∏ p ∈ Q, hit p n := by
  induction k generalizing S c with
  | zero => exact ⟨∅,empty_subset _,rfl,by simpa [moment] using large⟩
  | succ k ih =>
    let A := fun p => ∑ n ∈ Y, (c n * hit p n) * moment (centered n) k (S.erase p)
    have low : ∑ p ∈ S, (p:ℝ)⁻¹ * (L * (weightSum S)^k) =
        L * (weightSum S)^(k+1) := by
      rw [←sum_mul,pow_succ]
      change weightSum S * _ = _
      ring
    have high : ∑ p ∈ S, (p:ℝ)⁻¹ * A p = ∑ n ∈ Y, c n * moment (centered n) (k+1) S := by
      simp only [A,stepM,Finset.mul_sum,centered]
      rw [sum_comm]
      exact sum_congr rfl fun n _ => sum_congr rfl fun p _ => by ring
    have ne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨p,hp,good⟩ := exists_le_of_sum_le ne (low.le.trans (large.trans high.ge))
    have pos : 0 < (p:ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (hs _ hp).pos)
    have eq := le_of_mul_le_mul_left good pos
    have lower := pow_le_pow_left₀ (harmonic_nn _) (harmonic_mono (S := S.erase p)
      (T := S) (erase_subset _ _)) k
    have enough : k ≤ (S.erase p).card := by rw [card_erase_of_mem hp]; omega
    obtain ⟨Q,sub,card,t⟩ := ih (S.erase p) (fun q h => hs q (mem_of_mem_erase h)) enough
      (fun n => c n * hit p n) ((mul_le_mul_of_nonneg_left lower hL).trans eq)
    have nq : p ∉ Q := fun e => notMem_erase _ _ (sub e)
    refine ⟨insert p Q,insert_subset hp (sub.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem nq,card]
    · simpa only [prod_insert nq,mul_assoc] using t

private lemma prime_product {Q : Finset ℕ} (hq : primes Q) :
    Squarefree (denominator Q) := by
  induction Q using Finset.induction_on with
  | empty => simp [denominator]
  | @insert p Q hp ih =>
    have prime := hq p (mem_insert_self ..)
    have h : primes Q := fun x hx => hq _ (mem_insert_of_mem hx)
    have cop : Nat.Coprime p (denominator Q) := by
      apply Nat.Coprime.prod_right
      intro q hq'
      exact (Nat.coprime_primes prime (h q hq')).mpr (by rintro rfl; contradiction)
    rw [show denominator (insert p Q) = p*denominator Q from prod_insert hp]
    exact Nat.squarefree_mul_iff.mpr ⟨cop,prime.prime.squarefree,ih h⟩

private lemma numerator (Y Q : Finset ℕ) (hq : primes Q)
    {L : ℝ} (pos : 0 ≤ L) (large : L ≤ ∑ n ∈ Y, ∏ p ∈ Q, hit p n) :
    let q := denominator Q
    ∃ a < q, Nat.Coprime a q ∧ L ≤ q * peak Y ((a:ℝ)/q) := by
  let q := denominator Q
  let U := (range q).filter fun a => Nat.Coprime a q
  have ne : U.Nonempty := by
    have h : 0 < q := denom_pos hq
    by_cases eq : q = 1
    · exact ⟨0,by simp [U,eq]⟩
    · exact ⟨1,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.coprime_one_left _⟩⟩
  obtain ⟨a,ha,maximal⟩ := U.exists_max_image (fun j => peak Y ((j:ℝ)/q)) ne
  obtain ⟨lt,cop⟩ := mem_filter.mp ha
  refine ⟨a,mem_range.mp lt,cop,?_⟩
  have mid : L ≤ (U.card:ℝ) * peak Y ((a:ℝ)/q) := by
    have s : ∑ j ∈ U, peak Y ((j:ℝ)/q) ≤ ∑ _j ∈ U, peak Y ((a:ℝ)/q) :=
      sum_le_sum maximal
    rw [sum_const,nsmul_eq_mul] at s
    exact (large.trans (exact_sum Y Q hq).ge).trans s
  have val : 0 ≤ peak Y ((a:ℝ)/q) := by
    by_contra! neg
    have v : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
    exact (mul_neg_of_pos_of_neg v neg).not_ge (pos.trans mid)
  have sq : U.card ≤ q := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  exact mid.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sq) val)

private lemma arc (N : ℕ) (Y : Finset ℕ) (hy : Y ⊆ Ioc N (2*N)) (x y : ℝ) :
    peak Y y ≤ peak Y x + 4 * Real.pi * N * Y.card * |x-y| := by
  have bound : peak Y y - peak Y x ≤ ∑ _n ∈ Y, 4 * Real.pi * N * |x-y| := by
    unfold peak
    rw [←sum_sub_distrib]
    apply sum_le_sum
    intro n hn
    have le : (n:ℝ) ≤ 2*N := by exact_mod_cast (mem_Ioc.mp (hy hn)).2
    apply (le_abs_self _).trans
    apply (Real.abs_cos_sub_cos_le _ _).trans
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * n),
      abs_sub_comm y x]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    nlinarith [Real.pi_pos]
  rw [sum_const,nsmul_eq_mul] at bound
  linarith

private lemma den_bounds {B k : ℕ} {Q : Finset ℕ} (h : primes Q)
    (hb : ∀ p ∈ Q, p ≤ B) (hk : 0 < k) (card : Q.card = k) :
    1 < denominator Q ∧ Squarefree (denominator Q) ∧
      (denominator Q).primeFactors = Q ∧ denominator Q ≤ B^k := by
  have eq : (denominator Q).primeFactors = Q := Nat.primeFactors_prod h
  refine ⟨?_,prime_product h,eq,?_⟩
  · have z := denom_pos h
    by_contra! t
    have e : denominator Q = 1 := by omega
    rw [e,Nat.primeFactors_one] at eq
    rw [←eq,card_empty] at card
    omega
  · rw [←card,←prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) hb

end
end MajorArc

open MajorArc Finset OMA.S_mo_341563
theorem OMA.solution : type_of% @OMA.S_mo_341563.main := by
  refine ⟨exact_sum,?_⟩
  intro N B r h k P Y ne sub pr many limit
  let S := P.filter fun p => p ≤ B
  let H := weightSum S
  intro S' H' pos rich kp kh room
  have ps : primes S := fun p hp => pr p (mem_filter.mp hp).1
  have ms (n : ℕ) (hn : n ∈ Y) : h ≤ hits S n :=
    retain pr (sub hn) (many n hn) limit
  have c : k ≤ S.card := by
    obtain ⟨n,hn⟩ := ne
    exact (kh.trans (ms n hn)).trans (card_le_card (filter_subset _ _))
  let L := (Y.card:ℝ) * (((h:ℝ)-H)/(2*H))^k
  change 0 < H at pos
  change H < h at rich
  have m : 0 < (h:ℝ)-H := sub_pos.mpr rich
  have l : 0 ≤ L := by unfold L; positivity
  have lo : L * H^k ≤ ∑ n ∈ Y, (1:ℝ) * moment (centered n) k S := by
    calc
      _ = ∑ _n ∈ Y, (((h:ℝ)-H)/2)^k := by
        rw [sum_const,nsmul_eq_mul,show L = (Y.card:ℝ) * (((h:ℝ)-H)/(2*H))^k from rfl,
          mul_assoc,←mul_pow]
        congr 2
        field_simp
      _ ≤ _ := by
        apply sum_le_sum
        intro n hn
        rw [one_mul]
        exact pointwise ps n h k (ms n hn) pos rich room
  obtain ⟨Q,qs,card,large⟩ := extract Y L l k S ps c (fun _ => 1) lo
  simp only [one_mul] at large
  have pq : primes Q := fun p hp => ps p (qs hp)
  obtain ⟨a,b,e,ub⟩ := den_bounds pq (B := B)
    (fun p hp => (mem_filter.mp (qs hp)).2) kp card
  obtain ⟨u,hu,cp,v⟩ := numerator Y Q pq l large
  exact ⟨Q,qs,card,a,b,e,ub,u,hu,cp,fun x =>
    v.trans (mul_le_mul_of_nonneg_left (arc N Y sub x _) (Nat.cast_nonneg _))⟩
