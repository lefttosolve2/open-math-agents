import OMAStatements.S_oeis_a281440
import Mathlib

namespace A281440
open Polynomial Finset

noncomputable def op {R : Type*} [CommRing R] (m : ℕ) (g : R[X]) : R[X] :=
  (1 + X ^ 2) ^ (m + 1) * derivative g + X * (1 + X ^ 2) ^ m * g

noncomputable def slope {R : Type*} [CommRing R] (m : ℕ) (g : R[X]) : R[X] :=
  (1 + X ^ 2) ^ (m + 1) * derivative g

open PowerSeries in
lemma sequence_bridge (C S : PowerSeries ℚ) (hc : constantCoeff C = 1) (hs : constantCoeff S = 0)
    (dc : derivative ℚ C = C ^ 7 * S) (ds : derivative ℚ S = C ^ 8) (n : ℕ) :
    OMA.S_oeis_a281440.a C n = ((((op 3)^[2 * n] (1 : ℤ[X])).eval 0 : ℤ) : ℚ) := by
  let atS (g : ℤ[X]) : PowerSeries ℚ := aeval S (g.map (Int.castRingHom ℚ))
  have sq : C ^ 2 = 1 + S ^ 2 := derivative.ext (by simp only [map_add, PowerSeries.derivative_one, zero_add, pow_two, Derivation.leibniz, smul_eq_mul, dc, ds]; ring) (by simp [hc, hs])
  have hit : ∀ d, (derivative ℚ)^[d] C = C * atS ((op 3)^[d] 1) := fun d => by
    induction d with
    | zero => simp [atS]
    | succ d ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp only [atS, Derivation.leibniz, Derivation.comp_aeval_eq, smul_eq_mul, ds, dc, op,
        Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
        Polynomial.map_X, map_add, map_mul, map_pow, map_one, aeval_X, Polynomial.derivative_map]
      rw [← sq, ← pow_mul, ← pow_mul]; ring_nf
  have hconst (g : ℤ[X]) : constantCoeff (atS g) = ((g.eval 0 : ℤ) : ℚ) := by
    induction g using Polynomial.induction_on' with
    | add a b ha hb => simpa [atS] using congrArg₂ (· + ·) ha hb
    | monomial k z => simp [atS, Polynomial.aeval_monomial, hs, Polynomial.eval_monomial]
  have h := congrArg PowerSeries.constantCoeff (hit (2 * n))
  rwa [constantCoeff_iterate_derivative, map_mul, hc, one_mul, hconst] at h

variable {R : Type*} [CommRing R]

private noncomputable def pbAdd (m : ℕ) : R[X] →+ R[X] :=
  ⟨⟨op m, by simp [op]⟩, fun _ _ => by simp [op, mul_add]; ring⟩

private lemma opIterAdd (m n : ℕ) (a b : R[X]) : (op m)^[n] (a + b) = (op m)^[n] a + (op m)^[n] b := by
  induction n with | zero => rfl | succ n ih => simp only [Function.iterate_succ_apply', ih]; exact (pbAdd m).map_add _ _

private lemma opIterSub (m n : ℕ) (a b : R[X]) : (op m)^[n] (a - b) = (op m)^[n] a - (op m)^[n] b := by
  induction n with | zero => rfl | succ n ih => simp only [Function.iterate_succ_apply', ih]; exact (pbAdd m).map_sub _ _

private lemma opIterZero (m n : ℕ) : (op m)^[n] (0 : R[X]) = 0 := by
  induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih, op]

private lemma opScale (m : ℕ) (a : R) (f : R[X]) : op m (C a * f) = C a * op m f := by simp [op, derivative_mul]; ring

private lemma opIterScale (m n : ℕ) (a : R) (f : R[X]) : (op m)^[n] (C a * f) = C a * (op m)^[n] f := by
  induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih, opScale, Function.iterate_succ_apply']

private lemma pbPrimeProduct (m p : ℕ) [hp : Fact p.Prime] (f g : (ZMod p)[X]) :
    (op m)^[p] (f * g) = f * (op m)^[p] g + (slope m)^[p] f * g := by
  have hm : ∀ n, (op m)^[n] (f * g) = ∑ ij ∈ antidiagonal n, n.choose ij.1 • ((slope m)^[ij.1] f * (op m)^[ij.2] g) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_antidiagonal_choose_succ_nsmul (fun i j => (slope m)^[i] f * (op m)^[j] g) n, Function.iterate_succ_apply', ih]
      change pbAdd m _ = _
      simp only [map_sum, map_nsmul, pbAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        show ∀ a b : (ZMod p)[X], op m (a * b) = a * op m b + slope m a * b by intros; simp [op, slope, derivative_mul]; ring,
        nsmul_add, sum_add_distrib, Function.iterate_succ_apply', add_right_inj]
      exact sum_congr rfl fun ⟨_, _⟩ hij => by rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
  rw [hm, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  have h : (∑ i ∈ range p, p.choose i • ((slope m)^[i] f * (op m)^[p - i] g)) = f * (op m)^[p] g := by
    rw [sum_eq_single 0]
    · simp
    · intro i hi hn
      rw [nsmul_eq_mul, ← C_eq_natCast, (ZMod.natCast_eq_zero_iff _ _).2 (hp.out.dvd_choose_self hn (mem_range.1 hi)), C_0, zero_mul]
    · simp [hp.out.pos]
  simp only [h, Nat.choose_self, one_smul, Nat.sub_self, Function.iterate_zero_apply]

lemma prime_block (m p : ℕ) [hp : Fact p.Prime] (g : (ZMod p)[X]) :
    (X : (ZMod p)[X]) ^ p ∣ (op m)^[p + 2 * (p - 1) ^ 2] g - (op m)^[p] g := by
  have hsign : ∀ n, ((op m)^[n] (1 : (ZMod p)[X])).comp (-X) = C ((-1 : ZMod p) ^ n) * (op m)^[n] 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have href (f : (ZMod p)[X]) : (op m f).comp (-X) = -op m (f.comp (-X)) := by simp [op, derivative_comp, add_comp, mul_comp, pow_comp]; ring
      rw [Function.iterate_succ_apply', href, ih, opScale, pow_succ, map_mul, map_neg, map_one]; ring
  have hscalar (ho : Odd p) (f : (ZMod p)[X]) : ((op m)^[p] f).eval 0 = ((slope m)^[p] (X : (ZMod p)[X])).eval 0 * (op m f).eval 0 := by
    have hodd : ((op m)^[p] (1 : (ZMod p)[X])).eval 0 = 0 := by
      have h := congrArg (fun f : (ZMod p)[X] => f.eval 0) (hsign p); simp [eval_comp, ho.neg_one_pow] at h
      have ht : (2 : ZMod p) ≠ 0 := fun h2 => by
        have hd := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h2)
        have : p = 2 := by have := Nat.le_of_dvd (by decide : 0 < 2) hd; have := hp.out.two_le; omega
        subst this; exact (by decide : ¬ Odd 2) ho
      exact (mul_eq_zero.1 (by linear_combination h : (2 : ZMod p) * _ = 0)).resolve_left ht
    rw [← X_mul_divX_add f, opIterAdd, pbPrimeProduct, ← mul_one (C (f.coeff 0)), opIterScale, eval_add, eval_mul, hodd]
    simp [op, ← coeff_zero_eq_eval_zero, coeff_derivative]
  have hzero (f : (ZMod p)[X]) : ((op m)^[p + 2 * (p - 1) ^ 2] f).eval 0 = ((op m)^[p] f).eval 0 := by
    rcases hp.out.eq_two_or_odd with rfl | h
    · have h2 (u : (ZMod 2)[X]) : ((op m)^[2] u).eval 0 = u.eval 0 := by
        have h1 : ((op m)^[2] (1 : (ZMod 2)[X])).eval 0 = 1 := by simp [Function.iterate_succ_apply', op, derivative_mul, derivative_pow]
        have hx : ((slope m)^[2] (X : (ZMod 2)[X])).eval 0 = 0 := by simp [Function.iterate_succ_apply', slope, derivative_pow]
        rw [← X_mul_divX_add u, opIterAdd, pbPrimeProduct, ← mul_one (C (u.coeff 0)), opIterScale]
        simp only [eval_add, eval_mul, eval_X, eval_C, hx, h1, eval_one]; ring
      change ((op m)^[2 + 2] f).eval 0 = _; rw [Function.iterate_add_apply, h2]
    · have ho : Odd p := Nat.odd_iff.2 h
      have hrec : ∀ j (u : (ZMod p)[X]), ((op m)^[1 + j * (p - 1)] u).eval 0 = (((slope m)^[p] (X : (ZMod p)[X])).eval 0) ^ j * (op m u).eval 0 := fun j => by
        induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro u; have := hp.out.pos
          rw [show 1 + (j + 1) * (p - 1) = p + j * (p - 1) by rw [Nat.add_mul]; omega, Function.iterate_add_apply, hscalar ho,
            show op m ((op m)^[j * (p - 1)] u) = (op m)^[1 + j * (p - 1)] u by rw [Function.iterate_add_apply]; rfl, ih u, pow_succ]; ring
      have honce (u : (ZMod p)[X]) : ((op m)^[p + (p - 1) ^ 2] u).eval 0 = ((op m)^[p] u).eval 0 := by
        have h' : p + (p - 1) ^ 2 = 1 + p * (p - 1) := by cases p with | zero => exact absurd hp.out.pos (by omega) | succ q => simp; ring
        rw [h', hrec p, ZMod.pow_card, hscalar ho]
      rw [show p + 2 * (p - 1) ^ 2 = (p + (p - 1) ^ 2) + (p - 1) ^ 2 by omega, Function.iterate_add_apply,
        honce, ← Function.iterate_add_apply, honce]
  have htip : ∀ j (u : (ZMod p)[X]), ((op m)^[j] (X ^ j * u)).eval 0 = (j.factorial : ZMod p) * u.eval 0 := fun j => by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro u
      have hnext : op m (X ^ (j + 1) * u) = X ^ j * (((j + 1 : ℕ) : (ZMod p)[X]) * (1 + X ^ 2) ^ (m + 1) * u + X * op m u) := by
        rw [op, derivative_mul, derivative_X_pow_succ, pow_succ X j, op]; simp only [map_add, map_one, C_eq_natCast, Nat.cast_succ]; ring
      rw [Function.iterate_succ_apply, hnext, ih, Nat.factorial_succ]; simp; ring
  let w := (op m)^[p + 2 * (p - 1) ^ 2] g - (op m)^[p] g
  have hdiv : ∀ j ≤ p, X ^ j ∣ w := fun j => by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; obtain ⟨v, hv⟩ := ih (by omega)
      have hc (k : ℕ) : (op m)^[j] ((op m)^[k] g) = (op m)^[k] ((op m)^[j] g) := by rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
      have hh : ((op m)^[j] w).eval 0 = 0 := by dsimp only [w]; rw [opIterSub, eval_sub, sub_eq_zero, hc, hc]; exact hzero _
      rw [hv, htip] at hh
      have hz := (mul_eq_zero.1 hh).resolve_left (by rw [ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]; omega)
      obtain ⟨z, hz⟩ := X_dvd_iff.2 (v.coeff_zero_eq_eval_zero.trans hz)
      exact ⟨z, by rw [hv, hz, pow_succ]; ring⟩
  exact hdiv p le_rfl

inductive Layer (p : ℕ) : ℕ → ℤ[X] → Prop where
  | base (f) : Layer p 0 f
  | zero (i) : Layer p i 0
  | add {i f g} : Layer p i f → Layer p i g → Layer p i (f + g)
  | lower {i j f} : i ≤ j → Layer p j f → Layer p i f
  | prime {i f} : Layer p i f → Layer p (i + 2) ((p : ℤ[X]) * f)
  | shift {i f} : Layer p i f → Layer p (i + 1) (X ^ p * f)

lemma layer_mul {p i f} (h : Layer p i f) (a : ℤ[X]) : Layer p i (a * f) := by
  induction h with
  | base => exact .base _
  | zero => simpa using Layer.zero (p := p) _
  | add _ _ ha hb => simpa [mul_add] using ha.add hb
  | lower le _ ih => exact ih.lower le
  | prime _ ih => simpa only [mul_left_comm] using ih.prime
  | shift _ ih => simpa only [mul_left_comm] using ih.shift

lemma layer_eval {p i f} (hp : 0 < p) (h : Layer p i f) : (p : ℤ) ^ ((i + 1) / 2) ∣ f.eval 0 := by
  induction h with
  | base | zero => simp
  | add _ _ ha hb => simpa using dvd_add ha hb
  | lower le _ ih => exact dvd_trans (pow_dvd_pow _ (by omega)) ih
  | @prime i f _ ih => obtain ⟨z, hz⟩ := ih; exact ⟨z, by simp [show (i + 2 + 1) / 2 = (i + 1) / 2 + 1 by omega, hz, pow_succ, mul_comm, mul_left_comm]⟩
  | shift => simp [zero_pow hp.ne']

lemma op_shift (m p : ℕ) (f : ℤ[X]) : op m (X ^ p * f) = X ^ p * op m f + (p : ℤ[X]) * (((1 + X ^ 2) ^ (m + 1) * X ^ (p - 1)) * f) := by
  simp [op, derivative_mul, derivative_pow]; ring

lemma layer_op {p i f} (m : ℕ) (h : Layer p i f) : Layer p i (op m f) := by
  induction h with
  | base => exact .base _
  | zero => simpa [op] using Layer.zero (p := p) _
  | add _ _ ha hb => simpa [show op m (_ + _) = op m _ + op m _ from (pbAdd m).map_add _ _] using ha.add hb
  | lower le _ ih => exact ih.lower le
  | prime _ ih => simpa [show ∀ u : ℤ[X], op m ((p : ℤ[X]) * u) = (p : ℤ[X]) * op m u by intro u; simp [op]; ring] using ih.prime
  | shift h ih => rw [op_shift]; exact ih.shift.add (((layer_mul h _).prime).lower (by omega))

lemma layer_it {p i f} (m n : ℕ) (h : Layer p i f) : Layer p i ((op m)^[n] f) := by
  induction n with | zero => exact h | succ n ih => simpa only [Function.iterate_succ_apply'] using layer_op m ih

def Raises (m p a b w : ℕ) : Prop := ∀ i f, Layer p i f → Layer p (i + w) ((op m)^[a] f - (op m)^[b] f)

lemma prime_power_period (m p e : ℕ) [hp : Fact p.Prime] :
    ∃ h, ∀ d ≥ h, (p : ℤ) ^ (e + 1) ∣ ((op m)^[d + 2 * (Nat.totient (p ^ (e + 1))) ^ 2] (1 : ℤ[X])).eval 0 - ((op m)^[d] (1 : ℤ[X])).eval 0 := by
  have it_shift {i f} (n : ℕ) (h : Layer p i f) : Layer p (i + 2) ((op m)^[n] (X ^ p * f) - X ^ p * (op m)^[n] f) := by
    induction n with
    | zero => simpa only [Function.iterate_zero_apply, sub_self] using Layer.zero (p := p) (i + 2)
    | succ n ih =>
      have t := layer_op m ih
      rw [show op m (_ - _) = op m _ - op m _ from (pbAdd m).map_sub _ _, op_shift] at t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      convert t.add (layer_mul (layer_it m n h) ((1 + X ^ 2) ^ (m + 1) * X ^ (p - 1))).prime using 1; ring
  have hR1 : Raises m p (p + 2 * (p - 1) ^ 2) p 1 := by
    have h0 (f : ℤ[X]) : Layer p 1 ((op m)^[p + 2 * (p - 1) ^ 2] f - (op m)^[p] f) := by
      let π := Int.castRingHom (ZMod p)
      have nm : ∀ n, ((op m)^[n] f).map π = (op m)^[n] (f.map π) := fun n => by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', op]
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_X, ← Polynomial.derivative_map, ih, op]
      obtain ⟨v, hv⟩ := prime_block m p (f.map π)
      obtain ⟨u, rfl⟩ := Polynomial.map_surjective π ZMod.intCast_surjective v
      let w := (op m)^[p + 2 * (p - 1) ^ 2] f - (op m)^[p] f - X ^ p * u
      have hw : w.map π = 0 := by simp [w, nm, hv]
      obtain ⟨t, ht⟩ : C (p : ℤ) ∣ w := (C_dvd_iff_dvd_coeff _ _).2 fun j =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa [π] using congrArg (fun t : (ZMod p)[X] => t.coeff j) hw)
      convert ((Layer.base t).prime.lower (by decide)).add (Layer.base u).shift using 1
      simp only [w, map_natCast] at ht; linear_combination ht
    intro i f hf; induction hf with
    | base => exact h0 _
    | zero => simp only [opIterZero, sub_self]; exact .zero _
    | add _ _ ia ib => simp only [opIterAdd]; convert ia.add ib using 1; ring
    | lower le _ ih => exact ih.lower (by omega)
    | prime _ ih =>
      rw [← C_eq_natCast, opIterScale, opIterScale, ← mul_sub, C_eq_natCast]; exact ih.prime
    | shift hf ih =>
      convert ((it_shift (p + 2 * (p - 1) ^ 2) hf).add (layer_mul (it_shift p hf) (-1))).add ih.shift using 1; ring
  have hamp : ∀ n, ∃ h, Raises m p (h + 2 * (p - 1) ^ 2 * p ^ n) h (1 + n) := fun n => by
    induction n with
    | zero => exact ⟨p, by simpa using hR1⟩
    | succ n ih =>
      obtain ⟨h, H⟩ := ih
      have hfo {a b w i f} (Ha : Raises m p a b w) (hf : Layer p i f) (k : ℕ) :
          Layer p (i + w + w) ((op m)^[k * a + b] f - (op m)^[k * b + b] f - (k : ℤ[X]) * (op m)^[k * b] ((op m)^[a] f - (op m)^[b] f)) := by
        induction k with
        | zero => simp; exact .zero _
        | succ k ih =>
          have ht := (layer_it m a ih).add (layer_mul (Ha _ _ (layer_it m (k * b) (Ha _ _ hf))) (k : ℤ[X]))
          rw [opIterSub, opIterSub, ← C_eq_natCast k, opIterScale, C_eq_natCast] at ht
          simp only [opIterSub, ← Function.iterate_add_apply, Nat.cast_succ] at ht ⊢
          convert ht using 1; ring_nf
      refine ⟨p * h + h, ?_⟩
      convert (show Raises m p (p * (h + 2 * (p - 1) ^ 2 * p ^ n) + h) (p * h + h) (1 + n + 1) from fun i f hf => by
        have ht := (hfo H hf p).lower (show i + (1 + n + 1) ≤ i + (1 + n) + (1 + n) by omega)
        have hu := (layer_it m (p * h) (H _ _ hf)).prime.lower (show i + (1 + n + 1) ≤ i + (1 + n) + 2 by omega)
        simpa only [sub_add_cancel] using ht.add hu) using 1 <;> ring
  obtain ⟨h, hh⟩ := hamp (2 * e)
  refine ⟨h, fun d hd => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hd
  have he := layer_eval hp.out.pos (hh 0 ((op m)^[j] 1) (.base _))
  have hx : h + j + 2 * (Nat.totient (p ^ (e + 1))) ^ 2 = h + 2 * (p - 1) ^ 2 * p ^ (2 * e) + j := by
    rw [Nat.totient_prime_pow_succ hp.out, show p ^ (2 * e) = (p ^ e) ^ 2 by rw [mul_comm 2 e, pow_mul]]; ring
  simpa only [show (0 + (1 + 2 * e) + 1) / 2 = e + 1 by omega, Polynomial.eval_sub, ← Function.iterate_add_apply, hx] using he

end A281440

theorem OMA.solution : type_of% @OMA.S_oeis_a281440.main := fun C S hc hs dc ds k hk => by
  let s (n : ℕ) : ℤ := ((A281440.op 3)^[2 * n] (1 : Polynomial ℤ)).eval 0
  have bridge n : OMA.S_oeis_a281440.a C n = (s n : ℚ) := A281440.sequence_bridge C S hc hs dc ds n
  have pmul {m N t d : ℕ} (h : ∀ n ≥ N, s (n + t) ≡ s n [ZMOD (m : ℤ)]) (ht : t ∣ d) : ∀ n ≥ N, s (n + d) ≡ s n [ZMOD (m : ℤ)] := by
    obtain ⟨c, rfl⟩ := ht; intro n hn
    induction c with | zero => simp | succ c ih => simpa only [Nat.mul_succ, ← Nat.add_assoc] using (h (n + t * c) (by omega)).trans ih
  have hall : ∀ m : ℕ, 0 < m → ∃ N, ∀ n ≥ N, s (n + (Nat.totient m) ^ 2) ≡ s n [ZMOD (m : ℤ)] := by
    apply Nat.recOnPrimeCoprime
    · omega
    · intro p e hp _
      cases e with
      | zero => exact ⟨0, fun _ _ => by simpa using Int.modEq_one (a := s _) (b := s _)⟩
      | succ e =>
        let _ : Fact p.Prime := ⟨hp⟩
        obtain ⟨h, hh⟩ := A281440.prime_power_period 3 p e
        exact ⟨h, fun n hn => (Int.modEq_iff_dvd.2 (by rw [Nat.cast_pow]; simpa only [s, Nat.mul_add] using hh (2 * n) (by omega))).symm⟩
    · intro a b ha hb hab ia ib _
      obtain ⟨u, hu⟩ := ia (by omega); obtain ⟨v, hv⟩ := ib (by omega)
      refine ⟨max u v, fun n hn => ?_⟩
      rw [Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul (by simpa using hab : (a : ℤ).natAbs.Coprime (b : ℤ).natAbs)]
      exact ⟨pmul hu (pow_dvd_pow_of_dvd (Nat.totient_dvd_of_dvd (dvd_mul_right a b)) _) n (by omega),
             pmul hv (pow_dvd_pow_of_dvd (Nat.totient_dvd_of_dvd (dvd_mul_left b a)) _) n (by omega)⟩
  obtain ⟨N, hN⟩ := hall k hk
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.1 (hN n hn).symm
  exact ⟨z, by rw [bridge, bridge]; exact_mod_cast hz⟩
