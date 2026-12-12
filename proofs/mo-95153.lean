import OMAStatements.S_mo_95153
import Mathlib

/-!
If `c` and `c'` have the same image in `A`, then `c ^ p ^ m - c' ^ p ^ m` lies in
`p ^ m` times the kernel (induction on `m`, using the binomial formula for a prime exponent and
the condition `y ^ p ∈ p • ker`). Hence, since `p ^ n = 0`, the `n`-th ghost component of a
Witt vector over `B` only depends on the images in `A` of its first `n` coefficients and is
given by the lift formula. Composing with a section of the surjection `W(B) → W(A)` gives the
ring homomorphism; uniqueness and functoriality follow from surjectivity of `W(π)`. The last
part is a direct check for `R / p ^ n → R / p`.
-/

open OMA.S_mo_95153 in
theorem OMA.solution : type_of% @OMA.S_mo_95153.main := by
  intro p n _ hn
  have hp : p.Prime := Fact.out
  refine ⟨?_, ?_, ?_⟩
  · intro B A _ _ π hπ
    obtain ⟨hsurj, hpn, hpd⟩ := hπ
    have hG : ∀ w : WittVector p B, WittVector.ghostComponent n w =
        ∑ i ∈ Finset.range (n + 1), (p : B) ^ i * w.coeff i ^ p ^ (n - i) := fun w => by
      rw [WittVector.ghostComponent_apply, aeval_wittPolynomial]
    have hP : ∀ (m : ℕ) (c c' : B), π c = π c' →
        ∃ z, π z = 0 ∧ c ^ p ^ m - c' ^ p ^ m = (p : B) ^ m * z := by
      intro m c c' hcc
      induction m with
      | zero => exact ⟨c - c', by rw [map_sub, hcc, sub_self], by simp⟩
      | succ m ih =>
        obtain ⟨z, hz, hzz⟩ := ih
        obtain ⟨z₀, hz₀, hzp⟩ := hpd z hz
        obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (c' ^ p ^ m) ((p : B) ^ m * z)
        have hc : c ^ p ^ m = c' ^ p ^ m + (p : B) ^ m * z := by linear_combination hzz
        obtain ⟨e, he⟩ : ∃ e, m * p = e + m :=
          ⟨m * p - m, by have := Nat.le_mul_of_pos_right m hp.pos; omega⟩
        have h1 : ((p : B) ^ m * z) ^ p = (p : B) ^ (m + 1) * ((p : B) ^ e * z₀) := by
          rw [mul_pow, hzp, ← pow_mul, he]
          ring
        have e1 : c ^ p ^ (m + 1) = (c ^ p ^ m) ^ p := by rw [pow_succ, pow_mul]
        have e2 : c' ^ p ^ (m + 1) = (c' ^ p ^ m) ^ p := by rw [pow_succ, pow_mul]
        refine ⟨(p : B) ^ e * z₀ + c' ^ p ^ m * z * r, by simp [hz₀, hz], ?_⟩
        rw [e1, e2, hc, hr, h1]
        ring
    have hK : ∀ (w : WittVector p B) (b : ℕ → B), (∀ i < n, π (b i) = π (w.coeff i)) →
        WittVector.ghostComponent n w =
          ∑ i ∈ Finset.range n, (p : B) ^ i * b i ^ p ^ (n - i) := by
      intro w b hb
      rw [hG w, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one, hpn, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      obtain ⟨z, -, hz⟩ := hP (n - i) (w.coeff i) (b i) (hb i hi).symm
      have h3 : (p : B) ^ i * (p : B) ^ (n - i) = 0 := by
        rw [← pow_add, Nat.add_sub_cancel' hi.le, hpn]
      linear_combination (p : B) ^ i * hz + z * h3
    have hK2 : ∀ w w' : WittVector p B, WittVector.map π w = WittVector.map π w' →
        WittVector.ghostComponent n w = WittVector.ghostComponent n w' := fun w w' h =>
      (hK w w'.coeff (fun i _ => (congrArg (fun v => v.coeff i) h).symm)).trans
        (hK w' w'.coeff (fun i _ => rfl)).symm
    have hs : ∀ a : WittVector p A, ∃ w : WittVector p B, WittVector.map π w = a :=
      WittVector.map_surjective π hsurj
    choose s hs' using hs
    have hcoef : ∀ (a : WittVector p A) (i : ℕ), π ((s a).coeff i) = a.coeff i := fun a i => by
      rw [← WittVector.map_coeff π (s a) i, hs' a]
    obtain ⟨θ, hθ⟩ : ∃ θ : WittVector p A →+* B,
        ∀ a, θ a = WittVector.ghostComponent n (s a) :=
      ⟨{ toFun := fun a => WittVector.ghostComponent n (s a)
         map_one' := (hK2 (s 1) 1 (by rw [hs' 1, map_one])).trans (map_one _)
         map_mul' := fun a a' =>
           (hK2 (s (a * a')) (s a * s a') (by rw [hs', map_mul, hs', hs'])).trans
             (map_mul _ _ _)
         map_zero' := (hK2 (s 0) 0 (by rw [hs' 0, map_zero])).trans (map_zero _)
         map_add' := fun a a' =>
           (hK2 (s (a + a')) (s a + s a') (by rw [hs', map_add, hs', hs'])).trans
             (map_add _ _ _) }, fun a => rfl⟩
    have hform : ∀ (a : WittVector p A) (b : ℕ → B), (∀ i < n, π (b i) = a.coeff i) →
        θ a = ∑ i ∈ Finset.range n, (p : B) ^ i * (b i) ^ (p ^ (n - i)) := fun a b hb => by
      rw [hθ]
      exact hK (s a) b (fun i hi => (hb i hi).trans (hcoef a i).symm)
    refine ⟨θ, ⟨?_, hform, ?_, ?_⟩, ?_⟩
    · show θ.comp (WittVector.map π) = WittVector.ghostComponent n
      refine RingHom.ext fun w => ?_
      rw [RingHom.comp_apply, hθ]
      exact hK2 _ _ (hs' _)
    · intro a₁ a₂ h
      rw [hform a₁ (s a₁).coeff (fun i _ => hcoef a₁ i),
        hform a₂ (s a₁).coeff (fun i hi => (hcoef a₁ i).trans (h i hi))]
    · intro hpA a
      rw [hform a (s a).coeff (fun i _ => hcoef a i), map_sum, Finset.sum_eq_single 0]
      · rw [map_mul, map_pow, map_pow, hcoef, pow_zero, one_mul, Nat.sub_zero]
      · intro i _ hi
        rw [map_mul, map_pow, map_natCast, hpA, zero_pow hi, zero_mul]
      · intro h
        exact absurd (Finset.mem_range.mpr hn) h
    · rintro θ' ⟨hFM, -⟩
      have hFM' : θ'.comp (WittVector.map π) = WittVector.ghostComponent n := hFM
      refine RingHom.ext fun a => ?_
      rw [hθ, ← hFM', RingHom.comp_apply, hs']
  · intro B₁ B₂ A _ _ _ π₁ π₂ f θ₁ θ₂ h1 _ hf hθ1 hθ2
    obtain ⟨hsurj, -, -⟩ := h1
    have hθ1' : θ₁.comp (WittVector.map π₁) = WittVector.ghostComponent n := hθ1
    have hθ2' : θ₂.comp (WittVector.map π₂) = WittVector.ghostComponent n := hθ2
    refine RingHom.ext fun a => ?_
    obtain ⟨w, rfl⟩ := WittVector.map_surjective π₁ hsurj a
    have e1 : θ₁ (WittVector.map π₁ w) = WittVector.ghostComponent n w :=
      RingHom.congr_fun hθ1' w
    have e2 : θ₂ (WittVector.map π₂ (WittVector.map f w)) =
        WittVector.ghostComponent n (WittVector.map f w) := RingHom.congr_fun hθ2' _
    have e3 : WittVector.map π₂ (WittVector.map f w) = WittVector.map π₁ w :=
      WittVector.ext fun i => RingHom.congr_fun hf (w.coeff i)
    have e4 : f (WittVector.ghostComponent n w) =
        WittVector.ghostComponent n (WittVector.map f w) := by
      rw [WittVector.ghostComponent_apply, WittVector.ghostComponent_apply,
        aeval_wittPolynomial, aeval_wittPolynomial, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, map_pow, map_natCast, WittVector.map_coeff]
    show f (θ₁ (WittVector.map π₁ w)) = θ₂ (WittVector.map π₁ w)
    rw [e1, e4, ← e2, e3]
  · intro R _
    have hle : Ideal.span {(p : R) ^ n} ≤ Ideal.span {(p : R)} := by
      rw [Ideal.span_singleton_le_span_singleton]
      exact dvd_pow_self _ (by omega)
    refine ⟨Ideal.Quotient.factor hle, fun r => Ideal.Quotient.factor_mk hle r, ?_⟩
    unfold IsPDThickeningMod
    refine ⟨Ideal.Quotient.factor_surjective hle, ?_, ?_⟩
    · have h0 : ((p : R ⧸ Ideal.span {(p : R) ^ n})) ^ n =
          Ideal.Quotient.mk (Ideal.span {(p : R) ^ n}) ((p : R) ^ n) := by
        rw [map_pow, map_natCast]
      rw [h0, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    · intro y hy
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton] at hy
      obtain ⟨t, rfl⟩ := hy
      refine ⟨Ideal.Quotient.mk _ ((p : R) ^ (p - 1) * t ^ p), ?_, ?_⟩
      · rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact Dvd.dvd.mul_right (dvd_pow_self _ (by have := hp.two_le; omega)) _
      · have e : (p : R) ^ p = (p : R) * (p : R) ^ (p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
        rw [← map_pow, ← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : R) ^ n})) p,
          ← map_mul]
        congr 1
        rw [mul_pow, e]
        ring
