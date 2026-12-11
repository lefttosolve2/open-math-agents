import OMAStatements.S_mo_95153
import Mathlib

-- Problem: mo-95153
-- Upstream: https://mathoverflow.net/questions/95153
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_95153

open OMA.S_mo_95153

private theorem weighted_power_eq {p n i : ℕ} [Fact (Nat.Prime p)]
    {B A : Type*} [CommRing B] [CommRing A] {π : B →+* A}
    (hπ : IsPDThickeningMod p n π) (hi : i < n) {x y : B} (hxy : π x = π y) :
    (p : B) ^ i * x ^ (p ^ (n - i)) = (p : B) ^ i * y ^ (p ^ (n - i)) := by
  obtain ⟨z, _, hz⟩ := hπ.2.2 (x - y) (by rw [map_sub, hxy, sub_self])
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) y (x - y)
  rw [add_sub_cancel, hz] at hr
  have hd : (p : B) ∣ x ^ p - y ^ p := by
    refine ⟨z + y * (x - y) * r, ?_⟩
    rw [hr]
    ring
  obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
  obtain ⟨q, hq⟩ := dvd_sub_pow_of_dvd_sub hd k
  simp only [← pow_mul, ← pow_succ' p k] at hq
  rw [← sub_eq_zero, ← mul_sub, hk, hq, ← mul_assoc, ← pow_add,
    show i + (k + 1) = n by omega, hπ.2.1, zero_mul]

private theorem ghost_formula {p n : ℕ} [Fact (Nat.Prime p)] {B : Type*} [CommRing B]
    (h : (p : B) ^ n = 0) (x : WittVector p B) :
    WittVector.ghostComponent n x =
      ∑ i ∈ Finset.range n, (p : B) ^ i * (x.coeff i) ^ (p ^ (n - i)) := by
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ,
    h, zero_mul, add_zero]

private theorem exists_fontaine_messing {p n : ℕ} [Fact (Nat.Prime p)] (hn : 1 ≤ n)
    {B A : Type*} [CommRing B] [CommRing A] (π : B →+* A)
    (hπ : IsPDThickeningMod p n π) :
    ∃! θ : WittVector p A →+* B,
      IsFontaineMessingMap p n π θ ∧
      (∀ (a : WittVector p A) (b : ℕ → B),
        (∀ i < n, π (b i) = a.coeff i) →
        θ a = ∑ i ∈ Finset.range n, (p : B) ^ i * (b i) ^ (p ^ (n - i))) ∧
      (∀ a₁ a₂ : WittVector p A, (∀ i < n, a₁.coeff i = a₂.coeff i) → θ a₁ = θ a₂) ∧
      ((p : A) = 0 → ∀ a : WittVector p A, π (θ a) = (a.coeff 0) ^ (p ^ n)) := by
  let wπ : WittVector p B →+* WittVector p A := WittVector.map π
  have hs : Function.Surjective wπ := WittVector.map_surjective π hπ.1
  let g : WittVector p B →+* B := WittVector.ghostComponent n
  have hker : RingHom.ker wπ ≤ RingHom.ker g := by
    intro x hx
    have hx0 : wπ x = 0 := RingHom.mem_ker.mp hx
    have hcoeff : ∀ i, π (x.coeff i) = 0 := by
      intro i
      simpa only [wπ, WittVector.map_coeff, WittVector.zero_coeff] using
        congrArg (fun a : WittVector p A => a.coeff i) hx0
    rw [RingHom.mem_ker]
    change WittVector.ghostComponent n x = 0
    rw [ghost_formula hπ.2.1]
    apply Finset.sum_eq_zero
    intro i hi
    have he := weighted_power_eq hπ (Finset.mem_range.mp hi)
      (show π (x.coeff i) = π (0 : B) by rw [map_zero, hcoeff])
    simpa only [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero] using he
  let θ := wπ.liftOfSurjective hs ⟨g, hker⟩
  have hθ : IsFontaineMessingMap p n π θ := wπ.liftOfSurjective_comp hs ⟨g, hker⟩
  have hθx (x : WittVector p B) : θ (wπ x) = g x :=
    DFunLike.congr_fun hθ x
  have formula (a : WittVector p A) (b : ℕ → B) (hb : ∀ i < n, π (b i) = a.coeff i) :
      θ a = ∑ i ∈ Finset.range n, (p : B) ^ i * (b i) ^ (p ^ (n - i)) := by
    obtain ⟨x, rfl⟩ := hs a
    rw [hθx]
    change WittVector.ghostComponent n x = _
    rw [ghost_formula hπ.2.1]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact weighted_power_eq hπ (Finset.mem_range.mp hi) (hb i (Finset.mem_range.mp hi)).symm
  refine ⟨θ, ⟨hθ, formula, ?_, ?_⟩, ?_⟩
  · intro a₁ a₂ ha
    obtain ⟨x, hx⟩ := hs a₁
    have hb (i : ℕ) : π (x.coeff i) = a₁.coeff i :=
      congrArg (fun a : WittVector p A => a.coeff i) hx
    rw [formula a₁ x.coeff (fun i _ => hb i),
      formula a₂ x.coeff (fun i hi => (hb i).trans (ha i hi))]
  · intro hp a
    obtain ⟨x, hx⟩ := hs a
    have hb (i : ℕ) : π (x.coeff i) = a.coeff i :=
      congrArg (fun a : WittVector p A => a.coeff i) hx
    rw [formula a x.coeff (fun i _ => hb i), map_sum]
    simp only [map_mul, map_pow, map_natCast, hb, hp]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      rw [zero_pow hi, zero_mul]
    · exact fun h => (h (Finset.mem_range.mpr hn)).elim
  · intro φ hφ
    apply RingHom.ext
    intro a
    obtain ⟨x, rfl⟩ := hs a
    change φ (wπ x) = θ (wπ x)
    exact (DFunLike.congr_fun hφ.1 x).trans (hθx x).symm

private theorem fontaine_messing_compatible {p n : ℕ} [Fact (Nat.Prime p)]
    {B₁ B₂ A : Type*} [CommRing B₁] [CommRing B₂] [CommRing A]
    (π₁ : B₁ →+* A) (π₂ : B₂ →+* A) (f : B₁ →+* B₂)
    (θ₁ : WittVector p A →+* B₁) (θ₂ : WittVector p A →+* B₂)
    (h₁ : IsPDThickeningMod p n π₁) (h₂ : IsPDThickeningMod p n π₂)
    (hf : π₂.comp f = π₁) (hθ₁ : IsFontaineMessingMap p n π₁ θ₁)
    (hθ₂ : IsFontaineMessingMap p n π₂ θ₂) :
    f.comp θ₁ = θ₂ := by
  apply RingHom.ext
  intro a
  obtain ⟨x, rfl⟩ := WittVector.map_surjective π₁ h₁.1 a
  have he : WittVector.map π₁ x = WittVector.map π₂ (WittVector.map f x) := by
    ext i
    exact (DFunLike.congr_fun hf (x.coeff i)).symm
  change f (θ₁ (WittVector.map π₁ x)) = θ₂ (WittVector.map π₁ x)
  rw [show θ₁ (WittVector.map π₁ x) = _ from DFunLike.congr_fun hθ₁ x, he,
    show θ₂ (WittVector.map π₂ (WittVector.map f x)) = _ from
      DFunLike.congr_fun hθ₂ (WittVector.map f x)]
  simp only [ghost_formula h₁.2.1, ghost_formula h₂.2.1, WittVector.map_coeff,
    map_sum, map_mul, map_pow, map_natCast]

private theorem quotient_thickening {p n : ℕ} [Fact (Nat.Prime p)] (hn : 1 ≤ n)
    (R : Type*) [CommRing R] :
    ∃ π : R ⧸ Ideal.span {(p : R) ^ n} →+* R ⧸ Ideal.span {(p : R)},
      (∀ r : R, π (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ r) ∧
      IsPDThickeningMod p n π := by
  let I : Ideal R := Ideal.span {(p : R) ^ n}
  let J : Ideal R := Ideal.span {(p : R)}
  have hIJ : I ≤ J := Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self _ (by omega))
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  let q' : R →+* R ⧸ J := Ideal.Quotient.mk J
  have hp0 : q' (p : R) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  refine ⟨Ideal.Quotient.factor hIJ, Ideal.Quotient.factor_mk hIJ,
    Ideal.Quotient.factor_surjective hIJ, ?_, ?_⟩
  · rw [← map_natCast q, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  · intro y hy
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    change q' r = 0 at hy
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy)
    refine ⟨q ((p : R) ^ (p - 1) * s ^ p), ?_, ?_⟩
    · change q' ((p : R) ^ (p - 1) * s ^ p) = 0
      have hp1 : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
      rw [map_mul, map_pow, hp0, zero_pow hp1, zero_mul]
    · have hpow : ((p : R) * s) ^ p = (p : R) * ((p : R) ^ (p - 1) * s ^ p) := by
        rw [mul_pow, ← mul_assoc, ← pow_succ',
          show p - 1 + 1 = p by have := (Fact.out : p.Prime).pos; omega]
      simpa only [map_pow, map_mul, map_natCast] using congrArg q hpow

end OMA.Aux_mo_95153

theorem OMA.solution : type_of% @OMA.S_mo_95153.main := by
  intro p n inst hn
  exact ⟨fun π => OMA.Aux_mo_95153.exists_fontaine_messing hn π,
    OMA.Aux_mo_95153.fontaine_messing_compatible,
    OMA.Aux_mo_95153.quotient_thickening hn⟩
