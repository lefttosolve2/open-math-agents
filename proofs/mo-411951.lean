import OMAStatements.S_mo_411951
import Mathlib

namespace OMAaux
open Polynomial

def A : Subring ℚ[X] where
  carrier := {f | ∃ n : ℤ, f.coeff 0 = n}
  mul_mem' := by
    rintro f g ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨n * m, by simp [Polynomial.mul_coeff_zero, hn, hm]⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro f g ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨n + m, by simp [hn, hm]⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro f ⟨n, hn⟩
    exact ⟨-n, by simp [hn]⟩

noncomputable def phi : A →+* ℤ where
  toFun f := ⌊(f : ℚ[X]).coeff 0⌋
  map_one' := by simp
  map_mul' := by
    rintro ⟨f, n, hn⟩ ⟨g, m, hm⟩
    show ⌊(f * g).coeff 0⌋ = ⌊f.coeff 0⌋ * ⌊g.coeff 0⌋
    rw [Polynomial.mul_coeff_zero, hn, hm, ← Int.cast_mul, Int.floor_intCast, Int.floor_intCast,
      Int.floor_intCast]
  map_zero' := by simp
  map_add' := by
    rintro ⟨f, n, hn⟩ ⟨g, m, hm⟩
    show ⌊(f + g).coeff 0⌋ = ⌊f.coeff 0⌋ + ⌊g.coeff 0⌋
    rw [Polynomial.coeff_add, hn, hm, ← Int.cast_add, Int.floor_intCast, Int.floor_intCast,
      Int.floor_intCast]

lemma phi_spec (f : A) : ((phi f : ℤ) : ℚ) = (f : ℚ[X]).coeff 0 := by
  obtain ⟨f, n, hn⟩ := f
  show ((⌊f.coeff 0⌋ : ℤ) : ℚ) = f.coeff 0
  rw [hn, Int.floor_intCast]

instance instICA : IsIntegrallyClosed A := by
  have : IsIntegrallyClosedIn A ℚ[X] := by
    rw [isIntegrallyClosedIn_iff]
    refine ⟨Subtype.val_injective, fun {x} hx => ?_⟩
    have h1 : IsIntegral ℤ ((Polynomial.constantCoeff : ℚ[X] →+* ℚ) x) :=
      IsIntegral.map_of_comp_eq phi (Polynomial.constantCoeff : ℚ[X] →+* ℚ)
        (RingHom.ext fun f => phi_spec f) hx
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
    exact ⟨⟨x, n, by simpa using hn.symm⟩, rfl⟩
  exact IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn (R := A) (S := ℚ[X])

end OMAaux

open Polynomial OMAaux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_411951.main) := by
  intro H
  have hmap : (Ideal.span {(2 : (⊥ : Subalgebra ℤ A))}).map (⊥ : Subalgebra ℤ A).val.toRingHom
      = Ideal.span {(2 : A)} := by
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
  have hne : Ideal.span {(2 : A)} ≠ ⊤ := by
    intro h
    have h1 : (1 : A) ∈ Ideal.span {(2 : A)} := h ▸ Submodule.mem_top
    obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.mp h1
    have := congrArg phi hf
    rw [map_mul, map_ofNat, map_one] at this
    omega
  have hht : 2 ≤ (Ideal.span {(2 : A)}).height := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ (fun J hJ => ?_)
    have : J.IsPrime := hJ.1.1
    have h2J : (2 : A) ∈ J := hJ.1.2 (Ideal.subset_span rfl)
    have : (RingHom.ker phi).IsPrime := RingHom.ker_isPrime phi
    have hQJ : RingHom.ker phi < J := by
      refine lt_of_le_of_ne (fun f hf => ?_) (fun h => ?_)
      · have hf0 : (f : ℚ[X]).coeff 0 = 0 := by
          have := phi_spec f
          rw [RingHom.mem_ker.mp hf] at this
          simpa using this.symm
        have : f = (⟨C (1/2 : ℚ) * (f : ℚ[X]), 0, by simp [hf0]⟩ : A) * 2 := by
          apply Subtype.ext
          show (f : ℚ[X]) = C (1/2 : ℚ) * (f : ℚ[X]) * 2
          rw [show (2 : ℚ[X]) = C (2:ℚ) from (map_ofNat C 2).symm, mul_right_comm, ← C_mul]
          norm_num
        rw [this]; exact J.mul_mem_left _ h2J
      · have : (2 : A) ∈ RingHom.ker phi := h ▸ h2J
        rw [RingHom.mem_ker, map_ofNat] at this
        exact absurd this (by norm_num)
    have hbQ : (⊥ : Ideal A) < RingHom.ker phi := by
      refine lt_of_le_of_ne bot_le (fun h => ?_)
      have hX : (⟨X, 0, by simp⟩ : A) ∈ RingHom.ker phi := by
        rw [RingHom.mem_ker]; simp [phi]
      rw [← h] at hX
      have := congrArg Subtype.val (Ideal.mem_bot.mp hX)
      exact X_ne_zero this
    have e1 := Ideal.height_add_one_le_of_lt_of_isPrime hbQ
    have e2 := Ideal.height_add_one_le_of_lt_of_isPrime hQJ
    calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ (⊥ : Ideal A).height + 1 + 1 := by gcongr; exact zero_le
      _ ≤ (RingHom.ker phi).height + 1 := by gcongr
      _ ≤ J.height := e2
  obtain ⟨S, h, hS, h2⟩ := H A ⊥ Subalgebra.fg_bot (Ideal.span {2}) ⟨{2}, by simp⟩
    (hmap ▸ hne) (hmap ▸ hht)
  have : Algebra.FiniteType ℤ S := S.fg_iff_finiteType.mp hS
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  have hmap2 : (Ideal.span {(2 : (⊥ : Subalgebra ℤ A))}).map (Subalgebra.inclusion h).toRingHom
      = Ideal.span {(2 : S)} := by
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
  rw [hmap2] at h2
  have hnu : ¬ IsUnit (2 : S) := by
    rintro ⟨u, hu⟩
    have h1 : (2 : S) * ((u⁻¹ : Sˣ) : S) = 1 := by rw [← hu]; exact u.mul_inv
    have := congrArg (phi.comp S.val.toRingHom) h1
    rw [map_mul, map_ofNat, map_one] at this
    omega
  have := h2.trans (Ideal.height_span_singleton_le_one hnu)
  exact absurd this (by norm_num)

