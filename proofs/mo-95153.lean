import OMAStatements.S_mo_95153
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Ring

open OMA.S_mo_95153

namespace OMA.P_mo_95153

lemma weighted_power_eq {p n i : ℕ} [Fact p.Prime] {B A : Type*}
    [CommRing B] [CommRing A] {π : B →+* A} (h : IsPDThickeningMod p n π)
    (hi : i < n) {x y : B} (hxy : π x = π y) :
    (p : B) ^ i * x ^ (p ^ (n - i)) = (p : B) ^ i * y ^ (p ^ (n - i)) := by
  have hp : p.Prime := Fact.out
  have hy : π (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  obtain ⟨z, _, hz⟩ := h.2.2 (x - y) hy
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp y (x - y)
  rw [add_sub_cancel] at hr
  have hd : (p : B) ∣ x ^ p - y ^ p := by
    refine ⟨z + y * (x - y) * r, ?_⟩
    rw [hr, hz]
    ring
  let k := n - i - 1
  have hk : k + 1 = n - i := by dsimp [k]; omega
  obtain ⟨w, hw⟩ := dvd_sub_pow_of_dvd_sub hd k
  have hn : i + (k + 1) = n := by omega
  rw [← hk, pow_succ']
  simp only [pow_mul]
  apply sub_eq_zero.mp
  rw [← mul_sub, hw, ← mul_assoc, ← pow_add, hn, h.2.1, zero_mul]

lemma ghost_formula {p n : ℕ} [Fact p.Prime] {B : Type*} [CommRing B]
    (h : (p : B) ^ n = 0) (b : WittVector p B) :
    WittVector.ghostComponent n b =
      ∑ i ∈ Finset.range n, (p : B) ^ i * (b.coeff i) ^ (p ^ (n - i)) := by
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ,
    h, zero_mul, add_zero]

lemma factor_exists {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (R : Type*) [CommRing R] :
    ∃ π : R ⧸ Ideal.span {(p : R) ^ n} →+* R ⧸ Ideal.span {(p : R)},
      (∀ r : R, π (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ r) ∧
      IsPDThickeningMod p n π := by
  let I : Ideal R := Ideal.span {(p : R) ^ n}
  let J : Ideal R := Ideal.span {(p : R)}
  have hIJ : I ≤ J := by
    apply Ideal.span_le.mpr
    intro r hr
    obtain rfl := Set.mem_singleton_iff.mp hr
    exact Ideal.mem_span_singleton.mpr (by simpa using pow_dvd_pow (p : R) hn)
  refine ⟨Ideal.Quotient.factor hIJ, Ideal.Quotient.factor_mk hIJ,
    Ideal.Quotient.factor_surjective hIJ, ?_, ?_⟩
  · rw [← map_natCast (Ideal.Quotient.mk I), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  · intro y hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk J a = 0 at hy
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy)
    have hp : p.Prime := Fact.out
    have hp' : 0 < p - 1 := by have := hp.two_le; omega
    refine ⟨Ideal.Quotient.mk I (((p : R) * b) ^ (p - 1) * b), ?_, ?_⟩
    · have hj : Ideal.Quotient.mk J (p : R) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      rw [Ideal.Quotient.factor_mk, map_mul, map_pow, map_mul, hj, zero_mul,
        zero_pow hp'.ne', zero_mul]
    · rw [← map_natCast (Ideal.Quotient.mk I), ← map_mul, ← map_pow]
      congr 1
      calc
        ((p : R) * b) ^ p = ((p : R) * b) ^ ((p - 1) + 1) := by congr 1; omega
        _ = _ := by rw [pow_succ]; ring

end OMA.P_mo_95153

open OMA.P_mo_95153

theorem OMA.solution : type_of% @OMA.S_mo_95153.main := by
  classical
  intro p n hp hn
  refine ⟨?_, ?_, factor_exists hn⟩
  · intro B A _ _ π h
    let f : WittVector p B →+* WittVector p A := WittVector.map π
    let g : WittVector p B →+* B := WittVector.ghostComponent n
    have hf : Function.Surjective f := WittVector.map_surjective π h.1
    have hker : RingHom.ker f ≤ RingHom.ker g := by
      intro x hx
      have hx' : f x = f 0 := by simpa using RingHom.mem_ker.mp hx
      rw [RingHom.mem_ker, ← map_zero g]
      change WittVector.ghostComponent n x = WittVector.ghostComponent n 0
      rw [ghost_formula h.2.1, ghost_formula h.2.1]
      apply Finset.sum_congr rfl
      intro i hi
      exact weighted_power_eq h (Finset.mem_range.mp hi)
        (congrArg (fun a : WittVector p A => a.coeff i) hx')
    let θ := f.liftOfSurjective hf ⟨g, hker⟩
    have hθ : IsFontaineMessingMap p n π θ :=
      f.liftOfRightInverse_comp (Function.surjInv hf) (Function.rightInverse_surjInv hf) ⟨g, hker⟩
    have formula (a : WittVector p A) (b : ℕ → B)
        (hb : ∀ i < n, π (b i) = a.coeff i) :
        θ a = ∑ i ∈ Finset.range n, (p : B) ^ i * (b i) ^ (p ^ (n - i)) := by
      obtain ⟨x, rfl⟩ := hf a
      change θ (WittVector.map π x) = _
      have hx := DFunLike.congr_fun hθ x
      change θ (WittVector.map π x) = WittVector.ghostComponent n x at hx
      rw [hx, ghost_formula h.2.1]
      apply Finset.sum_congr rfl
      intro i hi
      exact weighted_power_eq h (Finset.mem_range.mp hi) (hb i (Finset.mem_range.mp hi)).symm
    refine ⟨θ, ⟨hθ, formula, ?_, ?_⟩, ?_⟩
    · intro a₁ a₂ ha
      obtain ⟨x, rfl⟩ := hf a₁
      rw [formula (f x) x.coeff (fun _ _ => rfl),
        formula a₂ x.coeff (fun i hi => ha i hi)]
    · intro hpA a
      obtain ⟨x, rfl⟩ := hf a
      rw [formula (f x) x.coeff (fun _ _ => rfl), map_sum]
      rw [Finset.sum_eq_single 0]
      · simp [f]
      · intro i _ hi
        simp [hpA, zero_pow hi]
      · exact fun h0 => False.elim (h0 (Finset.mem_range.mpr (by omega)))
    · intro θ' hθ'
      apply RingHom.ext
      intro a
      obtain ⟨x, rfl⟩ := hf a
      exact (DFunLike.congr_fun hθ'.1 x).trans (DFunLike.congr_fun hθ x).symm
  · intro B₁ B₂ A _ _ _ π₁ π₂ f θ₁ θ₂ h₁ h₂ hf hθ₁ hθ₂
    apply RingHom.ext
    intro a
    obtain ⟨x, rfl⟩ := WittVector.map_surjective (p := p) π₁ h₁.1 a
    have hmap : WittVector.map π₂ (WittVector.map f x) = WittVector.map π₁ x := by
      ext i
      exact DFunLike.congr_fun hf (x.coeff i)
    rw [RingHom.comp_apply]
    change θ₁.comp (WittVector.map π₁) = _ at hθ₁
    change θ₂.comp (WittVector.map π₂) = _ at hθ₂
    have hx₁ := DFunLike.congr_fun hθ₁ x
    have hx₂ := DFunLike.congr_fun hθ₂ (WittVector.map f x)
    simp only [RingHom.comp_apply] at hx₁ hx₂
    rw [hx₁, ← hmap, hx₂]
    rw [ghost_formula h₁.2.1, ghost_formula h₂.2.1, map_sum]
    simp
