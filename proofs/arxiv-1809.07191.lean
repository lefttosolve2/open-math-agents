import OMAStatements.S_arxiv_1809_07191
import Mathlib

namespace Ax180907191

open OMA.S_arxiv_1809_07191

theorem smul_mem (G : AddSubgroup ℚ) (r : ℚ) (hr : r ∈ Subring.closure (invertedPrimes G)) :
    ∀ x ∈ G, r * x ∈ G := by
  induction hr using Subring.closure_induction with
  | mem r hr =>
    obtain ⟨p, _, rfl, hdiv⟩ := hr
    intro x hx
    have h := hdiv x hx 1
    rw [pow_one] at h
    rw [inv_mul_eq_div]
    exact h
  | zero =>
    intro x _
    rw [zero_mul]
    exact G.zero_mem
  | one =>
    intro x hx
    rw [one_mul]
    exact hx
  | add r s _ _ hr hs =>
    intro x hx
    rw [add_mul]
    exact G.add_mem (hr x hx) (hs x hx)
  | neg r _ hr =>
    intro x hx
    rw [neg_mul]
    exact G.neg_mem (hr x hx)
  | mul r s _ _ hr hs =>
    intro x hx
    rw [mul_assoc]
    exact hr _ (hs x hx)

noncomputable def φ (G : AddSubgroup ℚ) :
    Subring.closure (invertedPrimes G) →+* AddMonoid.End G where
  toFun r := AddMonoidHom.mk' (fun x => ⟨r.1 * x.1, smul_mem G r.1 r.2 x.1 x.2⟩) (by
    intro x y
    apply Subtype.ext
    show r.1 * (x.1 + y.1) = r.1 * x.1 + r.1 * y.1
    ring)
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    show (1 : ℚ) * x.1 = x.1
    ring
  map_mul' := by
    intro r s
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    show (r.1 * s.1) * x.1 = r.1 * (s.1 * x.1)
    ring
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    show (0 : ℚ) * x.1 = 0
    ring
  map_add' := by
    intro r s
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    show (r.1 + s.1) * x.1 = r.1 * x.1 + s.1 * x.1
    ring

theorem φ_apply (G : AddSubgroup ℚ) (r : Subring.closure (invertedPrimes G)) (x : G) :
    ((φ G r x : G) : ℚ) = r.1 * x.1 := rfl

theorem inv_nat_mem (G : AddSubgroup ℚ) :
    ∀ v : ℕ, 0 < v → (∀ q : ℕ, q.Prime → q ∣ v → (q : ℚ)⁻¹ ∈ invertedPrimes G) →
      (v : ℚ)⁻¹ ∈ Subring.closure (invertedPrimes G) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv hq
    by_cases hv1 : v = 1
    · subst hv1
      rw [Nat.cast_one, inv_one]
      exact Subring.one_mem _
    · obtain ⟨q, hqp, hqv⟩ := Nat.exists_prime_and_dvd hv1
      obtain ⟨w, rfl⟩ := hqv
      have hw : 0 < w := Nat.pos_of_mul_pos_left hv
      have hwlt : w < q * w := by nlinarith [hqp.two_le]
      have h2 := ih w hwlt hw (fun q' hq' hq'w => hq q' hq' (Dvd.dvd.mul_left hq'w q))
      have h3 := Subring.subset_closure (hq q hqp (dvd_mul_right q w))
      have e : ((q * w : ℕ) : ℚ)⁻¹ = (q : ℚ)⁻¹ * (w : ℚ)⁻¹ := by
        rw [Nat.cast_mul, mul_inv]
      rw [e]
      exact Subring.mul_mem _ h3 h2

theorem div_closed (G : AddSubgroup ℚ) (c : ℚ) (hcG : ∀ x ∈ G, c * x ∈ G) (q : ℕ)
    (hq : q.Prime) (hqd : q ∣ c.den) : (q : ℚ)⁻¹ ∈ invertedPrimes G := by
  refine ⟨q, hq, rfl, ?_⟩
  have hDn : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_ne_zero
  have hN : c * (c.den : ℚ) = (c.num : ℚ) := Rat.mul_den_eq_num c
  have hv : ∀ x ∈ G, x / (c.den : ℚ) ∈ G := by
    intro x hx
    have hcop : Int.gcd c.num (c.den : ℤ) = 1 := by
      show Nat.gcd c.num.natAbs ((c.den : ℤ)).natAbs = 1
      rw [Int.natAbs_natCast]
      exact c.reduced
    have hb := Int.gcd_eq_gcd_ab c.num (c.den : ℤ)
    rw [hcop, Nat.cast_one] at hb
    have hbq : (1 : ℚ) = (c.num : ℚ) * (Int.gcdA c.num (c.den : ℤ) : ℚ)
        + (c.den : ℚ) * (Int.gcdB c.num (c.den : ℤ) : ℚ) := by exact_mod_cast hb
    have e : x / (c.den : ℚ) = (Int.gcdA c.num (c.den : ℤ)) • (c * x)
        + (Int.gcdB c.num (c.den : ℤ)) • x := by
      rw [zsmul_eq_mul, zsmul_eq_mul, div_eq_iff hDn]
      linear_combination x * hbq - (Int.gcdA c.num (c.den : ℤ) : ℚ) * x * hN
    rw [e]
    exact G.add_mem (G.zsmul_mem (hcG x hx) _) (G.zsmul_mem hx _)
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hq1 : ∀ x ∈ G, x / (q : ℚ) ∈ G := by
    intro x hx
    obtain ⟨w, hw⟩ := hqd
    have hw0 : (w : ℚ) ≠ 0 := by
      intro h0
      apply hDn
      rw [hw, Nat.cast_mul, h0, mul_zero]
    have hden : (c.den : ℚ) = (q : ℚ) * (w : ℚ) := by
      rw [hw, Nat.cast_mul]
    have e : x / (q : ℚ) = ((w : ℕ) : ℤ) • (x / (c.den : ℚ)) := by
      rw [zsmul_eq_mul, hden]
      push_cast
      field_simp
    rw [e]
    exact G.zsmul_mem (hv x hx) _
  intro x hx n
  induction n with
  | zero =>
    rw [pow_zero, div_one]
    exact hx
  | succ n ih =>
    have h := hq1 _ ih
    rw [div_div, ← pow_succ] at h
    exact h

theorem main' (G : AddSubgroup ℚ) (h1 : (1 : ℚ) ∈ G) :
    Nonempty (Subring.closure (invertedPrimes G) ≃+* AddMonoid.End G) := by
  refine ⟨RingEquiv.ofBijective (φ G) ⟨?_, ?_⟩⟩
  · intro r s hrs
    have h : ((φ G r ⟨1, h1⟩ : G) : ℚ) = ((φ G s ⟨1, h1⟩ : G) : ℚ) := by rw [hrs]
    rw [φ_apply, φ_apply] at h
    apply Subtype.ext
    simpa using h
  · intro f
    obtain ⟨c, hc⟩ : ∃ c : ℚ, c = ((f ⟨1, h1⟩ : G) : ℚ) := ⟨_, rfl⟩
    have hf : ∀ x : G, ((f x : G) : ℚ) = c * (x : ℚ) := by
      intro x
      have hden : ((x.1.den : ℤ) : ℚ) ≠ 0 := by
        rw [Int.cast_natCast]
        exact Nat.cast_ne_zero.mpr x.1.den_ne_zero
      have e : (x.1.den : ℤ) • x = x.1.num • (⟨1, h1⟩ : G) := by
        apply Subtype.ext
        rw [AddSubgroup.coe_zsmul, AddSubgroup.coe_zsmul, zsmul_eq_mul, zsmul_eq_mul, mul_one,
          Int.cast_natCast, mul_comm]
        exact Rat.mul_den_eq_num x.1
      have e2 := congrArg f e
      rw [map_zsmul, map_zsmul] at e2
      have e3 := congrArg (fun y : G => (y : ℚ)) e2
      simp only [AddSubgroup.coe_zsmul, zsmul_eq_mul] at e3
      rw [← hc] at e3
      have hx : (x.1.num : ℚ) = x.1 * ((x.1.den : ℤ) : ℚ) := by
        rw [Int.cast_natCast]
        exact (Rat.mul_den_eq_num x.1).symm
      apply mul_left_cancel₀ hden
      rw [e3, hx]
      ring
    have hcG : ∀ x ∈ G, c * x ∈ G := by
      intro x hx
      have h := hf ⟨x, hx⟩
      rw [← h]
      exact (f ⟨x, hx⟩).2
    have hinv : (c.den : ℚ)⁻¹ ∈ Subring.closure (invertedPrimes G) :=
      inv_nat_mem G c.den c.den_pos (fun q hq hqd => div_closed G c hcG q hq hqd)
    have hcl : c ∈ Subring.closure (invertedPrimes G) := by
      have e : c = (c.num : ℚ) * (c.den : ℚ)⁻¹ := by
        rw [← div_eq_mul_inv, Rat.num_div_den]
      rw [e]
      exact Subring.mul_mem _ (intCast_mem _ _) hinv
    refine ⟨⟨c, hcl⟩, ?_⟩
    refine AddMonoidHom.ext (fun x => Subtype.ext ?_)
    exact (φ_apply G ⟨c, hcl⟩ x).trans (hf x).symm

end Ax180907191

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_07191.main := fun G h1 => Ax180907191.main' G h1
