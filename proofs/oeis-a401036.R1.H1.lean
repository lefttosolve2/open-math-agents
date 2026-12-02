import OMAReductions.R_oeis_a401036_R1
import Mathlib


/-! A second moment of the trace character bounds collisions of the power map. Each nonzero fibre contains a translate of the kernel on units. -/
open scoped Classical
namespace OMA.S_oeis_a401036

theorem traceSign_add {m : ℕ} (u v : GaloisField 2 m) :
    sgn m (u + v) = sgn m u * sgn m v := by
  have h : ∀ a b : ZMod 2, (if a + b = 0 then (1 : ℤ) else -1) =
      (if a = 0 then (1 : ℤ) else -1) * (if b = 0 then (1 : ℤ) else -1) := by decide
  simpa only [sgn, map_add] using
    h (Algebra.trace (ZMod 2) (GaloisField 2 m) u) (Algebra.trace (ZMod 2) (GaloisField 2 m) v)

theorem traceSign_one (n : ℕ) :
    sgn (2*n+1) 1 = -1 := by
  let : Module.Free (ZMod 2) (GaloisField 2 (2*n+1)) := Module.Free.of_divisionRing _ _
  have h := Algebra.trace_algebraMap (R := ZMod 2) (S := GaloisField 2 (2*n+1)) (1 : ZMod 2)
  rw [map_one, GaloisField.finrank 2 (by omega), nsmul_eq_mul] at h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    CharTwo.two_eq_zero, zero_mul, zero_add, one_mul] at h
  simp [sgn, h]

theorem traceSign_orthogonal (n : ℕ) [Fintype (GaloisField 2 (2*n+1))]
    (x y : GaloisField 2 (2*n+1)) :
    (∑ b : GaloisField 2 (2*n+1), sgn (2*n+1) (b*x) * sgn (2*n+1) (b*y)) =
    if x = y then (Fintype.card (GaloisField 2 (2*n+1)) : ℤ) else 0 := by
  classical
  simp_rw [← traceSign_add, ← mul_add]
  split_ifs with h
  · subst y
    simp [CharTwo.add_self_eq_zero, sgn]
  · have hn : x+y ≠ 0 := by simpa only [← CharTwo.sub_eq_add, sub_ne_zero] using h
    let f := fun b : GaloisField 2 (2*n+1) => sgn (2*n+1) (b*(x+y))
    have hs (b : GaloisField 2 (2*n+1)) : f (b + (x+y)⁻¹) = -f b := by
      simp [f, add_mul, hn, traceSign_add, traceSign_one]
    have hh := Equiv.sum_comp (Equiv.addRight ((x+y)⁻¹)) f
    change (∑ b : GaloisField 2 (2*n+1), f (b + (x+y)⁻¹)) = ∑ b, f b at hh
    simp_rw [hs, Finset.sum_neg_distrib] at hh
    change ∑ b, f b = 0
    omega

end OMA.S_oeis_a401036



open Finset
namespace A401036Moment

/-- Orthogonality turns the square of each Walsh sum into a count of collisions.
The zero mask has sum `q`; each of the remaining `q-1` masks contributes at most `2q`. -/
lemma fiber_card_bound (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (s : F → ℤ) (d : ℕ) (M : ℤ) (hzero : s 0 = 1)
    (horth : ∀ x y : F, (∑ b : F, s (b*x)*s (b*y)) =
      if x = y then (Fintype.card F : ℤ) else 0)
    (hAB : ∀ b : F, b ≠ 0 → |∑ x : F, s (b*x^d)| ≤ M)
    (hM : M^2 = 2*(Fintype.card F : ℤ)) :
    (∑ x : F, ((Finset.univ.filter (fun y : F => x^d=y^d)).card : ℤ)) ≤
        3*(Fintype.card F : ℤ)-2 := by
  let q : ℤ := Fintype.card F
  let w (b : F) := ∑ x : F, s (b*x^d)
  have hq : 0 < q := by dsimp [q]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hz : w 0 = q := by simp [w, q, hzero]
  have hmask (b : F) : w b ^ 2 ≤ if b=0 then q^2 else 2*q := by
    by_cases hb : b = 0
    · simp [hb, hz]
    · rw [if_neg hb, ← hM]
      exact sq_le_sq.mpr ((hAB b hb).trans (le_abs_self M))
  have hrow (x : F) : (∑ y : F, if x^d=y^d then q else 0) =
      q * ((Finset.univ.filter (fun y : F => x^d=y^d)).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp [mul_comm]
  have hmom : (∑ b : F, (w b)^2) =
      q * ∑ x : F, ((Finset.univ.filter (fun y : F => x^d=y^d)).card : ℤ) := by
    calc
      (∑ b : F, (w b)^2) = ∑ b : F, ∑ x : F, ∑ y : F, s (b*x^d)*s (b*y^d) := by
        apply Finset.sum_congr rfl
        intro b _
        unfold w
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun x _ => Finset.mul_sum _ _ _)
      _ = ∑ x : F, ∑ y : F, ∑ b : F, s (b*x^d)*s (b*y^d) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ x : F, ∑ y : F, (if x^d=y^d then q else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_congr rfl (fun y _ => horth _ _)
      _ = _ := by
        simp_rw [hrow]
        rw [Finset.mul_sum]
  have hcap := Finset.sum_le_sum (s := (Finset.univ : Finset F)) (fun b _ => hmask b)
  have hnum : (∑ b : F, if b=0 then q^2 else 2*q) = q^2 + (q-1)*(2*q) := by
    calc
      _ = ∑ b : F, ((if b=0 then q^2-2*q else 0) + 2*q) := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : b=0 <;> simp [hb]
      _ = _ := by rw [Finset.sum_add_distrib]; simp [q]; ring
  rw [hmom, hnum] at hcap
  exact le_of_mul_le_mul_left (hcap.trans_eq (by ring)) hq

end A401036Moment



namespace WalshPowerCount

/-- In odd binary degree, the unit group has order congruent to one modulo three,
and has odd order. Hence its only divisor below five is one. -/
theorem coprime_of_gcd_le_four (n d : ℕ)
    (h : Nat.gcd d (2 ^ (2 * n + 1) - 1) ≤ 4) :
    d.Coprime (2 ^ (2 * n + 1) - 1) := by
  have hmod : (2 : ℕ) ^ (2 * n + 1) % 3 = 2 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have he : (2 : ℕ) ^ (2 * n + 1) % 2 = 0 := by simp [pow_succ]
  generalize hN : (2 : ℕ) ^ (2 * n + 1) = N at he hmod h ⊢
  have hd := Nat.gcd_dvd_right d (N - 1)
  obtain ⟨k, hk⟩ := hd
  change Nat.gcd d (N - 1) = 1
  interval_cases t : Nat.gcd d (N - 1) <;> omega

/-- The kernel of the power map on the cyclic multiplicative group, including
the exponent zero. -/
theorem card_unit_roots (n d : ℕ) :
    Nat.card {z : (GaloisField 2 (2*n+1))ˣ // z^d = 1} =
      Nat.gcd d (2 ^ (2*n+1)-1) := by
  let G := (GaloisField 2 (2*n+1))ˣ
  change Nat.card (powMonoidHom d : G →* G).ker = _
  rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_comm]
  dsimp only [G]
  rw [Nat.card_units, GaloisField.card 2 (2*n+1) (by omega)]

end WalshPowerCount



open scoped BigOperators Classical

namespace WalshPowerCount

theorem unit_fibres_lower (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) :
    ((Fintype.card F : ℤ) - 1) * (Nat.card {z : Fˣ // z ^ d = 1} : ℤ) + 1 ≤
    ∑ x : F, ((Finset.univ.filter (fun y : F => x ^ d = y ^ d)).card : ℤ) := by
  classical
  let S := {z : Fˣ // z ^ d = 1}
  let g : ℤ := Nat.card S
  let f (x : F) : ℤ := (Finset.univ.filter (fun y : F => x ^ d = y ^ d)).card
  have enough (x : F) (hx : x ≠ 0) : g ≤ f x := by
    let toFiber (z : S) : {y : F // x ^ d = y ^ d} :=
      ⟨x * (z.val : F), by
        have hz : (z.val : F) ^ d = 1 := by simpa using congrArg (fun v : Fˣ => (v : F)) z.property
        simp [mul_pow, hz]⟩
    have inj : Function.Injective toFiber := by
      intro u v h
      have ht : x * (u.val : F) = x * (v.val : F) := congrArg Subtype.val h
      exact Subtype.ext (Units.ext (mul_left_cancel₀ hx ht))
    have hcard := Nat.card_le_card_of_injective toFiber inj
    dsimp only [g, f]
    exact_mod_cast (by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using hcard :
        Nat.card S ≤ (Finset.univ.filter (fun y : F => x ^ d = y ^ d)).card)
  have hz : 1 ≤ f 0 := by
    have mem : (0 : F) ∈ Finset.univ.filter (fun y : F => (0 : F) ^ d = y ^ d) := by simp
    have := Finset.card_pos.mpr ⟨_, mem⟩
    dsimp [f]
    omega
  have hl : (∑ x ∈ (Finset.univ : Finset F).erase 0, g) ≤
      ∑ x ∈ (Finset.univ : Finset F).erase 0, f x :=
    Finset.sum_le_sum (fun x hx => enough x (Finset.mem_erase.mp hx).1)
  have he := Finset.sum_erase_add (s := (Finset.univ : Finset F)) f (Finset.mem_univ (0 : F))
  change ((Fintype.card F : ℤ) - 1) * g + 1 ≤ ∑ x : F, f x
  rw [← he]
  have hq := Fintype.card_pos (α := F)
  simpa [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Nat.cast_sub (by omega : 1 ≤ Fintype.card F)]
    using add_le_add hl hz

end WalshPowerCount

theorem OMA.solution : OMA.R_oeis_a401036_R1.H1 := by
  classical
  intro n _ d _ _ hAB
  let F := GaloisField 2 (2*n+1)
  let : Fintype F := Fintype.ofFinite F
  let s : F → ℤ := OMA.S_oeis_a401036.sgn (2*n+1)
  have hq : Fintype.card F = 2^(2*n+1) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (2*n+1) (by omega)]
  have hab (b : F) (hb : b ≠ 0) : |∑ x : F, s (b * x^d)| ≤ (2 : ℤ)^(n+1) := by
    have hh := hAB 0 b hb
    simpa only [zero_mul, add_zero, finsum_eq_sum_of_fintype,
      show (2*n+1+1)/2 = n+1 by omega] using hh
  have hM : ((2 : ℤ)^(n+1))^2 = 2*(Fintype.card F : ℤ) := by
    rw [hq, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
      show (n+1)*2 = (2*n+1)+1 by omega, pow_succ, mul_comm]
  have upper := A401036Moment.fiber_card_bound F s d ((2 : ℤ)^(n+1))
    (by simp [s, OMA.S_oeis_a401036.sgn]) (OMA.S_oeis_a401036.traceSign_orthogonal n) hab hM
  have both := le_trans (WalshPowerCount.unit_fibres_lower F d) upper
  rw [show Nat.card {z : Fˣ // z ^ d = 1} = _ from WalshPowerCount.card_unit_roots n d] at both
  apply WalshPowerCount.coprime_of_gcd_le_four
  have hc : 1 < Fintype.card F := Fintype.one_lt_card
  by_contra! bad
  have pos : (0 : ℤ) < (Fintype.card F : ℤ) - 1 := by omega
  have g4 : (3 : ℤ) < (Nat.gcd d (2^(2*n+1)-1) : ℤ) := by omega
  nlinarith [mul_pos pos (sub_pos.mpr g4)]
