import OMAStatements.S_mo_413704
import Mathlib

open scoped ComplexConjugate

namespace OMA.S_mo_413704

private noncomputable def ω (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

private noncomputable def e (N : ℕ) (k x : ZMod N) : ℂ :=
  ω N ^ (k.val * x.val)

private lemma ω_pow_N (N : ℕ) [NeZero N] : ω N ^ N = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [ω, ← Complex.exp_nat_mul]
  have harg : (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hN]
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma ω_pow_mod (N : ℕ) [NeZero N] (a : ℕ) : ω N ^ (a % N) = ω N ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a N]
  rw [pow_add, pow_mul, ω_pow_N, one_pow, one_mul]

private lemma conj_ω (N : ℕ) : conj (ω N) = (ω N)⁻¹ := by
  rw [ω, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  rw [map_div₀, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

private lemma e_add_one (N : ℕ) [NeZero N] (k x : ZMod N) :
    e N k (x + 1) = ω N ^ k.val * e N k x := by
  unfold e
  have hcast : ((k.val * (x + 1).val : ℕ) : ZMod N) = ((k.val * (x.val + 1) : ℕ) : ZMod N) := by
    simp [Nat.cast_mul, Nat.cast_add]
  have hmod : (k.val * (x + 1).val) % N = (k.val * (x.val + 1)) % N :=
    (ZMod.natCast_eq_natCast_iff' _ _ N).mp hcast
  rw [← ω_pow_mod N (k.val * (x + 1).val), hmod, ω_pow_mod N (k.val * (x.val + 1))]
  rw [mul_add, mul_one, pow_add, mul_comm]

private lemma diffOp_e (N : ℕ) [NeZero N] (k : ZMod N) :
    diffOp N (e N k) = (Complex.I * (N : ℂ) * (ω N ^ k.val - 1)) • e N k := by
  ext x
  simp only [diffOp, Pi.smul_apply, smul_eq_mul, e_add_one]
  ring

private lemma innerPer_e (N : ℕ) [NeZero N] (k l : ZMod N) :
    innerPer N (e N k) (e N l) = if k = l then 1 else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold innerPer
  set ζ : ℂ := ω N ^ k.val * (ω N)⁻¹ ^ l.val
  have hterm : ∀ x : ZMod N, e N k x * conj (e N l x) = ζ ^ x.val := by
    intro x
    unfold e
    rw [map_pow, conj_ω, pow_mul, pow_mul, ← mul_pow]
  have hsum : ∑ x : ZMod N, e N k x * conj (e N l x) = ∑ j ∈ Finset.range N, ζ ^ j := by
    simp_rw [hterm]
    refine Finset.sum_nbij ZMod.val ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_range.mpr (ZMod.val_lt x)
    · intro x _ y _ hxy
      exact ZMod.val_injective N hxy
    · intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      refine ⟨(j : ZMod N), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjN]
    · intro x _
      rfl
  rw [hsum]
  split_ifs with hkl
  · subst hkl
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      have hω : ω N ≠ 0 := Complex.exp_ne_zero _
      rw [← mul_pow, mul_inv_cancel₀ hω, one_pow]
    rw [hζ1]
    simp [hN]
  · have hζN : ζ ^ N = 1 := by
      dsimp [ζ]
      rw [mul_pow, ← pow_mul, mul_comm k.val N, pow_mul, ω_pow_N, one_pow, one_mul,
        ← pow_mul, mul_comm l.val N, pow_mul, inv_pow, ω_pow_N, inv_one, one_pow]
    have hζne : ζ ≠ 1 := by
      intro hζ1
      have hζexp : ζ = Complex.exp ((((k.val : ℤ) - (l.val : ℤ) : ℤ) : ℂ) / (N : ℂ) *
          (2 * Real.pi * Complex.I)) := by
        dsimp [ζ]
        rw [ω, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hζexp, Complex.exp_eq_one_iff] at hζ1
      rcases hζ1 with ⟨m, hm⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((((k.val : ℤ) - (l.val : ℤ) : ℤ) : ℂ) / (N : ℂ)) = (m : ℂ) :=
        mul_right_cancel₀ h2pi hm
      have hmul : (((k.val : ℤ) - (l.val : ℤ) : ℤ) : ℂ) = ((m * (N : ℤ) : ℤ) : ℂ) := by
        have h1 : ((((k.val : ℤ) - (l.val : ℤ) : ℤ) : ℂ)) = (m : ℂ) * (N : ℂ) :=
          (div_eq_iff hN).mp hdiv
        simpa [Int.cast_mul, Int.cast_natCast] using h1
      have hint : (k.val : ℤ) - (l.val : ℤ) = m * (N : ℤ) := Int.cast_inj.mp hmul
      have hk : (k.val : ℤ) < (N : ℤ) := by exact_mod_cast ZMod.val_lt k
      have hl : (l.val : ℤ) < (N : ℤ) := by exact_mod_cast ZMod.val_lt l
      have hk0 : (0 : ℤ) ≤ (k.val : ℤ) := Nat.cast_nonneg _
      have hl0 : (0 : ℤ) ≤ (l.val : ℤ) := Nat.cast_nonneg _
      have hm0 : m = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · nlinarith
        · nlinarith
      rw [hm0, zero_mul] at hint
      have hkeql : k.val = l.val := by omega
      exact hkl (ZMod.val_injective N hkeql)
    rw [geom_sum_eq hζne, hζN, sub_self, zero_div, mul_zero]

private lemma linearIndependent_e (N : ℕ) [NeZero N] : LinearIndependent ℂ (e N) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg l
  have h0 : innerPer N (∑ k : ZMod N, g k • e N k) (e N l) = 0 := by
    rw [hg]
    simp [innerPer]
  have hlin : innerPer N (∑ k : ZMod N, g k • e N k) (e N l) =
      ∑ k : ZMod N, g k * innerPer N (e N k) (e N l) := by
    unfold innerPer
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    ring
  rw [hlin] at h0
  simp only [innerPer_e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at h0
  exact h0

private lemma innerLit_e_sub (N : ℕ) [NeZero N] (k l : ZMod N) :
    ‖innerLit N (e N k) (e N l) - (if k = l then 1 else 0)‖ ≤ 1 / (N : ℝ) := by
  have he0 : ∀ m : ZMod N, e N m 0 = 1 := by
    intro m
    simp [e]
  have hlit : innerLit N (e N k) (e N l) =
      innerPer N (e N k) (e N l) + (1 / (N : ℂ)) * (e N k 0 * conj (e N l 0)) := by
    unfold innerLit innerPer
    ring
  rw [hlit, innerPer_e, he0 k, he0 l, map_one, mul_one, mul_one, add_sub_cancel_left]
  simp

end OMA.S_mo_413704

theorem OMA.solution : type_of% @OMA.S_mo_413704.main := by
  intro N hN
  let b : Module.Basis (ZMod N) ℂ (ZMod N → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank (OMA.S_mo_413704.linearIndependent_e N) (by simp)
  refine ⟨b, ?_, ?_, ?_⟩
  · intro k
    refine ⟨Complex.I * (N : ℂ) * (OMA.S_mo_413704.ω N ^ k.val - 1), ?_⟩
    simpa [b] using OMA.S_mo_413704.diffOp_e N k
  · intro k l
    simpa [b] using OMA.S_mo_413704.innerPer_e N k l
  · intro k l
    simpa [b] using OMA.S_mo_413704.innerLit_e_sub N k l
