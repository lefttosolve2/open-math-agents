import OMAStatements.S_mo_140147
import Mathlib

/-!
Gaussian integers form a UFD, which gives the factorisation. For a Gaussian prime dividing
`a + b i`, let `p` be the least positive integer it divides; `p` is prime and the norm `N` of the
prime divides `p ^ 2`. Norm `p ^ 2` would make `p` divide `a` and `b`, contradicting coprimality,
so `N = p` is a sum of two squares, hence `2` or `1 mod 4`. Norms are multiplicative, which gives
the product. The last part is a direct computation in `ZMod`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_140147.main := by
  intro a b hab h1
  have hcop : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr hab
  have hz0 : (⟨a, b⟩ : GaussianInt) ≠ 0 := by
    intro h
    have ha : a = 0 := congrArg Zsqrtd.re h
    have hb : b = 0 := congrArg Zsqrtd.im h
    subst ha hb
    norm_num at h1
  have hnorm : (⟨a, b⟩ : GaussianInt).norm = a ^ 2 + b ^ 2 := by
    show a * a - (-1) * b * b = a ^ 2 + b ^ 2
    ring
  have sq4 : ∀ x : ℤ, x * x % 4 = 0 ∨ x * x % 4 = 1 := by
    intro x
    obtain ⟨r, hr⟩ : ∃ r, r = x % 4 := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := hr ▸ Int.emod_nonneg x (by norm_num)
    have hr4 : r < 4 := hr ▸ Int.emod_lt_of_pos x (by norm_num)
    rw [Int.mul_emod, ← hr]
    interval_cases r <;> omega
  have key : ∀ π : GaussianInt, Prime π → π ∣ (⟨a, b⟩ : GaussianInt) →
      Nat.Prime π.norm.natAbs ∧ (π.norm.natAbs = 2 ∨ π.norm.natAbs % 4 = 1) := by
    intro π hπ hdz
    have hπ0 : π ≠ 0 := hπ.ne_zero
    have hNpos : 0 < π.norm.natAbs :=
      Int.natAbs_pos.mpr (fun h => hπ0 (GaussianInt.norm_eq_zero.mp h))
    have hNdvd : π ∣ ((π.norm.natAbs : ℕ) : GaussianInt) := by
      rw [GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
      exact dvd_mul_right _ _
    have hex : ∃ m : ℕ, 0 < m ∧ π ∣ ((m : ℕ) : GaussianInt) := ⟨_, hNpos, hNdvd⟩
    classical
    obtain ⟨p, hp1, hpmin⟩ : ∃ p : ℕ, (0 < p ∧ π ∣ ((p : ℕ) : GaussianInt)) ∧
        ∀ m, m < p → ¬ (0 < m ∧ π ∣ ((m : ℕ) : GaussianInt)) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
    have hp : p.Prime := by
      have hpne1 : p ≠ 1 := by
        intro h
        have h' := hp1.2
        rw [h, Nat.cast_one] at h'
        exact hπ.not_isUnit (isUnit_of_dvd_one h')
      obtain ⟨c, hc⟩ := Nat.minFac_dvd p
      have hmp : (Nat.minFac p).Prime := Nat.minFac_prime hpne1
      have h2 : π ∣ ((Nat.minFac p : ℕ) : GaussianInt) * ((c : ℕ) : GaussianInt) := by
        rw [← Nat.cast_mul, ← hc]
        exact hp1.2
      rcases hπ.dvd_or_dvd h2 with h3 | h3
      · by_contra hnp
        have hlt : Nat.minFac p < p := (Nat.not_prime_iff_minFac_lt (by omega)).mp hnp
        exact hpmin _ hlt ⟨hmp.pos, h3⟩
      · have hc0 : 0 < c := by
          rcases Nat.eq_zero_or_pos c with h | h
          · rw [h, mul_zero] at hc
            omega
          · exact h
        have hlt : c < p := by
          have := hmp.two_le
          rw [hc]
          nlinarith
        exact absurd ⟨hc0, h3⟩ (hpmin _ hlt)
    obtain ⟨w, hw⟩ := hp1.2
    have hnormeq : π.norm.natAbs * w.norm.natAbs = p * p := by
      rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hw, Zsqrtd.norm_natCast, Int.natAbs_mul,
        Int.natAbs_natCast]
    have hd : π.norm.natAbs ∣ p ^ 2 := ⟨w.norm.natAbs, by rw [hnormeq]; ring⟩
    obtain ⟨k, hk, hNk⟩ := (Nat.dvd_prime_pow hp).mp hd
    interval_cases k
    · exact absurd (Zsqrtd.norm_eq_one_iff.mp (by rw [hNk, pow_zero])) hπ.not_isUnit
    · have hNp : π.norm.natAbs = p := by rw [hNk, pow_one]
      rw [hNp]
      refine ⟨hp, ?_⟩
      have hsq : (p : ℤ) = π.re * π.re + π.im * π.im := by
        rw [← hNp, GaussianInt.abs_natCast_norm]
        show π.re * π.re - (-1) * π.im * π.im = _
        ring
      have hA := sq4 π.re
      have hB := sq4 π.im
      generalize π.re * π.re = A at hsq hA
      generalize π.im * π.im = B at hsq hB
      rcases hp.eq_two_or_odd with h2 | h2
      · exact Or.inl h2
      · right
        omega
    · exfalso
      have hW : w.norm.natAbs = 1 := by
        have h' : p ^ 2 * w.norm.natAbs = p ^ 2 * 1 := by
          rw [mul_one, ← hNk, hnormeq, hNk, sq]
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) h'
      have hwu : IsUnit w := Zsqrtd.norm_eq_one_iff.mp hW
      have hass : Associated π ((p : ℕ) : GaussianInt) :=
        ⟨hwu.unit, by rw [IsUnit.unit_spec]; exact hw.symm⟩
      have hpz : ((p : ℤ) : GaussianInt) ∣ (⟨a, b⟩ : GaussianInt) := by
        rw [Int.cast_natCast]
        exact hass.symm.dvd.trans hdz
      obtain ⟨hpa, hpb⟩ := (Zsqrtd.intCast_dvd _ _).mp hpz
      have hu : IsUnit (p : ℤ) := hcop.isUnit_of_dvd' hpa hpb
      have hp1' : p = 1 := Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu)
      exact hp.ne_one hp1'
  have hmapall : ∀ l : List GaussianInt,
      (l.map fun π => π.norm.natAbs).prod = l.prod.norm.natAbs := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, List.prod_cons, ih, Zsqrtd.norm_mul, Int.natAbs_mul]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨f, hf, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors _ hz0
    exact ⟨f.toList, fun π hπ => hf π (Multiset.mem_toList.mp hπ),
      by rw [Multiset.prod_toList]; exact hassoc.symm⟩
  · intro factors hprime hassoc
    constructor
    · intro p hpm
      obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hpm
      exact key π (hprime π hπ) ((List.dvd_prod hπ).trans hassoc.symm.dvd)
    · obtain ⟨u, hu⟩ := hassoc
      rw [hmapall, ← hu, Zsqrtd.norm_mul, Int.natAbs_mul, Zsqrtd.norm_eq_one_iff.mpr u.isUnit,
        mul_one, hnorm]
  · have hc : IsCoprime b (a ^ 2 + b ^ 2) := by
      have h2 : IsCoprime b (a ^ 2) := hcop.symm.pow_right
      have h3 := h2.add_mul_left_right b
      rwa [← sq] at h3
    refine ⟨hc, ?_⟩
    have hn : (((a ^ 2 + b ^ 2).natAbs : ℕ) : ℤ) = a ^ 2 + b ^ 2 :=
      Int.natAbs_of_nonneg (by positivity)
    have h1' : (b : ZMod (a ^ 2 + b ^ 2).natAbs) * (b : ZMod (a ^ 2 + b ^ 2).natAbs)⁻¹ = 1 :=
      ZMod.coe_int_mul_inv_eq_one (by rw [hn]; exact hc)
    have h2' : ((a ^ 2 + b ^ 2 : ℤ) : ZMod (a ^ 2 + b ^ 2).natAbs) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨1, by rw [hn, mul_one]⟩
    rw [Int.cast_add, Int.cast_pow, Int.cast_pow] at h2'
    linear_combination ((b : ZMod (a ^ 2 + b ^ 2).natAbs)⁻¹) ^ 2 * h2' -
      ((b : ZMod (a ^ 2 + b ^ 2).natAbs) * (b : ZMod (a ^ 2 + b ^ 2).natAbs)⁻¹ + 1) * h1'
