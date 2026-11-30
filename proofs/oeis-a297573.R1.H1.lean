import OMAReductions.R_oeis_a297573_R1

namespace A8A297573

lemma binet {K : Type*} [Field K] (φ ψ : K) (hφ : φ ^ 2 = φ + 1) (hψ : ψ ^ 2 = ψ + 1) :
    ∀ n : ℕ, (φ - ψ) * (Nat.fib n : K) = φ ^ n - ψ ^ n ∧
      (φ - ψ) * (Nat.fib (n + 1) : K) = φ ^ (n + 1) - ψ ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [Nat.fib_add_two, Nat.cast_add]
    have e1 : φ ^ (n + 1 + 1) = φ ^ n * φ ^ 2 := by ring
    have e2 : ψ ^ (n + 1 + 1) = ψ ^ n * ψ ^ 2 := by ring
    rw [e1, e2, hφ, hψ]
    linear_combination ih.1 + ih.2

lemma two_not_sq : ∀ r : ZMod 5, r * r ≠ 2 := by decide

lemma two_ne_zero5 : (2 : ZMod 5) ≠ 0 := by decide

lemma not_sq_five (l : ℕ) [Fact l.Prime] (hl5 : (l : ZMod 5) = 2) (hl2 : l ≠ 2) :
    ¬ IsSquare (5 : ZMod l) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := l) (by norm_num) hl2
  have e : ((5 : ℕ) : ZMod l) = 5 := by norm_num
  rw [e, hl5] at h
  rw [← h]
  rintro ⟨r, hr⟩
  exact two_not_sq r hr.symm

lemma fib_dvd (l : ℕ) (hl : l.Prime) (hl5 : (l : ZMod 5) = 2) (hl7 : 5 < l) :
    l ∣ Nat.fib (l + 1) := by
  haveI := Fact.mk hl
  have hl2 : l ≠ 2 := by omega
  have hodd : l % 2 = 1 := hl.eq_two_or_odd.resolve_left hl2
  have hns := not_sq_five l hl5 hl2
  have h5ne : (5 : ZMod l) ≠ 0 := by
    intro h
    have h' : ((5 : ℕ) : ZMod l) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := (Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp h'
    omega
  have h2ne : (2 : ZMod l) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod l) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h'
    omega
  have h5pow : (5 : ZMod l) ^ (l / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one l h5ne with h | h
    · exact absurd ((ZMod.euler_criterion l h5ne).mpr h) hns
    · exact h
  have h2pow : (2 : ZMod l) ^ l = 2 := ZMod.pow_card 2
  let K := AlgebraicClosure (ZMod l)
  let f := algebraMap (ZMod l) K
  have hf : Function.Injective f := f.injective
  haveI : CharP K l := charP_of_injective_algebraMap hf l
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (5 : K) (by norm_num : 0 < 2)
  have h5K : (5 : K) = f 5 := (map_ofNat f 5).symm
  have h2K : (2 : K) = f 2 := (map_ofNat f 2).symm
  have hs0 : s ≠ 0 := by
    intro h
    have h5z : (5 : K) = 0 := by rw [← hs, h]; ring
    rw [h5K, ← map_zero f] at h5z
    exact h5ne (hf h5z)
  have h2K0 : (2 : K) ≠ 0 := by
    rw [h2K]
    intro h
    exact h2ne (hf (by rw [h, map_zero]))
  have hsl : s ^ l = -s := by
    have e : s ^ (2 * (l / 2) + 1) = -s := by
      rw [pow_succ, pow_mul, hs, h5K, ← map_pow, h5pow, map_neg, map_one]
      ring
    have hl' : 2 * (l / 2) + 1 = l := by omega
    rw [hl'] at e
    exact e
  have h2l : (2 : K) ^ l = 2 := by
    rw [h2K, ← map_pow, h2pow]
  have hh : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ h2K0
  have h4 : (4 : K) ≠ 0 := by
    have e4 : (4 : K) = 2 * 2 := by norm_num
    rw [e4]
    exact mul_ne_zero h2K0 h2K0
  set φ : K := (1 + s) / 2 with hφdef
  set ψ : K := (1 - s) / 2 with hψdef
  have hφ : φ ^ 2 = φ + 1 := by
    have key : 4 * (φ ^ 2 - (φ + 1)) = s ^ 2 - 5 := by
      rw [hφdef, div_eq_mul_inv]
      linear_combination ((1 + s) ^ 2 * (2 * (2 : K)⁻¹ + 1) - 2 * (1 + s)) * hh
    rw [hs, sub_self] at key
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left h4)
  have hψ : ψ ^ 2 = ψ + 1 := by
    have key : 4 * (ψ ^ 2 - (ψ + 1)) = s ^ 2 - 5 := by
      rw [hψdef, div_eq_mul_inv]
      linear_combination ((1 - s) ^ 2 * (2 * (2 : K)⁻¹ + 1) - 2 * (1 - s)) * hh
    rw [hs, sub_self] at key
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left h4)
  have hφl : φ ^ l = ψ := by
    rw [hφdef, hψdef, div_pow, add_pow_char, one_pow, hsl, h2l]
    ring
  have hψl : ψ ^ l = φ := by
    rw [hφdef, hψdef, div_pow, sub_pow_char, one_pow, hsl, h2l]
    ring
  have hb := (binet φ ψ hφ hψ (l + 1)).1
  have hdiff : φ - ψ = s := by
    rw [hφdef, hψdef, div_eq_mul_inv, div_eq_mul_inv]
    linear_combination s * hh
  rw [pow_succ, pow_succ, hφl, hψl, hdiff, show ψ * φ - φ * ψ = 0 by ring] at hb
  have hfib : ((Nat.fib (l + 1) : ℕ) : K) = 0 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact absurd h hs0
    · exact h
  have hfib' : ((Nat.fib (l + 1) : ℕ) : ZMod l) = 0 := by
    apply hf
    rw [map_natCast, map_zero]
    exact hfib
  exact (ZMod.natCast_eq_zero_iff _ _).mp hfib'

end A8A297573

theorem OMA.solution : OMA.R_oeis_a297573_R1.H1 := by
  intro z N hz h5
  haveI : NeZero (5 * z) := ⟨by omega⟩
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hcop : Nat.Coprime 5 z := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h5
  let e := ZMod.chineseRemainder hcop
  let a : ZMod (5 * z) := e.symm (2, -1)
  have hu : IsUnit ((2, -1) : ZMod 5 × ZMod z) := by
    rw [Prod.isUnit_iff]
    refine ⟨?_, isUnit_one.neg⟩
    exact Ne.isUnit A8A297573.two_ne_zero5
  have ha : IsUnit a := hu.map e.symm
  obtain ⟨l, hlN, hl, hla⟩ := Nat.forall_exists_prime_gt_and_eq_mod ha (N + 5)
  have hel : e (l : ZMod (5 * z)) = (2, -1) := by
    rw [hla]
    exact e.apply_symm_apply _
  rw [map_natCast] at hel
  have h1 : ((l : ℕ) : ZMod 5) = 2 := by
    have := congrArg Prod.fst hel
    simpa using this
  have h2 : ((l : ℕ) : ZMod z) = -1 := by
    have := congrArg Prod.snd hel
    simpa using this
  refine ⟨l, by omega, hl, ?_, A8A297573.fib_dvd l hl h1 (by omega)⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [h2]
  ring
