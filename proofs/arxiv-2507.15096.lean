import OMAStatements.S_arxiv_2507_15096
import Mathlib

/-!
# Proof of arXiv:2507.15096 Proposition 8.1: Cyclic translation sum in characteristic p

Over a field `K` of prime characteristic `p`:
- When `y = 0`, the sum has `p` identical terms, giving `(p : K) * x ^ (p - 1) = 0 = -(0 ^ (p - 1))`.
- When `y ≠ 0`, factoring out `y ^ (p - 1)` reduces to
  `∑ i ∈ range p, ∏ j ∈ range (p - 1), (z + i + j) = -1`.
  In `K[X]`, `(X - 1) * ∏ j ∈ range (p - 1), (X + C j) = ∏ j ∈ range p, (X + C j) = X ^ p - X`,
  so `∏ j ∈ range (p - 1), (X + C j) = ∑ k ∈ range (p - 1), X ^ (k + 1)`.
  Summing `(z + i) ^ (k + 1)` over `i ∈ range p` vanishes for `k + 1 < p - 1` and equals `-1`
  for `k + 1 = p - 1`, because `∑ i ∈ range p, (i : K) ^ r` vanishes for `r < p - 1` and equals `-1`
  for `r = p - 1`.
-/

namespace OMA.Arxiv250715096

private lemma nat_sub_one_cast {p : ℕ} (hp : p.Prime) {K : Type*} [Field K] [CharP K p] :
    ((p - 1 : ℕ) : K) = -1 := by
  have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
  have h1 : ((p - 1 : ℕ) : K) + ((1 : ℕ) : K) = (p : K) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hp.pos]
  rw [Nat.cast_one, hp0] at h1
  exact eq_neg_of_add_eq_zero_left h1

private lemma prod_X_add_nat_eq {p : ℕ} (hp : p.Prime) {K : Type*} [Field K] [CharP K p] :
    (∏ j ∈ Finset.range p, (Polynomial.X + Polynomial.C (j : K))) =
      Polynomial.X ^ p - Polynomial.X := by
  let P : Polynomial K := ∏ j ∈ Finset.range p, (Polynomial.X + Polynomial.C (j : K))
  let Q : Polynomial K := Polynomial.X ^ p - Polynomial.X
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _)
  have hP_deg : P.natDegree = p := by
    rw [show P = ∏ j ∈ Finset.range p, (Polynomial.X + Polynomial.C (j : K)) from rfl]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _)]
    simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hQ_monic : Q.Monic := by
    have hp1 : 1 < p := hp.one_lt
    exact Polynomial.monic_X_pow_sub (by simp [hp1])
  have hQ_deg : Q.natDegree = p := by
    have hp1 : 1 < p := hp.one_lt
    dsimp [Q]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp [hp1]
  have hroots : ∀ j ∈ Finset.range p, Polynomial.IsRoot Q (-(j : K)) := by
    intro j hj
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    have hj_pow : (j : K) ^ p = (j : K) := by
      clear hj
      induction j with
      | zero => simp [hp.ne_zero]
      | succ m ih =>
        push_cast
        have : Fact p.Prime := ⟨hp⟩
        rw [add_pow_char, ih, one_pow]
    have hneg_pow : (-(j : K)) ^ p = -(j : K) := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
        have hj2 : -(j : K) = (j : K) := by
          have : (j : K) + (j : K) = 0 := by linear_combination (j : K) * h2
          linear_combination -this
        rw [hj2, hj_pow]
      · rw [neg_eq_neg_one_mul, mul_pow, (Nat.odd_iff.mpr hodd).neg_one_pow, hj_pow,
          neg_one_mul]
    rw [hneg_pow, sub_self]
  have hdvd : P ∣ Q := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      have hne : (a : K) ≠ (b : K) := by
        intro hcast
        rcases lt_trichotomy a b with hlt | heq | hgt
        · have hsub : ((b - a : ℕ) : K) = 0 := by
            rw [Nat.cast_sub hlt.le, ← hcast, sub_self]
          have hdvd : p ∣ b - a := (CharP.cast_eq_zero_iff K p (b - a)).mp hsub
          have hle : p ≤ b - a := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
          omega
        · exact hab heq
        · have hsub : ((a - b : ℕ) : K) = 0 := by
            rw [Nat.cast_sub hgt.le, hcast, sub_self]
          have hdvd : p ∣ a - b := (CharP.cast_eq_zero_iff K p (a - b)).mp hsub
          have hle : p ≤ a - b := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hdvd
          omega
      have hdiff : ((a : K) - (b : K)) ≠ 0 := sub_ne_zero.mpr hne
      refine ⟨Polynomial.C (((a : K) - (b : K))⁻¹), -Polynomial.C (((a : K) - (b : K))⁻¹), ?_⟩
      calc
        Polynomial.C (((a : K) - (b : K))⁻¹) * (Polynomial.X + Polynomial.C (a : K)) +
            (-Polynomial.C (((a : K) - (b : K))⁻¹)) * (Polynomial.X + Polynomial.C (b : K)) =
            Polynomial.C (((a : K) - (b : K))⁻¹ * ((a : K) - (b : K))) := by
          rw [map_mul, map_sub]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hdiff, map_one]
    · intro j hj
      have hr := hroots j hj
      rw [show Polynomial.X + Polynomial.C (j : K) = Polynomial.X - Polynomial.C (-(j : K)) by
        rw [map_neg, sub_neg_eq_add]]
      exact Polynomial.dvd_iff_isRoot.mpr hr
  rcases hdvd with ⟨R, hR⟩
  have hR_deg : R.natDegree = 0 := by
    have hQ0 : Q ≠ 0 := hQ_monic.ne_zero
    have hP0 : P ≠ 0 := hP_monic.ne_zero
    have hR0 : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hQ0)
    have hsum := Polynomial.natDegree_mul hP0 hR0
    rw [← hR, hP_deg, hQ_deg] at hsum
    omega
  have hR_lc : R.leadingCoeff = 1 := by
    have hl := congrArg Polynomial.leadingCoeff hR
    rw [hQ_monic, Polynomial.leadingCoeff_mul, hP_monic, one_mul] at hl
    exact hl.symm
  have hR_one : R = 1 := by
    have hc0 : R.coeff 0 = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg, Polynomial.leadingCoeff_C] at hR_lc
      exact hR_lc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg, hc0, map_one]
  change P = Q
  rw [hR, hR_one, mul_one]

private lemma prod_X_add_nat_sub_one_eq {p : ℕ} (hp : p.Prime) {K : Type*} [Field K] [CharP K p] :
    (∏ j ∈ Finset.range (p - 1), (Polynomial.X + Polynomial.C (j : K))) =
      ∑ k ∈ Finset.range (p - 1), Polynomial.X ^ (k + 1) := by
  let P : Polynomial K := ∏ j ∈ Finset.range (p - 1), (Polynomial.X + Polynomial.C (j : K))
  let S : Polynomial K := ∑ k ∈ Finset.range (p - 1), Polynomial.X ^ (k + 1)
  have hlin : Polynomial.X + Polynomial.C ((p - 1 : ℕ) : K) = Polynomial.X - 1 := by
    rw [nat_sub_one_cast hp, map_neg, map_one, sub_eq_add_neg]
  have hP_mul : (Polynomial.X - 1) * P = Polynomial.X ^ p - Polynomial.X := by
    rw [← hlin]
    have hsplit : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
    calc
      (Polynomial.X + Polynomial.C ((p - 1 : ℕ) : K)) * P =
          ∏ j ∈ Finset.range ((p - 1) + 1), (Polynomial.X + Polynomial.C (j : K)) := by
        rw [Finset.prod_range_succ, mul_comm]
      _ = ∏ j ∈ Finset.range p, (Polynomial.X + Polynomial.C (j : K)) := by rw [← hsplit]
      _ = Polynomial.X ^ p - Polynomial.X := prod_X_add_nat_eq hp
  have hS_mul : (Polynomial.X - 1) * S = Polynomial.X ^ p - Polynomial.X := by
    have hS_eq : S = Polynomial.X * ∑ k ∈ Finset.range (p - 1), Polynomial.X ^ k := by
      dsimp [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pow_succ']
    have hgeom : (Polynomial.X - (1 : Polynomial K)) * ∑ k ∈ Finset.range (p - 1), Polynomial.X ^ k =
        Polynomial.X ^ (p - 1) - (1 : Polynomial K) := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      have hshift : ∑ k ∈ Finset.range (p - 1), (Polynomial.X : Polynomial K) * Polynomial.X ^ k =
          ∑ k ∈ Finset.range (p - 1), (Polynomial.X : Polynomial K) ^ (k + 1) :=
        Finset.sum_congr rfl fun k _ => (pow_succ' _ _).symm
      rw [hshift, ← Finset.sum_sub_distrib]
      simpa using Finset.sum_range_sub (fun k => (Polynomial.X : Polynomial K) ^ k) (p - 1)
    rw [hS_eq, ← mul_assoc, mul_comm (Polynomial.X - 1) Polynomial.X, mul_assoc, hgeom,
      mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp.pos]
  have hX1 : Polynomial.X - (1 : Polynomial K) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  exact mul_left_cancel₀ hX1 (hP_mul.trans hS_mul.symm)

private lemma sum_zmod_pow_lt {p : ℕ} (hp : p.Prime) {K : Type*} [Field K] [CharP K p] :
    ∀ r : ℕ, r < p - 1 → ∑ i ∈ Finset.range p, (i : K) ^ r = 0 := by
  intro r hr
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp
  have : Fact p.Prime := ⟨hp⟩
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have hsum_eq : ∑ i ∈ Finset.range p, (i : K) ^ r = ∑ a : ZMod p, (φ a) ^ r := by
    refine (Finset.sum_bij (fun (a : ZMod p) _ => a.val) ?_ ?_ ?_ ?_).symm
    · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
    · intro a _ b _ hab; exact ZMod.val_injective p hab
    · intro i hi
      refine ⟨(i : ZMod p), Finset.mem_univ _, ?_⟩
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
    · intro a _
      have ha : φ a = (a.val : K) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val a, map_natCast]
      rw [ha]
  rw [hsum_eq]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let g0 : ZMod p := (g : ZMod p)
  have hg0 : g0 ≠ 0 := Units.ne_zero g
  have hshift : ∑ a : ZMod p, (φ a) ^ r = ∑ a : ZMod p, (φ (g0 * a)) ^ r :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ g0 hg0) _ _ (fun _ => rfl)).symm
  have hmul : ∑ a : ZMod p, (φ a) ^ r = (φ g0) ^ r * ∑ a : ZMod p, (φ a) ^ r := by
    calc
      ∑ a : ZMod p, (φ a) ^ r = ∑ a : ZMod p, (φ (g0 * a)) ^ r := hshift
      _ = ∑ a : ZMod p, (φ g0) ^ r * (φ a) ^ r := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul, mul_pow]
      _ = (φ g0) ^ r * ∑ a : ZMod p, (φ a) ^ r := (Finset.mul_sum _ _ _).symm
  have hprod : (1 - (φ g0) ^ r) * ∑ a : ZMod p, (φ a) ^ r = 0 := by linear_combination hmul
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hpow_ne : g ^ r ≠ 1 := by
    intro h1
    have hdvd : orderOf g ∣ r := orderOf_dvd_iff_pow_eq_one.mpr h1
    have hle : orderOf g ≤ r := Nat.le_of_dvd hr_pos hdvd
    omega
  have hg0_pow_ne : g0 ^ r ≠ 1 := by
    intro h1
    apply hpow_ne
    ext
    simpa [g0] using h1
  have hphi_ne : (φ g0) ^ r ≠ 1 := by
    intro h1
    apply hg0_pow_ne
    apply (RingHom.injective φ)
    simpa [map_pow, map_one] using h1
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hphi_ne.symm)

private lemma sum_zmod_pow_sub_one {p : ℕ} (hp : p.Prime) {K : Type*} [Field K] [CharP K p] :
    ∑ i ∈ Finset.range p, (i : K) ^ (p - 1) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have hterm : ∀ i ∈ Finset.range p, (i : K) ^ (p - 1) = if i = 0 then (0 : K) else 1 := by
    intro i hi
    rw [Finset.mem_range] at hi
    split_ifs with h0
    · subst h0
      simp [Nat.sub_ne_zero_of_lt hp.one_lt]
    · have hi_ne : (i : ZMod p) ≠ 0 := by
        intro hz
        have hdvd : p ∣ i := (ZMod.natCast_eq_zero_iff i p).mp hz
        have hle : p ≤ i := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd
        omega
      have hflt : (i : ZMod p) ^ (p - 1) = 1 := by
        simpa [Nat.card_eq_fintype_card, ZMod.card] using ZMod.pow_card_sub_one_eq_one hi_ne
      have hcast : φ ((i : ZMod p) ^ (p - 1)) = (i : K) ^ (p - 1) := by
        simp [φ]
      rw [← hcast, hflt, map_one]
  rw [Finset.sum_congr rfl hterm]
  have hp_pos : 0 < p := hp.pos
  have hsplit : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_pos).symm
  conv_lhs =>
    arg 1
    rw [hsplit]
  rw [Finset.sum_range_succ']
  simp only [↓reduceIte, add_zero]
  have hones : ∑ k ∈ Finset.range (p - 1), (if k + 1 = 0 then (0 : K) else 1) = ((p - 1 : ℕ) : K) := by
    simp
  rw [hones, nat_sub_one_cast hp]

end OMA.Arxiv250715096

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_15096.main := by
  intro p hp K _ _ x y
  by_cases hy : y = 0
  · subst hy
    simp [zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt)]
  · let z : K := x / y
    have hfactor : ∀ i j : ℕ, x + (i : K) * y + (j : K) * y = y * (z + (i : K) + (j : K)) := by
      intro i j
      dsimp [z]
      field_simp
    have hLHS : (∑ i ∈ Finset.range p, ∏ j ∈ Finset.range (p - 1), (x + (i : K) * y + (j : K) * y)) =
        y ^ (p - 1) * ∑ i ∈ Finset.range p, ∏ j ∈ Finset.range (p - 1), (z + (i : K) + (j : K)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        ∏ j ∈ Finset.range (p - 1), (x + (i : K) * y + (j : K) * y) =
            ∏ j ∈ Finset.range (p - 1), (y * (z + (i : K) + (j : K))) :=
          Finset.prod_congr rfl fun j _ => hfactor i j
        _ = y ^ (p - 1) * ∏ j ∈ Finset.range (p - 1), (z + (i : K) + (j : K)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hLHS]
    have hinner : ∑ i ∈ Finset.range p, ∏ j ∈ Finset.range (p - 1), (z + (i : K) + (j : K)) = -1 := by
      have heval : ∀ i : ℕ, ∏ j ∈ Finset.range (p - 1), (z + (i : K) + (j : K)) =
          ∑ k ∈ Finset.range (p - 1), (z + (i : K)) ^ (k + 1) := by
        intro i
        have hpoly := congrArg (Polynomial.eval (z + (i : K)))
          (OMA.Arxiv250715096.prod_X_add_nat_sub_one_eq hp.out (K := K))
        rw [Polynomial.eval_prod, Polynomial.eval_finsetSum] at hpoly
        simpa [add_assoc] using hpoly
      simp_rw [heval]
      rw [Finset.sum_comm]
      have hterm : ∀ k ∈ Finset.range (p - 1),
          ∑ i ∈ Finset.range p, (z + (i : K)) ^ (k + 1) =
            if k + 1 = p - 1 then (-1 : K) else 0 := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hbin : ∑ i ∈ Finset.range p, (z + (i : K)) ^ (k + 1) =
            ∑ r ∈ Finset.range (k + 2),
              z ^ (k + 1 - r) * ↑((k + 1).choose r) * ∑ i ∈ Finset.range p, (i : K) ^ r := by
          simp_rw [add_comm z (_ : K), add_pow]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [hbin]
        split_ifs with hk_top
        · have hk2 : k + 1 = p - 1 := hk_top
          rw [Finset.sum_range_succ]
          have hrest : ∑ r ∈ Finset.range (k + 1),
              z ^ (k + 1 - r) * ↑((k + 1).choose r) * ∑ i ∈ Finset.range p, (i : K) ^ r = 0 := by
            refine Finset.sum_eq_zero fun r hr => ?_
            rw [Finset.mem_range] at hr
            rw [OMA.Arxiv250715096.sum_zmod_pow_lt hp.out r (by omega), mul_zero]
          rw [hrest, zero_add, Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one,
            one_mul, hk2, OMA.Arxiv250715096.sum_zmod_pow_sub_one hp.out]
        · refine Finset.sum_eq_zero fun r hr => ?_
          rw [Finset.mem_range] at hr
          have hr_lt : r < p - 1 := by omega
          rw [OMA.Arxiv250715096.sum_zmod_pow_lt hp.out r hr_lt, mul_zero]
      rw [Finset.sum_congr rfl hterm]
      have hp2 : 2 ≤ p := hp.out.two_le
      have hsplit : p - 1 = (p - 2) + 1 := by omega
      conv_lhs =>
        arg 1
        rw [hsplit]
      rw [Finset.sum_range_succ]
      have hzeros : ∑ k ∈ Finset.range (p - 2), (if k + 1 = p - 1 then (-1 : K) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [if_neg (by omega)]
      rw [hzeros, zero_add, if_pos (by omega)]
    rw [hinner, mul_neg_one]
