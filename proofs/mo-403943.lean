import OMAStatements.S_mo_403943
import Mathlib

namespace OMA.S_mo_403943

open Polynomial

private lemma mult_apply {k : Type*} [Field k] (f h : k[X]) : mult f h = f * h := rfl

private lemma mult_mul {k : Type*} [Field k] (f g : k[X]) : mult (f * g) = mult f * mult g := by
  apply LinearMap.ext; intro h; simp [mult, mul_assoc]

private lemma mult_one {k : Type*} [Field k] : mult (1 : k[X]) = 1 := by
  apply LinearMap.ext; intro h; simp [mult]

private lemma mult_zero {k : Type*} [Field k] : mult (0 : k[X]) = 0 := by
  apply LinearMap.ext; intro h; simp [mult]

private lemma mult_add {k : Type*} [Field k] (f g : k[X]) : mult (f + g) = mult f + mult g := by
  apply LinearMap.ext; intro h; simp [mult]

private lemma mult_smul {k : Type*} [Field k] (c : k) (f : k[X]) :
    mult (c • f) = c • mult f := by
  apply LinearMap.ext; intro h; simp [mult]

private lemma mult_comm {k : Type*} [Field k] (f g : k[X]) : Commute (mult f) (mult g) := by
  apply LinearMap.ext; intro h; simp [mult, mul_left_comm]

private lemma signOp_mul {k : Type*} [Field k] (f g : k[X]) :
    signOp k (f * g) = signOp k f * signOp k g := by
  simp [signOp]

private lemma signOp_one {k : Type*} [Field k] : signOp k 1 = 1 := by
  simp [signOp]

private lemma signOp_X {k : Type*} [Field k] : signOp k X = -X := by
  simp [signOp]

private lemma signOp_coeff {k : Type*} [Field k] (f : k[X]) (a : ℕ) :
    (signOp k f).coeff a = (-1 : k) ^ a * f.coeff a := by
  induction f using Polynomial.induction_on' with
  | add f1 f2 ih1 ih2 =>
    simp only [map_add, coeff_add, ih1, ih2, mul_add]
  | monomial n c =>
    have h1 : signOp k (monomial n c) = monomial n ((-1 : k) ^ n * c) := by
      simp only [signOp, AlgHom.toLinearMap_apply, aeval_monomial, algebraMap_eq]
      rw [neg_eq_neg_one_mul, mul_pow, show (-1 : k[X]) ^ n = C ((-1 : k) ^ n) by simp,
        ← mul_assoc, ← C_mul, mul_comm c, C_mul_X_pow_eq_monomial]
    rw [h1, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp

private lemma signOp_hasseDeriv {k : Type*} [Field k] (j : ℕ) (f : k[X]) :
    signOp k (hasseDeriv j f) = (-1 : k) ^ j • hasseDeriv j (signOp k f) := by
  ext a
  rw [signOp_coeff, hasseDeriv_coeff, coeff_smul, hasseDeriv_coeff, signOp_coeff, smul_eq_mul]
  have hpow : (-1 : k) ^ j * (-1 : k) ^ (a + j) = (-1 : k) ^ a := by
    rw [← pow_add, show j + (a + j) = a + 2 * j by ring, pow_add, pow_mul]
    norm_num
  calc (-1 : k) ^ a * (↑((a + j).choose j) * f.coeff (a + j))
      = ((-1 : k) ^ j * (-1 : k) ^ (a + j)) * (↑((a + j).choose j) * f.coeff (a + j)) := by rw [hpow]
    _ = (-1 : k) ^ j * (↑((a + j).choose j) * ((-1 : k) ^ (a + j) * f.coeff (a + j))) := by ring

private lemma commute_signOp_mult_iff {k : Type*} [Field k] (f : k[X]) :
    Commute (signOp k) (mult f) ↔ signOp k f = f := by
  constructor
  · intro h
    have h1 := LinearMap.congr_fun h 1
    simp only [Module.End.mul_apply, mult_apply, mul_one, signOp_one] at h1
    exact h1
  · intro hf
    apply LinearMap.ext; intro g
    simp only [Module.End.mul_apply, mult_apply, signOp_mul, hf]

private lemma commute_signOp_hasseDeriv_of_even {k : Type*} [Field k] {j : ℕ} (hj : Even j) :
    Commute (signOp k) (hasseDeriv j : Module.End k k[X]) := by
  apply LinearMap.ext; intro f
  simp only [Module.End.mul_apply]
  rw [signOp_hasseDeriv, hj.neg_one_pow, one_smul]

private lemma commute_signOp_X_hasseDeriv_of_odd {k : Type*} [Field k] {j : ℕ} (hj : Odd j) :
    Commute (signOp k) (mult X * (hasseDeriv j : Module.End k k[X])) := by
  apply LinearMap.ext; intro f
  simp only [Module.End.mul_apply, mult_apply, signOp_mul, signOp_X]
  rw [signOp_hasseDeriv, hj.neg_one_pow, neg_one_smul, neg_mul_neg]

private lemma commute_signOp_of_char_two {k : Type*} [Field k] [CharP k 2]
    (T : Module.End k k[X]) : Commute (signOp k) T := by
  have h1 : signOp k = 1 := by
    apply LinearMap.ext; intro f
    rw [Module.End.one_apply]
    ext a
    rw [signOp_coeff]
    have hneg : (-1 : k) = 1 := by
      have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
      have h11 : (1 : k) + 1 = 0 := by
        rw [← two_mul, mul_one]; exact h2
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, neg_add_eq_sub]; linear_combination -h11)
    rw [hneg, one_pow, one_mul]
  rw [h1]
  exact Commute.one_left T

private lemma add_pow_prime_pow_X_one {k : Type*} [Field k] {p : ℕ} [CharP k p]
    (hp : p.Prime) (n : ℕ) :
    ((X + 1 : k[X]) ^ (p ^ n)) = X ^ (p ^ n) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [add_pow_char_pow, one_pow]

private lemma coeff_X_add_one_pow {k : Type*} [Field k] (a m : ℕ) :
    ((X + 1 : k[X]) ^ a).coeff m = (a.choose m : k) := by
  rw [add_pow]
  simp only [one_pow, mul_one, finsetSum_coeff]
  rw [Finset.sum_eq_single m]
  · rw [mul_comm, coeff_natCast_mul, coeff_X_pow, if_pos rfl, mul_one]
  · intro b _ hbm
    rw [mul_comm, coeff_natCast_mul, coeff_X_pow, if_neg hbm.symm, mul_zero]
  · intro hm
    have hlt : a < m := by
      simp only [Finset.mem_range, not_lt] at hm
      omega
    simp [Nat.choose_eq_zero_of_lt hlt]

private lemma choose_eq_zero_of_dvd_prime_pow {k : Type*} [Field k] {p : ℕ} [CharP k p]
    (hp : p.Prime) {n a m : ℕ} (hdvd : p ^ n ∣ a) (hm0 : 0 < m) (hmlt : m < p ^ n) :
    (a.choose m : k) = 0 := by
  obtain ⟨c, rfl⟩ := hdvd
  rw [← coeff_X_add_one_pow (p ^ n * c) m, pow_mul, add_pow_prime_pow_X_one hp n, add_pow]
  simp only [one_pow, mul_one, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [← pow_mul, mul_comm (X ^ (p ^ n * j)), coeff_natCast_mul, coeff_X_pow]
  split_ifs with h
  · exfalso
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · omega
    · have : p ^ n ≤ p ^ n * j := Nat.le_mul_of_pos_right _ hjpos
      omega
  · simp

private lemma dvd_succ_of_choose_prime_pow_eq_zero {k : Type*} [Field k] {p : ℕ} [CharP k p]
    (hp : p.Prime) {i a : ℕ} (hdvd : p ^ i ∣ a) (hzero : (a.choose (p ^ i) : k) = 0) :
    p ^ (i + 1) ∣ a := by
  obtain ⟨c, rfl⟩ := hdvd
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · simp
  have hpi_pos : 0 < p ^ i := pow_pos hp.pos i
  have h1 : ((X + 1 : k[X]) ^ (p ^ i * c)).coeff (p ^ i) = (c : k) := by
    rw [pow_mul, add_pow_prime_pow_X_one hp i, add_pow]
    simp only [one_pow, mul_one, finsetSum_coeff]
    rw [Finset.sum_eq_single 1]
    · rw [pow_one, Nat.choose_one_right, mul_comm, coeff_natCast_mul, coeff_X_pow, if_pos rfl,
        mul_one]
    · intro j _ hj1
      rw [← pow_mul, mul_comm (X ^ (p ^ i * j)), coeff_natCast_mul, coeff_X_pow]
      split_ifs with h
      · exfalso
        have : p ^ i * j = p ^ i * 1 := by simpa using h.symm
        exact hj1 (Nat.eq_of_mul_eq_mul_left hpi_pos this)
      · simp
    · intro hnot
      simp only [Finset.mem_range, not_lt] at hnot
      omega
  rw [coeff_X_add_one_pow] at h1
  have hc0 : (c : k) = 0 := h1.symm.trans hzero
  have hpc : p ∣ c := (CharP.cast_eq_zero_iff k p c).mp hc0
  obtain ⟨d, rfl⟩ := hpc
  exact ⟨d, by rw [pow_succ]; ring⟩

private lemma hasseDeriv_eq_zero_of_dvd_prime_pow {k : Type*} [Field k] {p : ℕ} [CharP k p]
    (hp : p.Prime) {n j : ℕ} {f : k[X]} (hf : ∀ a ∈ f.support, p ^ n ∣ a)
    (hj0 : 0 < j) (hjlt : j < p ^ n) :
    hasseDeriv j f = 0 := by
  ext m
  rw [hasseDeriv_coeff, coeff_zero]
  by_cases hmem : m + j ∈ f.support
  · rw [choose_eq_zero_of_dvd_prime_pow hp (hf (m + j) hmem) hj0 hjlt, zero_mul]
  · rw [mem_support_iff, not_not] at hmem
    rw [hmem, mul_zero]

private lemma commute_hasseDeriv_mult_of_dvd {k : Type*} [Field k] {p : ℕ} [CharP k p]
    (hp : p.Prime) {n j : ℕ} {f : k[X]} (hf : ∀ a ∈ f.support, p ^ n ∣ a) (hjlt : j < p ^ n) :
    Commute (hasseDeriv j : Module.End k k[X]) (mult f) := by
  apply LinearMap.ext; intro h
  simp only [Module.End.mul_apply, mult_apply]
  rw [hasseDeriv_mul]
  rw [Finset.sum_eq_single (0, j)]
  · simp
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hx1_pos : 0 < x.1 := by
      rcases Nat.eq_zero_or_pos x.1 with h0 | hpos
      · exfalso; apply hne; ext
        · exact h0
        · omega
      · exact hpos
    have hx1_lt : x.1 < p ^ n := by omega
    rw [hasseDeriv_eq_zero_of_dvd_prime_pow hp hf hx1_pos hx1_lt, zero_mul]
  · intro hnot
    exfalso
    exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add j))

private lemma hasseDeriv_mul_X {k : Type*} [Field k] (j : ℕ) (h : k[X]) :
    hasseDeriv j (X * h) = X * hasseDeriv j h + (if j = 0 then 0 else hasseDeriv (j - 1) h) := by
  rw [hasseDeriv_mul]
  rcases j with _ | j
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hsub : ({(0, j + 1), (1, j)} : Finset (ℕ × ℕ)) ⊆ Finset.HasAntidiagonal.antidiagonal (j + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      rcases hx with rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by simp)]
      simp
    · intro x hx hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hx1 : 1 < x.1 := by
        by_contra hle
        push Not at hle
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
        · apply hnot.1; ext <;> omega
        · apply hnot.2; ext <;> omega
      rw [hasseDeriv_X (k := x.1) hx1, zero_mul]

private lemma hasseDeriv_comm_X {k : Type*} [Field k] (j : ℕ) :
    (hasseDeriv j : Module.End k k[X]) * mult X - mult X * hasseDeriv j =
      if j = 0 then 0 else hasseDeriv (j - 1) := by
  apply LinearMap.ext; intro h
  simp only [LinearMap.sub_apply, Module.End.mul_apply, mult_apply, hasseDeriv_mul_X]
  split_ifs <;> simp

private lemma hasseDeriv_comm_X_sq {k : Type*} [Field k] (j : ℕ) :
    (hasseDeriv j : Module.End k k[X]) * mult (X ^ 2) - mult (X ^ 2) * hasseDeriv j =
      if j = 0 then 0
      else if j = 1 then mult (2 * X) * hasseDeriv 0
      else mult (2 * X) * hasseDeriv (j - 1) + hasseDeriv (j - 2) := by
  apply LinearMap.ext; intro h
  simp only [LinearMap.sub_apply, Module.End.mul_apply, mult_apply, sq, mul_assoc]
  rw [hasseDeriv_mul_X, hasseDeriv_mul_X]
  rcases j with _ | _ | j
  · simp
  · simp [mult, two_mul]; ring
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Nat.reduceEqDiff, LinearMap.add_apply, Module.End.mul_apply, mult_apply]
    rw [hasseDeriv_mul_X]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [show j + 1 + 1 - 2 = j by omega]
    ring

private noncomputable def diffOps (k : Type*) [Field k] : Submodule k (Module.End k k[X]) :=
  Submodule.span k {S | ∃ (j : ℕ) (g : k[X]), S = mult g * hasseDeriv j}

private lemma mem_diffOps_gen {k : Type*} [Field k] (j : ℕ) (g : k[X]) :
    mult g * hasseDeriv j ∈ diffOps k :=
  Submodule.subset_span ⟨j, g, rfl⟩

private lemma diffOps_mul_mem {k : Type*} [Field k] {S1 S2 : Module.End k k[X]}
    (h1 : S1 ∈ diffOps k) (h2 : S2 ∈ diffOps k) : S1 * S2 ∈ diffOps k := by
  have hgen : ∀ (j1 j2 : ℕ) (g1 g2 : k[X]),
      (mult g1 * hasseDeriv j1) * (mult g2 * hasseDeriv j2) ∈ diffOps k := by
    intro j1 j2 g1 g2
    have hmid : (hasseDeriv j1 : Module.End k k[X]) * mult g2 =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j1, mult (hasseDeriv x.1 g2) * hasseDeriv x.2 := by
      apply LinearMap.ext; intro h
      simp only [Module.End.mul_apply, mult_apply, LinearMap.sum_apply, hasseDeriv_mul]
    have heq : (mult g1 * hasseDeriv j1) * (mult g2 * hasseDeriv j2) =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j1,
          (((x.2 + j2).choose x.2 : ℕ) : k) •
            (mult (g1 * hasseDeriv x.1 g2) * hasseDeriv (x.2 + j2)) := by
      calc (mult g1 * hasseDeriv j1) * (mult g2 * hasseDeriv j2)
          = mult g1 * ((hasseDeriv j1 * mult g2) * hasseDeriv j2) := by simp [mul_assoc]
        _ = mult g1 * ((∑ x ∈ Finset.HasAntidiagonal.antidiagonal j1,
              mult (hasseDeriv x.1 g2) * hasseDeriv x.2) * hasseDeriv j2) := by rw [hmid]
        _ = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j1,
              mult g1 * (mult (hasseDeriv x.1 g2) * (hasseDeriv x.2 * hasseDeriv j2)) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _; simp [mul_assoc]
        _ = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j1,
              (((x.2 + j2).choose x.2 : ℕ) : k) •
                (mult (g1 * hasseDeriv x.1 g2) * hasseDeriv (x.2 + j2)) := by
            apply Finset.sum_congr rfl
            intro x _
            have hcomp : (hasseDeriv x.2 : Module.End k k[X]) * hasseDeriv j2 =
                ((x.2 + j2).choose x.2 : ℕ) • hasseDeriv (x.2 + j2) :=
              hasseDeriv_comp x.2 j2
            rw [hcomp, ← mul_assoc, ← mult_mul, mul_smul_comm, ← Nat.cast_smul_eq_nsmul k]
    rw [heq]
    exact Submodule.sum_mem _ (fun x _ => Submodule.smul_mem _ _ (mem_diffOps_gen _ _))
  refine Submodule.span_induction (p := fun S _ => S * S2 ∈ diffOps k) ?_ ?_ ?_ ?_ h1
  · rintro _ ⟨j1, g1, rfl⟩
    refine Submodule.span_induction
      (p := fun T _ => (mult g1 * hasseDeriv j1) * T ∈ diffOps k) ?_ ?_ ?_ ?_ h2
    · rintro _ ⟨j2, g2, rfl⟩; exact hgen j1 j2 g1 g2
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

private lemma operators_le_diffOps {k : Type*} [Field k] (p r : ℕ) {T : Module.End k k[X]}
    (hT : T ∈ operators k p r) : T ∈ diffOps k := by
  let A : Subalgebra k (Module.End k k[X]) :=
    { carrier := (diffOps k : Set (Module.End k k[X]))
      add_mem' := Submodule.add_mem (diffOps k)
      zero_mem' := Submodule.zero_mem (diffOps k)
      one_mem' := by
        have : (1 : Module.End k k[X]) = mult 1 * hasseDeriv 0 := by
          rw [mult_one, hasseDeriv_zero, one_mul]; rfl
        rw [this]; exact mem_diffOps_gen 0 1
      mul_mem' := fun ha hb => diffOps_mul_mem ha hb
      algebraMap_mem' := fun c => by
        have : algebraMap k (Module.End k k[X]) c = mult (C c) * hasseDeriv 0 := by
          apply LinearMap.ext; intro h
          simp [Algebra.algebraMap_eq_smul_one, mult, C_mul']
        rw [this]; exact mem_diffOps_gen 0 (C c) }
  have hle : operators k p r ≤ A := by
    apply Algebra.adjoin_le
    intro S hS
    refine Submodule.span_mono ?_ hS.2
    rintro _ ⟨j, g, -, rfl⟩
    exact ⟨j, g, rfl⟩
  exact hle hT

private lemma operators_comm_signOp {k : Type*} [Field k] (p r : ℕ) {T : Module.End k k[X]}
    (hT : T ∈ operators k p r) : Commute (signOp k) T := by
  let A : Subalgebra k (Module.End k k[X]) :=
    { carrier := {S | Commute (signOp k) S}
      mul_mem' := fun ha hb => ha.mul_right hb
      one_mem' := Commute.one_right _
      add_mem' := fun ha hb => ha.add_right hb
      zero_mem' := Commute.zero_right _
      algebraMap_mem' := fun c => by
        show Commute (signOp k) (c • (1 : Module.End k k[X]))
        exact (Commute.one_right _).smul_right c }
  have hle : operators k p r ≤ A := by
    apply Algebra.adjoin_le
    intro S hS
    exact hS.1
  exact hle hT

private lemma exists_diffOp_sum {k : Type*} [Field k] {T : Module.End k k[X]}
    (hT : T ∈ diffOps k) :
    ∃ (m : ℕ) (g : ℕ → k[X]), T = ∑ j ∈ Finset.range m, mult (g j) * hasseDeriv j := by
  refine Submodule.span_induction
    (p := fun S _ => ∃ (m : ℕ) (g : ℕ → k[X]), S = ∑ j ∈ Finset.range m, mult (g j) * hasseDeriv j)
    ?_ ?_ ?_ ?_ hT
  · rintro _ ⟨j, g, rfl⟩
    refine ⟨j + 1, fun i => if i = j then g else 0, ?_⟩
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij, mult_zero]
    · intro hnot; simp at hnot
  · exact ⟨0, fun _ => 0, by simp⟩
  · rintro a b _ _ ⟨m1, g1, rfl⟩ ⟨m2, g2, rfl⟩
    let m := max m1 m2
    refine ⟨m, fun i => (if i < m1 then g1 i else 0) + (if i < m2 then g2 i else 0), ?_⟩
    have h1 : ∑ j ∈ Finset.range m1, mult (g1 j) * hasseDeriv j =
        ∑ j ∈ Finset.range m, mult (if j < m1 then g1 j else 0) * hasseDeriv j := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_left m1 m2))]
      · apply Finset.sum_congr rfl
        intro j hj; rw [if_pos (Finset.mem_range.mp hj)]
      · intro j _ hj; rw [if_neg (by simpa [Finset.mem_range] using hj), mult_zero, zero_mul]
    have h2 : ∑ j ∈ Finset.range m2, mult (g2 j) * hasseDeriv j =
        ∑ j ∈ Finset.range m, mult (if j < m2 then g2 j else 0) * hasseDeriv j := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_right m1 m2))]
      · apply Finset.sum_congr rfl
        intro j hj; rw [if_pos (Finset.mem_range.mp hj)]
      · intro j _ hj; rw [if_neg (by simpa [Finset.mem_range] using hj), mult_zero, zero_mul]
    rw [h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [mult_add, add_mul]
  · rintro c a _ ⟨m, g, rfl⟩
    refine ⟨m, fun i => c • g i, ?_⟩
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mult_smul, smul_mul_assoc]

private lemma diffOp_sum_eq_zero {k : Type*} [Field k] {m : ℕ} {g : ℕ → k[X]}
    (h0 : ∑ j ∈ Finset.range m, mult (g j) * hasseDeriv j = 0) :
    ∀ j < m, g j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hjm
    have hev := LinearMap.congr_fun h0 (X ^ j)
    simp only [LinearMap.sum_apply, LinearMap.zero_apply, Module.End.mul_apply,
      mult_apply] at hev
    rw [Finset.sum_eq_single j] at hev
    · have hd : hasseDeriv j (X ^ j : k[X]) = 1 := by
        rw [show (X ^ j : k[X]) = monomial j 1 by rw [← C_mul_X_pow_eq_monomial, C_1, one_mul],
          hasseDeriv_monomial]
        simp
      rw [hd, mul_one] at hev
      exact hev
    · intro i hi hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [ih i hlt (lt_trans hlt hjm), zero_mul]
      · have hdeg : (X ^ j : k[X]).natDegree < i := by simp [hgt]
        rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ hdeg, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hjm) hnot

private lemma mem_operators_gen {k : Type*} [Field k] {p r j : ℕ} (g : k[X])
    (hj : j < 2 * p ^ r) (hcomm : Commute (signOp k) (mult g * hasseDeriv j)) :
    mult g * hasseDeriv j ∈ operators k p r := by
  apply Algebra.subset_adjoin
  exact ⟨hcomm, Submodule.subset_span ⟨j, g, hj, rfl⟩⟩

theorem w_main : ∀ (k : Type*) [Field k] (p r : ℕ) [CharP k p], p.Prime →
    ∀ T : Module.End k k[X],
    (T ∈ operators k p r ∧ ∀ S ∈ operators k p r, Commute S T) ↔
      ∃ f : k[X], T = mult f ∧ ∀ a ∈ f.support, Nat.lcm 2 (p^(r+1)) ∣ a := by
  intro k _ p r _ hp T
  have h2pr_pos : 0 < 2 * p ^ r := mul_pos (by norm_num) (pow_pos hp.pos r)
  constructor
  · rintro ⟨hTmem, hTcomm⟩
    have hTdiff := operators_le_diffOps p r hTmem
    have hTsign := operators_comm_signOp p r hTmem
    obtain ⟨m, g, hTeq⟩ := exists_diffOp_sum hTdiff
    have hg_zero : ∀ j, 1 ≤ j → j < m → g j = 0 := by
      by_cases hp2 : p = 2
      · subst hp2
        have hXmem : mult (X : k[X]) ∈ operators k 2 r := by
          have h1 : mult (X : k[X]) = mult X * hasseDeriv 0 := by
            rw [hasseDeriv_zero]; exact (mul_one _).symm
          rw [h1]
          exact mem_operators_gen X h2pr_pos (commute_signOp_of_char_two _)
        have hcommX : T * mult X - mult X * T = 0 :=
          sub_eq_zero.mpr (hTcomm _ hXmem).symm
        have hsum : T * mult X - mult X * T =
            ∑ i ∈ Finset.range (m - 1), mult (g (i + 1)) * hasseDeriv i := by
          rw [hTeq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          have hstep : ∑ j ∈ Finset.range m,
              (mult (g j) * hasseDeriv j * mult X - mult X * (mult (g j) * hasseDeriv j)) =
              ∑ j ∈ Finset.range m,
                mult (g j) * (if j = 0 then 0 else hasseDeriv (j - 1)) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [mul_assoc (mult (g j)), ← mul_assoc (mult X), (mult_comm X (g j)).eq,
              mul_assoc (mult (g j)), ← mul_sub, hasseDeriv_comm_X]
          rw [hstep]
          rcases m with _ | m'
          · simp
          · rw [Finset.sum_range_succ', if_pos rfl, mul_zero, add_zero]
            simp
        rw [hsum] at hcommX
        intro j hj1 hjm
        have h1 := diffOp_sum_eq_zero hcommX (j - 1) (by omega)
        rwa [Nat.sub_add_cancel hj1] at h1
      · have htwo_ne : (2 : k) ≠ 0 := by
          intro h0
          have hpd : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp h0
          have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpd
          exact hp2 this
        have hX2mem : mult (X ^ 2 : k[X]) ∈ operators k p r := by
          have h1 : mult (X ^ 2 : k[X]) = mult (X ^ 2) * hasseDeriv 0 := by
            rw [hasseDeriv_zero]; exact (mul_one _).symm
          rw [h1]
          apply mem_operators_gen (X ^ 2) h2pr_pos
          rw [← h1, commute_signOp_mult_iff]
          simp [signOp]
        have hcommX2 : T * mult (X ^ 2) - mult (X ^ 2) * T = 0 :=
          sub_eq_zero.mpr (hTcomm _ hX2mem).symm
        by_contra hne
        push Not at hne
        classical
        let S : Finset ℕ := (Finset.range m).filter (fun j => 1 ≤ j ∧ g j ≠ 0)
        have hSne : S.Nonempty := by
          obtain ⟨j, hj1, hjm, hgj⟩ := hne
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, hj1, hgj⟩⟩
        let j0 : ℕ := S.max' hSne
        have hj0_mem : j0 ∈ S := Finset.max'_mem S hSne
        have hj0_1 : 1 ≤ j0 := (Finset.mem_filter.mp hj0_mem).2.1
        have hj0_m : j0 < m := Finset.mem_range.mp (Finset.mem_filter.mp hj0_mem).1
        have hj0_ne : g j0 ≠ 0 := (Finset.mem_filter.mp hj0_mem).2.2
        have hgt_zero : ∀ j, j0 < j → j < m → g j = 0 := by
          intro j hgt hjm
          by_contra hgj
          have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, by omega, hgj⟩
          have hle : j ≤ j0 := Finset.le_max' S j hmem
          omega
        have hTtrunc : T = ∑ j ∈ Finset.range (j0 + 1), mult (g j) * hasseDeriv j := by
          rw [hTeq]
          symm
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro j hj hnot
          have hjm : j < m := Finset.mem_range.mp hj
          have hgt : j0 < j := by
            simp only [Finset.mem_range, not_lt] at hnot
            omega
          rw [hgt_zero j hgt hjm, mult_zero, zero_mul]
        have hsum : T * mult (X ^ 2) - mult (X ^ 2) * T =
            ∑ i ∈ Finset.range j0,
              mult (g (i + 1) * (2 * X) + if i + 2 ≤ j0 then g (i + 2) else 0) * hasseDeriv i := by
          rw [hTtrunc, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          have hstep : ∑ j ∈ Finset.range (j0 + 1),
              (mult (g j) * hasseDeriv j * mult (X ^ 2) -
                mult (X ^ 2) * (mult (g j) * hasseDeriv j)) =
              ∑ j ∈ Finset.range (j0 + 1),
                mult (g j) * (if j = 0 then 0
                  else if j = 1 then mult (2 * X) * hasseDeriv 0
                  else mult (2 * X) * hasseDeriv (j - 1) + hasseDeriv (j - 2)) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [mul_assoc (mult (g j)), ← mul_assoc (mult (X ^ 2)), (mult_comm (X ^ 2) (g j)).eq,
              mul_assoc (mult (g j)), ← mul_sub, hasseDeriv_comm_X_sq]
          rw [hstep, Finset.sum_range_succ', if_pos rfl, mul_zero, add_zero]
          have hpart1 : ∑ i ∈ Finset.range j0,
              mult (g (i + 1)) * (if i + 1 = 0 then 0
                else if i + 1 = 1 then mult (2 * X) * hasseDeriv 0
                else mult (2 * X) * hasseDeriv (i + 1 - 1) + hasseDeriv (i + 1 - 2)) =
              (∑ i ∈ Finset.range j0, mult (g (i + 1) * (2 * X)) * hasseDeriv i) +
              (∑ i ∈ Finset.range j0,
                if i = 0 then 0 else mult (g (i + 1)) * hasseDeriv (i - 1)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            rcases i with _ | i
            · simp [mult_mul, mul_assoc]
            · simp [mult_mul, mul_assoc, mul_add]
          rw [hpart1]
          have hpart2 : ∑ i ∈ Finset.range j0,
              (if i = 0 then 0 else mult (g (i + 1)) * hasseDeriv (i - 1)) =
              ∑ i ∈ Finset.range j0,
                mult (if i + 2 ≤ j0 then g (i + 2) else 0) * hasseDeriv i := by
            rcases j0 with _ | j0'
            · omega
            · rw [Finset.sum_range_succ', if_pos rfl, add_zero]
              rw [Finset.sum_range_succ]
              have hlast : ¬ (j0' + 2 ≤ j0' + 1) := by omega
              rw [if_neg hlast, mult_zero, zero_mul, add_zero]
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                Nat.add_sub_cancel]
              apply Finset.sum_congr rfl
              intro i hi
              have hilt : i < j0' := Finset.mem_range.mp hi
              rw [if_pos (by omega)]
          rw [hpart2, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [mult_add, add_mul]
        rw [hsum] at hcommX2
        have htop := diffOp_sum_eq_zero hcommX2 (j0 - 1) (by omega)
        have h1 : j0 - 1 + 1 = j0 := by omega
        have h2 : ¬ (j0 - 1 + 2 ≤ j0) := by omega
        rw [h1, if_neg h2, add_zero] at htop
        have h2X_ne : (2 * X : k[X]) ≠ 0 := by
          intro h0
          have hc := congrArg (fun q : k[X] => q.coeff 1) h0
          simp at hc
          exact htwo_ne hc
        rcases mul_eq_zero.mp htop with hgj0 | h2X0
        · exact hj0_ne hgj0
        · exact h2X_ne h2X0
    let f : k[X] := if 0 < m then g 0 else 0
    have hTmult : T = mult f := by
      rw [hTeq]
      rcases m with _ | m'
      · simp [f, mult_zero]
      · simp only [f, Nat.succ_pos, ↓reduceIte]
        rw [Finset.sum_eq_single 0]
        · rw [hasseDeriv_zero]; exact mul_one _
        · intro j hj hj0
          have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
          rw [hg_zero j hj1 (Finset.mem_range.mp hj), mult_zero, zero_mul]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m')) hnot
    refine ⟨f, hTmult, ?_⟩
    have hhd : ∀ i ≤ r, hasseDeriv (p ^ i) f = 0 := by
      intro i hir
      have hlt : p ^ i < 2 * p ^ r := by
        have hle : p ^ i ≤ p ^ r := Nat.pow_le_pow_right hp.pos hir
        have hpos : 0 < p ^ r := pow_pos hp.pos r
        omega
      by_cases hev : Even (p ^ i)
      · have hSmem : (hasseDeriv (p ^ i) : Module.End k k[X]) ∈ operators k p r := by
          have h1 : (hasseDeriv (p ^ i) : Module.End k k[X]) = mult 1 * hasseDeriv (p ^ i) := by
            rw [mult_one, one_mul]
          rw [h1]
          exact mem_operators_gen 1 hlt (by rw [← h1]; exact commute_signOp_hasseDeriv_of_even hev)
        have hcomm := LinearMap.congr_fun (hTcomm _ hSmem) 1
        rw [hTmult] at hcomm
        simp only [Module.End.mul_apply, mult_apply, mul_one] at hcomm
        rw [hasseDeriv_apply_one (k := p ^ i) (pow_pos hp.pos i), mul_zero] at hcomm
        exact hcomm
      · have hodd : Odd (p ^ i) := Nat.not_even_iff_odd.mp hev
        have hSmem : mult X * (hasseDeriv (p ^ i) : Module.End k k[X]) ∈ operators k p r :=
          mem_operators_gen X hlt (commute_signOp_X_hasseDeriv_of_odd hodd)
        have hcomm := LinearMap.congr_fun (hTcomm _ hSmem) 1
        rw [hTmult] at hcomm
        simp only [Module.End.mul_apply, mult_apply, mul_one] at hcomm
        rw [hasseDeriv_apply_one (k := p ^ i) (pow_pos hp.pos i), mul_zero, mul_zero] at hcomm
        exact (mul_eq_zero.mp hcomm).resolve_left X_ne_zero
    intro a ha
    have hpow_dvd : p ^ (r + 1) ∣ a := by
      have hind : ∀ t ≤ r + 1, p ^ t ∣ a := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro htr
          have hdvd_t : p ^ t ∣ a := ih (by omega)
          have hhd_t := hhd t (by omega)
          by_cases ha0 : a < p ^ t
          · have haeq : a = 0 := by
              rcases Nat.eq_zero_or_pos a with rfl | hapos
              · rfl
              · exact absurd (Nat.le_of_dvd hapos hdvd_t) (not_le.mpr ha0)
            rw [haeq]; exact dvd_zero _
          · push Not at ha0
            have hc := congrArg (fun q : k[X] => q.coeff (a - p ^ t)) hhd_t
            rw [hasseDeriv_coeff, Nat.sub_add_cancel ha0, coeff_zero] at hc
            have hfa : f.coeff a ≠ 0 := mem_support_iff.mp ha
            have hch : (a.choose (p ^ t) : k) = 0 := (mul_eq_zero.mp hc).resolve_right hfa
            exact dvd_succ_of_choose_prime_pow_eq_zero hp hdvd_t hch
      exact hind (r + 1) le_rfl
    have htwo_dvd : 2 ∣ a := by
      by_cases hp2 : p = 2
      · subst hp2
        exact dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero r)) hpow_dvd
      · have htwo_ne : (2 : k) ≠ 0 := by
          intro h0
          have hpd : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp h0
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpd)
        rw [hTmult, commute_signOp_mult_iff] at hTsign
        have hc := congrArg (fun q : k[X] => q.coeff a) hTsign
        rw [signOp_coeff] at hc
        by_contra hnot2
        have hodd : Odd a := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
        rw [hodd.neg_one_pow, neg_one_mul] at hc
        have hfa : f.coeff a ≠ 0 := mem_support_iff.mp ha
        have h2f : (2 : k) * f.coeff a = 0 := by
          rw [two_mul]
          exact eq_of_sub_eq_zero (by rw [sub_zero]; linear_combination -hc)
        exact (mul_eq_zero.mp h2f).elim htwo_ne hfa
    exact Nat.lcm_dvd htwo_dvd hpow_dvd
  · rintro ⟨f, rfl, hsupp⟩
    have h2 : ∀ a ∈ f.support, 2 ∣ a := fun a ha => dvd_trans (Nat.dvd_lcm_left _ _) (hsupp a ha)
    have hpr : ∀ a ∈ f.support, p ^ (r + 1) ∣ a :=
      fun a ha => dvd_trans (Nat.dvd_lcm_right _ _) (hsupp a ha)
    have hsign_f : signOp k f = f := by
      ext a
      rw [signOp_coeff]
      by_cases ha : a ∈ f.support
      · have hev : Even a := even_iff_two_dvd.mpr (h2 a ha)
        rw [hev.neg_one_pow, one_mul]
      · rw [mem_support_iff, not_not] at ha
        rw [ha, mul_zero]
    have hmem : mult f ∈ operators k p r := by
      have h1 : mult f = mult f * hasseDeriv 0 := by
        rw [hasseDeriv_zero]; exact (mul_one _).symm
      rw [h1]
      exact mem_operators_gen f h2pr_pos
        (by rw [← h1, commute_signOp_mult_iff]; exact hsign_f)
    refine ⟨hmem, ?_⟩
    let C : Subalgebra k (Module.End k k[X]) :=
      { carrier := {S | Commute S (mult f)}
        mul_mem' := fun ha hb => ha.mul_left hb
        one_mem' := Commute.one_left _
        add_mem' := fun ha hb => ha.add_left hb
        zero_mem' := Commute.zero_left _
        algebraMap_mem' := fun c => by
          show Commute (c • (1 : Module.End k k[X])) (mult f)
          exact (Commute.one_left _).smul_left c }
    have hle : operators k p r ≤ C := by
      apply Algebra.adjoin_le
      intro S hS
      refine Submodule.span_induction
        (p := fun U _ => Commute U (mult f)) ?_ ?_ ?_ ?_ hS.2
      · rintro _ ⟨j, g, hj, rfl⟩
        have hjlt : j < p ^ (r + 1) := by
          have hp2 : 2 ≤ p := hp.two_le
          have hmul : 2 * p ^ r ≤ p * p ^ r := Nat.mul_le_mul_right (p ^ r) hp2
          rw [pow_succ']
          omega
        exact (mult_comm g f).mul_left (commute_hasseDeriv_mult_of_dvd hp hpr hjlt)
      · exact Commute.zero_left _
      · intro a b _ _ ha hb; exact ha.add_left hb
      · intro c a _ ha; exact ha.smul_left c
    exact fun S hS => hle hS

end OMA.S_mo_403943

theorem OMA.solution : type_of% @OMA.S_mo_403943.main := OMA.S_mo_403943.w_main
