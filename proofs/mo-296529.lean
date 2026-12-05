import OMAStatements.S_mo_296529
import Mathlib

/-!
# Algebraic equation for the mod-2 Hecke `T_3` jump-number series

Proves `OMA.S_mo_296529.main`: `(J + J ^ 2) ^ 3 * (1 + X ^ 4) = X ^ 3` in `(ZMod 2)⟦X⟧`.

Setting `K = ∑_{b ∈ B} X^b`, where `B` consists of natural numbers whose base-4 digits are in
`{0, 1}`:
1. Over `ZMod 2`, squaring acts as the Frobenius endomorphism on power series:
   `coeff n (f ^ 2) = coeff (n / 2) f` for even `n` and `0` for odd `n`.
2. Splitting `b ∈ B` by its base-4 least significant digit gives `K = (1 + X) * K ^ 4`, hence
   `(1 + X) * K ^ 3 = 1` (since `K ≠ 0`) and `(1 + X ^ 4) * (K ^ 4) ^ 3 = 1`.
3. Splitting `S` into even elements `2 * S` and odd elements `1 + 4 * B` gives
   `J + J ^ 2 = X * K ^ 4`, whence `(J + J ^ 2) ^ 3 * (1 + X ^ 4) = X ^ 3`.
-/

open OMA.S_mo_296529

namespace OMA.P_mo_296529

open Classical

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

private lemma pow_add_pow_sq (u v : PowerSeries (ZMod 2)) : (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
  have htwo : ∀ w : PowerSeries (ZMod 2), w + w = 0 := fun w => by
    ext k
    simp [zmod2_add_self]
  calc
    (u + v) ^ 2 = u ^ 2 + (u * v + u * v) + v ^ 2 := by ring
    _ = u ^ 2 + 0 + v ^ 2 := by rw [htwo (u * v)]
    _ = u ^ 2 + v ^ 2 := by rw [add_zero]

private lemma one_add_X_pow_four :
    (1 + PowerSeries.X : PowerSeries (ZMod 2)) ^ 4 = 1 + PowerSeries.X ^ 4 := by
  calc
    (1 + PowerSeries.X : PowerSeries (ZMod 2)) ^ 4
        = ((1 + PowerSeries.X : PowerSeries (ZMod 2)) ^ 2) ^ 2 := by ring
    _ = (1 ^ 2 + PowerSeries.X ^ 2) ^ 2 := by rw [pow_add_pow_sq]
    _ = (1 ^ 2) ^ 2 + (PowerSeries.X ^ 2) ^ 2 := by rw [pow_add_pow_sq]
    _ = 1 + PowerSeries.X ^ 4 := by ring

private lemma coeff_sq (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 2) = if n % 2 = 0 then PowerSeries.coeff (n / 2) f else 0 := by
  rw [sq, PowerSeries.coeff_mul]
  let AD := Finset.HasAntidiagonal.antidiagonal n
  let g : ℕ × ℕ → ZMod 2 := fun p => PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f
  change ∑ p ∈ AD, g p = _
  have hpart :
      ∑ p ∈ AD, g p =
        (∑ p ∈ AD.filter (fun p => p.1 = p.2), g p) +
        (∑ p ∈ AD.filter (fun p => p.1 ≠ p.2), g p) := by
    rw [← Finset.sum_filter_add_sum_filter_not AD (fun p => p.1 = p.2)]
  have hne :
      ∑ p ∈ AD.filter (fun p => p.1 ≠ p.2), g p = 0 := by
    let s := AD.filter (fun p => p.1 ≠ p.2)
    let slt := AD.filter (fun p => p.1 < p.2)
    let sgt := AD.filter (fun p => p.2 < p.1)
    have hsplit : ∑ p ∈ s, g p = (∑ p ∈ slt, g p) + ∑ p ∈ sgt, g p := by
      have hunion : s = slt ∪ sgt := by
        ext p
        simp only [s, slt, sgt, Finset.mem_union, Finset.mem_filter]
        by_cases hp : p ∈ AD
        · simp [hp]
        · simp [hp]
      have hdisj : Disjoint slt sgt := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [slt, sgt, Finset.mem_filter] at hp1 hp2
        omega
      rw [hunion, Finset.sum_union hdisj]
    have hswap : ∑ p ∈ slt, g p = ∑ p ∈ sgt, g p := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [slt, sgt, AD, Finset.mem_filter,
          Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
        exact ⟨by omega, hp.2⟩
      · intro p1 _ p2 _ h
        ext <;> simp_all
      · intro q hq
        refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [slt, sgt, AD, Finset.mem_filter,
          Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
        exact ⟨by omega, hq.2⟩
      · intro p _
        simp [g, mul_comm]
    rw [hsplit, hswap]
    clear hsplit hswap
    induction sgt using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      have hz : ∀ x : ZMod 2, x + x = 0 := zmod2_add_self
      calc
        (g a + ∑ x ∈ t, g x) + (g a + ∑ x ∈ t, g x)
            = (g a + g a) + ((∑ x ∈ t, g x) + (∑ x ∈ t, g x)) := by ring
        _ = 0 + 0 := by rw [hz (g a), ih]
        _ = 0 := zero_add 0
  rw [hpart, hne, add_zero]
  by_cases hn : n % 2 = 0
  · rw [if_pos hn]
    have heq : AD.filter (fun p => p.1 = p.2) = {(n / 2, n / 2)} := by
      ext p
      simp only [AD, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_singleton, Prod.ext_iff]
      omega
    rw [heq, Finset.sum_singleton]
    simp [g, zmod2_mul_self]
  · rw [if_neg hn]
    have heq : AD.filter (fun p => p.1 = p.2) = ∅ := by
      ext p
      simp only [AD, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.notMem_empty, iff_false]
      omega
    rw [heq, Finset.sum_empty]

private lemma coeff_pow_four (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 4) = if n % 4 = 0 then PowerSeries.coeff (n / 4) f else 0 := by
  have h4 : f ^ 4 = (f ^ 2) ^ 2 := by ring
  rw [h4, coeff_sq, coeff_sq]
  by_cases h2 : n % 2 = 0
  · rw [if_pos h2]
    by_cases h4m : n % 4 = 0
    · have hm2 : (n / 2) % 2 = 0 := by omega
      rw [if_pos hm2, if_pos h4m]
      have hdiv : (n / 2) / 2 = n / 4 := by omega
      rw [hdiv]
    · have hm2 : (n / 2) % 2 ≠ 0 := by omega
      rw [if_neg hm2, if_neg h4m]
  · have h4m : n % 4 ≠ 0 := by omega
    rw [if_neg h2, if_neg h4m]

private lemma coeff_zero_X_mul (F : PowerSeries (ZMod 2)) :
    PowerSeries.coeff 0 (PowerSeries.X * F) = 0 := by
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (0, 0)]
  · rw [PowerSeries.coeff_X]
    simp
  · intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    exfalso
    apply hne
    ext <;> omega
  · intro hmem
    exfalso
    apply hmem
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    rfl

private lemma coeff_succ_X_mul (F : PowerSeries (ZMod 2)) (m : ℕ) :
    PowerSeries.coeff (m + 1) (PowerSeries.X * F) = PowerSeries.coeff m F := by
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (1, m)]
  · rw [PowerSeries.coeff_X]
    simp
  · intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hp1 : p.1 ≠ 1 := by
      intro h1
      apply hne
      ext
      · exact h1
      · omega
    rw [PowerSeries.coeff_X, if_neg hp1, zero_mul]
  · intro hmem
    exfalso
    apply hmem
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    omega

private lemma mem_B_iff (n : ℕ) : n ∈ B ↔ n % 4 ≤ 1 ∧ n / 4 ∈ B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [B]
  · have hdig : Nat.digits 4 n = (n % 4) :: Nat.digits 4 (n / 4) :=
      Nat.digits_def' (by decide : 1 < 4) hn
    simp only [B, Set.mem_ofPred_eq, hdig, List.mem_cons, forall_eq_or_imp]

private noncomputable def K : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if n ∈ B then 1 else 0

private lemma coeff_K (m : ℕ) : PowerSeries.coeff m K = if m ∈ B then 1 else 0 := by
  rw [K, PowerSeries.coeff_mk]

private lemma coeff_J (m : ℕ) : PowerSeries.coeff m J = if m ∈ S then 1 else 0 := by
  rw [J, PowerSeries.coeff_mk]

private lemma K_eq : K = (1 + PowerSeries.X) * K ^ 4 := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_K, coeff_pow_four]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [coeff_zero_X_mul, add_zero, coeff_K]
    have h0B : (0 : ℕ) ∈ B := by simp [B]
    simp [h0B]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [coeff_succ_X_mul, coeff_pow_four, coeff_K, coeff_K]
    have hmem := mem_B_iff (m + 1)
    rcases Nat.lt_trichotomy ((m + 1) % 4) 1 with hmod0 | hmod1 | hmod2
    · have hm4 : (m + 1) % 4 = 0 := by omega
      have hm4' : ¬ m % 4 = 0 := by omega
      rw [if_pos hm4, if_neg hm4', add_zero]
      have hb : m + 1 ∈ B ↔ (m + 1) / 4 ∈ B := by
        rw [hmem]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      by_cases hq : (m + 1) / 4 ∈ B
      · rw [if_pos (hb.mpr hq), if_pos hq]
      · rw [if_neg (mt hb.mp hq), if_neg hq]
    · have hm4 : ¬ (m + 1) % 4 = 0 := by omega
      have hm4' : m % 4 = 0 := by omega
      have hdiv : m / 4 = (m + 1) / 4 := by omega
      rw [if_neg hm4, if_pos hm4', zero_add, hdiv]
      have hb : m + 1 ∈ B ↔ (m + 1) / 4 ∈ B := by
        rw [hmem]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      by_cases hq : (m + 1) / 4 ∈ B
      · rw [if_pos (hb.mpr hq), if_pos hq]
      · rw [if_neg (mt hb.mp hq), if_neg hq]
    · have hm4 : ¬ (m + 1) % 4 = 0 := by omega
      have hm4' : ¬ m % 4 = 0 := by omega
      have hb : m + 1 ∉ B := by
        rw [hmem]
        omega
      rw [if_neg hm4, if_neg hm4', if_neg hb, add_zero]

private lemma one_add_X4_mul_K4_cube :
    (1 + PowerSeries.X ^ 4) * (K ^ 4) ^ 3 = 1 := by
  have hKne : K ≠ 0 := by
    intro h0
    have h00 : PowerSeries.coeff 0 K = 0 := by rw [h0]; simp
    have h01 : PowerSeries.coeff 0 K = 1 := by
      have : (0 : ℕ) ∈ B := by simp [B]
      rw [coeff_K, if_pos this]
    rw [h01] at h00
    exact one_ne_zero h00
  have hmul : K * 1 = K * ((1 + PowerSeries.X) * K ^ 3) := by
    rw [mul_one]
    calc
      K = (1 + PowerSeries.X) * K ^ 4 := K_eq
      _ = K * ((1 + PowerSeries.X) * K ^ 3) := by ring
  have hinv : 1 = (1 + PowerSeries.X) * K ^ 3 := mul_left_cancel₀ hKne hmul
  have h4 := congr_arg (· ^ 4) hinv
  have hlhs : (1 : PowerSeries (ZMod 2)) ^ 4 = 1 := one_pow 4
  have hrhs : ((1 + PowerSeries.X : PowerSeries (ZMod 2)) * K ^ 3) ^ 4 =
      (1 + PowerSeries.X ^ 4) * (K ^ 4) ^ 3 := by
    rw [mul_pow, one_add_X_pow_four]
    ring
  rw [hlhs, hrhs] at h4
  exact h4.symm

private lemma mul_two_mem_S_iff (m : ℕ) : 2 * m ∈ S ↔ m ∈ S := by
  constructor
  · rintro (h0 | ⟨a, b, hb, hm⟩)
    · left; omega
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · exfalso; omega
      · right
        obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
        refine ⟨a', b, hb, ?_⟩
        rw [pow_succ', mul_assoc] at hm
        exact Nat.mul_left_cancel (by decide : 0 < 2) hm
  · rintro (rfl | ⟨a, b, hb, rfl⟩)
    · left; rfl
    · right
      refine ⟨a + 1, b, hb, ?_⟩
      rw [pow_succ']
      ring

private lemma succ_even_mem_S_iff (m : ℕ) (hm : m % 2 = 0) :
    m + 1 ∈ S ↔ m % 4 = 0 ∧ m / 4 ∈ B := by
  constructor
  · rintro (h0 | ⟨a, b, hb, heq⟩)
    · exfalso; omega
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp only [pow_zero, one_mul] at heq
        have hm4b : m = 4 * b := by omega
        subst hm4b
        refine ⟨by omega, ?_⟩
        simpa using hb
      · have h2dvd : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
        rcases h2dvd with ⟨k, hk⟩
        rw [hk, mul_assoc] at heq
        exfalso
        omega
  · rintro ⟨hm4, hdivB⟩
    right
    refine ⟨0, m / 4, hdivB, ?_⟩
    simp only [pow_zero, one_mul]
    omega

private lemma J_add_sq : J + J ^ 2 = PowerSeries.X * K ^ 4 := by
  ext n
  rw [map_add, coeff_J, coeff_sq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [coeff_zero_X_mul, coeff_J]
    by_cases h0 : (0 : ℕ) ∈ S
    · rw [if_pos h0, if_pos (by decide : (0 : ℕ) % 2 = 0)]
      exact zmod2_add_self 1
    · rw [if_neg h0, if_pos (by decide : (0 : ℕ) % 2 = 0), add_zero]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [coeff_succ_X_mul, coeff_pow_four, coeff_K]
    by_cases hm2 : (m + 1) % 2 = 0
    · rw [if_pos hm2, coeff_J]
      have hm4 : ¬ m % 4 = 0 := by omega
      rw [if_neg hm4]
      have heq : m + 1 = 2 * ((m + 1) / 2) := by omega
      have hiff : m + 1 ∈ S ↔ (m + 1) / 2 ∈ S := by
        conv_lhs => rw [heq]
        exact mul_two_mem_S_iff ((m + 1) / 2)
      by_cases hmem : (m + 1) / 2 ∈ S
      · rw [if_pos (hiff.mpr hmem), if_pos hmem]
        exact zmod2_add_self 1
      · rw [if_neg (mt hiff.mp hmem), if_neg hmem, add_zero]
    · rw [if_neg hm2, add_zero]
      have hm_even : m % 2 = 0 := by omega
      have hiff := succ_even_mem_S_iff m hm_even
      by_cases hm4 : m % 4 = 0
      · rw [if_pos hm4]
        have hiff' : m + 1 ∈ S ↔ m / 4 ∈ B := by
          rw [hiff]
          exact ⟨fun h => h.2, fun h => ⟨hm4, h⟩⟩
        by_cases hb : m / 4 ∈ B
        · rw [if_pos (hiff'.mpr hb), if_pos hb]
        · rw [if_neg (mt hiff'.mp hb), if_neg hb]
      · rw [if_neg hm4]
        have hno : m + 1 ∉ S := by
          rw [hiff]
          exact fun h => hm4 h.1
        rw [if_neg hno]

end OMA.P_mo_296529

open OMA.S_mo_296529 OMA.P_mo_296529 in
theorem OMA.solution : type_of% @OMA.S_mo_296529.main := by
  rw [J_add_sq]
  calc
    (PowerSeries.X * K ^ 4) ^ 3 * (1 + PowerSeries.X ^ 4)
        = PowerSeries.X ^ 3 * ((1 + PowerSeries.X ^ 4) * (K ^ 4) ^ 3) := by ring
    _ = PowerSeries.X ^ 3 * 1 := by rw [one_add_X4_mul_K4_cube]
    _ = PowerSeries.X ^ 3 := mul_one _
