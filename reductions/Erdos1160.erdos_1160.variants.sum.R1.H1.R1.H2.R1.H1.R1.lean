import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reduction Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1 of step Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1

/-!
Reduce the large-deficit sum bound on R1 to three standard pieces:
* H1 is the sharp quadratic-error upper bound on 2-groups (word for word R1.H2.R1.H2,
  already proved via R1.H2.R1.H2.R2).
* H2 is Higman's lower bound on 2-groups (word for word R3.H1.R1.H1.R1.H3,
  already proved directly).
* H3 is the prescribed-Sylow upper bound using elementary presentations for odd Sylow
  subgroups (word for word R3.H1.R2.H2).

The 2-group comparison helper adapts R3.H1.R2.H1.R1 (by @TheLittleOne1234) and the odd
Sylow cubic bound adapts R3.H1.R2 (by @michelzerasafadaum-gif). Comparing each summand
n = 2^a * q < 2^m with a < m - r against g(2^(m - 1)) saves a full cubic (m - 1 - a)^3
at the 162nd power (using 2^11 <= 3^7), which absorbs the 4 * 2^m sum-length factor and
the quadratic overheads for r = 24*C + 1458*E + 726.
-/

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1

/-- Upper bound for 2-groups with quadratic error (same statement as R1.H2.R1.H2). -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, g (2 ^ m) ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3)

/-- Higman's lower bound for 2-groups (same statement as R3.H1.R1.H1.R1.H3). -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → 2 ^ (2 * m ^ 3) ≤ g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2)

/-- Prescribed-Sylow bound with elementary presentation codebooks for odd Sylow subgroups
(same statement as R3.H1.R2.H2). -/
def H3 : Prop :=
  ∃ E : ℕ, ∀ a q m : ℕ, Odd q → 2 ^ a * q < 2 ^ m →
    g (2 ^ a * q) ≤ 2 ^ (E * (m + 1) ^ 2) * g (2 ^ a) *
      ∏ p ∈ q.primeFactors, p ^ ((q.factorization p).choose 2 + (q.factorization p).choose 3)

theorem upper_all (h1 : H1) : ∃ K : ℕ, ∀ a : ℕ, g (2 ^ a) ^ 27 ≤ 2 ^ (2 * a ^ 3 + K) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp h1
  refine ⟨∑ a ∈ range A, g (2 ^ a) ^ 27, fun a => ?_⟩
  by_cases ha : A ≤ a
  · calc g (2 ^ a) ^ 27 ≤ g (2 ^ a) ^ 27 * 2 ^ (9 * a ^ 2) :=
          Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      _ ≤ 2 ^ (2 * a ^ 3) := hA a ha
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  · have hmem : a ∈ range A := mem_range.mpr (by omega)
    calc g (2 ^ a) ^ 27 ≤ ∑ a ∈ range A, g (2 ^ a) ^ 27 :=
          single_le_sum (f := fun a => g (2 ^ a) ^ 27) (fun _ _ => Nat.zero_le _) hmem
      _ ≤ 2 ^ (∑ a ∈ range A, g (2 ^ a) ^ 27) := Nat.lt_two_pow_self.le
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)

theorem relative_cubic (h1 : H1) (h2 : H2) :
    ∃ C : ℕ, ∀ a m : ℕ, 3 ≤ m → a ≤ m →
      2 ^ (2 * m ^ 3) * g (2 ^ a) ^ 27 ≤ g (2 ^ m) ^ 27 * 2 ^ (2 * a ^ 3 + C * (m + 1) ^ 2) := by
  obtain ⟨K, hK⟩ := upper_all h1
  refine ⟨12 + K, fun a m hm _ => ?_⟩
  calc 2 ^ (2 * m ^ 3) * g (2 ^ a) ^ 27
      ≤ (g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2)) * 2 ^ (2 * a ^ 3 + K) :=
        Nat.mul_le_mul (h2 m hm) (hK a)
    _ = g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2 + (2 * a ^ 3 + K)) := by rw [Nat.mul_assoc, ← pow_add]
    _ ≤ g (2 ^ m) ^ 27 * 2 ^ (2 * a ^ 3 + (12 + K) * (m + 1) ^ 2) := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_right (by decide)
        nlinarith only [Nat.zero_le m, Nat.zero_le K]

theorem choose_arith (n : ℕ) : 6 * (n.choose 2 + n.choose 3) + n = n ^ 3 := by
  have h2 : ∀ m : ℕ, 2 * m.choose 2 + m = m ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      nlinarith
  induction n with
  | zero => simp
  | succ m ih =>
    have := h2 m
    rw [Nat.choose_succ_succ m 2, Nat.choose_succ_succ m 1, Nat.choose_one_right]
    nlinarith

theorem odd_prime_code_bound {p a r : ℕ}
    (prime : p.Prime) (hp3 : 3 ≤ p) (hr : p ^ a ≤ 2 ^ r) :
    (p ^ (a.choose 2 + a.choose 3)) ^ 162 ≤ (p ^ a) ^ (11 * r ^ 2) := by
  have hx : 11 * a ≤ 7 * r := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc (2 : ℕ) ^ (11 * a) = (2 ^ 11) ^ a := pow_mul ..
      _ ≤ (p ^ 7) ^ a := Nat.pow_le_pow_left
          ((by decide : 2 ^ 11 ≤ 3 ^ 7).trans (Nat.pow_le_pow_left hp3 7)) _
      _ = (p ^ a) ^ 7 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (2 ^ r) ^ 7 := Nat.pow_le_pow_left hr _
      _ = 2 ^ (7 * r) := by rw [← pow_mul, Nat.mul_comm]
  have hs : 27 * a ^ 2 ≤ 11 * r ^ 2 := by
    nlinarith only [Nat.pow_le_pow_left hx 2, Nat.zero_le (r ^ 2)]
  have hb : (p ^ (a.choose 2 + a.choose 3)) ^ 6 ≤ p ^ (a ^ 3) := by
    rw [← pow_mul, Nat.mul_comm, ← choose_arith]
    exact Nat.pow_le_pow_right prime.pos (Nat.le_add_right _ _)
  calc (p ^ (a.choose 2 + a.choose 3)) ^ 162
      = ((p ^ (a.choose 2 + a.choose 3)) ^ 6) ^ 27 := pow_mul _ 6 27
    _ ≤ (p ^ (a ^ 3)) ^ 27 := Nat.pow_le_pow_left hb _
    _ = (p ^ a) ^ (27 * a ^ 2) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (Nat.pow_pos prime.pos) hs

theorem odd_sylow_product_bound
    {q r : ℕ} (ho : Odd q) (hq : q < 2 ^ r) :
    (∏ p ∈ q.primeFactors,
      (p ^ ((q.factorization p).choose 2 + (q.factorization p).choose 3))) ^ 162 ≤
      2 ^ (11 * r ^ 3) := by
  classical
  have hn : 0 < q := by obtain ⟨u, hu⟩ := ho; omega
  have hlocal (p : ℕ) (hp : p ∈ q.primeFactors) :
      (p ^ ((q.factorization p).choose 2 + (q.factorization p).choose 3)) ^ 162 ≤
        (p ^ q.factorization p) ^ (11 * r ^ 2) := by
    let a := q.factorization p
    have prime := Nat.prime_of_mem_primeFactors hp
    have hp3 : 3 ≤ p := by
      have hn2 : p ≠ 2 := fun h => ho.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
      have := prime.two_le
      omega
    have hr : p ^ a ≤ 2 ^ r := (Nat.le_of_dvd hn (Nat.ordProj_dvd q p)).trans hq.le
    exact odd_prime_code_bound prime hp3 hr
  calc _ = ∏ p ∈ q.primeFactors,
          (p ^ ((q.factorization p).choose 2 + (q.factorization p).choose 3)) ^ 162 :=
        (Finset.prod_pow ..).symm
    _ ≤ ∏ p ∈ q.primeFactors, (p ^ q.factorization p) ^ (11 * r ^ 2) :=
        Finset.prod_le_prod' hlocal
    _ = q ^ (11 * r ^ 2) := by
        have he : (∏ p ∈ q.primeFactors, p ^ q.factorization p) = q :=
          Nat.prod_factorization_pow_eq_self hn.ne'
        rw [Finset.prod_pow, he]
    _ ≤ (2 ^ r) ^ (11 * r ^ 2) := Nat.pow_le_pow_left hq.le _
    _ = _ := by rw [← pow_mul]; congr 1; ring

theorem large_deficit_budget_shift {a s C E : ℕ} (hs : 24 * C + 1458 * E + 726 ≤ s) :
    12 * a ^ 3 + 11 * (s + 1) ^ 3 + 6 * C * (a + s + 1) ^ 2 +
      162 * (a + s + 3) + 162 * E * (a + s + 2) ^ 2 ≤ 12 * (a + s) ^ 3 := by
  have hm : 1 ≤ a + s := by omega
  have hs1 : 1 ≤ s := by omega
  have h1 : (a + s + 1) ^ 2 ≤ 4 * (a + s) ^ 2 := by nlinarith
  have h2 : (a + s + 2) ^ 2 ≤ 9 * (a + s) ^ 2 := by nlinarith
  have h3 : a + s + 3 ≤ 4 * (a + s) ^ 2 := by nlinarith
  have h4 : 33 * s ^ 2 + 33 * s + 11 ≤ 77 * (a + s) ^ 2 := by nlinarith
  have hcC : 6 * C * (a + s + 1) ^ 2 ≤ 24 * C * (a + s) ^ 2 := by
    calc 6 * C * (a + s + 1) ^ 2 ≤ 6 * C * (4 * (a + s) ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 24 * C * (a + s) ^ 2 := by ring
  have hcE : 162 * E * (a + s + 2) ^ 2 ≤ 1458 * E * (a + s) ^ 2 := by
    calc 162 * E * (a + s + 2) ^ 2 ≤ 162 * E * (9 * (a + s) ^ 2) := Nat.mul_le_mul_left _ h2
      _ = 1458 * E * (a + s) ^ 2 := by ring
  have hc3 : 162 * (a + s + 3) ≤ 648 * (a + s) ^ 2 := by omega
  have h5 : 24 * C * (a + s) ^ 2 + 1458 * E * (a + s) ^ 2 + 726 * (a + s) ^ 2 ≤
      s * (a + s) ^ 2 := by
    calc 24 * C * (a + s) ^ 2 + 1458 * E * (a + s) ^ 2 + 726 * (a + s) ^ 2
        = (24 * C + 1458 * E + 726) * (a + s) ^ 2 := by ring
      _ ≤ s * (a + s) ^ 2 := Nat.mul_le_mul_right _ hs
  have h6 : s * (a + s) ^ 2 ≤ 36 * a ^ 2 * s + 36 * a * s ^ 2 + s ^ 3 := by
    have hsq : s * (a + s) ^ 2 = a ^ 2 * s + 2 * a * s ^ 2 + s ^ 3 := by ring
    linarith only [hsq, Nat.zero_le (a ^ 2 * s), Nat.zero_le (a * s ^ 2)]
  have hc1 : (s + 1) ^ 3 = s ^ 3 + 3 * s ^ 2 + 3 * s + 1 := by ring
  have hc2 : (a + s) ^ 3 = a ^ 3 + 3 * a ^ 2 * s + 3 * a * s ^ 2 + s ^ 3 := by ring
  rw [hc1, hc2]
  linarith only [h4, hcC, hcE, hc3, h5, h6, Nat.zero_le ((a + s) ^ 2)]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3
  obtain ⟨C, dyadic⟩ := relative_cubic h1 h2
  obtain ⟨E, profiles⟩ := h3
  let R := 24 * C + 1458 * E + 726
  refine ⟨R, by dsimp [R]; omega, eventually_atTop.mpr ⟨R + 4, ?_⟩⟩
  intro m hm
  set F := (Finset.Ico 1 (2 ^ m)).filter (fun n => ¬ 2 ^ (m - R) ∣ n)
  have hpt : ∀ n ∈ F, 4 * 2 ^ m * g n ≤ g (2 ^ (m - 1)) := by
    intro n hnF
    obtain ⟨hn, hdiv⟩ := Finset.mem_filter.mp hnF
    obtain ⟨hnpos, hnlt⟩ := Finset.mem_Ico.mp hn
    obtain ⟨a, q, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
    have ha : a < m - R := by
      by_contra! h
      exact hdiv ((Nat.pow_dvd_pow 2 h).trans (dvd_mul_right _ _))
    let M := m - 1
    let s := M - a
    have hM3 : 3 ≤ M := by dsimp [M]; omega
    have has : a + s = M := by dsimp [M, s]; omega
    have hmM : m = M + 1 := by dsimp [M]; omega
    have hsR : R ≤ s := by dsimp [M, s]; omega
    have hq : q < 2 ^ (s + 1) := by
      have h2m : 2 ^ m = 2 ^ a * 2 ^ (s + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [h2m] at hnlt
      exact Nat.lt_of_mul_lt_mul_left hnlt
    let oddCodes := ∏ p ∈ q.primeFactors,
      p ^ ((q.factorization p).choose 2 + (q.factorization p).choose 3)
    have hp : oddCodes ^ 162 ≤ 2 ^ (11 * (s + 1) ^ 3) := odd_sylow_product_bound hodd hq
    have hd := Nat.pow_le_pow_left (dyadic a M hM3 (by omega)) 6
    have hd' : 2 ^ (12 * M ^ 3) * g (2 ^ a) ^ 162 ≤
        g (2 ^ M) ^ 162 * 2 ^ (12 * a ^ 3 + 6 * C * (M + 1) ^ 2) := by
      convert hd using 1 <;> rw [mul_pow, ← pow_mul, ← pow_mul] <;> ring_nf
    have hprof : g (2 ^ a * q) ≤ 2 ^ (E * (M + 2) ^ 2) * g (2 ^ a) * oddCodes := by
      have h := profiles a q m hodd hnlt
      rwa [show m + 1 = M + 2 by omega] at h
    have h4m : 4 * 2 ^ m = 2 ^ (M + 3) := by
      rw [hmM, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
      congr 1
      omega
    have hb : 2 ^ (12 * M ^ 3) * (2 ^ (M + 3) * g (2 ^ a * q)) ^ 162 ≤
        2 ^ (12 * M ^ 3) * g (2 ^ M) ^ 162 := by
      calc 2 ^ (12 * M ^ 3) * (2 ^ (M + 3) * g (2 ^ a * q)) ^ 162
          ≤ 2 ^ (12 * M ^ 3) *
              (2 ^ (M + 3) * (2 ^ (E * (M + 2) ^ 2) * g (2 ^ a) * oddCodes)) ^ 162 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hprof) _)
        _ = (2 ^ (12 * M ^ 3) * g (2 ^ a) ^ 162) * oddCodes ^ 162 *
              2 ^ (162 * (M + 3) + 162 * E * (M + 2) ^ 2) := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add,
              show (M + 3) * 162 = 162 * (M + 3) by ring,
              show E * (M + 2) ^ 2 * 162 = 162 * E * (M + 2) ^ 2 by ring]
            ring
        _ ≤ (g (2 ^ M) ^ 162 * 2 ^ (12 * a ^ 3 + 6 * C * (M + 1) ^ 2)) *
              2 ^ (11 * (s + 1) ^ 3) * 2 ^ (162 * (M + 3) + 162 * E * (M + 2) ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hd' hp)
        _ = g (2 ^ M) ^ 162 * 2 ^ (12 * a ^ 3 + 11 * (s + 1) ^ 3 +
              6 * C * (a + s + 1) ^ 2 + 162 * (a + s + 3) + 162 * E * (a + s + 2) ^ 2) := by
            rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, has]
            congr 2
            ring
        _ ≤ g (2 ^ M) ^ 162 * 2 ^ (12 * (a + s) ^ 3) :=
            Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (by decide) (large_deficit_budget_shift hsR))
        _ = 2 ^ (12 * M ^ 3) * g (2 ^ M) ^ 162 := by rw [has, Nat.mul_comm]
    have hstep := (Nat.pow_le_pow_iff_left (by decide : 162 ≠ 0)).mp
      (Nat.le_of_mul_le_mul_left hb (Nat.two_pow_pos _))
    rwa [h4m]
  have hcard : F.card ≤ 2 ^ m := by
    calc F.card ≤ (Finset.Ico 1 (2 ^ m)).card := Finset.card_filter_le _ _
      _ = 2 ^ m - 1 := Nat.card_Ico 1 (2 ^ m)
      _ ≤ 2 ^ m := Nat.sub_le _ _
  have hsum : 2 ^ m * (4 * ∑ n ∈ F, g n) ≤ 2 ^ m * g (2 ^ (m - 1)) := by
    calc 2 ^ m * (4 * ∑ n ∈ F, g n)
        = ∑ n ∈ F, 4 * 2 ^ m * g n := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ ∑ _n ∈ F, g (2 ^ (m - 1)) := Finset.sum_le_sum fun n hn => hpt n hn
      _ = F.card * g (2 ^ (m - 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ m * g (2 ^ (m - 1)) := Nat.mul_le_mul_right _ hcard
  exact Nat.le_of_mul_le_mul_left hsum (Nat.two_pow_pos m)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1
