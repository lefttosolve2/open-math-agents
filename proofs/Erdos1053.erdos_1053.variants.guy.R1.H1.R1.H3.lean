import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1_H1_R1
import Mathlib

/-!
# Erdos1053.erdos_1053.variants.guy.R1.H1.R1.H3: a Dickson-type finiteness theorem

For fixed `b, d, r` there are finitely many odd `m` with `d σ(m) = b m` and `ω(m) ≤ r`.

Write `h(m) = σ(m)/m`. We prove a more general statement by a double induction: for every
rational `α > 0` and all `r, s`, there are finitely many pairs `(m, L)` with `m` odd, `ω(m) ≤ r`,
`L` a multiset of `s` odd numbers `N ≥ 3`, and `h(m) ∏_{N ∈ L} (1 - 1/N) = α`.

* `α = 1`: clearing denominators gives `σ(m) Q = m P` with `P` odd and `Q` even unless `L = ∅`;
  so `L = ∅` and `h(m) = 1`, i.e. `m = 1`.
* `α < 1`: the product over `L` is at most `α`, so some `N ∈ L` is bounded (else the product is
  `≥ 1 - s/K > α`); remove it (`s` decreases, `r` unchanged).
* `α > 1`: `h(m) ≥ α`, so `m` has a bounded prime factor `p` (if all primes exceed `K` then
  `h(m) ≤ 1 + (2^r - 1)/K`). With `p^a ‖ m`, `h(p^a) = p/(p-1) · (1 - 1/p^(a+1))`, so
  `(m / p^a, p^(a+1) :: L)` solves the problem for `(r - 1, s + 1, α (p-1)/p)`.

The parity in the first case is where oddness of `m` is essential (even perfect numbers show the
statement would otherwise encode the finiteness of Mersenne primes).
-/

namespace OMA.E1053H3

open scoped ArithmeticFunction.sigma

def fac (N : ℕ) : ℚ := 1 - 1 / (N : ℚ)

def h (m : ℕ) : ℚ := (σ 1 m : ℚ) / (m : ℚ)

def Sol (r s : ℕ) (α : ℚ) : Set (ℕ × Multiset ℕ) :=
  {x | Odd x.1 ∧ x.1.primeFactors.card ≤ r ∧ Multiset.card x.2 = s ∧
    (∀ N ∈ x.2, Odd N ∧ 3 ≤ N) ∧ h x.1 * (x.2.map fac).prod = α}

theorem sigma_gt {m : ℕ} (hm : 1 < m) : m + 1 ≤ σ 1 m := by
  rw [ArithmeticFunction.sigma_one_apply]
  have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
    intro d hd
    rw [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_divisors.2 ⟨one_dvd _, by omega⟩
    · exact Nat.mem_divisors.2 ⟨dvd_rfl, by omega⟩
  calc m + 1 = ∑ d ∈ ({1, m} : Finset ℕ), d := by
        rw [Finset.sum_pair (by omega)]; ring
    _ ≤ ∑ d ∈ m.divisors, d := Finset.sum_le_sum_of_subset hsub

theorem h_one : h 1 = 1 := by
  have : σ 1 1 = 1 := by rw [ArithmeticFunction.sigma_one_apply]; simp
  unfold h
  rw [this]
  simp

theorem h_gt {m : ℕ} (hm : 1 < m) : 1 < h m := by
  unfold h
  have h0 : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [lt_div_iff₀ h0, one_mul]
  have h1 := sigma_gt hm
  have h2 : ((m + 1 : ℕ) : ℚ) ≤ (σ 1 m : ℚ) := by exact_mod_cast h1
  push_cast at h2
  linarith

theorem h_ge {m : ℕ} (hm : m ≠ 0) : 1 ≤ h m := by
  rcases Nat.lt_or_ge 1 m with h1 | h1
  · exact (h_gt h1).le
  · have : m = 1 := by omega
    subst this
    exact h_one.ge

theorem fac_bounds (N : ℕ) (hN : 3 ≤ N) : 0 < fac N ∧ fac N < 1 := by
  unfold fac
  have h3 : (3 : ℚ) ≤ N := by exact_mod_cast hN
  constructor
  · rw [sub_pos, div_lt_one (by linarith)]
    linarith
  · have : 0 < 1 / (N : ℚ) := by positivity
    linarith

theorem prod_pos_le (L : Multiset ℕ) (hL : ∀ N ∈ L, 3 ≤ N) :
    0 < (L.map fac).prod ∧ (L.map fac).prod ≤ 1 := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    obtain ⟨h1, h2⟩ := ih (fun N hN => hL N (Multiset.mem_cons_of_mem hN))
    obtain ⟨h3, h4⟩ := fac_bounds a (hL a (Multiset.mem_cons_self a L))
    exact ⟨mul_pos h3 h1, by nlinarith⟩

theorem prod_lower (L : Multiset ℕ) (K : ℕ) (hK : (0 : ℚ) < K) (h3 : ∀ N ∈ L, 3 ≤ N)
    (hKN : ∀ N ∈ L, (K : ℚ) ≤ N) : 1 - (Multiset.card L : ℚ) / K ≤ (L.map fac).prod := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have ih' := ih (fun N hN => h3 N (Multiset.mem_cons_of_mem hN))
      (fun N hN => hKN N (Multiset.mem_cons_of_mem hN))
    obtain ⟨h1, h2⟩ := prod_pos_le L (fun N hN => h3 N (Multiset.mem_cons_of_mem hN))
    have ha := hKN a (Multiset.mem_cons_self a L)
    have hinv : 1 / (a : ℚ) ≤ 1 / K := one_div_le_one_div_of_le hK ha
    have hinv0 : 0 ≤ 1 / (a : ℚ) := by positivity
    have e : fac a * (L.map fac).prod = (L.map fac).prod - (L.map fac).prod * (1 / (a : ℚ)) := by
      unfold fac; ring
    have hm : (L.map fac).prod * (1 / (a : ℚ)) ≤ 1 * (1 / K) :=
      mul_le_mul h2 hinv hinv0 (by norm_num)
    have e2 : ((Multiset.card L + 1 : ℕ) : ℚ) / K = (Multiset.card L : ℚ) / K + 1 / K := by
      push_cast; ring
    rw [e, e2]
    linarith

theorem parity (L : Multiset ℕ) (hL : ∀ N ∈ L, Odd N ∧ 3 ≤ N) :
    ∃ P Q : ℕ, Odd P ∧ (L.map fac).prod = (Q : ℚ) / P ∧ (L ≠ 0 → Even Q) := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨1, 1, odd_one, by simp, fun h => absurd rfl h⟩
  | cons a L ih =>
    obtain ⟨P, Q, hP, hprod, -⟩ := ih (fun N hN => hL N (Multiset.mem_cons_of_mem hN))
    obtain ⟨hao, ha3⟩ := hL a (Multiset.mem_cons_self a L)
    refine ⟨a * P, (a - 1) * Q, hao.mul hP, ?_, fun _ => ?_⟩
    · rw [Multiset.map_cons, Multiset.prod_cons, hprod]
      have e : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have ha0 : (a : ℚ) ≠ 0 := by
        have : (3 : ℚ) ≤ a := by exact_mod_cast ha3
        linarith
      have hP0 : (P : ℚ) ≠ 0 := by exact_mod_cast hP.pos.ne'
      unfold fac
      push_cast
      rw [e]
      field_simp
    · obtain ⟨k, hk⟩ := hao
      exact Even.mul_right ⟨k, by omega⟩ _

theorem sol_one (r s : ℕ) : (Sol r s 1).Finite := by
  refine (Set.finite_singleton ((1, 0) : ℕ × Multiset ℕ)).subset ?_
  rintro ⟨m, L⟩ ⟨hm, -, -, hL, heq⟩
  simp only at hm hL heq
  obtain ⟨P, Q, hP, hprod, hQ⟩ := parity L hL
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have hL0 : L = 0 := by
    by_contra hne
    have hQe := hQ hne
    rw [hprod] at heq
    unfold h at heq
    have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
    have hPq : (P : ℚ) ≠ 0 := by exact_mod_cast hP.pos.ne'
    have e : (σ 1 m : ℚ) * Q = m * P := by
      field_simp at heq
      linarith
    have e' : σ 1 m * Q = m * P := by exact_mod_cast e
    have hev : Even (m * P) := by
      rw [← e']
      exact hQe.mul_left _
    exact (Nat.not_even_iff_odd.2 (hm.mul hP)) hev
  subst hL0
  simp only [Multiset.map_zero, Multiset.prod_zero, mul_one] at heq
  have h1 : m = 1 := by
    by_contra hne
    have := h_gt (by omega : 1 < m)
    linarith
  subst h1
  rfl

theorem sol_lt (r s : ℕ) (IH : ∀ α : ℚ, 0 < α → (Sol r s α).Finite) (α : ℚ) (h0 : 0 < α)
    (h1 : α < 1) : (Sol r (s + 1) α).Finite := by
  obtain ⟨K, hK⟩ := exists_nat_gt (((s : ℚ) + 1) / (1 - α))
  have hKpos : (0 : ℚ) < K := lt_trans (div_pos (by positivity) (by linarith)) hK
  have hbound : ((s : ℚ) + 1) / K < 1 - α := by
    rw [div_lt_iff₀ hKpos]
    rw [div_lt_iff₀ (by linarith)] at hK
    linarith
  have hT : (⋃ v ∈ {v : ℕ | v < K ∧ 3 ≤ v},
      (fun x : ℕ × Multiset ℕ => (x.1, v ::ₘ x.2)) '' Sol r s (α / fac v)).Finite :=
    Set.Finite.biUnion ((Set.finite_lt_nat K).subset fun v hv => hv.1) fun v hv =>
      (IH _ (div_pos h0 (fac_bounds v hv.2).1)).image _
  refine hT.subset ?_
  rintro ⟨m, L⟩ ⟨hm, hcard, hs, hL, heq⟩
  simp only at hm hcard hs hL heq
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  obtain ⟨hPpos, hPle⟩ := prod_pos_le L (fun N hN => (hL N hN).2)
  have hle : (L.map fac).prod ≤ α := by
    rw [← heq]
    have := h_ge hm0
    nlinarith
  have hex : ∃ v ∈ L, v < K := by
    by_contra hne
    push Not at hne
    have := prod_lower L K hKpos (fun N hN => (hL N hN).2)
      (fun N hN => by exact_mod_cast hne N hN)
    rw [hs] at this
    push_cast at this
    linarith
  obtain ⟨v, hv, hvK⟩ := hex
  obtain ⟨L', rfl⟩ := Multiset.exists_cons_of_mem hv
  have hv3 := (hL v (Multiset.mem_cons_self v L')).2
  refine Set.mem_iUnion₂.2 ⟨v, ⟨hvK, hv3⟩, (m, L'), ⟨hm, hcard, by simpa using hs,
    fun N hN => hL N (Multiset.mem_cons_of_mem hN), ?_⟩, rfl⟩
  rw [Multiset.map_cons, Multiset.prod_cons] at heq
  show h m * (L'.map fac).prod = α / fac v
  rw [eq_div_iff (fac_bounds v hv3).1.ne', ← heq]
  ring

theorem decomp {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) (hpm : p ∣ m) :
    ∃ a m', m = p ^ a * m' ∧ 1 ≤ a ∧ Nat.Coprime p m' ∧
      m.primeFactors.card = m'.primeFactors.card + 1 ∧
      h m = (p : ℚ) / ((p : ℚ) - 1) * fac (p ^ (a + 1)) * h m' ∧ m' ≠ 0 ∧
      m'.primeFactors ⊆ m.primeFactors := by
  obtain ⟨a, m', hnd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have ha : 1 ≤ a := by
    by_contra h0
    have : a = 0 := by omega
    subst this
    rw [pow_zero, one_mul] at hpm
    exact hnd hpm
  have hcop : Nat.Coprime p m' := (Nat.Prime.coprime_iff_not_dvd hp).2 hnd
  have hm' : m' ≠ 0 := by
    rintro rfl
    simp at hm
  have hpf : (p ^ a * m').primeFactors = {p} ∪ m'.primeFactors := by
    rw [(Nat.Coprime.pow_left a hcop).primeFactors_mul, Nat.primeFactors_prime_pow (by omega) hp]
  refine ⟨a, m', rfl, ha, hcop, ?_, ?_, hm', ?_⟩
  · rw [hpf, Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.2 fun hmem =>
      hnd (Nat.dvd_of_mem_primeFactors hmem)), Finset.card_singleton, add_comm]
  · have hσ : σ 1 (p ^ a * m') = σ 1 (p ^ a) * σ 1 m' :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow_left a hcop)
    have hgeo : (σ 1 (p ^ a) : ℚ) * ((p : ℚ) - 1) = (p : ℚ) ^ (a + 1) - 1 := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
      push_cast
      exact geom_sum_mul (p : ℚ) (a + 1)
    have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    have hne : (p : ℚ) - 1 ≠ 0 := by linarith
    have hS : (σ 1 (p ^ a) : ℚ) = ((p : ℚ) ^ (a + 1) - 1) / ((p : ℚ) - 1) :=
      eq_div_of_mul_eq hne hgeo
    have hp0 : (p : ℚ) ≠ 0 := by linarith
    have hm'q : (m' : ℚ) ≠ 0 := by exact_mod_cast hm'
    unfold h fac
    rw [hσ]
    push_cast
    rw [hS]
    field_simp
    ring
  · rw [hpf]
    exact Finset.subset_union_right

theorem h_le (K : ℕ) (hK : 1 ≤ K) : ∀ r m : ℕ, m ≠ 0 → m.primeFactors.card ≤ r →
    (∀ q ∈ m.primeFactors, K < q) → h m ≤ 1 + ((2 : ℚ) ^ r - 1) / K := by
  have hKq : (1 : ℚ) ≤ K := by exact_mod_cast hK
  intro r
  induction r with
  | zero =>
    intro m hm hc _
    have he : m.primeFactors = ∅ := Finset.card_eq_zero.1 (by omega)
    rcases Nat.primeFactors_eq_empty.1 he with h0 | h1
    · exact absurd h0 hm
    · subst h1
      rw [h_one]
      simp
  | succ r ih =>
    intro m hm hc hq
    have hc0 : (0 : ℚ) ≤ 2 ^ r - 1 := by
      have : (1 : ℚ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
      linarith
    by_cases h1 : m = 1
    · subst h1
      rw [h_one]
      have : (1 : ℚ) ≤ 2 ^ (r + 1) := one_le_pow₀ (by norm_num)
      have : 0 ≤ ((2 : ℚ) ^ (r + 1) - 1) / K := div_nonneg (by linarith) (by linarith)
      linarith
    · have hp := Nat.minFac_prime h1
      have hpd := Nat.minFac_dvd m
      obtain ⟨p, hpe⟩ : ∃ p, p = m.minFac := ⟨_, rfl⟩
      rw [← hpe] at hp hpd
      obtain ⟨a, m', hmeq, ha, hcop, hcd, hdec, hm'0, hsub⟩ := decomp hm hp hpd
      have hpK : K < p := hq p (Nat.mem_primeFactors.2 ⟨hp, hpd, hm⟩)
      have ihm := ih m' hm'0 (by omega) (fun q hq' => hq q (hsub hq'))
      have hH := h_ge hm'0
      have hpKq : (K : ℚ) + 1 ≤ p := by exact_mod_cast hpK
      have hA : (p : ℚ) / ((p : ℚ) - 1) ≤ 1 + 1 / K := by
        have hne : (p : ℚ) - 1 ≠ 0 := by linarith
        have e : (p : ℚ) / ((p : ℚ) - 1) = 1 + 1 / ((p : ℚ) - 1) := by
          field_simp
          ring
        rw [e]
        have := one_div_le_one_div_of_le (by linarith : (0 : ℚ) < K)
          (by linarith : (K : ℚ) ≤ p - 1)
        linarith
      have h3 : 3 ≤ p ^ (a + 1) := by
        have h2 : p ^ 2 ≤ p ^ (a + 1) := Nat.pow_le_pow_right hp.pos (by omega)
        have := hp.two_le
        nlinarith
      have hf := fac_bounds (p ^ (a + 1)) h3
      have hApos : 0 < (p : ℚ) / ((p : ℚ) - 1) := div_pos (by linarith) (by linarith)
      rw [hdec]
      have hx0 : (0 : ℚ) < 1 / K := by positivity
      have hx1 : (1 : ℚ) / K ≤ 1 := by
        rw [div_le_one (by linarith)]
        exact hKq
      have e1 : ((2 : ℚ) ^ r - 1) / K = (2 ^ r - 1) * (1 / K) := by ring
      have e2 : ((2 : ℚ) ^ (r + 1) - 1) / K = (2 * (2 ^ r - 1) + 1) * (1 / K) := by ring
      calc (p : ℚ) / ((p : ℚ) - 1) * fac (p ^ (a + 1)) * h m'
          ≤ (p : ℚ) / ((p : ℚ) - 1) * 1 * h m' :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf.2.le hApos.le) (by linarith)
        _ ≤ (1 + 1 / K) * (1 + ((2 : ℚ) ^ r - 1) / K) := by
            rw [mul_one]
            exact mul_le_mul hA ihm (by linarith) (by linarith)
        _ ≤ 1 + ((2 : ℚ) ^ (r + 1) - 1) / K := by
            rw [e1, e2]
            nlinarith [mul_nonneg hc0 (mul_nonneg hx0.le (sub_nonneg.2 hx1))]

theorem sol_gt (r : ℕ) (IH : ∀ s α, 0 < α → (Sol r s α).Finite) (s : ℕ) (α : ℚ) (h1 : 1 < α) :
    (Sol (r + 1) s α).Finite := by
  obtain ⟨K, hK⟩ := exists_nat_gt (((2 : ℚ) ^ (r + 1) - 1) / (α - 1))
  have hc : (0 : ℚ) < 2 ^ (r + 1) - 1 := by
    have : (1 : ℚ) < 2 ^ (r + 1) := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hKpos : (0 : ℚ) < K := lt_trans (div_pos hc (by linarith)) hK
  have hK1 : 1 ≤ K := by
    have : 0 < K := by exact_mod_cast hKpos
    omega
  have hbound : ((2 : ℚ) ^ (r + 1) - 1) / K < α - 1 := by
    rw [div_lt_iff₀ hKpos]
    rw [div_lt_iff₀ (by linarith)] at hK
    linarith
  have hT : (⋃ p ∈ {p : ℕ | p ≤ K ∧ 2 ≤ p},
      ⋃ y ∈ Sol r (s + 1) (α / ((p : ℚ) / ((p : ℚ) - 1))),
      ⋃ N ∈ {N : ℕ | N ∈ y.2}, {(y.1 * (N / p), y.2.erase N)}).Finite := by
    refine Set.Finite.biUnion ((Set.finite_le_nat K).subset fun p hp => hp.1) fun p hp => ?_
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.2
    refine Set.Finite.biUnion
      (IH _ _ (div_pos (by linarith) (div_pos (by linarith) (by linarith)))) fun y _ => ?_
    exact Set.Finite.biUnion (Multiset.finite_toSet y.2) fun N _ => Set.finite_singleton _
  refine hT.subset ?_
  rintro ⟨m, L⟩ ⟨hm, hcard, hs, hL, heq⟩
  simp only at hm hcard hs hL heq
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  obtain ⟨hPpos, hPle⟩ := prod_pos_le L (fun N hN => (hL N hN).2)
  have hα : α ≤ h m := by
    rw [← heq]
    have := h_ge hm0
    nlinarith
  have hex : ∃ p ∈ m.primeFactors, p ≤ K := by
    by_contra hne
    push Not at hne
    have := h_le K hK1 (r + 1) m hm0 hcard hne
    linarith
  obtain ⟨p, hpm, hpK⟩ := hex
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hpd := Nat.dvd_of_mem_primeFactors hpm
  obtain ⟨a, m', rfl, ha, hcop, hcd, hdec, hm'0, -⟩ := decomp hm0 hp hpd
  have hpodd : Odd p := by
    rcases hp.eq_two_or_odd' with rfl | ho
    · exfalso
      have hev : Even (2 ^ a * m') := (Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right _
      exact (Nat.not_even_iff_odd.2 hm) hev
    · exact ho
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨k, hk⟩ := hpodd
    omega
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  refine Set.mem_iUnion₂.2 ⟨p, ⟨hpK, hp.two_le⟩, Set.mem_iUnion₂.2
    ⟨(m', p ^ (a + 1) ::ₘ L), ?_, Set.mem_iUnion₂.2 ⟨p ^ (a + 1), Multiset.mem_cons_self _ _, ?_⟩⟩⟩
  · refine ⟨Nat.Odd.of_mul_right hm, (by omega : m'.primeFactors.card ≤ r), by simp [hs], ?_, ?_⟩
    · intro N hN
      rcases Multiset.mem_cons.1 hN with rfl | hN
      · exact ⟨hpodd.pow, le_trans hp3 (Nat.le_self_pow (by omega) p)⟩
      · exact hL N hN
    · show h m' * (Multiset.map fac (p ^ (a + 1) ::ₘ L)).prod = _
      rw [Multiset.map_cons, Multiset.prod_cons,
        eq_div_iff (div_pos (by linarith) (by linarith)).ne', ← heq, hdec]
      ring
  · rw [Set.mem_singleton_iff]
    show (p ^ a * m', L) = (m' * (p ^ (a + 1) / p), (p ^ (a + 1) ::ₘ L).erase (p ^ (a + 1)))
    rw [Multiset.erase_cons_head, pow_succ, Nat.mul_div_cancel _ hp.pos, mul_comm]

theorem assemble (r : ℕ) (hgt : ∀ s α, 1 < α → (Sol r s α).Finite) :
    ∀ s α, 0 < α → (Sol r s α).Finite := by
  intro s
  induction s with
  | zero =>
    intro α h0
    rcases lt_trichotomy α 1 with hlt | rfl | hlt
    · refine Set.finite_empty.subset ?_
      rintro ⟨m, L⟩ ⟨hm, -, hs, -, heq⟩
      simp only at hm hs heq
      exfalso
      have hL0 : L = 0 := Multiset.card_eq_zero.1 hs
      subst hL0
      simp only [Multiset.map_zero, Multiset.prod_zero, mul_one] at heq
      have hm0 : m ≠ 0 := by
        rintro rfl
        simp at hm
      have := h_ge hm0
      linarith
    · exact sol_one r 0
    · exact hgt 0 α hlt
  | succ s ih =>
    intro α h0
    rcases lt_trichotomy α 1 with hlt | rfl | hlt
    · exact sol_lt r s ih α h0 hlt
    · exact sol_one r (s + 1)
    · exact hgt (s + 1) α hlt

theorem sol_finite : ∀ r s α, 0 < α → (Sol r s α).Finite := by
  intro r
  induction r with
  | zero =>
    apply assemble
    intro s α h1
    refine Set.finite_empty.subset ?_
    rintro ⟨m, L⟩ ⟨hm, hcard, -, hL, heq⟩
    simp only at hm hcard hL heq
    exfalso
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have he : m.primeFactors = ∅ := Finset.card_eq_zero.1 (by omega)
    rcases Nat.primeFactors_eq_empty.1 he with h0 | h1'
    · exact hm0 h0
    · subst h1'
      rw [h_one, one_mul] at heq
      have := (prod_pos_le L (fun N hN => (hL N hN).2)).2
      linarith
  | succ r ih => exact assemble (r + 1) (fun s α h1 => sol_gt r ih s α h1)

end OMA.E1053H3

open scoped ArithmeticFunction.sigma in
theorem OMA.solution : OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H1_R1.H3 := by
  intro b d r hd
  have hd0 : 0 < d := hd.pos
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · refine Set.finite_empty.subset ?_
    rintro m ⟨hm, he, -⟩
    exfalso
    have hm1 : 1 ≤ m := hm.pos
    have hσ : 0 < σ 1 m := by
      rcases Nat.lt_or_ge 1 m with h1 | h1
      · have := OMA.E1053H3.sigma_gt h1
        omega
      · have : m = 1 := by omega
        subst this
        rw [ArithmeticFunction.sigma_one_apply]
        simp
    rw [zero_mul] at he
    exact (Nat.mul_pos hd0 hσ).ne' he
  · have hpos : (0 : ℚ) < (b : ℚ) / d := by positivity
    refine ((OMA.E1053H3.sol_finite r 0 _ hpos).image Prod.fst).subset ?_
    rintro m ⟨hm, he, hr⟩
    refine ⟨(m, 0), ⟨hm, hr, rfl, by simp, ?_⟩, rfl⟩
    show OMA.E1053H3.h m * (Multiset.map OMA.E1053H3.fac 0).prod = (b : ℚ) / d
    rw [Multiset.map_zero, Multiset.prod_zero, mul_one]
    unfold OMA.E1053H3.h
    have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.pos.ne'
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
    rw [div_eq_div_iff hmq hdq]
    have he' : σ 1 m * d = b * m := by rw [mul_comm]; exact he
    exact_mod_cast he'
