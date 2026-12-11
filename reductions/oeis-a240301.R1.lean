import OMAStatements.S_oeis_a240301

/-!
The common difference determines both earlier entries. A one-dimensional
certificate exhibits every positive count through 32. At large prime
endpoints the remaining finiteness question asks for all positive counts
to exceed each fixed bound.
-/

namespace OMA.R_oeis_a240301_R1

open OMA.S_oeis_a240301 (a)

private def differences (p : ℕ) : Finset ℕ :=
  (Finset.range p).filter fun d =>
    0 < d ∧ 2 * d < p ∧ (p - 2 * d = 1 ∨ (p - 2 * d).Prime) ∧
      (p - d = 1 ∨ (p - d).Prime)

private theorem a_eq (n : ℕ) : a n = (differences (Nat.nth Nat.Prime (n - 1))).card := by
  classical
  let p := Nat.nth Nat.Prime (n - 1)
  let cand := Finset.Icc 1 (p - 1)
  let pairs := (cand ×ˢ cand).filter fun q => q.1 < q.2 ∧ 2 * q.2 = q.1 + p ∧
    (q.1 = 1 ∨ q.1.Prime) ∧ (q.2 = 1 ∨ q.2.Prime)
  change pairs.card = (differences p).card
  have forward {x : ℕ × ℕ} (hx : x ∈ pairs) :
      p - x.2 ∈ differences p ∧ p - 2 * (p - x.2) = x.1 ∧ p - (p - x.2) = x.2 := by
    have hx' := Finset.mem_filter.mp hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx'.1
    obtain ⟨h1, h2, h3, h4⟩ := hx'.2
    obtain ⟨hl1, hu1⟩ := Finset.mem_Icc.mp hx1
    obtain ⟨hl2, hu2⟩ := Finset.mem_Icc.mp hx2
    have he1 : p - 2 * (p - x.2) = x.1 := by omega
    have he2 : p - (p - x.2) = x.2 := by omega
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, he1, he2⟩
    exact ⟨by omega, by omega, he1.symm ▸ h3, he2.symm ▸ h4⟩
  have backward {d : ℕ} (hd : d ∈ differences p) : (p - 2 * d, p - d) ∈ pairs := by
    obtain ⟨_, hd0, hd2, hd3, hd4⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega, hd3, hd4⟩
  refine Finset.card_bij' (fun x _ => p - x.2) (fun d _ => (p - 2 * d, p - d))
    (fun _ hx => (forward hx).1) (fun _ hd => backward hd) ?_ ?_
  · intro x hx
    exact Prod.ext (forward hx).2.1 (forward hx).2.2
  · intro d hd
    have hd' := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
    change p - (p - d) = d
    omega

private def blocker : ℕ := 1182266884102822267511361600

set_option maxRecDepth 10000 in
private theorem blocker_checked :
    ((List.range 64).all fun j => decide ((j + 1) ∣ blocker)) = true := by decide

private theorem div_blocker (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 64) : d ∣ blocker := by
  have h := List.all_eq_true.mp blocker_checked (d - 1) (List.mem_range.mpr (by omega))
  rw [show d - 1 + 1 = d by omega] at h
  exact of_decide_eq_true h

set_option maxRecDepth 10000 in
private theorem blocker_dvd : blocker ∣ (64 : ℕ).factorial := by decide

private def primeTest (n : ℕ) : Bool :=
  if n ≤ 64 then decide n.Prime else decide (n.gcd blocker = 1)

private theorem primeTest_spec {n : ℕ} (hn : n ≤ 2213) : primeTest n = true ↔ n.Prime := by
  unfold primeTest
  split_ifs with h64
  · exact decide_eq_true_iff
  rw [decide_eq_true_eq]
  constructor
  · intro hcop
    by_contra hnp
    have hmin := Nat.minFac_prime (by omega : n ≠ 1)
    have hle := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hb : n.minFac ≤ 64 := by
      by_contra! h
      nlinarith only [hle, hn, Nat.pow_le_pow_left (show 65 ≤ n.minFac by omega) 2]
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (div_blocker _ hmin.pos hb)
    rw [hcop] at hd
    exact hmin.not_dvd_one hd
  · intro hp
    exact (hp.coprime_factorial_of_lt (by omega : 64 < n)).coprime_dvd_right blocker_dvd

private def finiteCount (p : ℕ) : ℕ :=
  ((Finset.range p).filter fun d =>
    (decide (0 < d ∧ 2 * d < p) &&
      (decide (p - 2 * d = 1) || primeTest (p - 2 * d)) &&
      (decide (p - d = 1) || primeTest (p - d))) = true).card

private theorem finiteCount_eq {p : ℕ} (hp : p ≤ 2213) :
    finiteCount p = (differences p).card := by
  unfold finiteCount differences
  congr 1
  ext d
  simp only [Finset.mem_filter, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    primeTest_spec ((Nat.sub_le _ _).trans hp), and_assoc]

private def endpoints : Array ℕ := #[
  3, 19, 43, 71, 113, 173, 191, 251, 283, 353, 467, 443, 449, 617, 691,
  823, 887, 881, 977, 953, 1097, 1123, 1223, 1283, 1373, 1607, 1583, 1613,
  1637, 1867, 1619, 2213]

private def row (i : ℕ) : Bool :=
  let p := endpoints[i]!
  decide (3 ≤ p ∧ p ≤ 2213) && primeTest p && decide (finiteCount p = i + 1)

private def checkBlock (j : ℕ) : Bool := (List.range 4).all fun d => row (4 * j + d)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem blocks : ∀ j < 8, checkBlock j = true := by
  intro j hj
  interval_cases j <;> decide

private theorem row_checked {i : ℕ} (hi : i < 32) : row i = true := by
  have h := List.all_eq_true.mp (blocks (i / 4) (by omega)) (i % 4)
    (List.mem_range.mpr (by omega))
  rwa [show 4 * (i / 4) + i % 4 = i by omega] at h

private theorem index_of_prime {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    ∃ n, 2 ≤ n ∧ Nat.nth Nat.Prime (n - 1) = p := by
  have hn := Nat.nth_count hp
  have h0 : Nat.count Nat.Prime p ≠ 0 := by
    intro hz
    rw [hz, Nat.nth_prime_zero_eq_two] at hn
    omega
  exact ⟨Nat.count Nat.Prime p + 1, by omega, by simpa only [Nat.add_sub_cancel] using hn⟩

/-- All positive counts through 32 occur at explicit prime endpoints. -/
theorem small_levels (k : ℕ) (hk : 0 < k) (hb : k ≤ 32) :
    ∃ n, 2 ≤ n ∧ a n = k := by
  let p := endpoints[k - 1]!
  have hr := row_checked (i := k - 1) (by omega)
  have h : (decide (3 ≤ p ∧ p ≤ 2213) && primeTest p &&
      decide (finiteCount p = k - 1 + 1)) = true := hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hprime := (primeTest_spec h.1.1.2).mp h.1.2
  obtain ⟨n, hn, hp⟩ := index_of_prime hprime h.1.1.1
  refine ⟨n, hn, ?_⟩
  rw [a_eq, hp, ← finiteCount_eq h.1.1.2, h.2]
  omega

/-- Every level beyond the certified table occurs at a prime endpoint. -/
def H1 : Prop := ∀ k : ℕ, 32 < k → ∃ p, 3 ≤ p ∧ p.Prime ∧ (differences p).card = k

/-- At sufficiently large prime endpoints, positive counts exceed each fixed bound. -/
def H2 : Prop := ∀ k : ℕ, 0 < k → ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
  (differences p).card = 0 ∨ k < (differences p).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240301.main := by
  intro h₁ h₂ k hk
  constructor
  · change ∃ n, 2 ≤ n ∧ a n = k
    by_cases h : k ≤ 32
    · exact small_levels k hk h
    · obtain ⟨p, h3, hp, hcard⟩ := h₁ k (by omega)
      obtain ⟨n, hn, he⟩ := index_of_prime hp h3
      exact ⟨n, hn, by rw [a_eq, he, hcard]⟩
  · obtain ⟨P, hP⟩ := h₂ k hk
    refine (Set.finite_Iic P).subset ?_
    intro n hn
    change 2 ≤ n ∧ a n = k at hn
    change n ≤ P
    let p := Nat.nth Nat.Prime (n - 1)
    have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hc : (differences p).card = k := (a_eq n).symm.trans hn.2
    have hlt : p < P := by
      by_contra! hge
      have hh := hP p hge hp
      rw [hc] at hh
      omega
    have hindex : n - 1 ≤ p := Nat.le_nth (fun hf =>
      (Nat.infinite_setOfPred_prime hf).elim)
    omega

end OMA.R_oeis_a240301_R1
