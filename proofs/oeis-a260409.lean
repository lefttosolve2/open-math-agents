import OMAStatements.S_oeis_a260409
import Mathlib

-- Problem: A260409: Bisection of A260310.
-- Upstream: statements/oeis-a260409.lean (declaration OMA.S_oeis_a260409.main)
-- Credit: @radiatus-generis
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.A260409Aux

open OMA.S_oeis_a260409

lemma primeFactors_of_prime {p : ℕ} (hp : p.Prime) : p.primeFactors = {p} := by
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hqp, _⟩
    exact (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one
  · rintro rfl
    exact ⟨hp, dvd_rfl, hp.ne_zero⟩

lemma quotientSum_lt_primeSum_of_prime {p : ℕ} (hp : p.Prime) :
    quotientSum p < primeSum p := by
  unfold quotientSum primeSum
  rw [primeFactors_of_prime hp, Finset.sum_singleton, Finset.sum_singleton, Nat.div_self hp.pos]
  exact hp.one_lt

lemma sum_le_sum_prod_erase :
    ∀ k : ℕ, 2 ≤ k → ∀ s : Finset ℕ, s.card = k → (∀ p ∈ s, 2 ≤ p) →
      ∑ p ∈ s, p ≤ ∑ p ∈ s, ∏ q ∈ s.erase p, q := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro s hs _
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
    rw [Finset.sum_pair hab, Finset.sum_pair hab]
    have ha : ({a, b} : Finset ℕ).erase a = {b} := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hb : ({a, b} : Finset ℕ).erase b = {a} := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [ha, hb, Finset.prod_singleton, Finset.prod_singleton]
    omega
  | succ k hk ih =>
    intro s hs hge
    have hs_pos : 0 < s.card := by omega
    obtain ⟨a, has⟩ := Finset.card_pos.mp hs_pos
    let t := s.erase a
    have hat : a ∉ t := Finset.notMem_erase a s
    have ht_card : t.card = k := by
      dsimp [t]
      rw [Finset.card_erase_of_mem has, hs]
      omega
    have ht_ge : ∀ p ∈ t, 2 ≤ p := fun p hp => hge p (Finset.mem_of_mem_erase hp)
    have h_ih := ih t ht_card ht_ge
    have hs_eq : s = insert a t := (Finset.insert_erase has).symm
    have hsum_s : ∑ p ∈ s, p = a + ∑ p ∈ t, p := by
      rw [hs_eq, Finset.sum_insert hat]
    have hprod_erase : ∀ p ∈ t, ∏ q ∈ s.erase p, q = a * ∏ q ∈ t.erase p, q := by
      intro p hp
      have hpa : p ≠ a := fun h => hat (h ▸ hp)
      have her : s.erase p = insert a (t.erase p) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, t]
        tauto
      have ha_er : a ∉ t.erase p := fun h => hat (Finset.mem_of_mem_erase h)
      rw [her, Finset.prod_insert ha_er]
    have ht_pos : 0 < t.card := by omega
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp ht_pos
    have h_er_pos : 0 < (t.erase p₀).card := by
      rw [Finset.card_erase_of_mem hp₀, ht_card]
      omega
    obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp h_er_pos
    have hprod_ge2 : 2 ≤ ∏ q ∈ t.erase p₀, q := by
      rw [← Finset.mul_prod_erase (t.erase p₀) (fun q => q) hq₀]
      have hq₀_ge : 2 ≤ q₀ := ht_ge q₀ (Finset.mem_of_mem_erase hq₀)
      have hpos : 0 < ∏ q ∈ (t.erase p₀).erase q₀, q :=
        Finset.prod_pos fun q hq => by
          have := ht_ge q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
          omega
      nlinarith
    have ha_ge : 2 ≤ a := hge a has
    have hstep_p₀ : a + ∏ q ∈ t.erase p₀, q ≤ a * ∏ q ∈ t.erase p₀, q := by nlinarith
    have hstep_other : ∑ p ∈ t.erase p₀, ∏ q ∈ t.erase p, q ≤
        ∑ p ∈ t.erase p₀, (a * ∏ q ∈ t.erase p, q) := by
      apply Finset.sum_le_sum
      intro p _
      exact Nat.le_mul_of_pos_left _ (by omega)
    have hsum_t : a + ∑ p ∈ t, ∏ q ∈ t.erase p, q ≤ ∑ p ∈ t, (a * ∏ q ∈ t.erase p, q) := by
      rw [← Finset.add_sum_erase t (fun p => ∏ q ∈ t.erase p, q) hp₀,
          ← Finset.add_sum_erase t (fun p => a * ∏ q ∈ t.erase p, q) hp₀]
      omega
    have hsum_rhs : ∑ p ∈ t, (a * ∏ q ∈ t.erase p, q) ≤ ∑ p ∈ s, ∏ q ∈ s.erase p, q := by
      rw [hs_eq, Finset.sum_insert hat]
      have hcongr : ∑ p ∈ t, (a * ∏ q ∈ t.erase p, q) =
          ∑ p ∈ t, ∏ q ∈ (insert a t).erase p, q := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [← hs_eq]
        exact (hprod_erase p hp).symm
      rw [hcongr]
      exact Nat.le_add_left _ _
    omega

lemma primeSum_le_quotientSum_of_not_prime {n : ℕ} (hn2 : 2 ≤ n) (hnp : ¬ n.Prime) :
    primeSum n ≤ quotientSum n := by
  have hmin_mem : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩
  have hcard_pos : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr ⟨n.minFac, hmin_mem⟩
  by_cases hcard1 : n.primeFactors.card = 1
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
    have hp_mem : p ∈ n.primeFactors := hp_eq ▸ Finset.mem_singleton_self p
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    unfold primeSum quotientSum
    rw [hp_eq, Finset.sum_singleton, Finset.sum_singleton, Nat.le_div_iff_mul_le hp.pos]
    obtain ⟨m, rfl⟩ := hpdvd
    have hm2 : 2 ≤ m := by
      by_contra hm_lt
      have hm_cases : m = 0 ∨ m = 1 := by omega
      rcases hm_cases with rfl | rfl
      · simp at hn2
      · simp [hp] at hnp
    have hm_min_mem : m.minFac ∈ (p * m).primeFactors :=
      Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime (by omega), dvd_mul_of_dvd_right (Nat.minFac_dvd m) p, by omega⟩
    rw [hp_eq, Finset.mem_singleton] at hm_min_mem
    have hpm : p ≤ m := by
      rw [← hm_min_mem]
      exact Nat.le_of_dvd (by omega) (Nat.minFac_dvd m)
    exact Nat.mul_le_mul_left p hpm
  · have hcard2 : 2 ≤ n.primeFactors.card := by omega
    have hprod_dvd : ∏ q ∈ n.primeFactors, q ∣ n :=
      Finset.prod_primes_dvd _
        (fun q hq => Nat.prime_of_mem_primeFactors hq)
        (fun q hq => Nat.dvd_of_mem_primeFactors hq)
    have hle_div : ∀ p ∈ n.primeFactors, ∏ q ∈ n.primeFactors.erase p, q ≤ n / p := by
      intro p hp
      have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
      rw [Nat.le_div_iff_mul_le hp_pos, mul_comm, Finset.mul_prod_erase _ (fun q => q) hp]
      exact Nat.le_of_dvd (by omega) hprod_dvd
    have hge2 : ∀ p ∈ n.primeFactors, 2 ≤ p :=
      fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    have h1 := sum_le_sum_prod_erase n.primeFactors.card hcard2 n.primeFactors rfl hge2
    have h2 : ∑ p ∈ n.primeFactors, ∏ q ∈ n.primeFactors.erase p, q ≤ quotientSum n :=
      Finset.sum_le_sum hle_div
    unfold primeSum
    exact h1.trans h2

end OMA.A260409Aux

open OMA.A260409Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a260409.main := by
  intro x y ⟨hx2, hxy, hsum, hne⟩
  have hy2 : 2 ≤ y := by omega
  by_cases hx : x.Prime <;> by_cases hy : y.Prime
  · have h1 := quotientSum_lt_primeSum_of_prime hx
    have h2 := quotientSum_lt_primeSum_of_prime hy
    omega
  · simp [hx, hy]
  · simp [hx, hy]
  · have h1 := primeSum_le_quotientSum_of_not_prime hx2 hx
    have h2 := primeSum_le_quotientSum_of_not_prime hy2 hy
    omega
