import OMAStatements.S_mo_365392
import Mathlib

open OMA.S_mo_365392

lemma g2 {k : ℕ} (hk : 0 < k) : k + 1 ≤ gapWeight k := by
  have := Nat.add_two_le_nth_prime (k - 1)
  unfold gapWeight; omega

lemma g3 {k : ℕ} (hk : 3 ≤ k) : k + 2 ≤ gapWeight k := by
  have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).add_le_nat (k - 3) 2
  rw [Nat.nth_prime_two_eq_five, show k - 3 + 2 = k - 1 by omega] at this
  exact le_trans (by omega) this

lemma S1 (l : List ℕ) (h : ∀ k ∈ l, 0 < k) :
    l.sum + 1 ≤ (l.map gapWeight).prod ∧ (3 ≤ l.sum → l.sum + 2 ≤ (l.map gapWeight).prod) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨h1, -⟩ := ih fun k hk => h k (List.mem_cons_of_mem a hk)
    have ha := h a (by simp)
    have h4 := Nat.mul_le_mul (g2 ha) h1
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    refine ⟨by nlinarith [Nat.zero_le (a * t.sum)], fun h3 => ?_⟩
    rcases Nat.eq_zero_or_pos t.sum with h0 | h0
    · have := Nat.mul_le_mul (g3 (by omega : 3 ≤ a)) h1
      rw [h0] at this ⊢
      linarith
    · nlinarith [Nat.mul_pos ha h0]

lemma K1 {ks : List ℕ} (hpos : ∀ k ∈ ks, 0 < k) (h : (ks.map gapWeight).prod = 2 * ks.sum) :
    1 ∈ ks ∧ ks.sum ≤ 3 := by
  have h1 : 1 ∈ ks := by
    obtain ⟨k, hk, hk2⟩ := List.mem_map.1 (mem_list_primes_of_dvd_prod (L := ks.map gapWeight) Nat.prime_two.prime
      (fun q hq => by obtain ⟨k, -, rfl⟩ := List.mem_map.1 hq; exact (Nat.prime_nth_prime _).prime)
      ⟨_, h⟩)
    unfold gapWeight at hk2
    rw [← Nat.nth_prime_zero_eq_two] at hk2
    have := Nat.nth_injective Nat.infinite_setOfPred_prime hk2
    obtain rfl : k = 1 := by have := hpos k hk; omega
    exact hk
  refine ⟨h1, ?_⟩
  have hp := List.perm_cons_erase h1
  have e1 := (hp.map gapWeight).prod_eq
  have e2 := hp.sum_eq
  have e : gapWeight 1 = 2 := by simp [gapWeight]
  simp [e] at e1 e2
  obtain ⟨-, hS⟩ := S1 (ks.erase 1) fun k hk => hpos k (List.mem_of_mem_erase hk)
  by_contra hc
  have := hS (by omega)
  omega

lemma C1 {a b : ℕ} {ks : List ℕ} (h : GapChain a b ks) :
    a.Prime ∧ 3 ≤ a ∧ b = a + 2 * ks.sum ∧ (∀ k ∈ ks, 0 < k) ∧
      (1 ∈ ks → ∃ p ≥ a, p.Prime ∧ (p + 2).Prime) := by
  induction h with
  | single p hp ho => simp [hp, ho]
  | step hp ho hk he hgap tail ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    refine ⟨hp, ho, by simp only [List.sum_cons]; omega, List.forall_mem_cons.2 ⟨hk, h4⟩, fun h => ?_⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, le_rfl, hp, by simpa [he] using h1⟩
    · obtain ⟨x, hx, h6⟩ := h5 h
      exact ⟨x, by omega, h6⟩

theorem OMA.solution : type_of% @OMA.S_mo_365392.main := by
  refine ⟨fun h N => ?_, fun h N => ?_⟩
  · obtain ⟨n, hn, -, -, r, ks, -, hc, hp⟩ := h (N + 3)
    obtain ⟨-, h3, hs, hpos, hone⟩ := C1 hc
    obtain ⟨h1, h4⟩ := K1 hpos (by omega)
    obtain ⟨p, hp, h⟩ := hone h1
    exact ⟨p, by omega, h⟩
  · obtain ⟨p, hp, h1, h2⟩ := h (N + 3)
    have ho := h1.eq_two_or_odd
    have hn : ¬ (p + 1).Prime := fun h => by rcases h.eq_two_or_odd <;> omega
    refine ⟨p + 1, by omega, by omega, hn, 1, [1], ⟨⟨one_pos, h1, h2⟩, fun s hs => hs.1⟩, ?_,
      by simp [gapWeight]⟩
    simpa using GapChain.step h1 (by omega) one_pos rfl
      (fun j h h' => by obtain rfl : j = p + 1 := (by omega); exact hn)
      (GapChain.single (p + 2) h2 (by omega))
