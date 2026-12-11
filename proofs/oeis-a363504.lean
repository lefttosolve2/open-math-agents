import OMAStatements.S_oeis_a363504
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic

open scoped BigOperators
open OMA.S_oeis_a363504

namespace A363504Proof

private lemma sel_prime {r : ℕ} (hr : r.Prime) : selectedPrime r = 2 := by
  simp [selectedPrime, Nat.primeFactorsList_prime hr, Nat.nth_prime_zero_eq_two]

private lemma sel_pow {r : ℕ} (hr : r.Prime) (k : ℕ) :
    selectedPrime (r^k) = Nat.nth Nat.Prime (k-1) := by
  simp [selectedPrime, hr.primeFactorsList_pow]

private lemma sel_mul_pow {r : ℕ} (hr : r.Prime) (t : ℕ) :
    selectedPrime (2^t*r) = Nat.nth Nat.Prime t := by
  have hlen := (Nat.perm_primeFactorsList_mul (pow_ne_zero t (by decide : (2 : ℕ) ≠ 0)) hr.ne_zero).length_eq
  simp only [List.length_append, Nat.prime_two.primeFactorsList_pow,
    List.length_replicate, Nat.primeFactorsList_prime hr, List.length_singleton] at hlen
  simp [selectedPrime, hlen]

private lemma hex (s : Finset ℕ) (p : ℕ) (hp : 0 < p) : ∃ m, 0 < m ∧ p ∣ m ∧ m ∉ s :=
  ⟨p * (s.sup id + 1), Nat.mul_pos hp (by omega), dvd_mul_right _ _, fun hm => by
    have : p * (s.sup id + 1) ≤ s.sup id := Finset.le_sup (f := id) hm
    have := Nat.le_mul_of_pos_left (s.sup id + 1) hp; omega⟩

private noncomputable def seq : ℕ → ℕ × Finset ℕ
  | 0 => (1, {1})
  | 1 => (2, {1, 2})
  | n + 2 =>
    let s := seq (n + 1)
    let m := Nat.find (hex s.2 (selectedPrime s.1) (Nat.prime_nth_prime _).pos)
    (m, insert m s.2)

private lemma seq_hist (n : ℕ) :
    (seq n).2 = (Finset.range (n + 1)).image (fun i => (seq i).1) := by
  classical
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    cases n with
    | zero => ext x; simp [seq, Finset.range_add_one]; tauto
    | succ n =>
      change insert _ (seq (n + 1)).2 = _
      rw [Finset.range_add_one (n := n + 2), Finset.image_insert, ← ih]; rfl

lemma exists_greedy : ∃ a, Greedy a := by
  classical
  refine ⟨fun n => (seq n).1, rfl, rfl, fun n => ?_⟩
  have hf := Nat.find_spec (hex (seq (n + 1)).2 (selectedPrime (seq (n + 1)).1) (Nat.prime_nth_prime _).pos)
  have hmem (m : ℕ) : m ∈ (seq (n + 1)).2 ↔ ∃ i ≤ n + 1, (seq i).1 = m := by
    rw [seq_hist]; simp only [Finset.mem_image, Finset.mem_range]; constructor <;> rintro ⟨i, hi, e⟩ <;> exact ⟨i, by omega, e⟩
  exact ⟨⟨hf.1, hf.2.1, fun i hi e => hf.2.2 ((hmem _).mpr ⟨i, hi, e⟩)⟩,
    fun m hm => Nat.find_min' _ ⟨hm.1, hm.2.1, fun h => by obtain ⟨i, hi, e⟩ := (hmem m).mp h; exact hm.2.2 i hi e⟩⟩

lemma full_of_greedy (a : ℕ → ℕ) (ha : Greedy a) :
    Function.Injective a ∧ Set.range a = Set.Ioi 0 := by
  classical
  obtain ⟨h0, h1, hs⟩ := ha
  let p (n : ℕ) := selectedPrime (a (n + 1))
  have hprime (n : ℕ) : (p n).Prime := Nat.prime_nth_prime _
  have hgt (n : ℕ) : 1 < a (n + 1) := by
    cases n with
    | zero => change 1 < a 1; omega
    | succ n =>
      have : p n ≤ a (n + 2) := Nat.le_of_dvd (hs n).1.1 (hs n).1.2.1
      have := (hprime n).two_le; change 1 < a (n + 2); omega
  have hinj : Function.Injective a := by
    have hnot : ∀ i j, i < j → a i ≠ a j := fun i j hij => by
      cases j with
      | zero => omega
      | succ j =>
        cases j with
        | zero =>
          obtain rfl : i = 0 := by omega
          change a 0 ≠ a 1; omega
        | succ j => exact (hs j).1.2.2 i (by omega)
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hnot i j h)
    · exact h
    · exact absurd hij.symm (hnot j i h)
  have hlarge (B : ℕ) : ∃ N, ∀ n ≥ N, B < a n := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (hinj.nat_tendsto_atTop.eventually (Filter.eventually_ge_atTop (B + 1)))
    exact ⟨N, fun n hn => by have := hN n hn; omega⟩
  have hfull (q : ℕ) (hrec : ∀ N, ∃ n ≥ N, p n = q) (m : ℕ) (hm : 0 < m) (hqm : q ∣ m) :
      m ∈ Set.range a := by
    by_contra hmiss
    have hmiss' : ∀ i, a i ≠ m := by simpa [Set.mem_range] using hmiss
    obtain ⟨N, hN⟩ := hlarge m
    obtain ⟨n, hn, hpn⟩ := hrec N
    have hle := (hs n).2 ⟨hm, show p n ∣ m from hpn ▸ hqm, fun i _ => hmiss' i⟩
    have := hN (n + 2) (by omega); omega
  have htwo : ∀ N, ∃ n ≥ N, p n = 2 := by
    by_contra h; push Not at h; obtain ⟨N, hN⟩ := h
    let B := 2 + ∑ i ∈ Finset.range (N + 2), a i
    have hearly (i : ℕ) (hi : i ≤ N + 1) : a i < B := by
      have := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_range.mpr (by omega : i < N + 2))
      dsimp [B]; omega
    have hbound (n : ℕ) (hn : N ≤ n) : p n ≤ B := by
      by_contra hbig
      have hmiss : ∀ i, a i ≠ p n := fun i heq => by
        by_cases hi : i ≤ N + 1
        · have := hearly i hi; omega
        · exact hN (i - 1) (by omega) (by show selectedPrime (a (i - 1 + 1)) = 2; rw [Nat.sub_add_cancel (by omega), heq, sel_prime (hprime n)])
      have hle := (hs n).2 ⟨(hprime n).pos, dvd_rfl, fun i _ => hmiss i⟩
      have hge : p n ≤ a (n + 2) := Nat.le_of_dvd (hs n).1.1 (hs n).1.2.1
      have heq : a (n + 2) = p n := by omega
      exact hN (n + 1) (by omega) (by show selectedPrime (a (n + 2)) = 2; rw [heq, sel_prime (hprime n)])
    let k := B + 2
    have hpowmiss (r : ℕ) (hr : r.Prime) (i : ℕ) : a i ≠ r ^ k := fun heq => by
      by_cases hi : i ≤ N + 1
      · have := hearly i hi; have : k < 2 ^ k := Nat.lt_two_pow_self
        have : 2 ^ k ≤ r ^ k := Nat.pow_le_pow_left hr.two_le k; dsimp [k] at *; omega
      · have hb := hbound (i - 1) (by omega)
        have hidx := Nat.add_two_le_nth_prime (k - 1)
        have : p (i - 1) = Nat.nth Nat.Prime (k - 1) := by
          show selectedPrime (a (i - 1 + 1)) = _; rw [Nat.sub_add_cancel (by omega), heq, sel_pow hr]
        dsimp [k] at *; omega
    obtain ⟨K, hK⟩ := hlarge (B ^ k)
    let n := max K N
    have hle := (hs n).2 ⟨pow_pos (hprime n).pos _, dvd_pow_self _ (by dsimp [k]; omega), fun i _ => hpowmiss (p n) (hprime n) i⟩
    have : (p n) ^ k ≤ B ^ k := Nat.pow_le_pow_left (hbound n (le_max_right _ _)) k
    have := hK (n + 2) (by dsimp [n]; omega); omega
  have hprec (q : ℕ) (hq : q.Prime) : ∀ N, ∃ n ≥ N, p n = q := by
    let t := Nat.count Nat.Prime q
    have hqn : Nat.nth Nat.Prime t = q := Nat.nth_count hq
    by_cases ht : t = 0
    · simpa only [show q = 2 by simpa [ht, Nat.nth_prime_zero_eq_two] using hqn.symm] using htwo
    intro N
    let B := 2 + ∑ i ∈ Finset.range (N + 2), a i
    obtain ⟨r, hrB, hr⟩ := Nat.exists_infinite_primes (B + 1)
    let m := 2 ^ t * r
    have hm : B < m := by have := Nat.le_mul_of_pos_left r (pow_pos (by decide : 0 < 2) t); dsimp [m]; omega
    obtain ⟨i, hi⟩ := hfull 2 htwo m (by omega) (dvd_mul_of_dvd_left (dvd_pow_self 2 ht) _)
    have hiN : N + 1 < i := by
      by_contra hn
      have := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_range.mpr (by omega : i < N + 2))
      dsimp [B] at hm; omega
    refine ⟨i - 1, by omega, ?_⟩
    show selectedPrime (a (i - 1 + 1)) = q
    rw [Nat.sub_add_cancel (by omega), hi, sel_mul_pow hr, hqn]
  refine ⟨hinj, Set.ext fun m => ⟨?_, ?_⟩⟩
  · rintro ⟨n, rfl⟩
    cases n with
    | zero => change 0 < a 0; omega
    | succ n => have := hgt n; change 0 < a (n + 1); omega
  · intro hm
    change 0 < m at hm
    by_cases hm1 : m = 1
    · exact ⟨0, by omega⟩
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact hfull q (hprec q hq) m hm hqm

end A363504Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a363504.main :=
  ⟨A363504Proof.exists_greedy, A363504Proof.full_of_greedy⟩
