import Mathlib

/-! Simultaneous chains of proper divisors among the prime-base values of A283450. -/

namespace PrimePolynomialChains

def value (n a : ℕ) := n * (a^n - 1) + 1

private theorem restored {n a : ℕ} (hn : 0 < n) (ha : 0 < a) :
    value n a + (n-1) = n * a^n := by
  have hp : 1 ≤ a^n := Nat.pow_pos ha
  unfold value
  rw [Nat.mul_sub, Nat.mul_one]
  have h := Nat.mul_le_mul_left n hp
  omega

private theorem congruent {a b M : ℕ} (n : ℕ) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (h : a ≡ b [MOD M]) : value n a ≡ value n b [MOD M] := by
  apply Nat.ModEq.add_right_cancel' (n-1)
  rw [restored hn ha, restored hn hb]
  exact (h.pow n).mul_left n

theorem anchor_coprime {n a : ℕ} (hn : 2 ≤ n) (ha : a.Prime) (hna : n < a) :
    a.Coprime (value n a) := by
  apply ha.coprime_iff_not_dvd.mpr
  intro hd
  have hpow : a ∣ a^n := dvd_pow_self _ (by omega)
  have hsum : a ∣ value n a + (n-1) := by
    rw [restored (by omega) ha.pos]
    exact dvd_mul_of_dvd_right hpow n
  have hminus : a ∣ n-1 := (Nat.dvd_add_iff_right hd).mpr hsum
  exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < n-1) (by omega : n-1 < a)) hminus

private theorem value_strict {a b n : ℕ} (hn : 0 < n) (ha : 0 < a) (hab : a < b) :
    value n a < value n b := by
  have e := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hab (by omega : n ≠ 0)) hn
  have h₁ := restored (a := a) hn ha
  have h₂ := restored (a := b) hn (by omega)
  omega

/-- Every admissible anchor prime has arbitrarily large prime successors preserving
all the indicated polynomial values as proper divisors. -/
theorem common_successor (S : Finset ℕ) (a B : ℕ) (ha : a.Prime)
    (hS : ∀ n ∈ S, 2 ≤ n ∧ n < a) :
    ∃ p, max B a < p ∧ p.Prime ∧ ∀ n ∈ S, value n a ∣ value n p ∧ value n a < value n p := by
  let M := ∏ n ∈ S, value n a
  have hM : 0 < M := Finset.prod_pos fun _ _ => Nat.succ_pos _
  have hc : a.Coprime M := Nat.coprime_prod_right_iff.mpr fun n hn =>
    anchor_coprime (hS n hn).1 ha (hS n hn).2
  obtain ⟨p,hp,hprime,he⟩ := Nat.forall_exists_prime_gt_and_modEq (max B a) hM.ne' hc
  refine ⟨p,hp,hprime,fun n hn => ⟨?_,value_strict (by have := (hS n hn).1; omega) ha.pos
    (lt_of_le_of_lt (le_max_right _ _) hp)⟩⟩
  have hs := congruent n (by have := (hS n hn).1; omega) hprime.pos ha.pos he
  exact (hs.dvd_iff (Finset.dvd_prod_of_mem _ hn)).mpr dvd_rfl

/-- Starting from any prime above the exponents, all the polynomial sequences
grow strictly and form divisibility chains along the same increasing prime bases. -/
theorem infinite_chains (S : Finset ℕ) (a : ℕ) (ha : a.Prime)
    (hS : ∀ n ∈ S, 2 ≤ n ∧ n < a) :
    ∃ u : ℕ → ℕ, u 0 = a ∧ StrictMono u ∧ (∀ i, (u i).Prime) ∧
      ∀ n ∈ S, StrictMono (fun i => value n (u i)) ∧
        ∀ i j, i ≤ j → value n (u i) ∣ value n (u j) := by
  classical
  let A := {p : ℕ // p.Prime ∧ a ≤ p}
  have hs (p : A) := common_successor S p.val 0 p.property.1 (fun n hn =>
    ⟨(hS n hn).1,lt_of_lt_of_le (hS n hn).2 p.property.2⟩)
  let next (p : A) : A := ⟨(hs p).choose,(hs p).choose_spec.2.1,
    p.property.2.trans (lt_of_le_of_lt (le_max_right _ _) (hs p).choose_spec.1).le⟩
  let u (i : ℕ) : A := next^[i] ⟨a,ha,le_rfl⟩
  have step (i : ℕ) : u (i+1) = next (u i) := Function.iterate_succ_apply' _ _ _
  have hu : StrictMono (fun i => (u i).val) := strictMono_nat_of_lt_succ fun i => by
    rw [step]
    exact lt_of_le_of_lt (le_max_right _ _) (hs (u i)).choose_spec.1
  refine ⟨fun i => (u i).val,rfl,hu,fun i => (u i).property.1,fun n hn => ⟨?_,?_⟩⟩
  · exact fun i j h => value_strict (by have := (hS n hn).1; omega) (u i).property.1.pos (hu h)
  · intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact dvd_rfl
    | succ j _ ih =>
      apply ih.trans
      change value n (u j).val ∣ value n (u (j+1)).val
      rw [step]
      exact ((hs (u j)).choose_spec.2.2 n hn).1

/-- A single increasing sequence of primes eventually gives a proper divisibility
chain for each exponent n≥2, simultaneously over all natural n. -/
theorem diagonal_chains (B : ℕ) :
    ∃ u : ℕ → ℕ, B < u 0 ∧ StrictMono u ∧ (∀ i, (u i).Prime) ∧
      ∀ n i j, 2 ≤ n → n ≤ i+2 → i < j →
        value n (u i) ∣ value n (u j) ∧ value n (u i) < value n (u j) := by
  classical
  let A (i : ℕ) := {p : ℕ // p.Prime ∧ i+2 < p}
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (B+3)
  have hs (i : ℕ) (x : A i) := common_successor (Finset.Icc 2 (i+2)) x.val (x.val+1)
    x.property.1 (fun n hn => ⟨(Finset.mem_Icc.mp hn).1,
      lt_of_le_of_lt (Finset.mem_Icc.mp hn).2 x.property.2⟩)
  let next (i : ℕ) (x : A i) : A (i+1) :=
    ⟨(hs i x).choose, (hs i x).choose_spec.2.1, by
      have h := (hs i x).choose_spec.1
      have h' := x.property.2
      omega⟩
  let u (i : ℕ) : A i := Nat.rec (motive := A) ⟨p,hprime,by change 2 < p; omega⟩ next i
  have step (i : ℕ) : u (i+1) = next i (u i) := rfl
  have hu : StrictMono (fun i => (u i).val) := strictMono_nat_of_lt_succ fun i => by
    rw [step]
    exact lt_of_le_of_lt (le_max_right _ _) (hs i (u i)).choose_spec.1
  refine ⟨fun i => (u i).val, show B < p by omega, hu, fun i => (u i).property.1,
    fun n i j hn hi hij => ⟨?_, value_strict (by omega) (u i).property.1.pos (hu hij)⟩⟩
  have factors (j : ℕ) (hij : i ≤ j) : value n (u i).val ∣ value n (u j).val := by
    induction j, hij using Nat.le_induction with
    | base => exact dvd_rfl
    | succ j hj ih =>
      apply ih.trans
      rw [step]
      exact ((hs j (u j)).choose_spec.2.2 n (Finset.mem_Icc.mpr ⟨hn,by omega⟩)).1
  exact factors j hij.le

/-- At the i+1-th base, every exponent from two through i+2 yields a
composite number. The same sequence works for all cutoffs. -/
theorem diagonal_composites (B : ℕ) :
    ∃ u : ℕ → ℕ, B < u 0 ∧ StrictMono u ∧ (∀ i, (u i).Prime) ∧
      ∀ i n, 2 ≤ n → n ≤ i+2 → ¬ (value n (u (i+1))).Prime := by
  obtain ⟨u,hB,hu,hp,hd⟩ := diagonal_chains B
  refine ⟨u,hB,hu,hp,fun i n hn hi hprime => ?_⟩
  obtain ⟨hdiv,hlt⟩ := hd n i (i+1) hn hi (Nat.lt_succ_self i)
  have hpow : 1 < u i ^ n := one_lt_pow₀ (hp i).one_lt (by omega)
  have hpos := Nat.mul_pos (by omega : 0 < n) (by omega : 0 < u i^n-1)
  have hv : 1 < value n (u i) := by unfold value; omega
  rcases (Nat.dvd_prime hprime).mp hdiv with h|h <;> omega

#print axioms diagonal_composites
#print axioms diagonal_chains
#print axioms common_successor
#print axioms infinite_chains
end PrimePolynomialChains
