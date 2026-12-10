import Research.PowerDigitDensity
import Research.FewDigitAsymptotics

namespace PeriodicFiveRuns

open Finset Filter Topology DecimalDigitCounts PowerSuffix

/-- Starting positions for which at least one of the requested offsets fails. -/
def exceptional (S : Finset ℕ) (k start m : ℕ) : Finset ℕ :=
  S.biUnion fun j => (range (10^(k+4))).filter fun i => fives (k+4) (3^(start+j+i)) < m

theorem exceptional_bound (S : Finset ℕ) (k start m : ℕ) :
    (exceptional S k start m).card ≤ S.card * (10000 * fewWays k m) := by
  unfold exceptional
  calc
    _ ≤ ∑ j ∈ S, ((range (10^(k+4))).filter fun i => fives (k+4) (3^(start+j+i)) < m).card :=
      card_biUnion_le
    _ ≤ ∑ _j ∈ S, (10000 * fewWays k m) := sum_le_sum fun j _ => suffix_few_bound k (start+j) m
    _ = _ := by simp

/-- Uniformly in the translate, an arbitrarily large fraction of starting positions
satisfy the digit requirement simultaneously at every prescribed offset. -/
theorem exceptional_rare (S : Finset ℕ) (m D : ℕ) :
    ∀ᶠ k in atTop, ∀ start, D * (exceptional S k start m).card < 10^(k+4) := by
  have hconv : Tendsto (fun k : ℕ => ((D * S.card : ℕ) : ℝ) * ((fewWays k m : ℝ) / 10^k))
      atTop (𝓝 0) := by
    simpa only [fewWays, mul_zero] using
      (tendsto_const_nhds (x := ((D * S.card : ℕ) : ℝ))).mul (FewDigitAsymptotics.binomial_tail m)
  filter_upwards [(tendsto_order.mp hconv).2 1 zero_lt_one] with k hk start
  have hp : 0 < (10 : ℝ)^k := by positivity
  change ((D * S.card : ℕ) : ℝ) * ((fewWays k m : ℝ) / 10^k) < 1 at hk
  rw [← mul_div_assoc, div_lt_one hp] at hk
  have hn : D * S.card * fewWays k m < 10^k := by exact_mod_cast hk
  calc
    _ ≤ D * (S.card * (10000 * fewWays k m)) := Nat.mul_le_mul_left D (exceptional_bound S k start m)
    _ = (D * S.card * fewWays k m) * 10000 := by ring
    _ < 10^k * 10000 := Nat.mul_lt_mul_of_pos_right hn (by decide)
    _ = 10^(k+4) := by rw [pow_add]; norm_num

theorem fives_periodic (k z q : ℕ) :
    fives (k+4) (3^(z+q*period k)) = fives (k+4) (3^z) := by
  have he := (exact_period k (q*period k)).2 (dvd_mul_left (period k) q)
  have hz : 3^(z+q*period k) ≡ 3^z [MOD width k] := by
    rw [pow_add]
    simpa using he.mul_left (3^z)
  have hw : width k = 10^(k+4) := by unfold width; rw [pow_add]; ring
  rw [hw] at hz
  calc
    _ = fives (k+4) (3^(z+q*period k) % 10^(k+4)) := (fives_mod _ _).symm
    _ = fives (k+4) (3^z % 10^(k+4)) := congrArg _ hz
    _ = _ := fives_mod _ _

/-- A good starting residue can be chosen in a single period. -/
theorem periodic_patterns_at (S : Finset ℕ) (m k start : ℕ)
    (hc : (exceptional S k start m).card < 10^(k+4)) :
    ∃ b, start ≤ b ∧ b < start + period k ∧
      ∀ q j : ℕ, j ∈ S → m ≤ fives (k+4) (3^(b+q*period k+j)) := by
  have hex : ∃ i ∈ range (10^(k+4)), i ∉ exceptional S k start m := by
    by_contra! hall
    have hsubset : range (10^(k+4)) ⊆ exceptional S k start m := by
      intro i hi
      exact hall i hi
    have h := card_le_card hsubset
    rw [card_range] at h
    omega
  obtain ⟨i, hi, hgood⟩ := hex
  have hT : 0 < period k := by unfold period; positivity
  refine ⟨start+i%period k, Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt i hT) _, ?_⟩
  intro q j hj
  have hg : m ≤ fives (k+4) (3^(start+j+i)) := by
    by_contra! hf
    exact hgood (mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hi, hf⟩⟩)
  have he : start+j+i = (start+i%period k+j)+(i/period k)*period k := by
    have e := Nat.mod_add_div i (period k)
    rw [Nat.mul_comm (period k)] at e
    omega
  rw [he, fives_periodic] at hg
  rw [show start+i%period k+q*period k+j = (start+i%period k+j)+q*period k by omega,
    fives_periodic]
  exact hg

/-- Any finite pattern occurs periodically at all sufficiently large precisions,
with a successful starting exponent in every window of one period. -/
theorem periodic_patterns (S : Finset ℕ) (m : ℕ) :
    ∀ᶠ k in atTop, ∀ start : ℕ, ∃ b, start ≤ b ∧ b < start + period k ∧
      ∀ q j : ℕ, j ∈ S → m ≤ fives (k+4) (3^(b+q*period k+j)) := by
  filter_upwards [exceptional_rare S m 1] with k hk start
  exact periodic_patterns_at S m k start (by simpa only [one_mul] using hk start)

theorem periodic_runs (L m start : ℕ) :
    ∃ k b, start ≤ b ∧ 0 < 500 * 10^k ∧ ∀ q j : ℕ, j < L →
      m ≤ fives (k+4) (3^(b+q*(500*10^k)+j)) := by
  obtain ⟨k, hk⟩ := (periodic_patterns (range L) m).exists
  obtain ⟨b, hb, _, h⟩ := hk start
  exact ⟨k, b, hb, by positivity, fun q j hj => h q j (mem_range.mpr hj)⟩

end PeriodicFiveRuns
