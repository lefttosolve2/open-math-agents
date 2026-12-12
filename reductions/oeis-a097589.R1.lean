import OMAStatements.S_oeis_a097589

-- Reduction oeis-a097589.R1 of A097589: a(n) = Sum_{i=1..n} A005235(i).
-- Credit: @para1lel
-- Separate bounded Fortunate excesses from the contribution of the large gaps.

namespace OMA.R_oeis_a097589_R1

open Filter Topology
open OMA.S_oeis_a097589 (fortunate)

/-- The bounded-cap means have limits that approach the conjectured excess. -/
def H1 : Prop :=
  let p (i : ℕ) : ℝ := Nat.nth Nat.Prime i
  let e (i : ℕ) : ℝ := (fortunate (i + 1) : ℝ) - p i
  ∃ L : ℕ → ℝ,
    (∀ C : ℕ, Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, min (e i) ((C : ℝ) * p i)) / ∑ i ∈ Finset.range n, p i)
      atTop (𝓝 (L C))) ∧ Tendsto L atTop (𝓝 (Real.pi / 2 - 1))

/-- Uniform integrability with weights proportional to the cutoff primes. -/
def H2 : Prop :=
  let p (i : ℕ) : ℝ := Nat.nth Nat.Prime i
  let e (i : ℕ) : ℝ := (fortunate (i + 1) : ℝ) - p i
  ∀ ε : ℝ, 0 < ε → ∀ᶠ C : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    (∑ i ∈ Finset.range n, max (e i - (C : ℝ) * p i) 0) / ∑ i ∈ Finset.range n, p i < ε

/-- Every prime divisor of a candidate offset exceeds the primorial cutoff. -/
theorem cutoff_lt_fortunate (i : ℕ) : Nat.nth Nat.Prime i < fortunate (i + 1) := by
  let p := Nat.nth Nat.Prime i
  let M := primorial p
  let A : Set ℕ := {a | 1 < a ∧ (M + a).Prime}
  have hA : A.Nonempty := by
    obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (M + 2)
    refine ⟨q - M, ?_⟩
    change 1 < q - M ∧ (M + (q - M)).Prime
    exact ⟨by omega, by rwa [show M + (q - M) = q by omega]⟩
  have hmem : sInf A ∈ A := Nat.sInf_mem hA
  change 1 < sInf A ∧ (M + sInf A).Prime at hmem
  have hcut : p < sInf A := by
    by_contra! hle
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (show sInf A ≠ 1 by omega)
    have hrle := Nat.le_of_dvd (show 0 < sInf A by omega) hrd
    have hrM : r ∣ M := hr.dvd_primorial_iff.2 (hrle.trans hle)
    have hre := (hmem.2.eq_one_or_self_of_dvd r (dvd_add hrM hrd)).resolve_left hr.ne_one
    have hM : 0 < M := primorial_pos _
    omega
  change p < sInf A
  exact hcut

theorem primeSum_pos {n : ℕ} (hn : 0 < n) :
    0 < ∑ i ∈ Finset.range n, (Nat.nth Nat.Prime i : ℝ) := by
  apply Finset.sum_pos
  · intro i hi
    exact_mod_cast (Nat.prime_nth_prime i).pos
  · exact ⟨0, Finset.mem_range.mpr hn⟩

theorem sum_split (s : Finset ℕ) (f p cap : ℕ → ℝ)
    (hp : (∑ i ∈ s, p i) ≠ 0) :
    (∑ i ∈ s, f i) / (∑ i ∈ s, p i) =
      1 + ((∑ i ∈ s, min (f i - p i) (cap i)) / (∑ i ∈ s, p i) +
        (∑ i ∈ s, max (f i - p i - cap i) 0) / (∑ i ∈ s, p i)) := by
  have hsum : (∑ i ∈ s, f i) = (∑ i ∈ s, p i) +
      ∑ i ∈ s, (min (f i - p i) (cap i) + max (f i - p i - cap i) 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rcases le_total (f i - p i) (cap i) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      ring
  rw [hsum, add_div, div_self hp, Finset.sum_add_distrib, add_div]

theorem shifted_fortunate_sum (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, (fortunate i : ℝ)) =
      ∑ i ∈ Finset.range n, (fortunate (i + 1) : ℝ) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a097589.main := by
  rintro ⟨L, hL, hlim⟩ htail
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨C, hC, hLC⟩ := ((htail (ε / 3) (by positivity)).and
    (Metric.tendsto_nhds.1 hlim (ε / 3) (by positivity))).exists
  filter_upwards [hC, Metric.tendsto_nhds.1 (hL C) (ε / 3) (by positivity),
    eventually_ge_atTop (1 : ℕ)] with n ht hc hn
  let p (i : ℕ) : ℝ := Nat.nth Nat.Prime i
  let f (i : ℕ) : ℝ := fortunate (i + 1)
  let S := ∑ i ∈ Finset.range n, p i
  let B := (∑ i ∈ Finset.range n, min (f i - p i) ((C : ℝ) * p i)) / S
  let T := (∑ i ∈ Finset.range n, max (f i - p i - (C : ℝ) * p i) 0) / S
  change T < ε / 3 at ht
  change dist B (L C) < ε / 3 at hc
  have hS : 0 < S := primeSum_pos hn
  have ht0 : 0 ≤ T := div_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _) hS.le
  have hs : (∑ i ∈ Finset.Icc 1 n, (fortunate i : ℝ)) / S = 1 + (B + T) := by
    rw [shifted_fortunate_sum n]
    exact sum_split (Finset.range n) f p (fun i => C * p i) hS.ne'
  change dist ((∑ i ∈ Finset.Icc 1 n, (fortunate i : ℝ)) / S) (Real.pi / 2) < ε
  rw [hs, Real.dist_eq, abs_lt]
  rw [Real.dist_eq, abs_lt] at hc hLC
  constructor <;> linarith

end OMA.R_oeis_a097589_R1
