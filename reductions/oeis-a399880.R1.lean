import OMAStatements.S_oeis_a399880

namespace OMA.R_oeis_a399880_R1

open Filter OMA.S_oeis_a399880

/-- A prime divisor of `p - 1` at which the primitive-root order test fails. -/
private def obstructs (n : ℤ) (p q : ℕ) : Prop :=
  q.Prime ∧ q ∣ p - 1 ∧ (n : ZMod p) ^ ((p - 1) / q) = 1

/-- Primes surviving the tests with test primes at most `B`. -/
private noncomputable def sifted (n : ℤ) (B N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter fun p =>
    p.Prime ∧ (n : ZMod p) ≠ 0 ∧ ∀ q ≤ B, ¬ obstructs n p q

/-- Survivors that fail a test with a prime above `B`. -/
private noncomputable def tail (n : ℤ) (B N : ℕ) : Finset ℕ := by
  classical
  exact (sifted n B N).filter fun p => ∃ q, B < q ∧ obstructs n p q

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bf96b17767da8284d45ec48a42386c2d9fe263cc/reductions/ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.parts.i.R1.lean#L95-L107 (via LTS Wiki)
private theorem order_eq_sub_one_iff {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    orderOf (a : ZMod p) = p - 1 ↔
      ∀ q : ℕ, q.Prime → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h q hq hqd heq
    have hdvd := orderOf_dvd_of_pow_eq_one heq
    rw [h] at hdvd
    have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have h1 := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hpos hqd) hq.pos) hdvd
    have h2 := Nat.div_lt_self hpos hq.one_lt
    omega
  · intro h
    exact orderOf_eq_of_pow_and_pow_div_prime (Nat.sub_pos_of_lt hp.one_lt)
      (ZMod.pow_card_sub_one_eq_one ha) h

private theorem primitive_iff (n : ℤ) {p : ℕ} (hp : p.Prime) :
    orderOf (n : ZMod p) = p - 1 ↔ (n : ZMod p) ≠ 0 ∧ ∀ q, ¬ obstructs n p q := by
  let : Fact p.Prime := ⟨hp⟩
  have hm : 0 < p - 1 := by have := hp.two_le; omega
  constructor
  · intro ho
    have hz : (n : ZMod p) ≠ 0 := by
      intro hz
      rw [hz, orderOf_zero] at ho
      omega
    exact ⟨hz, fun q ⟨hq, hd, hw⟩ => (order_eq_sub_one_iff hp hz).mp ho q hq hd hw⟩
  · rintro ⟨hz, hs⟩
    exact (order_eq_sub_one_iff hp hz).mpr fun q hq hd hw => hs q ⟨hq, hd, hw⟩

private theorem card_partition (n : ℤ) (B N : ℕ) :
    primRootCount n N + (tail n B N).card = (sifted n B N).card := by
  classical
  have hset : sifted n B N \ tail n B N =
      (Finset.range (N + 1)).filter fun p => p.Prime ∧ orderOf (n : ZMod p) = p - 1 := by
    ext p
    simp only [Finset.mem_sdiff, sifted, tail, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hr, hp, hz, hs⟩, ht⟩
      refine ⟨hr, hp, (primitive_iff n hp).mpr ⟨hz, ?_⟩⟩
      intro q hq
      by_cases hqB : q ≤ B
      · exact hs q hqB hq
      · exact ht ⟨⟨hr, hp, hz, hs⟩, q, lt_of_not_ge hqB, hq⟩
    · rintro ⟨hr, hp, ho⟩
      obtain ⟨hz, hs⟩ := (primitive_iff n hp).mp ho
      exact ⟨⟨hr, hp, hz, fun q _ => hs q⟩, fun ⟨_, q, _, hq⟩ => hs q hq⟩
  have hsub : tail n B N ⊆ sifted n B N := Finset.filter_subset _ _
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [hset] at hcard
  exact hcard

private noncomputable def ratio (N k : ℕ) : ℝ := (k : ℝ) / (Nat.primeCounting N : ℝ)

private theorem ratio_partition (n : ℤ) (B N : ℕ) :
    ratio N (primRootCount n N) + ratio N (tail n B N).card =
      ratio N (sifted n B N).card := by
  unfold ratio
  rw [← add_div, ← Nat.cast_add, card_partition]

/-- The finite-sieve densities exist and approach the Artin product with its correction factor. -/
def H1 : Prop :=
  ∀ (n : ℤ) (b : ℕ) (c : ℤ) (k : ℕ), 1 < n.natAbs → 0 < k → Squarefree c → (0 < n → 0 < c) →
    (∀ (u : ℤ) (v : ℕ), 2 ≤ v → (b : ℤ) ^ 2 * c ≠ u ^ v) → n = ((b : ℤ) ^ 2 * c) ^ k →
    ∃ α : ℕ → ℝ, (∀ B, Tendsto (fun N => ratio N (sifted n B N).card) atTop (nhds (α B))) ∧
      Tendsto α atTop (nhds ((artinFactor c k : ℝ) * artinConstant))

/-- Among the truncated survivors the relative count of large-prime obstructions vanishes. -/
def H2 : Prop :=
  ∀ n : ℤ, 1 < n.natAbs → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ratio N (tail n B N).card < ε

/-- Combine the finite-cutoff density formula with control of the discarded survivors. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399880.main := by
  intro hlocal htail n b c k hn hk hc hs hp he
  obtain ⟨α, hα, hlimit⟩ := hlocal n b c k hn hk hc hs hp he
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨B, hB, hsmall⟩ := ((Metric.tendsto_nhds.mp hlimit (ε / 3) hε').and
    (htail n hn (ε / 3) hε')).exists
  filter_upwards [Metric.tendsto_nhds.mp (hα B) (ε / 3) hε', hsmall] with N hN ht
  have hnnt : 0 ≤ ratio N (tail n B N).card := by unfold ratio; positivity
  have hsplit := ratio_partition n B N
  rw [Real.dist_eq] at hB hN ⊢
  obtain ⟨hBlo, hBhi⟩ := abs_lt.mp hB
  obtain ⟨hNlo, hNhi⟩ := abs_lt.mp hN
  change |ratio N (primRootCount n N) - (artinFactor c k : ℝ) * artinConstant| < ε
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end OMA.R_oeis_a399880_R1
