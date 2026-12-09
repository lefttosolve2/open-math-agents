import OMAReductions.R_oeis_a335654_R1

/-!
OEIS A335654. Reduction of R1.H2, the divisibility-by-9 step.
Credit: @survexman. Mirrors the merged reduction R1.H1.R1 of the divisibility-by-8 step
by @green87945 and reuses its lemmas (unit box, `six`, `smallIndex`, `covered`, `excluded`,
`coverBases`, `smoothNecessary`), which rest on @perturbedmuffin's coindex classification
(#146706); statement by @SudharsanAnimations.

Proved here: if `InSeq m` and `9 ∤ m`, then `m` has a prime factor outside {2,3,7}
(on the support {2,3,7}, `smoothNecessary` forces `72 ∣ m`), `1` lies in a quadruple,
and either `7 ∣ m`, in which case `8,9,5 ∤ m` and every divisor `f ≤ m/6` must belong to
`quadElems m`, or `7 ∤ m`, in which case every element `e` satisfies `10 e < m`.
The remaining hypotheses ask for a missing divisor in these two residual regimes.
H2 coincides with H2 of R1.H1.R1; H1 is the analogue of its H1 with `9 ∤ m` in place of `8 ∤ m`.
-/

namespace OMA.R_oeis_a335654_R1_H2_R1
open OMA.S_oeis_a335654 OMA.R_oeis_a335654_R1

-- Without 7, all participants lie strictly below m/10; find a gap below one of them.
def H1 : Prop := ∀ m : ℕ, 0 < m → 6 ∣ m → ¬ 7 ∣ m → ¬ 9 ∣ m →
  (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7) →
  1 ∈ quadElems m → (∀ e ∈ quadElems m, 10 * e < m) →
  ∃ e f : ℕ, e ∈ quadElems m ∧ f ∣ m ∧ f < e ∧ f ∉ quadElems m

-- With 7, every divisor up to m/6 would have to participate; find one that does not.
def H2 : Prop := ∀ m : ℕ, 0 < m → 42 ∣ m → ¬ 8 ∣ m → ¬ 9 ∣ m → ¬ 5 ∣ m →
  (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 11 ≤ p) → 1 ∈ quadElems m →
  ∃ f : ℕ, f ∣ m ∧ 6 * f ≤ m ∧ f ∉ quadElems m

-- Initial segments are downward closed among divisors.
lemma down {m e f : ℕ} (hm : InSeq m) (he : e ∈ quadElems m) (hf : f ∣ m) (hle : f ≤ e) :
    f ∈ quadElems m := by
  obtain ⟨h, k, _, _, eq⟩ := hm
  rw [eq] at he ⊢
  exact first_closed he (Nat.mem_divisors.mpr ⟨hf, h.ne'⟩) hle

lemma box {m e : ℕ} (hm : 0 < m) (he : e ∈ quadElems m) :
    ∃ x y z w : ℕ, x ∣ m ∧ y ∣ m ∧ z ∣ m ∧ w ∣ m ∧ 0 < x ∧ x < y ∧ y < z ∧ z < w ∧
      x ^ 2 + y ^ 2 + z ^ 2 = w ^ 2 ∧ (e = x ∨ e = y ∨ e = z ∨ e = w) := by
  simp only [quadElems, Finset.mem_filter, Nat.mem_divisors] at he
  obtain ⟨_, x, hx, y, hy, z, hz, w, hw, hxy, hyz, eq, he⟩ := he
  have hp := Nat.pos_of_dvd_of_pos hx.1 hm
  exact ⟨x, y, z, w, hx.1, hy.1, hz.1, hw.1, hp, hxy, hyz, lt_hyp hp eq, eq, he⟩

lemma sq4 (n : ℕ) : n ^ 2 % 4 = n % 2 := by
  rw [Nat.pow_mod]
  have h : n % 4 < 4 := by omega
  interval_cases h' : n % 4 <;> norm_num <;> omega

lemma sq3 (n : ℕ) : n ^ 2 % 3 = if 3 ∣ n then 0 else 1 := by
  rw [Nat.pow_mod]
  have h : n % 3 < 3 := by omega
  split <;> interval_cases h' : n % 3 <;> norm_num <;> omega

lemma sq7 (n : ℕ) : n ^ 2 % 7 ≠ 6 := by
  rw [Nat.pow_mod]
  have h : n % 7 < 7 := by omega
  interval_cases n % 7 <;> norm_num

-- A box through 1 always has two even edges and an odd diagonal.
lemma unitBox {m : ℕ} (hm : InSeq m) :
    ∃ y z w : ℕ, y ∣ m ∧ z ∣ m ∧ w ∣ m ∧ 1 < y ∧ y < z ∧ z < w ∧
      2 ∣ y ∧ 2 ∣ z ∧ ¬ 2 ∣ w ∧ 1 + y ^ 2 + z ^ 2 = w ^ 2 := by
  obtain ⟨k, hg⟩ := hm.2
  obtain ⟨e, he⟩ := hg.1
  have ep := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1 hm.1
  obtain ⟨x, y, z, w, hx, hy, hz, hw, hpos, hxy, hyz, hzw, eq, hu⟩ :=
    box hm.1 (down hm he (one_dvd m) ep)
  have : x = 1 := by omega
  subst x
  simp only [one_pow] at eq
  have := sq4 y
  have := sq4 z
  have := sq4 w
  exact ⟨y, z, w, hy, hz, hw, hxy, hyz, hzw, by omega, by omega, by omega, eq⟩

lemma six {m : ℕ} (hm : InSeq m) : 6 ∣ m := by
  obtain ⟨y, z, w, hy, hz, hw, _, _, _, ey, _, _, eq⟩ := unitBox hm
  have := ey.trans hy
  by_contra h
  have no (t : ℕ) (ht : t ∣ m) : t ^ 2 % 3 = 1 := by
    have : ¬ 3 ∣ t := fun a => by have := a.trans ht; omega
    simp [sq3, this]
  have := no y hy
  have := no z hz
  have := no w hw
  omega

-- In a counterexample the only possible small coindices are 6 and 7,
-- and even those require the prime 7.
lemma smallIndex {m e : ℕ} (hm : 0 < m) (bad : ¬ 72 ∣ m) (he : e ∈ quadElems m)
    (large : m ≤ 10 * e) : 7 ∣ m ∧ (m = 6 * e ∨ m = 7 * e) := by
  obtain ⟨x, y, z, w, hx, hy, hz, hw, _, hxy, hyz, hzw, eq, which⟩ := box hm he
  rcases quad_classify hm hx hy hz hw hxy hyz eq (by omega) with
    ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact ⟨⟨z, b⟩, by omega⟩
  · exact (bad ⟨x, d⟩).elim

lemma covered {m e : ℕ} (hm : InSeq m) (h7 : 7 ∣ m) (he : e ∣ m) (hle : 6 * e ≤ m) :
    e ∈ quadElems m := by
  have := six hm
  obtain ⟨t, rfl⟩ : 42 ∣ m := by omega
  have ht := hm.1
  apply down hm (e := 7 * t) _ he (by omega)
  exact quad_mem (x := 2 * t) (y := 3 * t) (z := 6 * t) (w := 7 * t) (by omega)
    ⟨21, by ring⟩ ⟨14, by ring⟩ ⟨7, by ring⟩ ⟨6, by ring⟩
    (by omega) (by omega) (by ring) (by simp)

lemma excluded {m : ℕ} (hm : InSeq m) (h7 : 7 ∣ m) (bad : ¬ 72 ∣ m) :
    ¬ 8 ∣ m ∧ ¬ 9 ∣ m ∧ ¬ 5 ∣ m := by
  have pos := hm.1
  have outside (d : ℕ) (lo : 8 ≤ d) (hi : d ≤ 10) : ¬ d ∣ m := by
    rintro ⟨e, eq⟩
    have low : 8 * e ≤ m := by rw [eq]; gcongr
    have high : m ≤ 10 * e := by rw [eq]; gcongr
    have he := covered hm h7 (show e ∣ m by rw [eq]; simp) (by omega)
    have := smallIndex pos bad he high
    omega
  have := outside 8 (by decide) (by decide)
  have := outside 9 (by decide) (by decide)
  have := outside 10 (by decide) (by decide)
  have := six hm
  omega

-- If all prime factors are 2,3,7 then any divisor ≥ 5 contains
-- one of the four small coindices 6,7,8,9 as a factor.
lemma coverBases {m : ℕ} (supp : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p = 3 ∨ p = 7)
    (d : ℕ) (hd : d ∣ m) (big : 5 ≤ d) : 6 ∣ d ∨ 7 ∣ d ∨ 8 ∣ d ∨ 9 ∣ d := by
  have split (a : ℕ) (ha : a ∣ m) (h : 1 < a) : 2 ∣ a ∨ 3 ∣ a ∨ 7 ∣ a := by
    obtain ⟨p, hp, pa⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
    rcases supp p hp (pa.trans ha) with rfl | rfl | rfl <;> tauto
  have again (k : ℕ) (hk : k ∣ d) (lt : k < d) :
      ∃ t : ℕ, d = k * t ∧ (2 ∣ t ∨ 3 ∣ t ∨ 7 ∣ t) := by
    obtain ⟨t, eq⟩ := hk
    have one : 1 < t := by nlinarith
    exact ⟨t, eq, split t ((show t ∣ d by rw [eq]; simp).trans hd) one⟩
  rcases split d hd (by omega) with h | h | h
  · obtain ⟨t, eq, hs⟩ := again 2 h (by omega)
    by_cases four : 4 ∣ d
    · obtain ⟨s, es, hs'⟩ := again 4 four (by omega)
      omega
    · omega
  · obtain ⟨t, eq, hs⟩ := again 3 h (by omega)
    omega
  · tauto

/-- Divisibility by 72 holds on arbitrary powers of 2, 3, 7. -/
theorem smoothNecessary {m : ℕ} (hm : InSeq m)
    (supp : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p = 3 ∨ p = 7) : 72 ∣ m := by
  obtain ⟨y, z, w, hy, hz, hw, h1, h2, h3, ey, ez, ow, eq⟩ := unitBox hm
  have diag := coverBases supp w hw (by omega)
  by_contra bad
  by_cases h7 : 7 ∣ m
  · obtain ⟨n8, n9, _⟩ := excluded hm h7 bad
    have nw : ¬ 9 ∣ w := fun a => n9 (a.trans hw)
    have w7 : 7 ∣ w := by omega
    have w0 : 7 ∣ w ^ 2 := dvd_pow w7 (by decide)
    have avoid (i j : ℕ) (e : 1 + i ^ 2 + j ^ 2 = w ^ 2) : ¬ 7 ∣ i := by
      intro h
      have a : 7 ∣ i ^ 2 := dvd_pow h (by decide)
      have := sq7 j
      omega
    have cap (i : ℕ) (hi : i ∣ m) (no : ¬ 7 ∣ i) : i ≤ 12 := by
      by_contra large
      have := coverBases supp i hi (by omega)
      have ni8 : ¬ 8 ∣ i := fun a => n8 (a.trans hi)
      have ni9 : ¬ 9 ∣ i := fun a => n9 (a.trans hi)
      obtain ⟨t, et⟩ : 6 ∣ i := by omega
      have ht : t ∣ i := by rw [et]; simp
      have big : 5 ≤ t := by
        by_contra hh
        interval_cases t <;> omega
      have := coverBases supp t (ht.trans hi) big
      omega
    have cy := cap y hy (avoid y z eq)
    have cz := cap z hz (avoid z y (by omega))
    have : w < 21 := by nlinarith
    have : w = 7 := by omega
    subst w
    have := sq3 y
    have := sq3 z
    split_ifs at * <;> omega
  · have nw : ¬ 7 ∣ w := fun a => h7 (a.trans hw)
    have w9 : 9 ∣ w := by omega
    have := w9.trans hw
    have w0 : 3 ∣ w ^ 2 := dvd_pow (by omega) (by decide)
    have z3 : ¬ 3 ∣ z := by
      have := sq3 y
      have := sq3 z
      split_ifs at * <;> omega
    have nz7 : ¬ 7 ∣ z := fun a => h7 (a.trans hz)
    have nz8 : ¬ 8 ∣ z := fun a => by have := a.trans hz; omega
    have cz : z ≤ 4 := by
      by_contra h
      have := coverBases supp z hz (by omega)
      omega
    have : 9 ≤ w := by omega
    nlinarith


theorem main : H1 → H2 → OMA.R_oeis_a335654_R1.H2 := by
  intro left right m hm
  have pos := hm.1
  have h6 := six hm
  by_contra h9
  have bad : ¬ 72 ∣ m := fun h => h9 (Nat.dvd_trans (by norm_num) h)
  have outside : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7 := by
    by_contra! no
    have supp (p : ℕ) (hp : p.Prime) (hd : p ∣ m) : p = 2 ∨ p = 3 ∨ p = 7 := by
      have := no p hp hd
      tauto
    exact bad (smoothNecessary hm supp)
  have one : 1 ∈ quadElems m := by
    obtain ⟨y, z, w, hy, hz, hw, h1, h2, _, _, _, _, eq⟩ := unitBox hm
    exact quad_mem pos.ne' (one_dvd m) hy hz hw h1 h2 (by simpa using eq) (Or.inl rfl)
  by_cases h7 : 7 ∣ m
  · obtain ⟨h8, _, h5⟩ := excluded hm h7 bad
    obtain ⟨p, hp, hd, n2, n3, n7⟩ := outside
    have n5 : p ≠ 5 := by rintro rfl; contradiction
    have big : 11 ≤ p := by
      by_contra small
      interval_cases p <;> norm_num at *
    obtain ⟨f, hf, le, gap⟩ := right m pos (by omega) h8 h9 h5 ⟨p, hp, hd, big⟩ one
    exact gap (covered hm h7 hf le)
  · have bound (e : ℕ) (he : e ∈ quadElems m) : 10 * e < m := by
      by_contra h
      exact h7 (smallIndex pos bad he (by omega)).1
    obtain ⟨e, f, he, hf, lt, gap⟩ := left m pos h6 h7 h9 outside one bound
    exact gap (down hm he hf lt.le)

end OMA.R_oeis_a335654_R1_H2_R1
