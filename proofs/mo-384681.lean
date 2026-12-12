import OMAStatements.S_mo_384681
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Optimal uniform-digit mixing for labelled matroids

Index the precomputed catalogue in any order. Each step appends a digit
and reduces modulo the number of matroids. The proof uses integer counts
throughout, so that the claim includes a sharp comparison with every
possible decoder of the same number of equally likely random words.
-/

open Finset OMA.S_mo_384681

namespace MatroidDigitWalk

lemma hasState (n r : ℕ) (hr : r ≤ n) : 0 < (catalogue n r).card := by
  obtain ⟨A, hA⟩ := (powersetCard_nonempty (s := (univ : Finset (Fin n))) (n := r)).2
    (by simpa using hr)
  apply card_pos.mpr
  refine ⟨{A}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hA), ?_⟩⟩
  simp
  exact fun _ he hne => (hne he).elim

lemma mass {m L : ℕ} {f : ℕ → ℕ} (hf : ∀ w < L, f w < m) :
    ∑ y ∈ range m, hits L f y = L := by
  have h : Set.MapsTo f (↑(range L)) (↑(range m)) := by
    intro w hw
    exact mem_range.mpr (hf w (mem_range.mp hw))
  exact (card_eq_sum_card_fiberwise h).symm.trans (card_range L)

/-- A residue occurs once in any full turn, even across the wrap. -/
lemma oneTurn {m y : ℕ} (hy : y < m) (a : ℕ) :
    hits m (fun w => (a + w) % m) y = 1 := by
  have ha := Nat.mod_lt a (by omega : 0 < m)
  apply card_eq_one.mpr
  refine ⟨if a % m ≤ y then y - a % m else m + y - a % m, ?_⟩
  ext w
  simp only [mem_filter, mem_range, mem_singleton]
  rw [← Nat.mod_add_mod a m w]
  by_cases hw : w < m
  · by_cases h : a % m + w < m
    · rw [Nat.mod_eq_of_lt h]
      split <;> omega
    · rw [Nat.mod_eq_sub_mod (by omega : a % m + w ≥ m),
          Nat.mod_eq_of_lt (by omega : a % m + w - m < m)]
      split <;> omega
  · split <;> omega

lemma countAdd (m a y L K : ℕ) :
    hits (L + K) (fun w => (a + w) % m) y =
      hits L (fun w => (a + w) % m) y +
      hits K (fun w => (a + L + w) % m) y := by
  have convertSum (s b : ℕ) :
      hits s (fun w => (b + w) % m) y =
        ∑ w ∈ range s, if (b + w) % m = y then 1 else 0 := by
    simp [hits, sum_boole]
  rw [convertSum, convertSum, convertSum, sum_range_add]
  simp only [Nat.add_assoc]

lemma turns {m y : ℕ} (hy : y < m) (q a : ℕ) :
    hits (m * q) (fun w => (a + w) % m) y = q := by
  induction q with
  | zero => simp [hits]
  | succ q ih => rw [Nat.mul_succ, countAdd, ih, oneTurn hy]

lemma balanced {m y : ℕ} (hy : y < m) (a L : ℕ) :
    let c := hits L (fun w => (a + w) % m) y
    c = L / m ∨ c = L / m + 1 := by
  have hmod := Nat.mod_lt L (by omega : 0 < m)
  have h (b : ℕ) : hits (L % m) (fun w => (b + w) % m) y ≤ 1 := by
    rw [← oneTurn hy b]
    exact card_le_card (filter_subset_filter _ (range_mono hmod.le))
  have hh := h (a + m * (L / m))
  dsimp only
  have H := countAdd m a y (m * (L / m)) (L % m)
  rw [Nat.div_add_mod, turns hy] at H
  omega

/-- The affine lower bound on positive deviations is tight at the two
integers on either side of the mean. -/
lemma affine (m q r c : ℕ) (hr : r < m) :
    (m - r) * c ≤ (m * c - (m * q + r)) + (m - r) * q := by
  by_cases h : c ≤ q
  · exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_left _ _)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (by omega : q + 1 ≤ c)
  rw [hk, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  have hk' := Nat.mul_le_mul_right k (Nat.sub_le m r)
  omega

lemma tight (m q r c : ℕ) (hr : r < m) (hc : c = q ∨ c = q + 1) :
    (m - r) * c = (m * c - (m * q + r)) + (m - r) * q := by
  rcases hc with h | h
  · rw [h]
    omega
  · rw [h, Nat.mul_succ, Nat.mul_succ]
    omega

/-- Sum the common supporting line over the catalogue. -/
lemma profile {m L : ℕ} (hm : 0 < m) (f : ℕ → ℕ) (hf : ∀ w < L, f w < m) :
    L % m * (m - L % m) ≤ errorMass m L f ∧
    ((∀ y < m, hits L f y = L / m ∨ hits L f y = L / m + 1) →
      errorMass m L f = L % m * (m - L % m)) := by
  let u := m - L % m
  have hr := Nat.mod_lt L hm
  have lhs : (∑ y ∈ range m, u * hits L f y) =
      L % m * u + m * (u * (L / m)) := by
    rw [← mul_sum, mass hf]
    calc
      _ = u * (m * (L / m) + L % m) := by rw [Nat.div_add_mod]
      _ = _ := by ring
  have rhs : (∑ y ∈ range m, ((m * hits L f y - L) + u * (L / m))) =
      errorMass m L f + m * (u * (L / m)) := by
    rw [sum_add_distrib, sum_const, card_range, Nat.nsmul_eq_mul]
    rfl
  constructor
  · apply Nat.le_of_add_le_add_right (b := m * (u * (L / m)))
    change L % m * u + _ ≤ _
    rw [← lhs, ← rhs]
    apply sum_le_sum
    intro y _
    have h := affine m (L / m) (L % m) (hits L f y) hr
    rw [Nat.div_add_mod] at h
    exact h
  · intro hb
    symm
    apply Nat.add_right_cancel (m := m * (u * (L / m)))
    change L % m * u + _ = _
    rw [← lhs, ← rhs]
    refine sum_congr rfl ?_
    intro y hy
    have h := tight m (L / m) (L % m) (hits L f y) hr (hb y (mem_range.mp hy))
    rw [Nat.div_add_mod] at h
    exact h

end MatroidDigitWalk

open MatroidDigitWalk

theorem OMA.solution : type_of% @OMA.S_mo_384681.main := by
  intro n r hr
  let m := (catalogue n r).card
  have hm : 0 < m := hasState n r hr
  refine ⟨hm, ⟨(catalogue n r).equivFin.symm⟩, ?_, ?_⟩
  · intro x y hy
    exact oneTurn hy (m * x)
  intro d hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    simpa only [step, Nat.div_add_mod, Nat.zero_add] using
      (turns (m := m) hy d 0)
  · intro x hx
    simp only [endpoint, pow_zero, one_mul, Nat.add_zero, Nat.mod_eq_of_lt hx]
  · intro t x w b
    unfold endpoint step
    rw [← Nat.mod_add_mod (d * ((d ^ t * x + w) % m)) m b, Nat.mul_mod_mod,
      Nat.mod_add_mod]
    congr 1
    rw [pow_succ]
    ring
  · intro t x hx
    have valid : ∀ w < d ^ t, endpoint m d t x w < m :=
      fun w _ => Nat.mod_lt _ hm
    refine ⟨valid, (profile hm _ valid).2 ?_, fun f hf => (profile hm f hf).1⟩
    intro y hy
    exact balanced hy (d ^ t * x) (d ^ t)
