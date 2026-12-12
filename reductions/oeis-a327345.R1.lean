
import OMAStatements.S_oeis_a327345

/-!
# A327345: finite part of the Frobenius-Markoff uniqueness conjecture

The target is the Frobenius-Markoff uniqueness conjecture (open since 1913):
every Markoff number is the maximum of at most one triple of the Markoff tree.

This reduction proves the conjecture for all maxima `≤ 1535` by exhaustive
kernel computation over rows `0..10` of `maximaRow` (the rows are small: at most
256 entries, the largest at most 56 decimal digits), and leaves the tail as two
hypotheses:

* `H1`: within a single row, maxima above `1535` do not repeat;
* `H2`: a maximum above `1535` does not occur in two different rows.

The finite part is complete: `6 * 2^k - 1` is a lower bound for every triple in
`tripleRow k`, so any maximum `≤ 1535` occurs in a row `r ≤ 10`.  `H1` and `H2`
are genuinely different cases (same row vs. different rows).
-/

open OMA.S_oeis_a327345

namespace OMA.R_oeis_a327345_R1

/-- Cap for the exhaustive finite check. -/
private def B : ℕ := 1535
/-- Rows 0..R are checked exhaustively. -/
private def R : ℕ := 10

private def children : ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ)
  | (x, y, m) => [(y, m, 3 * y * m - x), (x, m, 3 * x * m - y)]

lemma tripleRow_succ (k : ℕ) : tripleRow (k + 1) = (tripleRow k).flatMap children := rfl

private def Good (t : ℕ × ℕ × ℕ) : Prop := 1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2

lemma children_spec {x y m : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hym : y < m) :
    (∀ u ∈ children (x, y, m), Good u) ∧ (∀ u ∈ children (x, y, m), 2 * m + 1 ≤ u.2.2) := by
  have hy1 : 1 ≤ y := by omega
  have hm1 : 1 ≤ m := by omega
  constructor
  · intro u hu
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨hy1, hym, by
        show m < 3 * y * m - x
        rw [Nat.lt_sub_iff_add_lt]; nlinarith⟩
    · exact ⟨hx, by show x < m; omega, by
        show m < 3 * x * m - y
        rw [Nat.lt_sub_iff_add_lt]; nlinarith⟩
  · intro u hu
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · show 2 * m + 1 ≤ 3 * y * m - x
      rw [Nat.le_sub_iff_add_le]
      · nlinarith
      · have h1 : x ≤ y * m := by
          calc x ≤ y := le_of_lt hxy
            _ = y * 1 := by ring
            _ ≤ y * m := Nat.mul_le_mul_left y hm1
        nlinarith [h1]
    · show 2 * m + 1 ≤ 3 * x * m - y
      rw [Nat.le_sub_iff_add_le]
      · nlinarith
      · have h1 : y ≤ 3 * (x * m) := by
          have h2 : 1 * m ≤ x * m := Nat.mul_le_mul_right m hx
          nlinarith
        nlinarith [h1]

lemma tripleRow_good : ∀ (k : ℕ) (t : ℕ × ℕ × ℕ), t ∈ tripleRow k → Good t
  | 0, t, ht => by
      simp only [tripleRow, List.mem_singleton] at ht
      subst ht
      norm_num [Good]
  | k + 1, t, ht => by
      rw [tripleRow_succ] at ht
      simp only [List.mem_flatMap] at ht
      obtain ⟨u, hu, htu⟩ := ht
      obtain ⟨hx, hxy, hym⟩ := tripleRow_good k u hu
      exact (children_spec hx hxy hym).1 t htu

lemma tripleRow_bound : ∀ (k : ℕ) (t : ℕ × ℕ × ℕ), t ∈ tripleRow k → 6 * 2 ^ k - 1 ≤ t.2.2
  | 0, t, ht => by
      simp only [tripleRow, List.mem_singleton] at ht
      subst ht
      norm_num
  | k + 1, t, ht => by
      rw [tripleRow_succ] at ht
      simp only [List.mem_flatMap] at ht
      obtain ⟨u, hu, htu⟩ := ht
      obtain ⟨hx, hxy, hym⟩ := tripleRow_good k u hu
      have h1 : 6 * 2 ^ k - 1 ≤ u.2.2 := tripleRow_bound k u hu
      have h2 : 2 * u.2.2 + 1 ≤ t.2.2 := (children_spec hx hxy hym).2 t htu
      have h3 : 6 * 2 ^ (k + 1) = 2 * (6 * 2 ^ k - 1) + 2 := by
        rw [Nat.pow_succ]
        have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      omega

lemma maximaRow_bound {r : ℕ} (hr : 2 ≤ r) {v : ℕ} (hv : v ∈ maximaRow r) :
    6 * 2 ^ (r - 2) - 1 ≤ v := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  simp only [maximaRow, List.mem_map] at hv
  obtain ⟨t, ht, rfl⟩ := hv
  simpa using tripleRow_bound n t ht

set_option maxRecDepth 200000 in
lemma witness_nodup : ((List.range (R + 1)).flatMap maximaRow).Nodup := by
  decide +kernel

lemma flatMap_nodup {L : List ℕ} {f : ℕ → List ℕ} (h : (L.flatMap f).Nodup) :
    (∀ a ∈ L, (f a).Nodup) ∧ (∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ v ∈ f a, v ∉ f b) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons] at h
    rw [List.nodup_append] at h
    obtain ⟨hfa, htail, hdisj⟩ := h
    obtain ⟨ih1, ih2⟩ := ih htail
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hfa
      · exact ih1 x hx
    · intro x hx y hy hne v hv hw
      rcases List.mem_cons.mp hx with hxa | hxL
      · rw [hxa] at hv
        rcases List.mem_cons.mp hy with hya | hyL
        · exact absurd (hxa.trans hya.symm) hne
        · exact (hdisj v hv v (List.mem_flatMap.mpr ⟨y, hyL, hw⟩)) rfl
      · rcases List.mem_cons.mp hy with hya | hyL
        · rw [hya] at hw
          exact (hdisj v hw v (List.mem_flatMap.mpr ⟨x, hxL, hv⟩)) rfl
        · exact ih2 x hxL y hyL hne v hv hw

lemma maximaRow_nodup {r : ℕ} (hr : r ≤ R) : (maximaRow r).Nodup :=
  (flatMap_nodup witness_nodup).1 r (List.mem_range.mpr (by omega))

lemma maximaRow_disjoint {r s : ℕ} (hr : r ≤ R) (hs : s ≤ R) (hne : r ≠ s) :
    ∀ v ∈ maximaRow r, v ∉ maximaRow s :=
  (flatMap_nodup witness_nodup).2 r (List.mem_range.mpr (by omega))
    s (List.mem_range.mpr (by omega)) hne

lemma row_le_of_le_B {r : ℕ} (i : Fin (maximaRow r).length)
    (h : (maximaRow r).get i ≤ B) : r ≤ R := by
  by_cases hr : r < 2
  · simp only [R]; omega
  · push_neg at hr
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
    have hmem : (maximaRow (n + 2)).get i ∈ maximaRow (n + 2) := List.get_mem _ _
    have hb : 6 * 2 ^ n - 1 ≤ (maximaRow (n + 2)).get i := by
      simpa using maximaRow_bound (r := n + 2) (by omega) hmem
    have h2n : 2 ^ n ≤ 256 := by
      have h6 : 6 * 2 ^ n ≤ 1536 := by
        simp only [B] at h; omega
      nlinarith
    have hn : n ≤ 8 := by
      by_contra hc
      have h9 : 9 ≤ n := by omega
      have hp : 2 ^ 9 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h9
      norm_num at hp
      omega
    simp only [R]; omega

lemma finite_inj {p q : Σ row : ℕ, Fin (maximaRow row).length}
    (hpq : (maximaRow p.1).get p.2 = (maximaRow q.1).get q.2)
    (hle : (maximaRow p.1).get p.2 ≤ B) : p = q := by
  have hp : p.1 ≤ R := row_le_of_le_B p.2 hle
  have hq : q.1 ≤ R := row_le_of_le_B q.2 (by rw [← hpq]; exact hle)
  by_cases hrow : p.1 = q.1
  · obtain ⟨r, i⟩ := p
    obtain ⟨s, j⟩ := q
    simp only at hrow
    subst s
    have hnod : (maximaRow r).Nodup := maximaRow_nodup (r := r) (by omega)
    have hij : i = j := hnod.get_inj_iff.mp hpq
    cases hij
    rfl
  · exfalso
    have h1 : (maximaRow q.1).get q.2 ∈ maximaRow p.1 := by
      rw [← hpq]; exact List.get_mem _ _
    have h2 : (maximaRow q.1).get q.2 ∈ maximaRow q.1 := List.get_mem _ _
    exact (maximaRow_disjoint hp hq hrow _ h1) h2

/-- Tail hypothesis: no repeated maximum above `B` within a single row. -/
def H1 : Prop :=
  ∀ (r : ℕ) (i j : Fin (maximaRow r).length),
    B < (maximaRow r).get i → (maximaRow r).get i = (maximaRow r).get j → i = j

/-- Tail hypothesis: no maximum above `B` occurs in two different rows. -/
def H2 : Prop :=
  ∀ (r s : ℕ) (i : Fin (maximaRow r).length) (j : Fin (maximaRow s).length),
    r ≠ s → B < (maximaRow r).get i →
      (maximaRow r).get i = (maximaRow s).get j → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a327345.main := by
  intro h1 h2 p q hpq
  by_cases hle : (maximaRow p.1).get p.2 ≤ B
  · exact finite_inj hpq hle
  · push_neg at hle
    by_cases hrow : p.1 = q.1
    · obtain ⟨r, i⟩ := p
      obtain ⟨s, j⟩ := q
      simp only at hrow
      subst s
      have hij : i = j := h1 r i j hle hpq
      cases hij
      rfl
    · exact absurd hpq (h2 p.1 q.1 p.2 q.2 hrow hle)

end OMA.R_oeis_a327345_R1
