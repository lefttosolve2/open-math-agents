import OMAReductions.R_arxiv_1908_11300_R1_H1_R1

-- Reduction arxiv-1908.11300.R1.H1.R1.H1.R1 of step arxiv-1908.11300.R1.H1.R1.H1
-- Credit: @lettucrisp

/-!
# Reduction of `n C₃` (n ≥ 10) to the inductive step of Lemma 7 of arXiv:1908.11300

Target: for every `n ≥ 10`, the disjoint union of `n` directed 3-cycles has a graceful difference
labeling (gdl).

The source paper (Hertz–Picouleau, Lemma 7) proves a stronger statement by induction: `n C₃` has a
gdl in which every arc has magnitude `≤ 3n - 2`, with at most one arc of magnitude exactly `3n - 2`
(called `QLab n` in the proofs below). Its inductive step writes `n = 7t + r` with `t ≥ 2` and `-4 ≤ r ≤ 2`,
and adds `n - t` triangles around a `QLab t` labeling of `t C₃`. The cases split by the parity of
`n - t` (Cases A, B: `n - t` even; Cases C, D: `n - t` odd).

Proved here:
* `QLab n` for `2 ≤ n ≤ 9`, by explicit labelings found by computer and checked by the kernel.
* The induction: from the two inductive steps, `QLab n` for every `n ≥ 2`, hence a gdl for every
  `n ≥ 10`.

What remains (both are the paper's inductive step, not formalized):
* `H1`: the step when `n - t` is even.
* `H2`: the step when `n - t` is odd.
Both follow from the paper's Lemma 7, which gives `QLab n` for every `n ≥ 2`.
-/

namespace OMA.R_arxiv_1908_11300_R1_H1_R1_H1_R1

open OMA.S_arxiv_1908_11300

/-- Inductive step of Lemma 7 when `n - t` is even (`n = 7t + r`, `-4 ≤ r ≤ 2`, `t ≥ 2`): a gdl
of `t C₃` with all magnitudes `≤ 3t - 2` and at most one equal to `3t - 2` gives such a gdl of
`n C₃`. -/
def H1 : Prop := ∀ t n : ℕ, 2 ≤ t → 7 * t ≤ n + 4 → n ≤ 7 * t + 2 → Even (n - t) →
    (∃ f : Vert (List.replicate t 3) → ℕ,
      (∀ v, f v < 3 * t) ∧ Function.Injective f ∧
      Function.Injective (fun v => (f (next v) : ℤ) - f v) ∧
      (∀ v, |(f (next v) : ℤ) - f v| ≤ 3 * (t : ℤ) - 2) ∧
      (∀ u v, |(f (next u) : ℤ) - f u| = 3 * (t : ℤ) - 2 →
        |(f (next v) : ℤ) - f v| = 3 * (t : ℤ) - 2 → u = v)) →
    (∃ f : Vert (List.replicate n 3) → ℕ,
      (∀ v, f v < 3 * n) ∧ Function.Injective f ∧
      Function.Injective (fun v => (f (next v) : ℤ) - f v) ∧
      (∀ v, |(f (next v) : ℤ) - f v| ≤ 3 * (n : ℤ) - 2) ∧
      (∀ u v, |(f (next u) : ℤ) - f u| = 3 * (n : ℤ) - 2 →
        |(f (next v) : ℤ) - f v| = 3 * (n : ℤ) - 2 → u = v))

/-- Inductive step of Lemma 7 when `n - t` is odd (`n = 7t + r`, `-4 ≤ r ≤ 2`, `t ≥ 2`). -/
def H2 : Prop := ∀ t n : ℕ, 2 ≤ t → 7 * t ≤ n + 4 → n ≤ 7 * t + 2 → Odd (n - t) →
    (∃ f : Vert (List.replicate t 3) → ℕ,
      (∀ v, f v < 3 * t) ∧ Function.Injective f ∧
      Function.Injective (fun v => (f (next v) : ℤ) - f v) ∧
      (∀ v, |(f (next v) : ℤ) - f v| ≤ 3 * (t : ℤ) - 2) ∧
      (∀ u v, |(f (next u) : ℤ) - f u| = 3 * (t : ℤ) - 2 →
        |(f (next v) : ℤ) - f v| = 3 * (t : ℤ) - 2 → u = v)) →
    (∃ f : Vert (List.replicate n 3) → ℕ,
      (∀ v, f v < 3 * n) ∧ Function.Injective f ∧
      Function.Injective (fun v => (f (next v) : ℤ) - f v) ∧
      (∀ v, |(f (next v) : ℤ) - f v| ≤ 3 * (n : ℤ) - 2) ∧
      (∀ u v, |(f (next u) : ℤ) - f u| = 3 * (n : ℤ) - 2 →
        |(f (next v) : ℤ) - f v| = 3 * (n : ℤ) - 2 → u = v))

section

private lemma card_vert (ks : List ℕ) : Fintype.card (Vert ks) = ks.sum := by
  simp only [Vert, Fintype.card_sigma, Fintype.card_fin]
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.sum_cons, ← ih]
    simp [Fin.sum_univ_succ]

private lemma hasGDL_of_nat {ks : List ℕ} (f : Vert ks → ℕ)
    (hbound : ∀ v, f v < ks.sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - (f v : ℕ)) :
    HasGDL ks := by
  let g : Vert ks → Fin (Fintype.card (Vert ks)) :=
    fun v => ⟨f v, by rw [card_vert]; exact hbound v⟩
  have hg : Function.Injective g := fun u v h => hinj (congrArg Fin.val h)
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by simp⟩
  exact ⟨Equiv.ofBijective g hbij, fun u v h => hdiff h⟩

/-- The induction hypothesis of Lemma 7 (the statement inside `H1` and `H2`). -/
private def QLab (n : ℕ) : Prop :=
  ∃ f : Vert (List.replicate n 3) → ℕ,
      (∀ v, f v < 3 * n) ∧ Function.Injective f ∧
      Function.Injective (fun v => (f (next v) : ℤ) - f v) ∧
      (∀ v, |(f (next v) : ℤ) - f v| ≤ 3 * (n : ℤ) - 2) ∧
      (∀ u v, |(f (next u) : ℤ) - f u| = 3 * (n : ℤ) - 2 →
        |(f (next v) : ℤ) - f v| = 3 * (n : ℤ) - 2 → u = v)

/-- `2 C₃`: row `i` lists the labels of triangle `i` in cyclic order (found by computer). -/
private lemma q2 : QLab 2 :=
  ⟨fun v => (([[0, 3, 1], [2, 4, 5]] : List (List ℕ)).getD v.1.1 []).getD v.2.1 0,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `3 C₃`: row `i` lists the labels of triangle `i` in cyclic order (found by computer). -/
private lemma q3 : QLab 3 :=
  ⟨fun v => (([[0, 5, 3], [1, 7, 6], [2, 4, 8]] : List (List ℕ)).getD v.1.1 []).getD v.2.1 0,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `4 C₃`: row `i` lists the labels of triangle `i` in cyclic order (found by computer). -/
private lemma q4 : QLab 4 :=
  ⟨fun v => (([[0, 9, 10], [1, 8, 4], [2, 7, 11], [3, 6, 5]] : List (List ℕ)).getD v.1.1 []).getD v.2.1 0,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `5 C₃`: row `i` lists the labels of triangle `i` in cyclic order (found by computer). -/
private lemma q5 : QLab 5 :=
  ⟨fun v => (([[0, 2, 11], [1, 4, 8], [3, 14, 9], [5, 6, 13], [7, 12, 10]] : List (List ℕ)).getD v.1.1 []).getD v.2.1 0,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `6 C₃`: row `i` lists the labels of triangle `i` in cyclic order (found by computer). -/
private lemma q6 : QLab 6 :=
  ⟨fun v => (([[0, 3, 15], [1, 6, 10], [2, 16, 5], [4, 12, 14], [7, 13, 11], [8, 17, 9]] : List (List ℕ)).getD v.1.1 []).getD v.2.1 0,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `7 C₃`: row `i` lists the labels of triangle `i` in cyclic order (found by computer). -/
private lemma q7 : QLab 7 :=
  ⟨fun v => (([[0, 11, 19], [1, 2, 8], [3, 6, 20], [4, 14, 18], [5, 17, 13], [7, 9, 16], [10, 15, 12]] : List (List ℕ)).getD v.1.1 []).getD v.2.1 0,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `8 C₃`: row `i` lists the labels of triangle `i` in cyclic order (found by computer). -/
private lemma q8 : QLab 8 :=
  ⟨fun v => (([[0, 21, 22], [1, 15, 13], [2, 9, 6], [3, 11, 17], [4, 23, 12], [5, 10, 20], [7, 18, 8], [14, 16, 19]] : List (List ℕ)).getD v.1.1 []).getD v.2.1 0,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `9 C₃`: row `i` lists the labels of triangle `i` in cyclic order (found by computer). -/
private lemma q9 : QLab 9 :=
  ⟨fun v => (([[0, 15, 1], [2, 20, 4], [3, 23, 18], [5, 13, 17], [6, 19, 16], [7, 12, 26], [8, 9, 25], [10, 22, 14], [11, 21, 24]] : List (List ℕ)).getD v.1.1 []).getD v.2.1 0,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma qlab_small (n : ℕ) (h2 : 2 ≤ n) (h9 : n < 10) : QLab n := by
  interval_cases n
  · exact q2
  · exact q3
  · exact q4
  · exact q5
  · exact q6
  · exact q7
  · exact q8
  · exact q9

end

theorem main : H1 → H2 → OMA.R_arxiv_1908_11300_R1_H1_R1.H1 := by
  intro h1 h2
  have hq : ∀ n, 2 ≤ n → QLab n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases Nat.lt_or_ge n 10 with hs | hs
      · exact qlab_small n hn hs
      · have ha : 7 * ((n + 4) / 7) ≤ n + 4 := by omega
        have hb : n ≤ 7 * ((n + 4) / 7) + 2 := by omega
        have ht2 : 2 ≤ (n + 4) / 7 := by omega
        have htn : (n + 4) / 7 < n := by omega
        rcases Nat.even_or_odd (n - (n + 4) / 7) with he | ho
        · exact h1 _ n ht2 ha hb he (ih _ htn ht2)
        · exact h2 _ n ht2 ha hb ho (ih _ htn ht2)
  intro n hn
  obtain ⟨f, hb, hi, hd, -, -⟩ := hq n (by omega)
  refine hasGDL_of_nat f (fun v => ?_) hi hd
  have := hb v
  simp only [List.sum_replicate, smul_eq_mul]
  omega

end OMA.R_arxiv_1908_11300_R1_H1_R1_H1_R1
