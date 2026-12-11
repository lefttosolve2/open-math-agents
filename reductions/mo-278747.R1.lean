import OMAStatements.S_mo_278747

-- Reduction mo-278747.R1 of Is the set of integers of the form $a/(b+c)+b/(a+c)+c/(a+b)$ computable?
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Odd numbers are never represented; the even case is the open core

`HasRepresentation` is always semi-decidable: search all triples `(a, b, c)` of positive integers
(coded as `Nat.pair a (Nat.pair b c)`) for one satisfying the cubic obtained by clearing the three
denominators. `main` proves this, so what is left is to semi-decide the complement.

* `H1` (provable, Bremner–MacLeod, "An unusual cubic representation problem",
  Ann. Math. Inform. 43 (2014) 29–41, Theorem 4.1 + Theorem 5.1): no odd number is represented.
  A positive solution gives a point with `x < 0` on `y² = x³ + (4N² + 12N − 3)x² + 32(N + 3)x`.
  Writing `x = d r²/s²` with `d` squarefree, `d ∣ 64M` (`N + 3 = 2M`), the quartic
  `d r⁴ + (16M² − 24M − 3) r² s² + (64M/d) s⁴ = w²` has no solution with `d < 0`: a prime `p ∣ 4M − 1`
  with `(d/p) = −1` (it exists since the Jacobi symbol is `−1`) kills it, except for `d = −2u` with
  `M` odd, which is 2-adic.
* `H2` (open core): non-representability of even numbers is semi-decidable. By the elliptic curve
  model this asks to certify that a curve has no rational point on its bounded real component,
  which is not known to be computable (it would follow from finiteness of Sha).

`main`: the complement of `HasRepresentation` is the union of the odd numbers (by `H1`) and of the
even `2k` with `¬ HasRepresentation (2k)` (by `H2`), glued by `Partrec.cond`; then
`ComputablePred.computable_iff_re_compl_re'`.
-/

namespace OMA.R_mo_278747_R1

open OMA.S_mo_278747

/-- The equation with the three denominators cleared. -/
private theorem rep_iff_cubic {n a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a : ℚ) / ((b : ℚ) + c) + (b : ℚ) / ((a : ℚ) + c) + (c : ℚ) / ((a : ℚ) + b) = (n : ℚ) ↔
      a * ((a + b) * (a + c)) + b * ((a + b) * (b + c)) + c * ((a + c) * (b + c)) =
        n * ((b + c) * ((a + c) * (a + b))) := by
  have hbc : (b : ℚ) + c ≠ 0 := by positivity
  have hac : (a : ℚ) + c ≠ 0 := by positivity
  have hab : (a : ℚ) + b ≠ 0 := by positivity
  rw [div_add_div _ _ hbc hac, div_add_div _ _ (mul_ne_zero hbc hac) hab,
    div_eq_iff (mul_ne_zero (mul_ne_zero hbc hac) hab), ← Nat.cast_inj (R := ℚ)]
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- The search test on a code `k` of a triple. -/
private theorem rep_iff_exists_code (n : ℕ) :
    HasRepresentation n ↔ ∃ k : ℕ, (0 < n ∧ 0 < k.unpair.1 ∧ 0 < k.unpair.2.unpair.1 ∧
      0 < k.unpair.2.unpair.2 ∧
      k.unpair.1 * ((k.unpair.1 + k.unpair.2.unpair.1) * (k.unpair.1 + k.unpair.2.unpair.2)) +
        k.unpair.2.unpair.1 * ((k.unpair.1 + k.unpair.2.unpair.1) *
          (k.unpair.2.unpair.1 + k.unpair.2.unpair.2)) +
        k.unpair.2.unpair.2 * ((k.unpair.1 + k.unpair.2.unpair.2) *
          (k.unpair.2.unpair.1 + k.unpair.2.unpair.2)) =
      n * ((k.unpair.2.unpair.1 + k.unpair.2.unpair.2) *
        ((k.unpair.1 + k.unpair.2.unpair.2) * (k.unpair.1 + k.unpair.2.unpair.1)))) := by
  constructor
  · rintro ⟨hn, a, b, c, ha, hb, hc, h⟩
    refine ⟨Nat.pair a (Nat.pair b c), ?_⟩
    simp only [Nat.unpair_pair]
    exact ⟨hn, ha, hb, hc, (rep_iff_cubic ha hb hc).1 h⟩
  · rintro ⟨k, hn, ha, hb, hc, h⟩
    exact ⟨hn, _, _, _, ha, hb, hc, (rep_iff_cubic ha hb hc).2 h⟩

/-- `HasRepresentation` is semi-decidable (search over coded triples). -/
private theorem re_rep : REPred HasRepresentation := by
  have hA : Primrec fun p : ℕ × ℕ => p.2.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp .snd)
  have hB : Primrec fun p : ℕ × ℕ => p.2.unpair.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp .snd)))
  have hC : Primrec fun p : ℕ × ℕ => p.2.unpair.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp .snd)))
  have hN : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have add : ∀ {f g : ℕ × ℕ → ℕ}, Primrec f → Primrec g → Primrec fun p => f p + g p :=
    fun hf hg => Primrec.nat_add.comp hf hg
  have mul : ∀ {f g : ℕ × ℕ → ℕ}, Primrec f → Primrec g → Primrec fun p => f p * g p :=
    fun hf hg => Primrec.nat_mul.comp hf hg
  have pos : ∀ {f : ℕ × ℕ → ℕ}, Primrec f → PrimrecPred fun p => 0 < f p :=
    fun hf => Primrec.nat_lt.comp (Primrec.const 0) hf
  have hP : PrimrecPred fun p : ℕ × ℕ => 0 < p.1 ∧ 0 < p.2.unpair.1 ∧ 0 < p.2.unpair.2.unpair.1 ∧
      0 < p.2.unpair.2.unpair.2 ∧
      p.2.unpair.1 * ((p.2.unpair.1 + p.2.unpair.2.unpair.1) *
          (p.2.unpair.1 + p.2.unpair.2.unpair.2)) +
        p.2.unpair.2.unpair.1 * ((p.2.unpair.1 + p.2.unpair.2.unpair.1) *
          (p.2.unpair.2.unpair.1 + p.2.unpair.2.unpair.2)) +
        p.2.unpair.2.unpair.2 * ((p.2.unpair.1 + p.2.unpair.2.unpair.2) *
          (p.2.unpair.2.unpair.1 + p.2.unpair.2.unpair.2)) =
      p.1 * ((p.2.unpair.2.unpair.1 + p.2.unpair.2.unpair.2) *
        ((p.2.unpair.1 + p.2.unpair.2.unpair.2) * (p.2.unpair.1 + p.2.unpair.2.unpair.1))) :=
    (pos hN).and ((pos hA).and ((pos hB).and ((pos hC).and
      (Primrec.eq.comp
        (add (add (mul hA (mul (add hA hB) (add hA hC))) (mul hB (mul (add hA hB) (add hB hC))))
          (mul hC (mul (add hA hC) (add hB hC))))
        (mul hN (mul (add hB hC) (mul (add hA hC) (add hA hB))))))))
  classical
  have hcomp : Computable₂ fun n k : ℕ => decide (0 < n ∧ 0 < k.unpair.1 ∧
      0 < k.unpair.2.unpair.1 ∧ 0 < k.unpair.2.unpair.2 ∧
      k.unpair.1 * ((k.unpair.1 + k.unpair.2.unpair.1) * (k.unpair.1 + k.unpair.2.unpair.2)) +
        k.unpair.2.unpair.1 * ((k.unpair.1 + k.unpair.2.unpair.1) *
          (k.unpair.2.unpair.1 + k.unpair.2.unpair.2)) +
        k.unpair.2.unpair.2 * ((k.unpair.1 + k.unpair.2.unpair.2) *
          (k.unpair.2.unpair.1 + k.unpair.2.unpair.2)) =
      n * ((k.unpair.2.unpair.1 + k.unpair.2.unpair.2) *
        ((k.unpair.1 + k.unpair.2.unpair.2) * (k.unpair.1 + k.unpair.2.unpair.1)))) :=
    (PrimrecPred.decide hP).to_comp
  refine (Partrec.dom_re (Partrec.rfind hcomp.partrec₂)).of_eq fun n => ?_
  rw [rep_iff_exists_code, Nat.rfind_dom]
  simp

/-- Unfolded form of a semi-decidable predicate. -/
private theorem re_unfold {p : ℕ → Prop} (hp : REPred p) :
    ∃ f : ℕ →. Unit, Partrec f ∧ ∀ k, (f k).Dom ↔ p k :=
  ⟨_, hp, fun _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩⟩

/-- Provable (Bremner–MacLeod 2014, Theorem 4.1 + Theorem 5.1): no odd number is represented. -/
def H1 : Prop := ∀ n : ℕ, n % 2 = 1 → ¬ HasRepresentation n

/-- Open core: non-representability of even numbers is semi-decidable. -/
def H2 : Prop := REPred fun k : ℕ => ¬ HasRepresentation (2 * k)

theorem main : H1 → H2 → type_of% @OMA.S_mo_278747.main := by
  intro h1 h2
  obtain ⟨g, hg, hgdom⟩ := re_unfold h2
  have hco : REPred fun n => ¬ HasRepresentation n := by
    have hf : Partrec fun n : ℕ => cond (Nat.bodd n) (Part.some ()) (g (Nat.div2 n)) :=
      Partrec.cond Primrec.nat_bodd.to_comp (Partrec.const' _) (hg.comp Primrec.nat_div2.to_comp)
    refine (Partrec.dom_re hf).of_eq fun n => ?_
    have hm := Nat.mod_two_of_bodd n
    cases hb : Nat.bodd n
    · simp only [cond_false, hgdom]
      rw [hb] at hm
      rw [Nat.div2_val, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)]
    · simp only [cond_true, Part.some_dom, true_iff]
      rw [hb] at hm
      exact h1 n hm
  exact ComputablePred.computable_iff_re_compl_re'.2 ⟨re_rep, hco⟩

end OMA.R_mo_278747_R1
