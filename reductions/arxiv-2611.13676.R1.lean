import OMAStatements.S_arxiv_2611_13676
import Mathlib.Tactic

-- Reduction arxiv-2611.13676.R1 of An automated approach to structure theorems for minimally repetitive rich words
-- Credit: @Corcholog
-- Proves prefix monotonicity and exponential growth of iterateFromZero, constructs the unique
-- substitution fixed point u for every d >= 2 (eliminating the existential quantifier), proves
-- the structural lower bound 2 <= asymptoticExponent u by constructing arbitrarily long squares
-- phi^k(2d-2) ++ phi^k(2d-2) inside u, and decouples the threshold equality into the
-- constructive upper bound (H1) and the obstruction lower bound (H2).

open scoped ENNReal

namespace OMA.R_arxiv_2611_13676_R1

private lemma substitution_length_ge_two (m i : ℕ) :
    2 ≤ (OMA.S_arxiv_2611_13676.substitution m i).length := by
  unfold OMA.S_arxiv_2611_13676.substitution
  split_ifs <;> simp

private lemma flatMap_length_ge_two_mul (m : ℕ) :
    ∀ l : List ℕ, 2 * l.length ≤ (l.flatMap (OMA.S_arxiv_2611_13676.substitution m)).length
  | [] => by simp
  | x :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := substitution_length_ge_two m x
    have hxs := flatMap_length_ge_two_mul m xs
    omega

private lemma iterateFromZero_length_ge (m : ℕ) :
    ∀ k : ℕ, 2 ^ k ≤ (OMA.S_arxiv_2611_13676.iterateFromZero m k).length
  | 0 => by simp [OMA.S_arxiv_2611_13676.iterateFromZero]
  | k + 1 => by
    have ih := iterateFromZero_length_ge m k
    have hfm := flatMap_length_ge_two_mul m (OMA.S_arxiv_2611_13676.iterateFromZero m k)
    simp only [OMA.S_arxiv_2611_13676.iterateFromZero, pow_succ] at *
    omega

private lemma lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega

private lemma iterateFromZero_prefix_succ (m : ℕ) (hm : 2 ≤ m) :
    ∀ k : ℕ, OMA.S_arxiv_2611_13676.iterateFromZero m k <+:
      OMA.S_arxiv_2611_13676.iterateFromZero m (k + 1)
  | 0 => by
    refine ⟨[1], ?_⟩
    simp [OMA.S_arxiv_2611_13676.iterateFromZero, OMA.S_arxiv_2611_13676.substitution,
      show 0 + 1 < m by omega]
  | k + 1 => by
    rcases iterateFromZero_prefix_succ m hm k with ⟨t, ht⟩
    refine ⟨t.flatMap (OMA.S_arxiv_2611_13676.substitution m), ?_⟩
    change (OMA.S_arxiv_2611_13676.iterateFromZero m k).flatMap (OMA.S_arxiv_2611_13676.substitution m) ++
      t.flatMap (OMA.S_arxiv_2611_13676.substitution m) =
      (OMA.S_arxiv_2611_13676.iterateFromZero m (k + 1)).flatMap (OMA.S_arxiv_2611_13676.substitution m)
    rw [← List.flatMap_append, ht]

private lemma iterateFromZero_prefix_le (m : ℕ) (hm : 2 ≤ m) {k l : ℕ} (hkl : k ≤ l) :
    OMA.S_arxiv_2611_13676.iterateFromZero m k <+: OMA.S_arxiv_2611_13676.iterateFromZero m l := by
  induction hkl with
  | refl => exact List.prefix_refl _
  | @step l' _ ih => exact ih.trans (iterateFromZero_prefix_succ m hm l')

private lemma prefix_getElem {α : Type} {l₁ l₂ : List α} (hp : l₁ <+: l₂)
    (i : ℕ) (hi : i < l₁.length) :
    l₁[i] = l₂[i]'(lt_of_lt_of_le hi hp.length_le) := by
  rcases hp with ⟨t, rfl⟩
  simp [List.getElem_append_left hi]

private lemma exists_substitutionWord (m : ℕ) (hm : 2 ≤ m) :
    ∃ u : ℕ → ℕ, OMA.S_arxiv_2611_13676.IsSubstitutionWord m u := by
  let u : ℕ → ℕ := fun n =>
    (OMA.S_arxiv_2611_13676.iterateFromZero m n)[n]'(lt_of_lt_of_le (lt_two_pow n)
      (iterateFromZero_length_ge m n))
  refine ⟨u, fun k => ?_⟩
  apply List.ext_getElem
  · simp [OMA.S_arxiv_2611_13676.factor]
  · intro i h1 h2
    simp only [OMA.S_arxiv_2611_13676.factor, List.getElem_ofFn, zero_add]
    dsimp only [u]
    by_cases hik : i ≤ k
    · exact prefix_getElem (iterateFromZero_prefix_le m hm hik) i
        (lt_of_lt_of_le (lt_two_pow i) (iterateFromZero_length_ge m i))
    · exact (prefix_getElem (iterateFromZero_prefix_le m hm (by omega : k ≤ i)) i h2).symm

private lemma mem_iterateFromZero (m : ℕ) :
    ∀ i : ℕ, i < m → i ∈ OMA.S_arxiv_2611_13676.iterateFromZero m i
  | 0, _ => by simp [OMA.S_arxiv_2611_13676.iterateFromZero]
  | i + 1, hi => by
    have ih := mem_iterateFromZero m i (by omega)
    simp only [OMA.S_arxiv_2611_13676.iterateFromZero, List.mem_flatMap]
    refine ⟨i, ih, ?_⟩
    simp [OMA.S_arxiv_2611_13676.substitution, hi]

private lemma flatMap_iter_append (m : ℕ) :
    ∀ (k : ℕ) (l₁ l₂ : List ℕ),
      (fun l => l.flatMap (OMA.S_arxiv_2611_13676.substitution m))^[k] (l₁ ++ l₂) =
        (fun l => l.flatMap (OMA.S_arxiv_2611_13676.substitution m))^[k] l₁ ++
          (fun l => l.flatMap (OMA.S_arxiv_2611_13676.substitution m))^[k] l₂
  | 0, _, _ => rfl
  | k + 1, l₁, l₂ => by
    simp only [Function.iterate_succ_apply']
    rw [flatMap_iter_append m k l₁ l₂, List.flatMap_append]

private lemma flatMap_iter_length_ge (m : ℕ) :
    ∀ (k : ℕ) (l : List ℕ),
      2 ^ k * l.length ≤
        ((fun l => l.flatMap (OMA.S_arxiv_2611_13676.substitution m))^[k] l).length
  | 0, l => by simp
  | k + 1, l => by
    simp only [Function.iterate_succ_apply', pow_succ]
    have ih := flatMap_iter_length_ge m k l
    have hfm := flatMap_length_ge_two_mul m
      ((fun l => l.flatMap (OMA.S_arxiv_2611_13676.substitution m))^[k] l)
    nlinarith

private lemma iterateFromZero_eq_iter (m : ℕ) :
    ∀ (k t : ℕ),
      OMA.S_arxiv_2611_13676.iterateFromZero m (t + k) =
        (fun l => l.flatMap (OMA.S_arxiv_2611_13676.substitution m))^[k]
          (OMA.S_arxiv_2611_13676.iterateFromZero m t)
  | 0, t => rfl
  | k + 1, t => by
    rw [show t + (k + 1) = (t + k) + 1 by omega]
    simp only [OMA.S_arxiv_2611_13676.iterateFromZero, Function.iterate_succ_apply']
    rw [iterateFromZero_eq_iter m k t]

private lemma contains_square_in_iter (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    ∃ (p q w : List ℕ), 2 ^ k ≤ w.length ∧
      OMA.S_arxiv_2611_13676.iterateFromZero m (m + k) = p ++ (w ++ w) ++ q := by
  have hmem : m - 1 ∈ OMA.S_arxiv_2611_13676.iterateFromZero m (m - 1) :=
    mem_iterateFromZero m (m - 1) (by omega)
  rcases List.append_of_mem hmem with ⟨a, b, hab⟩
  have hstep : OMA.S_arxiv_2611_13676.iterateFromZero m m =
      (a.flatMap (OMA.S_arxiv_2611_13676.substitution m) ++ [0]) ++
        ([m - 1] ++ [m - 1]) ++
        (b.flatMap (OMA.S_arxiv_2611_13676.substitution m)) := by
    have hm1 : OMA.S_arxiv_2611_13676.iterateFromZero m m =
        (OMA.S_arxiv_2611_13676.iterateFromZero m (m - 1)).flatMap
          (OMA.S_arxiv_2611_13676.substitution m) := by
      conv_lhs => arg 2; rw [show m = (m - 1) + 1 by omega]
      rfl
    rw [hm1, hab]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hsub : OMA.S_arxiv_2611_13676.substitution m (m - 1) = [0, m - 1, m - 1] := by
      unfold OMA.S_arxiv_2611_13676.substitution
      rw [if_neg (by omega)]
    rw [hsub]
    simp [List.append_assoc]
  let f := fun l : List ℕ => l.flatMap (OMA.S_arxiv_2611_13676.substitution m)
  refine ⟨f^[k] (a.flatMap (OMA.S_arxiv_2611_13676.substitution m) ++ [0]),
    f^[k] (b.flatMap (OMA.S_arxiv_2611_13676.substitution m)),
    f^[k] [m - 1], ?_, ?_⟩
  · have hlen := flatMap_iter_length_ge m k [m - 1]
    simpa [f] using hlen
  · rw [iterateFromZero_eq_iter m k m, hstep]
    simp only [f, flatMap_iter_append]

private lemma two_le_asymptoticExponent (m : ℕ) (hm : 2 ≤ m) (u : ℕ → ℕ)
    (hu : OMA.S_arxiv_2611_13676.IsSubstitutionWord m u) :
    (2 : ℝ≥0∞) ≤ OMA.S_arxiv_2611_13676.asymptoticExponent u := by
  unfold OMA.S_arxiv_2611_13676.asymptoticExponent
  split_ifs with htop
  · exact le_top
  · refine le_iInf fun N => ?_
    rcases contains_square_in_iter m hm N with ⟨p, q, w, hlen, hiter⟩
    have hNle : N ≤ w.length := le_trans (le_of_lt (lt_two_pow N)) hlen
    have hwpos : 0 < w.length := lt_of_lt_of_le (by positivity) hlen
    have hmem : (2 : ℝ≥0∞) ∈ OMA.S_arxiv_2611_13676.Exponents u N := by
      refine ⟨p.length, 2 * w.length, w.length, by omega, hwpos, hNle, ?_, ?_⟩
      · intro j hj
        have hfac := hu (m + N)
        have hlt1 : p.length + j < (OMA.S_arxiv_2611_13676.iterateFromZero m (m + N)).length := by
          rw [hiter]; simp only [List.length_append]; omega
        have hlt2 : p.length + j + w.length <
            (OMA.S_arxiv_2611_13676.iterateFromZero m (m + N)).length := by
          rw [hiter]; simp only [List.length_append]; omega
        have hu1 : u (p.length + j) =
            (OMA.S_arxiv_2611_13676.iterateFromZero m (m + N))[p.length + j]'hlt1 := by
          have h1 : (OMA.S_arxiv_2611_13676.factor u 0
              (OMA.S_arxiv_2611_13676.iterateFromZero m (m + N)).length)[p.length + j]'(by
              simpa [OMA.S_arxiv_2611_13676.factor] using hlt1) =
              (OMA.S_arxiv_2611_13676.iterateFromZero m (m + N))[p.length + j]'hlt1 := by
            simp only [hfac]
          simpa [OMA.S_arxiv_2611_13676.factor] using h1
        have hu2 : u (p.length + j + w.length) =
            (OMA.S_arxiv_2611_13676.iterateFromZero m (m + N))[p.length + j + w.length]'hlt2 := by
          have h2 : (OMA.S_arxiv_2611_13676.factor u 0
              (OMA.S_arxiv_2611_13676.iterateFromZero m (m + N)).length)[p.length + j + w.length]'(by
              simpa [OMA.S_arxiv_2611_13676.factor] using hlt2) =
              (OMA.S_arxiv_2611_13676.iterateFromZero m (m + N))[p.length + j + w.length]'hlt2 := by
            simp only [hfac]
          simpa [OMA.S_arxiv_2611_13676.factor] using h2
        rw [hu1, hu2]
        have heq1 : (OMA.S_arxiv_2611_13676.iterateFromZero m (m + N))[p.length + j]'hlt1 =
            w[j]'(by omega) := by
          simp only [hiter, List.append_assoc]
          rw [List.getElem_append_right (by omega)]
          simp [List.getElem_append_left (by omega : j < w.length)]
        have heq2 : (OMA.S_arxiv_2611_13676.iterateFromZero m (m + N))[p.length + j + w.length]'hlt2 =
            w[j]'(by omega) := by
          simp only [hiter, List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          simp [show p.length + j + w.length - p.length - w.length = j by omega,
            List.getElem_append_left (by omega : j < w.length)]
        rw [heq1, heq2]
      · have hne0 : (w.length : ℝ≥0∞) ≠ 0 := by exact_mod_cast (ne_of_gt hwpos)
        have hnetop : (w.length : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_div_cancel_right hne0 hnetop]
    exact le_sSup hmem

def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ u : ℕ → ℕ,
    OMA.S_arxiv_2611_13676.IsSubstitutionWord (2 * d - 1) u →
    (2 : ℝ≥0∞) ≤ OMA.S_arxiv_2611_13676.asymptoticExponent u →
    OMA.S_arxiv_2611_13676.repetitionThreshold d ≤ OMA.S_arxiv_2611_13676.asymptoticExponent u

def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ u : ℕ → ℕ,
    OMA.S_arxiv_2611_13676.IsSubstitutionWord (2 * d - 1) u →
    (2 : ℝ≥0∞) ≤ OMA.S_arxiv_2611_13676.asymptoticExponent u →
    OMA.S_arxiv_2611_13676.asymptoticExponent u ≤ OMA.S_arxiv_2611_13676.repetitionThreshold d

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_13676.main := by
  intro h1 h2 d hd
  rcases exists_substitutionWord (2 * d - 1) (by omega) with ⟨u, hu⟩
  have h2le : (2 : ℝ≥0∞) ≤ OMA.S_arxiv_2611_13676.asymptoticExponent u :=
    two_le_asymptoticExponent (2 * d - 1) (by omega) u hu
  exact ⟨u, hu, le_antisymm (h1 d hd u hu h2le) (h2 d hd u hu h2le)⟩

end OMA.R_arxiv_2611_13676_R1
