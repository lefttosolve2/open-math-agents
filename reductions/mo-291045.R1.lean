import OMAStatements.S_mo_291045

-- Credit: @para1lel

namespace OMA.R_mo_291045_R1

open OMA.S_mo_291045 MvPolynomial
open scoped BigOperators

private theorem divisorSum_primrec : Primrec (fun n : ℕ => ∑ d ∈ n.divisors, d) := by
  let step (n : ℕ) (p : ℕ × ℕ) := p.2 + if p.1 ∣ n then p.1 else 0
  have hdvd : PrimrecPred (fun p : ℕ × (ℕ × ℕ) => p.2.1 ∣ p.1) := by
    apply (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.const 0)).of_eq
    intro p
    exact Nat.dvd_iff_mod_eq_zero.symm
  have hstep : Primrec₂ step :=
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.ite hdvd (Primrec.fst.comp Primrec.snd) (Primrec.const 0))).to₂
  have hrec : Primrec (fun n : ℕ => (n + 1).rec (motive := fun _ => ℕ) 0
      fun d sum => step n (d, sum)) :=
    Primrec.nat_rec' (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) (Primrec.const 0) hstep
  apply hrec.of_eq
  intro n
  have hsum (k : ℕ) : k.rec (motive := fun _ => ℕ) 0 (fun d sum => step n (d, sum)) =
      ∑ d ∈ Finset.range k, if d ∣ n then d else 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      show step n (k, k.rec 0 (fun d sum => step n (d, sum))) = _
      rw [ih]
  refine (hsum (n + 1)).trans ?_
  by_cases hn : n = 0
  · simp [hn]
  symm
  calc
    (∑ d ∈ n.divisors, d) = ∑ d ∈ n.divisors, if d ∣ n then d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [if_pos (Nat.mem_divisors.mp hd).1]
    _ = ∑ d ∈ Finset.range (n + 1), if d ∣ n then d else 0 := by
      apply Finset.sum_subset
      · intro d hd
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
          (Nat.mem_divisors.mp hd).1))
      · intro d _ hd
        exact if_neg (fun h => hd (Nat.mem_divisors.mpr ⟨h, hn⟩))

private theorem bind_degree_le {σ τ : Type} (q : MvPolynomial σ ℤ)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, (f i).totalDegree ≤ 2) :
    (bind₁ f q).totalDegree ≤ 2 * q.totalDegree := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ i ∈ d.support, ((f i) ^ d i).totalDegree ≤ ∑ i ∈ d.support, d i * 2 :=
      Finset.sum_le_sum fun i _ => (totalDegree_pow (f i) (d i)).trans (Nat.mul_le_mul_left _ (hf i))
    _ = 2 * (d.sum fun _ e => e) := by simp only [Finsupp.sum, Nat.mul_comm _ 2, Finset.mul_sum]
    _ ≤ 2 * q.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hd)

private theorem represent_pair {k : ℕ} (P : ℕ → Prop) (q : MvPolynomial (Fin (1 + k)) ℤ)
    (hq : ∀ a, P a ↔ ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
      eval (Fin.append (fun _ : Fin 1 => (a : ℤ)) (fun i => (x i : ℤ))) q = 0)
    (hpair : ∀ n c, (P ((n + c) * (n + c) + n) ↔ (0 < n → c = ∑ d ∈ n.divisors, d))) :
    ∃ p : MvPolynomial (Fin (2 + k)) ℤ, p.totalDegree ≤ 2 * q.totalDegree ∧ DescribesDivisorSum p := by
  let u : MvPolynomial (Fin (2 + k)) ℤ := X (Fin.castAdd k (0 : Fin 2))
  let v : MvPolynomial (Fin (2 + k)) ℤ := X (Fin.castAdd k (1 : Fin 2))
  let w := (u + v) ^ 2 + u
  let f : Fin (1 + k) → MvPolynomial (Fin (2 + k)) ℤ :=
    Fin.append (fun _ : Fin 1 => w) (fun j : Fin k => X (Fin.natAdd 2 j))
  refine ⟨bind₁ f q, bind_degree_le q f ?_, ?_⟩
  · intro i
    cases i using Fin.addCases with
    | left j =>
      simp only [f, Fin.append_left]
      have hsum : (u + v).totalDegree ≤ 1 := by
        apply (totalDegree_add _ _).trans
        simp [u, v]
      apply (totalDegree_add _ _).trans
      apply max_le
      · exact (totalDegree_pow _ _).trans (by omega)
      · simp [u]
    | right j => simp [f]
  · intro n c
    rw [← hpair n c, hq]
    have hEval (x : Fin k → ℕ) :
        eval (valuesWithWitnesses n c x) (bind₁ f q) =
          eval (Fin.append (fun _ : Fin 1 => (((n + c) * (n + c) + n : ℕ) : ℤ))
            (fun i => (x i : ℤ))) q := by
      change eval₂Hom (RingHom.id ℤ) _ (bind₁ f q) = eval₂Hom (RingHom.id ℤ) _ q
      rw [eval₂Hom_bind₁]
      have hCoords : (fun i => eval (valuesWithWitnesses n c x) (f i)) =
          Fin.append (fun _ : Fin 1 => (((n + c) * (n + c) + n : ℕ) : ℤ))
            (fun i => (x i : ℤ)) := by
        funext i
        cases i using Fin.addCases with
        | left j => simp [f, w, u, v, valuesWithWitnesses, pow_two]
        | right j => simp [f, valuesWithWitnesses]
      exact congrArg (fun g => eval g q) hCoords
    simp only [hEval]

/-- The nine-positive-witness unary Diophantine representation theorem. -/
def H1 : Prop :=
  ∀ P : ℕ → Prop, REPred P → ∃ q : MvPolynomial (Fin (1 + 9)) ℤ,
    ∀ a, P a ↔ ∃ x : Fin 9 → ℕ, (∀ i, 0 < x i) ∧
      eval (Fin.append (fun _ : Fin 1 => (a : ℤ)) (fun i => (x i : ℤ))) q = 0

/-- The 58-positive-witness unary representation theorem of degree at most four. -/
def H2 : Prop :=
  ∀ P : ℕ → Prop, REPred P → ∃ q : MvPolynomial (Fin (1 + 58)) ℤ, q.totalDegree ≤ 4 ∧
    ∀ a, P a ↔ ∃ x : Fin 58 → ℕ, (∀ i, 0 < x i) ∧
      eval (Fin.append (fun _ : Fin 1 => (a : ℤ)) (fun i => (x i : ℤ))) q = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_291045.main := by
  intro hNine hDegree
  let left (t : ℕ) := t - t.sqrt * t.sqrt
  let right (t : ℕ) := t.sqrt - left t
  let P (t : ℕ) : Prop := left t = 0 ∨ right t = ∑ d ∈ (left t).divisors, d
  have hLeft : Primrec left := Primrec.nat_sub.comp Primrec.id
    (Primrec.nat_mul.comp Primrec.nat_sqrt Primrec.nat_sqrt)
  have hRight : Primrec right := Primrec.nat_sub.comp Primrec.nat_sqrt hLeft
  have hRE : REPred P := ((Primrec.eq.comp hLeft (Primrec.const 0)).or
    (Primrec.eq.comp hRight (divisorSum_primrec.comp hLeft))).computablePred.to_re
  have hPair (n c : ℕ) : P ((n + c) * (n + c) + n) ↔ (0 < n → c = ∑ d ∈ n.divisors, d) := by
    have hs : Nat.sqrt ((n + c) * (n + c) + n) = n + c := Nat.sqrt_add_eq _ (by omega)
    have hl : left ((n + c) * (n + c) + n) = n := by simp [left, hs]
    simp only [P, right, hs, hl, Nat.add_sub_cancel_left]
    by_cases hn : n = 0 <;> simp [hn, Nat.pos_of_ne_zero]
  obtain ⟨q₉, hq₉⟩ := hNine P hRE
  obtain ⟨q₅₈, hqd, hq₅₈⟩ := hDegree P hRE
  obtain ⟨p₉, _, hp₉⟩ := represent_pair P q₉ hq₉ hPair
  obtain ⟨p₅₈, hpd, hp₅₈⟩ := represent_pair P q₅₈ hq₅₈ hPair
  exact ⟨⟨p₉, hp₉⟩, ⟨p₅₈, hpd.trans (by omega), hp₅₈⟩⟩

end OMA.R_mo_291045_R1
