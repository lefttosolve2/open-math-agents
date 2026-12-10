import OMAStatements.S_mo_390535

-- Reduction mo-390535.R1 of Is decidability reducible to unique decidability?
-- Credit: @para1lel
-- Source: https://mathoverflow.net/questions/390535
-- Natural-domain representation: Theorem 1.1 of OpenAI, Single-fold Diophantine representations.
-- https://github.com/openai/math/tree/main/preprints/Single-fold-Diophantine-representations-September-24-2026

namespace OMA.R_mo_390535_R1

open OMA.S_mo_390535 Encodable MvPolynomial
open scoped BigOperators

private theorem prim_scale (c : ℤ) (e : ℕ) :
    Primrec (fun a : ℕ => c * (a : ℤ) ^ e) := by
  have pp : Primrec (fun a : ℕ => a ^ e) := by
    induction e with
    | zero => simpa using (Primrec.const (α := ℕ) (1 : ℕ))
    | succ k ih => simpa only [pow_succ, id_eq] using Primrec.nat_mul.comp ih Primrec.id
  have ofNat : Primrec Int.ofNat := Primrec.encode_iff.mp Primrec.nat_double
  have negSucc : Primrec Int.negSucc := Primrec.encode_iff.mp Primrec.nat_double_succ
  have negNat : Primrec (fun n : ℕ => -(n : ℤ)) := by
    refine (Primrec.nat_casesOn Primrec.id (Primrec.const (0 : ℤ))
      (negSucc.comp Primrec.snd).to₂).of_eq ?_
    intro n
    cases n <;> rfl
  cases c with
  | ofNat c =>
    exact (ofNat.comp (Primrec.nat_mul.comp (Primrec.const c) pp)).of_eq (fun a => by simp)
  | negSucc c =>
    exact (negNat.comp (Primrec.nat_mul.comp (Primrec.const (c + 1)) pp)).of_eq (fun a => by
      push_cast
      rw [Int.negSucc_eq]
      ring)

private abbrev Monomials (n : ℕ) := List ((Fin (n + 1) →₀ ℕ) × ℤ)

private def specializeTerms {n : ℕ} (terms : Monomials n) (a : ℕ) : List (ℤ × List ℕ) :=
  terms.map fun (d, c) => (c * (a : ℤ) ^ d 0, List.ofFn fun i : Fin n => d i.succ)

private theorem specializeTerms_prim {n : ℕ} (terms : Monomials n) :
    Primrec (specializeTerms terms) := by
  induction terms with
  | nil => exact Primrec.const []
  | cons term terms ih =>
    obtain ⟨d, c⟩ := term
    exact Primrec.list_cons.comp ((prim_scale c (d 0)).pair (Primrec.const _)) ih

private noncomputable def specialize {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℤ) (a : ℕ) : Equation :=
  (n, specializeTerms (P.support.toList.map fun d => (d, P.coeff d)) a)

private theorem specialize_eval {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℤ) (a : ℕ)
    (x : Fin n → ℤ) : evaluate (specialize P a) x = eval (Fin.cons (a : ℤ) x) P := by
  classical
  rw [eval_eq']
  unfold evaluate specialize specializeTerms
  simp only [List.map_map]
  rw [Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  intro d _
  rw [Fin.prod_univ_succ]
  simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ, List.getElem?_ofFn,
    Fin.isLt, dif_pos, Option.getD_some]
  exact mul_assoc (P.coeff d) ((a : ℤ) ^ d 0) (∏ i : Fin n, x i ^ d i.succ)

private abbrev Vars (m k : ℕ) := Fin m ⊕ (Fin m × Fin k)

private def varIndex (m k : ℕ) : Vars m k ≃ Fin (m + m * k) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

private def value {m k : ℕ} (x : Fin (m + m * k) → ℤ) (i : Fin m) : ℤ :=
  x (varIndex m k (.inl i))

private def aux {m k : ℕ} (x : Fin (m + m * k) → ℤ) (i : Fin m) (j : Fin k) : ℤ :=
  x (varIndex m k (.inr (i, j)))

private noncomputable def together {m k : ℕ} (P : MvPolynomial (Fin (m + 1)) ℤ)
    (N : MvPolynomial (Fin (k + 1)) ℤ) : MvPolynomial (Fin ((m + m * k) + 1)) ℤ :=
  let first := Fin.cons 0 fun i : Fin m => (varIndex m k (.inl i)).succ
  let block := fun i : Fin m =>
    Fin.cons (varIndex m k (.inl i)).succ fun j : Fin k => (varIndex m k (.inr (i, j))).succ
  rename first P ^ 2 + ∑ i : Fin m, rename (block i) N ^ 2

private theorem zeros_together {m k : ℕ} (P : MvPolynomial (Fin (m + 1)) ℤ)
    (N : MvPolynomial (Fin (k + 1)) ℤ) (a : ℕ) (x : Fin (m + m * k) → ℤ) :
    evaluate (specialize (together P N) a) x = 0 ↔
      eval (Fin.cons (a : ℤ) (value x)) P = 0 ∧
        ∀ i : Fin m, eval (Fin.cons (value x i) (aux x i)) N = 0 := by
  rw [specialize_eval]
  unfold together
  have hfirst : (Fin.cons (a : ℤ) x) ∘
      (Fin.cons 0 fun i : Fin m => (varIndex m k (.inl i)).succ) = Fin.cons (a : ℤ) (value x) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have hblock (i : Fin m) : (Fin.cons (a : ℤ) x) ∘
      (Fin.cons (varIndex m k (.inl i)).succ fun j : Fin k => (varIndex m k (.inr (i, j))).succ) =
        Fin.cons (value x i) (aux x i) := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  simp only [map_add, map_pow, map_sum, eval_rename, hfirst, hblock]
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

/-- A single polynomial represents solvability of the encoded input over natural witnesses,
with at most one complete tuple for each input. -/
def H1 : Prop := ∃ (m : ℕ) (P : MvPolynomial (Fin (m + 1)) ℤ),
  ∀ equation : Equation,
    let witnesses := {u : Fin m → ℕ | MvPolynomial.eval
      (Fin.cons (Encodable.encode equation : ℤ) (fun i => (u i : ℤ))) P = 0}
    witnesses.Subsingleton ∧ ((solutions equation).Nonempty ↔ witnesses.Nonempty)

/-- Nonnegativity has a single-fold Diophantine representation over unrestricted integers. -/
def H2 : Prop := ∃ (k : ℕ) (N : MvPolynomial (Fin (k + 1)) ℤ),
  ∀ z : ℤ,
    let witnesses := {w : Fin k → ℤ | MvPolynomial.eval (Fin.cons z w) N = 0}
    witnesses.Subsingleton ∧ (0 ≤ z ↔ witnesses.Nonempty)

theorem main : H1 → H2 → type_of% @OMA.S_mo_390535.main := by
  rintro ⟨m, P, hP⟩ ⟨k, N, hN⟩
  refine ⟨fun equation => specialize (together P N) (encode equation), ?_, ?_⟩
  · exact ((Primrec.const (m + m * k)).pair ((specializeTerms_prim _).comp Primrec.encode)).to_comp
  · intro equation
    let a := encode equation
    let out := specialize (together P N) a
    have parse (x : Fin (m + m * k) → ℤ) (hx : x ∈ solutions out) :
        eval (Fin.cons (a : ℤ) (value x)) P = 0 ∧
        (∀ i : Fin m, eval (Fin.cons (value x i) (aux x i)) N = 0) ∧
        (∀ i : Fin m, ((value x i).toNat : ℤ) = value x i) := by
      obtain ⟨hp, hn⟩ := (zeros_together P N a x).mp hx
      exact ⟨hp, hn, fun i => Int.toNat_of_nonneg ((hN (value x i)).2.mpr ⟨aux x i, hn i⟩)⟩
    refine ⟨?_, ?_⟩
    · intro x hx y hy
      obtain ⟨hp, hnx, hcx⟩ := parse x hx
      obtain ⟨hq, hny, hcy⟩ := parse y hy
      have hnat : (fun i : Fin m => (value x i).toNat) = (fun i : Fin m => (value y i).toNat) :=
        (hP equation).1 (by simpa only [Set.mem_ofPred_eq, hcx] using hp)
          (by simpa only [Set.mem_ofPred_eq, hcy] using hq)
      have hval : value x = value y := by
        funext i
        exact (hcx i).symm.trans ((congrArg (fun u : Fin m → ℕ => (u i : ℤ)) hnat).trans (hcy i))
      have haux (i : Fin m) : aux x i = aux y i :=
        (hN (value x i)).1 (hnx i) (by rw [hval]; exact hny i)
      funext i
      obtain ⟨j, rfl⟩ := (varIndex m k).surjective i
      cases j with
      | inl j => exact congrFun hval j
      | inr j => exact congrFun (haux j.1) j.2
    · constructor
      · intro h
        obtain ⟨u, hu⟩ := (hP equation).2.mp h
        have hn (i : Fin m) : ∃ y : Fin k → ℤ, eval (Fin.cons (u i : ℤ) y) N = 0 :=
          (hN (u i)).2.mp (Int.natCast_nonneg _)
        choose y hy using hn
        let x : Fin (m + m * k) → ℤ := fun i =>
          Sum.elim (fun j => (u j : ℤ)) (fun j => y j.1 j.2) ((varIndex m k).symm i)
        have hvalue : value x = fun i => (u i : ℤ) := by
          funext i
          simp [value, x]
        have haux (i : Fin m) : aux x i = y i := by
          funext j
          simp [aux, x]
        refine ⟨x, (zeros_together P N a x).mpr ?_⟩
        exact ⟨by rw [hvalue]; exact hu, fun i => by rw [hvalue, haux]; exact hy i⟩
      · rintro ⟨x, hx⟩
        obtain ⟨hp, _, hc⟩ := parse x hx
        exact (hP equation).2.mpr ⟨fun i => (value x i).toNat,
          by simpa only [Set.mem_ofPred_eq, hc] using hp⟩

end OMA.R_mo_390535_R1
