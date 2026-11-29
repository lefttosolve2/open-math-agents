import InfoTheory.Core.Entropy
import Mathlib.Data.List.OfFn

/-! Finite words from a sequential law on a deterministic state update. -/

noncomputable section

open scoped BigOperators

namespace InfoTheory.Solutions.FSC

variable {X B Ω : Type*}

/-- State reached at the end of a word. -/
def wordEnd (T : X → B → X) (x : X) (w : List B) : X := w.foldl T x

/-- Probability of a word, with each factor evaluated at the current state. -/
def wordWeight (p : X → B → ℝ) (T : X → B → X) (x : X) : List B → ℝ
  | [] => 1
  | b :: w => p x b * wordWeight p T (T x b) w

@[simp] theorem wordEnd_nil (T : X → B → X) (x : X) : wordEnd T x [] = x := rfl

@[simp] theorem wordEnd_cons (T : X → B → X) (x : X) (a : B) (w : List B) :
    wordEnd T x (a :: w) = wordEnd T (T x a) w := rfl

@[simp] theorem wordWeight_nil (p : X → B → ℝ) (T : X → B → X) (x : X) :
    wordWeight p T x [] = 1 := rfl

@[simp] theorem wordWeight_cons (p : X → B → ℝ) (T : X → B → X) (x : X) (a : B) (w : List B) :
    wordWeight p T x (a :: w) = p x a * wordWeight p T (T x a) w := rfl

@[simp] theorem wordEnd_append (T : X → B → X) (x : X) (u v : List B) :
    wordEnd T x (u ++ v) = wordEnd T (wordEnd T x u) v := by
  simp [wordEnd, List.foldl_append]

theorem wordWeight_append (p : X → B → ℝ) (T : X → B → X) (x : X) (u v : List B) :
    wordWeight p T x (u ++ v) = wordWeight p T x u * wordWeight p T (wordEnd T x u) v := by
  induction u generalizing x with
  | nil => simp
  | cons a u ih => simp [ih, mul_assoc]

theorem wordEnd_mem {Good : X → Prop} {T : X → B → X}
    (closed : ∀ x, Good x → ∀ b, Good (T x b)) {x : X} (hx : Good x) (w : List B) :
    Good (wordEnd T x w) := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih => exact ih (closed x hx a)

theorem wordWeight_nonneg {Good : X → Prop} {p : X → B → ℝ} {T : X → B → X}
    (closed : ∀ x, Good x → ∀ b, Good (T x b)) (nonneg : ∀ x, Good x → ∀ b, 0 ≤ p x b)
    {x : X} (hx : Good x) (w : List B) : 0 ≤ wordWeight p T x w := by
  induction w generalizing x with
  | nil => exact zero_le_one
  | cons a w ih => exact mul_nonneg (nonneg x hx a) (ih (closed x hx a))

theorem wordWeight_pos {Good : X → Prop} {p : X → B → ℝ} {T : X → B → X}
    (closed : ∀ x, Good x → ∀ b, Good (T x b)) (pos : ∀ x, Good x → ∀ b, 0 < p x b)
    {x : X} (hx : Good x) (w : List B) : 0 < wordWeight p T x w := by
  induction w generalizing x with
  | nil => exact zero_lt_one
  | cons a w ih => exact mul_pos (pos x hx a) (ih (closed x hx a))

variable [Fintype B]

theorem wordWeight_consistent {Good : X → Prop} {p : X → B → ℝ} {T : X → B → X}
    (closed : ∀ x, Good x → ∀ b, Good (T x b)) (normalized : ∀ x, Good x → ∑ b, p x b = 1)
    {x : X} (hx : Good x) (w : List B) :
    ∑ b, wordWeight p T x (w ++ [b]) = wordWeight p T x w := by
  simp_rw [wordWeight_append, wordWeight_cons, wordWeight_nil, mul_one]
  rw [← Finset.mul_sum, normalized _ (wordEnd_mem closed hx w), mul_one]

/-- Sum over all possible continuations of a fixed prefix. -/
theorem sum_extensions_eq (F : List B → ℝ) (consistent : ∀ w, ∑ b, F (w ++ [b]) = F w)
    (u : List B) (n : ℕ) : (∑ v : Fin n → B, F (u ++ List.ofFn v)) = F u := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => B).sum_comp, Fintype.sum_prod_type]
    calc
      _ = ∑ b : B, ∑ v : Fin n → B, F ((u ++ [b]) ++ List.ofFn v) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => ?_
        change F (u ++ List.ofFn (Fin.cons b v)) = _
        rw [List.ofFn_cons]; simp [List.append_assoc]
      _ = F u := by simp_rw [ih]; exact consistent u

theorem wordWeight_sum {Good : X → Prop} {p : X → B → ℝ} {T : X → B → X}
    (closed : ∀ x, Good x → ∀ b, Good (T x b)) (normalized : ∀ x, Good x → ∑ b, p x b = 1)
    {x : X} (hx : Good x) (n : ℕ) : ∑ v : Fin n → B, wordWeight p T x (List.ofFn v) = 1 := by
  simpa using sum_extensions_eq (wordWeight p T x) (wordWeight_consistent closed normalized hx) [] n

/-- The catalogue's finite distribution induced on a fixed-length word. -/
noncomputable def wordDist {Good : X → Prop} (p : X → B → ℝ) (T : X → B → X)
    (closed : ∀ x, Good x → ∀ b, Good (T x b)) (nonneg : ∀ x, Good x → ∀ b, 0 ≤ p x b)
    (normalized : ∀ x, Good x → ∑ b, p x b = 1) (x : X) (hx : Good x) (n : ℕ) :
    ProbDist (Fin n → B) where
  pmf v := wordWeight p T x (List.ofFn v)
  nonneg v := wordWeight_nonneg closed nonneg hx (List.ofFn v)
  sum_one := wordWeight_sum closed normalized hx n

/-- The first `u.length` letters of `v` spell `u`. -/
def prefixEvent {n : ℕ} (u : List B) (v : Fin n → B) : Prop := (List.ofFn v).take u.length = u

/-- Mass of an event in a finite discrete law. -/
noncomputable def eventMass [Fintype Ω] (P : ProbDist Ω) (E : Ω → Prop) : ℝ := by
  classical
  exact ∑ w, if E w then P.pmf w else 0

open Classical in
/-- Summing a consistent word law over a prefix event recovers its cylinder weight. -/
theorem sum_prefix_eq (F : List B → ℝ) (consistent : ∀ w, ∑ b, F (w ++ [b]) = F w)
    (u : List B) (n : ℕ) (hu : u.length ≤ n) :
    (∑ v : Fin n → B, if prefixEvent u v then F (List.ofFn v) else 0) = F u := by
  induction u generalizing F n with
  | nil =>
    simpa [prefixEvent] using sum_extensions_eq F consistent [] n
  | cons a u ih =>
    cases n with
    | zero => simp at hu
    | succ n =>
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => B).sum_comp, Fintype.sum_prod_type]
      calc
        _ = ∑ b : B, if b = a then
              ∑ v : Fin n → B, if prefixEvent u v then F (a :: List.ofFn v) else 0
            else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : b = a
          · subst b
            simp only
            refine Finset.sum_congr rfl fun v _ => ?_
            change (if prefixEvent (a :: u) (Fin.cons a v) then F (List.ofFn (Fin.cons a v)) else 0) = _
            simp only [prefixEvent, List.ofFn_cons, List.length_cons, List.take_succ_cons, List.cons.injEq, eq_self, true_and]
            by_cases h : (List.ofFn v).take u.length = u <;> simp [h]
          · simp only [hb, ite_false]
            refine Finset.sum_eq_zero fun v _ => ?_
            change (if prefixEvent (a :: u) (Fin.cons b v) then F (List.ofFn (Fin.cons b v)) else 0) = 0
            simp only [prefixEvent, List.ofFn_cons, List.length_cons, List.take_succ_cons, List.cons.injEq, hb, false_and, ite_false]
        _ = F (a :: u) := by
          classical
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          apply ih (fun w => F (a :: w)) (fun w => ?_) n (by simpa using hu)
          simpa using consistent (a :: w)

theorem wordDist_prefix_mass {Good : X → Prop} (p : X → B → ℝ) (T : X → B → X)
    (closed : ∀ x, Good x → ∀ b, Good (T x b)) (nonneg : ∀ x, Good x → ∀ b, 0 ≤ p x b)
    (normalized : ∀ x, Good x → ∑ b, p x b = 1) (x : X) (hx : Good x)
    (u : List B) (n : ℕ) (hu : u.length ≤ n) :
    eventMass (wordDist p T closed nonneg normalized x hx n) (prefixEvent u) = wordWeight p T x u :=
  sum_prefix_eq _ (wordWeight_consistent closed normalized hx) u n hu

/-- Cylinder weights for a mixture of consistent word laws. -/
theorem prefix_mass_of_mixture {S : Type*} [Fintype S] {n : ℕ} (P : ProbDist (Fin n → B))
    (α : S → ℝ) (F : S → List B → ℝ)
    (consistent : ∀ z u, ∑ b, F z (u ++ [b]) = F z u)
    (hP : ∀ v, P.pmf v = ∑ z, α z * F z (List.ofFn v)) (u : List B) (hu : u.length ≤ n) :
    eventMass P (prefixEvent u) = ∑ z, α z * F z u := by
  classical
  calc
    eventMass P (prefixEvent u) = ∑ v : Fin n → B, ∑ z, α z * (if prefixEvent u v then F z (List.ofFn v) else 0) := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : prefixEvent u v <;> simp [hv, hP]
    _ = ∑ z, α z * F z u := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.mul_sum, sum_prefix_eq (F z) (consistent z) u n hu]

end InfoTheory.Solutions.FSC
