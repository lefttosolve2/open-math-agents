import OMAStatements.S_mo_343619
import Mathlib

/-!
The reduction compiles a sparse polynomial into a stack circuit: first push the accumulator 0,
then for every term push its coefficient, multiply it successively by each of its variables,
and add the result to the accumulator. By induction the circuit leaves exactly the one-element
stack holding the value of the polynomial, so it evaluates to the stack [0] for some assignment
exactly when the polynomial has an integer root. The compilation is built from primitive
recursive list operations, hence it is computable.
-/

open OMA.S_mo_343619 in
theorem OMA.solution : type_of% @OMA.S_mo_343619.main := by
  have hin : Primrec₂ (fun (_ : ℤ × List ℕ) (v : ℕ) =>
      ([((1 : ℕ), ((0 : ℤ), v)), ((4 : ℕ), ((0 : ℤ), (0 : ℕ)))] : List (ℕ × (ℤ × ℕ)))) :=
    (Primrec.list_cons.comp ((Primrec.const (1 : ℕ)).pair ((Primrec.const (0 : ℤ)).pair Primrec.snd))
      (Primrec.const [((4 : ℕ), ((0 : ℤ), (0 : ℕ)))])).to₂
  have htc : Primrec (fun t : ℤ × List ℕ =>
      (((0 : ℕ), (t.1, (0 : ℕ))) :: (t.2.flatMap (fun v =>
        ([((1 : ℕ), ((0 : ℤ), v)), ((4 : ℕ), ((0 : ℤ), (0 : ℕ)))] : List (ℕ × (ℤ × ℕ))))
        ++ [((2 : ℕ), ((0 : ℤ), (0 : ℕ)))]) : List (ℕ × (ℤ × ℕ)))) :=
    Primrec.list_cons.comp ((Primrec.const (0 : ℕ)).pair (Primrec.fst.pair (Primrec.const (0 : ℕ))))
      (Primrec.list_append.comp (Primrec.list_flatMap Primrec.snd hin)
        (Primrec.const [((2 : ℕ), ((0 : ℤ), (0 : ℕ)))]))
  have hf : Primrec (fun p : List (ℤ × List ℕ) =>
      (((0 : ℕ), ((0 : ℤ), (0 : ℕ))) :: p.flatMap (fun t =>
        (((0 : ℕ), (t.1, (0 : ℕ))) :: (t.2.flatMap (fun v =>
          ([((1 : ℕ), ((0 : ℤ), v)), ((4 : ℕ), ((0 : ℤ), (0 : ℕ)))] : List (ℕ × (ℤ × ℕ))))
          ++ [((2 : ℕ), ((0 : ℤ), (0 : ℕ)))]) : List (ℕ × (ℤ × ℕ)))) : List (ℕ × (ℤ × ℕ)))) :=
    Primrec.list_cons.comp (Primrec.const _) (Primrec.list_flatMap Primrec.id (htc.comp Primrec.snd).to₂)
  have hV : ∀ (x : ℕ → ℤ) (vs : List ℕ) (m : ℤ) (rest : List ℤ),
      (vs.flatMap (fun v =>
        ([((1 : ℕ), ((0 : ℤ), v)), ((4 : ℕ), ((0 : ℤ), (0 : ℕ)))] : List (ℕ × (ℤ × ℕ))))).foldl
        (step x) (m :: rest) = (m * (vs.map x).prod) :: rest := by
    intro x vs
    induction vs with
    | nil => intro m rest; simp
    | cons v vs ih =>
      intro m rest
      have h2 : ([((1 : ℕ), ((0 : ℤ), v)), ((4 : ℕ), ((0 : ℤ), (0 : ℕ)))] :
          List (ℕ × (ℤ × ℕ))).foldl (step x) (m :: rest) = (m * x v) :: rest := rfl
      rw [List.flatMap_cons, List.foldl_append, h2, ih, List.map_cons, List.prod_cons, mul_assoc]
  have hT : ∀ (x : ℕ → ℤ) (t : ℤ × List ℕ) (acc : ℤ) (rest : List ℤ),
      ((((0 : ℕ), (t.1, (0 : ℕ))) :: (t.2.flatMap (fun v =>
        ([((1 : ℕ), ((0 : ℤ), v)), ((4 : ℕ), ((0 : ℤ), (0 : ℕ)))] : List (ℕ × (ℤ × ℕ))))
        ++ [((2 : ℕ), ((0 : ℤ), (0 : ℕ)))]) : List (ℕ × (ℤ × ℕ)))).foldl (step x) (acc :: rest)
        = (acc + t.1 * (t.2.map x).prod) :: rest := by
    intro x t acc rest
    rw [List.foldl_cons, List.foldl_append,
      show step x (acc :: rest) ((0 : ℕ), (t.1, (0 : ℕ))) = t.1 :: acc :: rest from rfl, hV]
    rfl
  have hP : ∀ (x : ℕ → ℤ) (p : List (ℤ × List ℕ)) (acc : ℤ),
      (p.flatMap (fun t =>
        (((0 : ℕ), (t.1, (0 : ℕ))) :: (t.2.flatMap (fun v =>
          ([((1 : ℕ), ((0 : ℤ), v)), ((4 : ℕ), ((0 : ℤ), (0 : ℕ)))] : List (ℕ × (ℤ × ℕ))))
          ++ [((2 : ℕ), ((0 : ℤ), (0 : ℕ)))]) : List (ℕ × (ℤ × ℕ))))).foldl (step x) [acc]
        = [acc + evalPolynomial x p] := by
    intro x p
    induction p with
    | nil => intro acc; simp [evalPolynomial]
    | cons t ps ih =>
      intro acc
      rw [List.flatMap_cons, List.foldl_append, hT, ih]
      simp [evalPolynomial, add_assoc]
  refine ⟨_, hf.to_comp, fun p => ?_⟩
  have key : ∀ x : ℕ → ℤ, ((((0 : ℕ), ((0 : ℤ), (0 : ℕ))) :: p.flatMap (fun t =>
        (((0 : ℕ), (t.1, (0 : ℕ))) :: (t.2.flatMap (fun v =>
          ([((1 : ℕ), ((0 : ℤ), v)), ((4 : ℕ), ((0 : ℤ), (0 : ℕ)))] : List (ℕ × (ℤ × ℕ))))
          ++ [((2 : ℕ), ((0 : ℤ), (0 : ℕ)))]) : List (ℕ × (ℤ × ℕ))))) :
        List (ℕ × (ℤ × ℕ))).foldl (step x) [] = [evalPolynomial x p] := by
    intro x
    rw [List.foldl_cons, show step x [] ((0 : ℕ), ((0 : ℤ), (0 : ℕ))) = [0] from rfl, hP, zero_add]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, (key x).trans (by rw [hx])⟩,
    fun ⟨x, hx⟩ => ⟨x, (List.cons.inj ((key x).symm.trans hx)).1⟩⟩
