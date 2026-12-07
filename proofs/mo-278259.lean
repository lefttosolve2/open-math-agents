import OMAStatements.S_mo_278259
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_278259.main := by
  intro U hU f
  let g : ℕ → ℕ → ℕ := fun i n => if n < i then f n else 0
  have hprim : ∀ i, Primrec (g i) := by
    intro i
    induction i with
    | zero =>
        have hz : Primrec (fun _ : ℕ => (0 : ℕ)) := Primrec.const 0
        simpa [g] using hz
    | succ i hi =>
        have hp : PrimrecPred (fun n : ℕ => n = i) :=
          Primrec.eq.comp Primrec.id (Primrec.const i)
        have hnew : Primrec (fun n : ℕ => if n = i then f i else g i n) :=
          Primrec.ite hp (Primrec.const (f i)) hi
        have heq : g (i + 1) = fun n => if n = i then f i else g i n := by
          funext n
          by_cases h : n = i
          · subst n
            simp [g]
          · have hn : n < i + 1 ↔ n < i := by omega
            simp [g, h, hn]
        change Primrec (g (i + 1))
        rw [heq]
        exact hnew
  have hex : ∀ i, ∃ c : Nat.Partrec.Code,
      ∀ n, Nat.Partrec.Code.eval c n = Part.some (g i n) := by
    intro i
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (hprim i).to_comp
    exact ⟨c, fun n => by simpa using congrFun hc n⟩
  choose e he using hex
  refine ⟨e, fun n => ?_⟩
  apply hU
  refine (Set.finite_Iic n).subset ?_
  intro i hi
  change i ≤ n
  by_contra hni
  have hlt : n < i := by omega
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hi
  apply hi
  rw [he i n]
  simp [g, hlt]
