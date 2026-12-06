import OMAStatements.S_mo_360383
import Mathlib

open Matrix

namespace OMA.P360383

open OMA.S_mo_360383 OMA.S_mo_360383.Circuit

noncomputable def lf {n : ℕ} (u : Reg n) : Reg n →L[ℝ] ℝ :=
  ∑ m : Fin n, u m • ContinuousLinearMap.proj m

lemma lf_apply {n : ℕ} (u v : Reg n) : lf u v = ∑ m, u m * v m := by
  simp [lf, ContinuousLinearMap.sum_apply]

lemma accumulate_value {n : ℕ} (w : Reg n) (i : Fin n) (c : ℝ) :
    (Tally.accumulate w i c).value = w + c • Pi.single i 1 := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [Tally.accumulate, Tally.bind, Tally.add, Tally.pure]
  · simp [Tally.accumulate, Tally.bind, Tally.add, Tally.pure, Function.update_of_ne hk,
      Pi.single_apply, hk]

lemma accumulate_ops {n : ℕ} (w : Reg n) (i : Fin n) (c : ℝ) :
    (Tally.accumulate w i c).ops = 1 := by
  simp [Tally.accumulate, Tally.bind, Tally.add, Tally.pure]

noncomputable def grad {n : ℕ} : Gate n → Reg n → Reg n
  | .constant _, _ => 0
  | .copy i, _ => Pi.single i 1
  | .add i j, _ => Pi.single i 1 + Pi.single j 1
  | .sub i j, _ => Pi.single i 1 - Pi.single j 1
  | .mul i j, x => x j • Pi.single i 1 + x i • Pi.single j 1

lemma runReverse_value {n : ℕ} (g : Gate n) (x : Reg n) (u : Reg (n + 1)) :
    (g.runReverse x u).value = (fun i => u i.succ) + u 0 • grad g x := by
  cases g <;> funext k <;>
    simp [Gate.runReverse, grad, Tally.bind, Tally.pure, Tally.mul, Tally.neg,
      accumulate_value] <;> ring

lemma runReverse_ops {n : ℕ} (g : Gate n) (x : Reg n) (u : Reg (n + 1)) :
    (g.runReverse x u).ops ≤ 4 := by
  cases g <;> simp [Gate.runReverse, Tally.bind, Tally.pure, Tally.mul, Tally.neg, accumulate_ops]

lemma runForward_value {n : ℕ} (g : Gate n) (x : Reg n) : (g.runForward x).value = g.eval x := by
  cases g <;> rfl

lemma runForward_ops {n : ℕ} (g : Gate n) (x : Reg n) : (g.runForward x).ops ≤ 1 := by
  cases g <;> simp [Gate.runForward, Tally.pure, Tally.add, Tally.sub, Tally.mul]

lemma gate_deriv {n : ℕ} (g : Gate n) (x : Reg n) : HasFDerivAt g.eval (lf (grad g x)) x := by
  cases g with
  | constant c =>
    have : lf (grad (Gate.constant c) x) = 0 := by refine ContinuousLinearMap.ext fun v => ?_; simp [lf_apply, grad]
    rw [this]
    exact hasFDerivAt_const c x
  | copy i =>
    have : lf (grad (Gate.copy i) x) = ContinuousLinearMap.proj i := by
      refine ContinuousLinearMap.ext fun v => ?_; simp [lf_apply, grad, Pi.single_apply]
    rw [this]
    exact hasFDerivAt_apply i x
  | add i j =>
    have : lf (grad (Gate.add i j) x) =
        (ContinuousLinearMap.proj i : Reg n →L[ℝ] ℝ) + ContinuousLinearMap.proj j := by
      refine ContinuousLinearMap.ext fun v => ?_; simp [lf_apply, grad, Pi.single_apply, add_mul, Finset.sum_add_distrib]
    rw [this]
    exact (hasFDerivAt_apply i x).add (hasFDerivAt_apply j x)
  | sub i j =>
    have : lf (grad (Gate.sub i j) x) =
        (ContinuousLinearMap.proj i : Reg n →L[ℝ] ℝ) - ContinuousLinearMap.proj j := by
      refine ContinuousLinearMap.ext fun v => ?_; simp [lf_apply, grad, Pi.single_apply, sub_mul, Finset.sum_sub_distrib]
    rw [this]
    exact (hasFDerivAt_apply i x).sub (hasFDerivAt_apply j x)
  | mul i j =>
    have : lf (grad (Gate.mul i j) x) =
        x i • (ContinuousLinearMap.proj j : Reg n →L[ℝ] ℝ) + x j • ContinuousLinearMap.proj i := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp [lf_apply, grad, Pi.single_apply, add_mul, Finset.sum_add_distrib]
      ring
    rw [this]
    exact (hasFDerivAt_apply i x).mul (hasFDerivAt_apply j x)

theorem run_spec {n : ℕ} (p : Program n) (x : Reg n) :
    (p.run x).value.1 = p.eval x ∧ HasFDerivAt p.eval (lf (p.run x).value.2) x ∧
      (p.run x).ops ≤ 5 * p.nodes := by
  induction p with
  | output i =>
    refine ⟨rfl, ?_, by simp [Program.run, Tally.pure]⟩
    have : lf (Program.run (Program.output i) x).value.2 = ContinuousLinearMap.proj i := by
      refine ContinuousLinearMap.ext fun v => ?_; simp [lf_apply, Program.run, Tally.pure, Pi.single_apply]
    rw [this]
    exact hasFDerivAt_apply i x
  | @step m g rest ih =>
    obtain ⟨h1, h2, h3⟩ := ih (Fin.cons (g.eval x) x)
    have hrun : (Program.run (Program.step g rest) x) =
        ⟨((rest.run (Fin.cons (g.eval x) x)).value.1,
          (g.runReverse x (rest.run (Fin.cons (g.eval x) x)).value.2).value),
         (g.runForward x).ops + ((rest.run (Fin.cons (g.eval x) x)).ops +
          ((g.runReverse x (rest.run (Fin.cons (g.eval x) x)).value.2).ops + 0))⟩ := by
      simp only [Program.run, Tally.bind, Tally.pure, runForward_value]
    rw [hrun]
    refine ⟨h1, ?_, ?_⟩
    · set R := (rest.run (Fin.cons (g.eval x) x)).value.2
      let Φ' : Reg m →L[ℝ] Reg (m + 1) :=
        ContinuousLinearMap.pi fun k => Fin.cases (lf (grad g x)) (fun i => ContinuousLinearMap.proj i) k
      have hΦ : HasFDerivAt (fun y : Reg m => (Fin.cons (g.eval y) y : Reg (m + 1))) Φ' x := by
        rw [hasFDerivAt_pi]
        intro k
        refine Fin.cases ?_ (fun i => ?_) k
        · simpa using gate_deriv g x
        · simpa using hasFDerivAt_apply i x
      have hc := HasFDerivAt.comp (f := fun y : Reg m => (Fin.cons (g.eval y) y : Reg (m + 1)))
        x h2 hΦ
      have heq : (lf R).comp Φ' = lf (g.runReverse x R).value := by
        refine ContinuousLinearMap.ext fun v => ?_
        rw [ContinuousLinearMap.comp_apply, lf_apply, lf_apply, Fin.sum_univ_succ, runReverse_value]
        simp [Φ', lf_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        ring
      rw [heq] at hc
      exact hc
    · have := runForward_ops g x
      have := runReverse_ops g x (rest.run (Fin.cons (g.eval x) x)).value.2
      simp only [Program.nodes]
      omega

lemma stack_inl {ι κ ν : Type*} (X : Mat ι ν) (Y : Mat κ ν) (a : ι) (b : ν) :
    stack X Y (Sum.inl a) b = X a b := rfl

lemma stack_inr {ι κ ν : Type*} (X : Mat ι ν) (Y : Mat κ ν) (a : κ) (b : ν) :
    stack X Y (Sum.inr a) b = Y a b := rfl

lemma line_deriv {n : ℕ} (f : Reg n → ℝ) (u x : Reg n) (m : Fin n)
    (h : HasFDerivAt f (lf u) x) :
    HasDerivAt (fun t : ℝ => f (x + t • (Pi.single m 1 : Reg n))) (u m) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • (Pi.single m 1 : Reg n)) (Pi.single m 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single m (1 : ℝ) : Reg n)).const_add x
  have h' : HasFDerivAt f (lf u) ((fun t : ℝ => x + t • (Pi.single m 1 : Reg n)) 0) := by
    simpa using h
  have := HasFDerivAt.comp_hasDerivAt (0 : ℝ) h' hl
  have e : lf u (Pi.single m 1) = u m := by simp [lf_apply, Pi.single_apply]
  rw [e] at this
  exact this

lemma tall_part (d r N : ℕ) (e : Inputs (Fin d ⊕ Fin r) (Fin r) (Fin r) ≃ Fin N)
    (p : Program N) (hp : ComputesTall e p) (X Y : Mat (Fin d) (Fin r)) :
    (p.run (tallBase e X Y)).ops ≤ 5 * p.nodes ∧
      ∀ i j, (p.run (tallBase e X Y)).value.2 (e (.inr (.inl (.inr i, j)))) =
        (Y.transpose * X) i j := by
  obtain ⟨-, hd, hops⟩ := run_spec p (tallBase e X Y)
  refine ⟨hops, fun i j => ?_⟩
  have h1 := line_deriv p.eval _ _ (e (.inr (.inl (.inr i, j)))) hd
  let U0 : Mat (Fin d ⊕ Fin r) (Fin r) := stack X 0
  let F0 : Mat (Fin d ⊕ Fin r) (Fin r) := stack Y 1
  let E : Mat (Fin d ⊕ Fin r) (Fin r) := Matrix.single (Sum.inr i) j 1
  have hline : ∀ t : ℝ, tallBase e X Y + t • (Pi.single (e (.inr (.inl (.inr i, j)))) 1 : Reg N) =
      pack e U0 (t • E) F0 := by
    intro t
    funext k
    obtain ⟨s, rfl⟩ := e.surjective k
    rcases s with ab | ab | ab
    · simp [tallBase, pack, Pi.single_apply, e.injective.eq_iff, U0]
    · obtain ⟨a, b⟩ := ab
      by_cases h : a = Sum.inr i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := h
        simp [tallBase, pack, E, Matrix.single_apply]
      · have hne : (Sum.inr (Sum.inl (a, b)) : Inputs (Fin d ⊕ Fin r) (Fin r) (Fin r)) ≠
            Sum.inr (Sum.inl (Sum.inr i, j)) := by
          intro h'; apply h; simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h'; exact h'
        simp [tallBase, pack, E, Matrix.single_apply, Pi.single_apply, e.injective.eq_iff, hne]
        tauto
    · simp [tallBase, pack, Pi.single_apply, e.injective.eq_iff, F0]
  have hval : ∀ t : ℝ, p.eval (tallBase e X Y + t • (Pi.single (e (.inr (.inl (.inr i, j)))) 1 : Reg N)) =
      t * objective U0 E F0 := by
    intro t
    rw [hline, hp]
    simp [objective, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
  have h2 : HasDerivAt (fun t : ℝ => p.eval (tallBase e X Y +
      t • (Pi.single (e (.inr (.inl (.inr i, j)))) 1 : Reg N))) (objective U0 E F0) 0 := by
    simp_rw [hval]
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (objective U0 E F0)
  rw [h1.unique h2]
  simp only [objective, U0, E, F0, stack_inl, stack_inr, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.single_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.zero_apply, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
    and_false, if_false, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
    ite_mul, one_mul, mul_one, ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

lemma shear_ok {d : ℕ} (A : Mat (Fin d) (Fin d)) :
    (∀ i j, rowBefore i j → shear A i j = 0) ∧ (∀ i, 0 < shear A i i) := by
  constructor
  · intro i j h
    rcases i with i | i <;> rcases j with j | j <;>
      simp [rowBefore, shear, Matrix.one_apply] at h ⊢
    · exact fun h' => (ne_of_lt h) h'
    · exact fun h' => (ne_of_lt h) h'
  · intro i
    rcases i with i | i <;> simp [shear]

lemma tri_part (d r N : ℕ) (e : Inputs (Fin d ⊕ Fin d) (Fin r) (Fin d ⊕ Fin d) ≃ Fin N)
    (p : Program N) (hp : ComputesTriangular e p) (A : Mat (Fin d) (Fin d))
    (V : Mat (Fin d) (Fin r)) :
    (p.run (triangularBase e A V)).ops ≤ 5 * p.nodes ∧
      ∀ i j, (p.run (triangularBase e A V)).value.2 (e (.inl (.inr i, j))) = (A * V) i j := by
  obtain ⟨-, hd, hops⟩ := run_spec p (triangularBase e A V)
  refine ⟨hops, fun i j => ?_⟩
  have h1 := line_deriv p.eval _ _ (e (.inl (.inr i, j))) hd
  let V0 : Mat (Fin d ⊕ Fin d) (Fin r) := stack V 0
  let F0 := shear A
  let E : Mat (Fin d ⊕ Fin d) (Fin r) := Matrix.single (Sum.inr i) j 1
  have hline : ∀ t : ℝ, triangularBase e A V + t • (Pi.single (e (.inl (.inr i, j))) 1 : Reg N) =
      pack e (t • E) V0 F0 := by
    intro t
    funext k
    obtain ⟨s, rfl⟩ := e.surjective k
    rcases s with ab | ab | ab
    · obtain ⟨a, b⟩ := ab
      by_cases h : a = Sum.inr i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := h
        simp [triangularBase, pack, E, Matrix.single_apply]
      · have hne : (Sum.inl (a, b) : Inputs (Fin d ⊕ Fin d) (Fin r) (Fin d ⊕ Fin d)) ≠
            Sum.inl (Sum.inr i, j) := by
          intro h'; apply h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h'; exact h'
        simp [triangularBase, pack, E, Matrix.single_apply, Pi.single_apply, e.injective.eq_iff, hne]
        tauto
    · simp [triangularBase, pack, Pi.single_apply, e.injective.eq_iff, V0]
    · simp [triangularBase, pack, Pi.single_apply, e.injective.eq_iff, F0]
  have hval : ∀ t : ℝ, p.eval (triangularBase e A V +
      t • (Pi.single (e (.inl (.inr i, j))) 1 : Reg N)) = t * objective E V0 F0 := by
    intro t
    rw [hline, hp _ _ _ (shear_ok A).1 (shear_ok A).2]
    show objective (t • E) V0 F0 = t * objective E V0 F0
    simp only [objective, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have h2 : HasDerivAt (fun t : ℝ => p.eval (triangularBase e A V +
      t • (Pi.single (e (.inl (.inr i, j))) 1 : Reg N))) (objective E V0 F0) 0 := by
    simp_rw [hval]
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (objective E V0 F0)
  rw [h1.unique h2]
  simp only [objective, E, V0, F0, shear, stack_inl, stack_inr, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.single_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, false_and, and_false, if_false, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add, ite_mul, one_mul, mul_one, ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm, Finset.mul_sum]

lemma card_index : ∀ k : ℕ, Fintype.card (Strassen.Index k) = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    show Fintype.card (Strassen.Index k ⊕ Strassen.Index k) = 2 ^ (k + 1)
    rw [Fintype.card_sum, card_index k]
    ring

lemma cm_spec : ∀ (k : ℕ) (A B : Strassen.Square k),
    (Strassen.countedMultiply k A B).value = A * B ∧
      (Strassen.countedMultiply k A B).ops + 6 * (2 ^ k) ^ 2 = 7 ^ (k + 1)
  | 0, A, B => by
    refine ⟨?_, rfl⟩
    ext u v
    simp [Strassen.countedMultiply, Matrix.mul_apply]
  | k + 1, A, B => by
    have IH1 := fun A B => (cm_spec k A B).1
    have IH2 := fun A B => (cm_spec k A B).2
    constructor
    · simp only [Strassen.countedMultiply, Strassen.countedBlock, IH1]
      conv_rhs => rw [← Matrix.fromBlocks_toBlocks A, ← Matrix.fromBlocks_toBlocks B]
      erw [Matrix.fromBlocks_multiply]
      congr 1 <;> noncomm_ring
    · simp only [Strassen.countedMultiply, Strassen.countedBlock]
      rw [card_index]
      have h1 := IH2 (A.toBlocks₁₁ + A.toBlocks₂₂) (B.toBlocks₁₁ + B.toBlocks₂₂)
      have h2 := IH2 (A.toBlocks₂₁ + A.toBlocks₂₂) B.toBlocks₁₁
      have h3 := IH2 A.toBlocks₁₁ (B.toBlocks₁₂ - B.toBlocks₂₂)
      have h4 := IH2 A.toBlocks₂₂ (B.toBlocks₂₁ - B.toBlocks₁₁)
      have h5 := IH2 (A.toBlocks₁₁ + A.toBlocks₁₂) B.toBlocks₂₂
      have h6 := IH2 (A.toBlocks₂₁ - A.toBlocks₁₁) (B.toBlocks₁₁ + B.toBlocks₁₂)
      have h7 := IH2 (A.toBlocks₁₂ - A.toBlocks₂₂) (B.toBlocks₂₁ + B.toBlocks₂₂)
      have e1 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
      have e2 : (7 : ℕ) ^ (k + 1 + 1) = 7 * 7 ^ (k + 1) := by ring
      rw [e1, e2]
      nlinarith

section padding

variable {ρ γ κ P G K : Type} [Fintype ρ] [Fintype γ] [Fintype κ] [Fintype P] [Fintype G]
  [Fintype K]

lemma pad_apply (e : ρ ↪ P) (f : κ ↪ K) (X : Mat ρ κ) (i : ρ) (j : κ) :
    pad e f X (e i) (f j) = X i j := by
  have hi : e i ∈ Set.range e := ⟨i, rfl⟩
  have hj : f j ∈ Set.range f := ⟨j, rfl⟩
  simp only [pad, dif_pos hi, dif_pos hj]
  exact congrArg₂ X (e.injective hi.choose_spec) (f.injective hj.choose_spec)

lemma pad_left (e : ρ ↪ P) (f : κ ↪ K) (X : Mat ρ κ) (r : P) (hr : r ∉ Set.range e) (c : K) :
    pad e f X r c = 0 := by
  simp [pad, hr]

lemma pad_right (e : ρ ↪ P) (f : κ ↪ K) (X : Mat ρ κ) (r : P) (c : K) (hc : c ∉ Set.range f) :
    pad e f X r c = 0 := by
  unfold pad
  split_ifs <;> rfl

lemma sum_emb {ι I : Type} [Fintype ι] [Fintype I] (e : ι ↪ I) (g : I → ℝ)
    (hg : ∀ x ∉ Set.range e, g x = 0) : ∑ x, g x = ∑ i, g (e i) := by
  classical
  rw [← Finset.sum_map Finset.univ e g]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  apply hg
  rintro ⟨i, rfl⟩
  exact hx (Finset.mem_map_of_mem e (Finset.mem_univ i))

lemma pad_mul (e : ρ ↪ P) (g : γ ↪ G) (f : κ ↪ K) (F : Mat ρ γ) (U : Mat ρ κ) :
    (pad e g F).transpose * pad e f U = pad g f (F.transpose * U) := by
  ext I J
  by_cases hI : I ∈ Set.range g
  · by_cases hJ : J ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hI
      obtain ⟨j, rfl⟩ := hJ
      rw [pad_apply, Matrix.mul_apply, Matrix.mul_apply]
      rw [sum_emb e]
      · simp only [Matrix.transpose_apply, pad_apply]
      · intro x hx
        simp only [Matrix.transpose_apply, pad_left e g F x hx, zero_mul]
    · rw [pad_right g f _ I J hJ, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun x _ => by rw [pad_right e f U x J hJ, mul_zero]
  · rw [pad_left g f _ I hI J, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun x _ => by
      rw [Matrix.transpose_apply, pad_right e g F x I hI, zero_mul]

lemma pairing_pad (g : γ ↪ G) (f : κ ↪ K) (X Y : Mat γ κ) :
    pairing (pad g f X) (pad g f Y) = pairing X Y := by
  unfold pairing
  rw [sum_emb g]
  · apply Finset.sum_congr rfl
    intro i _
    rw [sum_emb f]
    · simp only [pad_apply]
    · intro x hx
      rw [pad_right g f X _ x hx, zero_mul]
  · intro x hx
    exact Finset.sum_eq_zero fun j _ => by rw [pad_left g f X x hx, zero_mul]

end padding

lemma pairing_trace {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] (U V : Mat ι κ)
    (F : Mat ι ν) : pairing (F.transpose * U) (F.transpose * V) = objective U V F := by
  have h1 : ∀ X Y : Mat ν κ, pairing X Y = (X * Y.transpose).trace := by
    intro X Y
    simp [pairing, Matrix.trace, Matrix.mul_apply]
  rw [h1, Matrix.transpose_mul, Matrix.transpose_transpose, objective, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ U, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc]

lemma gram_value {β ι : Type} [Fintype β] [Fintype ι] (F U : Mat (β × ι) ι) :
    ∑ b, (rows F b).transpose * rows U b = F.transpose * U := by
  ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply, rows, Fintype.sum_prod_type]

lemma panel_value {β ι : Type} [Fintype β] [Fintype ι] (M : Mat (β × ι) (β × ι))
    (U : Mat (β × ι) ι) (a : β) :
    ∑ b, (block M b a).transpose * rows U b = rows (M.transpose * U) a := by
  ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply, rows, block, Fintype.sum_prod_type]

lemma pairing_rows {β ι : Type} [Fintype β] [Fintype ι] (X Y : Mat (β × ι) ι) :
    ∑ a, pairing (rows X a) (rows Y a) = pairing X Y := by
  simp [pairing, rows, Fintype.sum_prod_type]

lemma cs_value (k : ℕ) (X Y : Strassen.Square k) : (countedSquare k X Y).value = X * Y :=
  (cm_spec k X Y).1

lemma cs_ops (k : ℕ) (X Y : Strassen.Square k) : (countedSquare k X Y).ops ≤ 7 ^ (k + 1) := by
  have := (cm_spec k X Y).2
  show (Strassen.countedMultiply k X Y).ops ≤ 7 ^ (k + 1)
  omega

lemma blockDot_ops_le {ι : Type} [Fintype ι] (b k : ℕ)
    (g : Fin b → Strassen.Square k × Strassen.Square k) :
    ∑ b', ((countedSquare k (g b').1 (g b').2).ops + Fintype.card (Strassen.Index k) ^ 2) ≤
      b * (7 ^ (k + 1) + (2 ^ k) ^ 2) := by
  rw [card_index]
  calc _ ≤ ∑ _b' : Fin b, (7 ^ (k + 1) + (2 ^ k) ^ 2) :=
        Finset.sum_le_sum fun b' _ => by
          have := cs_ops k (g b').1 (g b').2
          omega
    _ = b * (7 ^ (k + 1) + (2 ^ k) ^ 2) := by simp

lemma thin_spec {d r b : ℕ} (k : ℕ) (e : Fin d ↪ Fin b × Strassen.Index k)
    (f : Fin r ↪ Strassen.Index k) (U V F : Mat (Fin d) (Fin r)) :
    (thinRun k e f U V F).value = objective U V F ∧
      (thinRun k e f U V F).ops ≤ 2 * b * (7 ^ (k + 1) + (2 ^ k) ^ 2) + 2 * (2 ^ k) ^ 2 := by
  constructor
  · simp only [thinRun, tallAlgorithm, pairTally, gramBlocks, blockDot, cs_value]
    rw [gram_value, gram_value, pad_mul, pad_mul, pairing_pad, pairing_trace]
  · simp only [thinRun, tallAlgorithm, pairTally, gramBlocks, blockDot]
    have h1 := blockDot_ops_le (ι := Unit) b k
      (fun b' => ((rows (pad e f F) b').transpose, rows (pad e f U) b'))
    have h2 := blockDot_ops_le (ι := Unit) b k
      (fun b' => ((rows (pad e f F) b').transpose, rows (pad e f V) b'))
    simp only at h1 h2
    rw [card_index] at h1 h2 ⊢
    nlinarith

lemma square_spec {d r b : ℕ} (k : ℕ) (e : Fin d ↪ Fin b × Strassen.Index k)
    (f : Fin r ↪ Strassen.Index k) (U V : Mat (Fin d) (Fin r)) (M : Mat (Fin d) (Fin d)) :
    (squareRun k e f U V M).value = objective U V M ∧
      (squareRun k e f U V M).ops ≤
        b * (2 * b * (7 ^ (k + 1) + (2 ^ k) ^ 2) + 2 * (2 ^ k) ^ 2 + 1) := by
  constructor
  · simp only [squareRun, triangularAlgorithm, pairTally, panel, blockDot, cs_value]
    simp_rw [panel_value]
    rw [pairing_rows, pad_mul, pad_mul, pairing_pad, pairing_trace]
  · simp only [squareRun, triangularAlgorithm, pairTally, panel, blockDot]
    calc _ ≤ ∑ _a : Fin b, (2 * b * (7 ^ (k + 1) + (2 ^ k) ^ 2) + 2 * (2 ^ k) ^ 2 + 1) :=
          Finset.sum_le_sum fun a _ => by
            have h1 := blockDot_ops_le (ι := Unit) b k
              (fun b' => ((block (pad e e M) b' a).transpose, rows (pad e f U) b'))
            have h2 := blockDot_ops_le (ι := Unit) b k
              (fun b' => ((block (pad e e M) b' a).transpose, rows (pad e f V) b'))
            simp only at h1 h2
            rw [card_index] at h1 h2 ⊢
            nlinarith
      _ = b * (2 * b * (7 ^ (k + 1) + (2 ^ k) ^ 2) + 2 * (2 ^ k) ^ 2 + 1) := by simp

end OMA.P360383

theorem OMA.solution : type_of% @OMA.S_mo_360383.main := by
  refine ⟨?_, fun d r N e p hp X Y => OMA.P360383.tall_part d r N e p hp X Y,
    fun d r N e p hp A V => OMA.P360383.tri_part d r N e p hp A V⟩
  intro d r b k hd hr
  have hcard1 : Fintype.card (Fin d) ≤
      Fintype.card (Fin b × OMA.S_mo_360383.Strassen.Index k) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, OMA.P360383.card_index]
    exact hd
  have hcard2 : Fintype.card (Fin r) ≤ Fintype.card (OMA.S_mo_360383.Strassen.Index k) := by
    rw [Fintype.card_fin, OMA.P360383.card_index]
    exact hr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard1
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard2
  exact ⟨e, f, fun U V F => OMA.P360383.thin_spec k e f U V F,
    fun U V M => OMA.P360383.square_spec k e f U V M⟩
