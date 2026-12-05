import OMAStatements.S_mo_441710
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441710.main := by
  classical
  intro C hC
  let Node := (ℕ → ℕ) × ℕ
  choose M hM S hS hmem using fun (n : ℕ) (t : Node) =>
    hC n t.2 (fun i => t.1 i)
  let step : ℕ → Node → ℕ → Node := fun n t b =>
    (fun j => if hj : j < M n t then S n t ⟨j, hj⟩ else b, M n t + 1)
  have pref_step (n : ℕ) (t : Node) (b : ℕ) :
      t.2 ≤ (step n t b).2 ∧
        ∀ j, j < t.2 → (step n t b).1 j = t.1 j := by
    constructor
    · change t.2 ≤ M n t + 1
      exact (hM n t).trans (Nat.le_succ _)
    · intro j hj
      have hjM : j < M n t := lt_of_lt_of_le hj (hM n t)
      calc
        (step n t b).1 j = S n t ⟨j, hjM⟩ := by simp [step, hjM]
        _ = t.1 j := by
          simpa [Fin.castLE] using hS n t (⟨j, hj⟩ : Fin t.2)
  have mem_step (n : ℕ) (t : Node) (b : ℕ) (f : ℕ → ℕ)
      (hf : ∀ j, j < (step n t b).2 → f j = (step n t b).1 j) :
      f ∈ C n := by
    apply hmem n t f
    intro i
    have hi : (i : ℕ) < (step n t b).2 := by
      change (i : ℕ) < M n t + 1
      exact Nat.lt_succ_of_lt i.isLt
    calc
      f i = (step n t b).1 i := hf i hi
      _ = S n t i := by simp [step, i.isLt]
  have value_step (n : ℕ) (t : Node) (b : ℕ) :
      (step n t b).1 (M n t) = b := by
    simp [step]
  let A : ℕ → (ℕ → ℕ) → Node :=
    Nat.rec (fun _ => ((fun _ => 0), 0))
      (fun n a g => step n (a g) (g n))
  have hAstep (n : ℕ) (g : ℕ → ℕ) :
      (A n g).2 ≤ (A (n + 1) g).2 ∧
        ∀ j, j < (A n g).2 →
          (A (n + 1) g).1 j = (A n g).1 j := by
    exact pref_step n (A n g) (g n)
  have hlen_step (n : ℕ) (g : ℕ → ℕ) :
      (A n g).2 < (A (n + 1) g).2 := by
    change (A n g).2 < M n (A n g) + 1
    exact lt_of_le_of_lt (hM n (A n g)) (Nat.lt_succ_self _)
  have hlen : ∀ (n : ℕ) (g : ℕ → ℕ), n ≤ (A n g).2 := by
    intro n
    induction n with
    | zero =>
        intro g
        simp [A]
    | succ n ih =>
        intro g
        have h₁ := ih g
        have h₂ := hlen_step n g
        omega
  have hpref : ∀ {n k : ℕ} (g : ℕ → ℕ), n ≤ k →
      (A n g).2 ≤ (A k g).2 ∧
        ∀ j, j < (A n g).2 → (A k g).1 j = (A n g).1 j := by
    intro n k g hnk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
    induction d with
    | zero =>
        exact ⟨le_rfl, fun _ _ => rfl⟩
    | succ d ih =>
        have hs := hAstep (n + d) g
        have ih' := ih (by omega)
        rw [Nat.add_succ]
        refine ⟨ih'.1.trans hs.1, ?_⟩
        intro j hj
        calc
          (A (n + d + 1) g).1 j = (A (n + d) g).1 j :=
            hs.2 j (lt_of_lt_of_le hj ih'.1)
          _ = (A n g).1 j := ih'.2 j hj
  have hstable : ∀ (n : ℕ) (g h : ℕ → ℕ),
      (∀ k, k < n → g k = h k) → A n g = A n h := by
    intro n
    induction n with
    | zero =>
        intro g h _
        rfl
    | succ n ih =>
        intro g h hgh
        change step n (A n g) (g n) = step n (A n h) (h n)
        rw [ih g h (fun k hk => hgh k (Nat.lt_trans hk (Nat.lt_succ_self n))),
          hgh n (Nat.lt_succ_self n)]
  let branch : (ℕ → ℕ) → (ℕ → ℕ) := fun g j => (A (j + 1) g).1 j
  have hagree (g : ℕ → ℕ) (n j : ℕ) (hj : j < (A n g).2) :
      branch g j = (A n g).1 j := by
    unfold branch
    rcases le_total n (j + 1) with h | h
    · exact (hpref g h).2 j hj
    · have hj' : j < (A (j + 1) g).2 := by
        have hn := hlen (j + 1) g
        omega
      exact ((hpref g h).2 j hj').symm
  have branch_mem (g : ℕ → ℕ) (n : ℕ) : branch g ∈ C n := by
    apply mem_step n (A n g) (g n)
    intro j hj
    change j < (A (n + 1) g).2 at hj
    change branch g j = (A (n + 1) g).1 j
    exact hagree g (n + 1) j hj
  have branch_value (g : ℕ → ℕ) (n : ℕ) :
      branch g (M n (A n g)) = g n := by
    have hidx : M n (A n g) < (A (n + 1) g).2 := by
      change M n (A n g) < M n (A n g) + 1
      exact Nat.lt_succ_self _
    calc
      branch g (M n (A n g)) = (A (n + 1) g).1 (M n (A n g)) :=
        hagree g (n + 1) _ hidx
      _ = (step n (A n g) (g n)).1 (M n (A n g)) := rfl
      _ = g n := value_step n (A n g) (g n)
  have branch_inj : Function.Injective branch := by
    intro g h hgh
    funext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        have hAn : A n g = A n h :=
          hstable n g h (fun k hk => ih k hk)
        have hg := branch_value g n
        have hh := branch_value h n
        rw [← hAn] at hh
        exact hg.symm.trans ((congrFun hgh (M n (A n g))).trans hh)
  have hnonempty : (⋂ i, C i).Nonempty := by
    refine ⟨branch (fun _ => 0), ?_⟩
    exact Set.mem_iInter.mpr (branch_mem (fun _ => 0))
  let F : (ℕ → ℕ) → {f : ℕ → ℕ // ∀ i, f ∈ C i} :=
    fun g => ⟨branch g, branch_mem g⟩
  have hF : Function.Injective F := by
    intro g h hgh
    apply branch_inj
    exact congrArg Subtype.val hgh
  refine ⟨hnonempty, le_antisymm ?_ ?_⟩
  · exact Cardinal.mk_le_of_injective
      (f := fun x : {f : ℕ → ℕ // ∀ i, f ∈ C i} => x.1)
      (fun _ _ h => Subtype.ext h)
  · exact Cardinal.mk_le_of_injective hF
