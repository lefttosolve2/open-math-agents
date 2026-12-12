import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

/-!
Use a profile of pair-merging costs at different subset sizes.
The graph of pairs that survive all words of length at most the three-state
cost is triangle-free. Mantel's bound limits the final pair surcharge.
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3_H2_R1

variable {α σ : Type} [Fintype σ] (M : DFA α σ)

/-- If every triple contains a pair merging within k, all pairs merge
within k plus the maximum number of edges in a triangle-free graph. -/
theorem triangle_bound (hsync : M.IsSynchronizing) (k : ℕ)
    (triples : ∀ S : Finset σ, S.card = 3 → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ k) (x y : σ) :
    ∃ v : List α, M.evalFrom x v = M.evalFrom y v ∧
      v.length ≤ (Fintype.card σ)^2 / 4 + k := by
  classical
  let G : SimpleGraph σ := {
    Adj := fun i j => ¬ ∃ w : List α, M.evalFrom i w = M.evalFrom j w ∧ w.length ≤ k
    symm := ⟨fun i j h ⟨w, e, l⟩ => h ⟨w, e.symm, l⟩⟩
    loopless := ⟨fun i h => h ⟨[], rfl, Nat.zero_le k⟩⟩ }
  have free : G.CliqueFree (2 + 1) := by
    intro S hS
    obtain ⟨i, hi, j, hj, hne, v, eq, len⟩ := triples S hS.card_eq
    exact (hS.isClique hi hj hne) ⟨v, eq, len⟩
  have count : G.edgeFinset.card ≤ (Fintype.card σ)^2 / 4 := by
    have h := free.card_edgeFinset_le
    have hmod : (Fintype.card σ % 2).choose 2 = 0 :=
      Nat.choose_eq_zero_of_lt (Nat.mod_lt _ (by decide))
    simp only [hmod, Nat.reduceSub, mul_one, Nat.reduceMul, add_zero] at h
    exact h.trans (Nat.div_le_div_right (Nat.sub_le _ _))
  let A : DFA α (Sym2 σ) := {
    step := fun e a => Sym2.map (fun q => M.step q a) e
    start := s(x,y)
    accept := ∅ }
  have eval (i j : σ) (w : List α) :
      A.evalFrom s(i,j) w = s(M.evalFrom i w, M.evalFrom j w) := by
    induction w generalizing i j with
    | nil => rfl
    | cons a w ih =>
      rw [DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_cons]
      exact ih (M.step i a) (M.step j a)
  obtain ⟨r,z,reset⟩ := hsync
  have exits : ∃ w : List α, A.evalFrom s(x,y) w ∉ G.edgeFinset := by
    refine ⟨r, ?_⟩
    rw [eval, reset x, reset y, SimpleGraph.mem_edgeFinset]
    exact G.loopless.irrefl z
  obtain ⟨u, hu, lu⟩ := OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3.short_exit A s(x,y) G.edgeFinset exits
  rw [eval, SimpleGraph.mem_edgeFinset] at hu
  have easy : ¬ G.Adj (M.evalFrom x u) (M.evalFrom y u) := hu
  obtain ⟨v, hv, lv⟩ := not_not.mp easy
  refine ⟨u ++ v, by simp only [DFA.evalFrom_of_append, hv], ?_⟩
  rw [List.length_append]
  exact Nat.add_le_add (lu.trans count) lv

/-- Compress any subset by charging each cardinality at most once.
The last two states pay the triangle bound separately. -/
theorem profile_bound (hsync : M.IsSynchronizing) (f : ℕ → ℕ)
    (cost : ∀ S : Finset σ, 3 ≤ S.card → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ f S.card)
    (S : Finset σ) :
    ∃ (w : List α) (z : σ), (∀ q ∈ S, M.evalFrom q w = z) ∧
      w.length ≤ (∑ i ∈ Finset.Icc 3 S.card, f i) + ((Fintype.card σ)^2 / 4 + f 3) := by
  classical
  by_cases big : 3 ≤ S.card
  · obtain ⟨x,hx,y,hy,hne,u,hu,lu⟩ := cost S big
    let T := S.image (fun q => M.evalFrom q u)
    have smaller : T.card < S.card := by
      refine lt_of_le_of_ne Finset.card_image_le ?_
      intro eq
      exact hne (Finset.card_image_iff.mp eq hx hy hu)
    obtain ⟨v,z,hv,lv⟩ := profile_bound hsync f cost T
    refine ⟨u ++ v, z, ?_, ?_⟩
    · intro q hq
      rw [DFA.evalFrom_of_append]
      exact hv _ (Finset.mem_image_of_mem _ hq)
    have hle : (∑ i ∈ Finset.Icc 3 T.card, f i) ≤ ∑ i ∈ Finset.Icc 3 (S.card - 1), f i := by
      apply Finset.sum_le_sum_of_subset
      intro i hi
      have h := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
    have split := Finset.sum_Icc_succ_top (show 3 ≤ S.card - 1 + 1 by omega) f
    rw [Nat.sub_add_cancel (by omega : 1 ≤ S.card)] at split
    rw [List.length_append, split]
    omega
  by_cases two : S.card = 2
  · obtain ⟨x,y,_,rfl⟩ := Finset.card_eq_two.mp two
    have triple (T : Finset σ) (h : T.card = 3) := cost T h.ge
    obtain ⟨v,hv,lv⟩ := triangle_bound M hsync (f 3) (by
      intro T h
      simpa only [h] using triple T h) x y
    refine ⟨v,M.evalFrom y v,?_,lv.trans (Nat.le_add_left _ _)⟩
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hv
    · rfl
  by_cases one : S.card = 1
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp one
    exact ⟨[],x,by simp, Nat.zero_le _⟩
  have empty : S = ∅ := Finset.card_eq_zero.mp (by omega)
  exact ⟨[],M.start,by simp [empty],Nat.zero_le _⟩
termination_by S.card
decreasing_by exact smaller


/-- The profile bound applied to all states. -/
theorem affordable_profile (hsync : M.IsSynchronizing) (f : ℕ → ℕ)
    (cost : ∀ S : Finset σ, 3 ≤ S.card → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ f S.card)
    (price : (∑ i ∈ Finset.Icc 3 (Fintype.card σ), f i) +
      ((Fintype.card σ)^2 / 4 + f 3) ≤ (Fintype.card σ - 1)^2) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2 := by
  obtain ⟨w,z,hw,hl⟩ := profile_bound M hsync f cost Finset.univ
  rw [Finset.card_univ] at hl
  exact ⟨w, ⟨z, fun q => hw q (Finset.mem_univ _)⟩, hl.trans price⟩

/-- The remaining machines with an n-step merge in every triple. -/
def H1 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), 7 ≤ Fintype.card Q →
    M.IsSynchronizing → (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card Q) →
    (∀ a : α, 6 ≤ (Finset.univ.image (fun q => M.step q a)).card) →
    (∀ S : Finset Q, S.card = 3 → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card Q) →
    (∀ f : ℕ → ℕ, (∀ S : Finset Q, 3 ≤ S.card → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ f S.card) →
      (Fintype.card Q - 1)^2 < (∑ i ∈ Finset.Icc 3 (Fintype.card Q), f i) +
        ((Fintype.card Q)^2 / 4 + f 3)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q - 1)^2

/-- The remaining machines with a triple surviving every n-step merge. -/
def H2 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), 7 ≤ Fintype.card Q →
    M.IsSynchronizing → (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card Q) →
    (∀ a : α, 6 ≤ (Finset.univ.image (fun q => M.step q a)).card) →
    (¬ (∀ S : Finset Q, S.card = 3 → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card Q)) →
    (∀ f : ℕ → ℕ, (∀ S : Finset Q, 3 ≤ S.card → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ f S.card) →
      (Fintype.card Q - 1)^2 < (∑ i ∈ Finset.Icc 3 (Fintype.card Q), f i) +
        ((Fintype.card Q)^2 / 4 + f 3)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q - 1)^2


theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3.H2 := by
  intro quick slow α Q inst dec M hn hs reach hard high
  by_cases expensive : (∀ f : ℕ → ℕ, (∀ S : Finset Q, 3 ≤ S.card → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ f S.card) →
      (Fintype.card Q - 1)^2 < (∑ i ∈ Finset.Icc 3 (Fintype.card Q), f i) +
        ((Fintype.card Q)^2 / 4 + f 3))
  · by_cases fast : (∀ S : Finset Q, S.card = 3 → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card Q)
    · exact quick M hn hs reach hard high fast expensive
    · exact slow M hn hs reach hard high fast expensive
  push Not at expensive
  obtain ⟨f, cost, price⟩ := expensive
  exact affordable_profile M hs f cost price

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3_H2_R1
