import OMAStatements.S_mo_449617

/-!
# mo-449617: A formula which is true in all possibilities for variables in IPL

Source: https://mathoverflow.net/questions/449617
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
Credit: the argument is Emil Jeřábek's, from his comments under the MathOverflow question.

Answer: yes, this can happen. Under any valuation `V` as in the question, every `p_t` holds at all
nodes `(i, j)` with `i ≤ n - 3`, in particular at the two maximal nodes `(0, 0)` and `(0, 1)`;
hence `¬¬p_1` is forced everywhere. But `¬¬p_1` is not valid on the frame: under the empty
valuation it fails at every node. A valuation with the required properties exists: at level
`n - 2` let `(n-2, j)` force `p_t` iff bit `t` of `j` is set, force everything on the levels
`i ≤ n - 3` and nothing at the root. As controls we also check small frames, that the root is
the least node, that `(0, j)` is maximal, that `p → p` is valid, and Jeřábek's second witness
`¬p ∨ ¬¬p` (true under such `V`, not valid on the frame).
-/

open OMA.S_mo_449617

namespace OMA.P_mo_449617

/-- Negation `¬φ := φ → ⊥`. -/
def fneg {α : Type} (φ : Formula α) : Formula α := Formula.imp φ Formula.bot

/-- Weak excluded middle `¬φ ∨ ¬¬φ`. -/
def fwem {α : Type} (φ : Formula α) : Formula α := Formula.disj (fneg φ) (fneg (fneg φ))

theorem mem_lanternSet {n m i j : ℕ} :
    (i, j) ∈ lanternSet n m ↔
      (i ≤ n - 3 ∧ j ≤ 1) ∨ (i = n - 2 ∧ j ≤ 2 ^ m - 1) ∨ (i = n - 1 ∧ j = 0) :=
  Iff.rfl

theorem lanternLe_iff {a b : ℕ × ℕ} : lanternLe a b ↔ a = b ∨ a.1 > b.1 := Iff.rfl

theorem forces_var {α : Type} {S : Set (ℕ × ℕ)} {V : α → ℕ × ℕ → Prop} {a : α}
    {w : ℕ × ℕ} : forces S V (Formula.var a) w ↔ V a w := Iff.rfl

theorem forces_bot {α : Type} {S : Set (ℕ × ℕ)} {V : α → ℕ × ℕ → Prop}
    {w : ℕ × ℕ} : forces S V (Formula.bot : Formula α) w ↔ False := Iff.rfl

theorem forces_imp {α : Type} {S : Set (ℕ × ℕ)} {V : α → ℕ × ℕ → Prop} {φ ψ : Formula α}
    {w : ℕ × ℕ} : forces S V (Formula.imp φ ψ) w ↔
      ∀ w' ∈ S, lanternLe w w' → forces S V φ w' → forces S V ψ w' := Iff.rfl

theorem forces_neg {α : Type} {S : Set (ℕ × ℕ)} {V : α → ℕ × ℕ → Prop} {φ : Formula α}
    {w : ℕ × ℕ} : forces S V (fneg φ) w ↔
      ∀ w' ∈ S, lanternLe w w' → forces S V φ w' → False := Iff.rfl

theorem forces_wem {α : Type} {S : Set (ℕ × ℕ)} {V : α → ℕ × ℕ → Prop} {φ : Formula α}
    {w : ℕ × ℕ} : forces S V (fwem φ) w ↔
      forces S V (fneg φ) w ∨ forces S V (fneg (fneg φ)) w := Iff.rfl

theorem mem00 (n m : ℕ) : ((0, 0) : ℕ × ℕ) ∈ lanternSet n m :=
  mem_lanternSet.mpr (Or.inl ⟨Nat.zero_le _, Nat.zero_le _⟩)

/-- The valuation of the proof: everything on levels `i ≤ n - 3`, the bits of `j` at
`(n - 2, j)`, nothing at the root. -/
def goodV (n m : ℕ) (t : Fin m) (p : ℕ × ℕ) : Prop :=
  p.1 ≤ n - 3 ∨ (p.1 = n - 2 ∧ Nat.testBit p.2 t.val = true)

theorem goodV_apply {n m : ℕ} {t : Fin m} {i j : ℕ} :
    goodV n m t (i, j) ↔ i ≤ n - 3 ∨ (i = n - 2 ∧ Nat.testBit j t.val = true) := Iff.rfl

theorem goodV_persistent (n m : ℕ) : IsPersistent (lanternSet n m) (goodV n m) := by
  intro t w _ w' _ hle hv
  obtain ⟨i, j⟩ := w
  obtain ⟨i', j'⟩ := w'
  rcases lanternLe_iff.mp hle with h | h
  · rw [← h]
    exact hv
  · have hii : i' < i := h
    rw [goodV_apply] at hv ⊢
    left
    rcases hv with hv | ⟨hv, _⟩ <;> omega

theorem goodV_separates (n m : ℕ) (hn : 3 ≤ n) :
    ∀ x y : ℕ, x ≤ 2 ^ m - 1 → y ≤ 2 ^ m - 1 → x ≠ y →
      ∃ t : Fin m, (goodV n m t (n - 2, x) ↔ ¬ goodV n m t (n - 2, y)) := by
  intro x y hx hy hxy
  have hpos : 0 < 2 ^ m := by positivity
  have hx' : x < 2 ^ m := Nat.lt_of_le_of_lt hx (Nat.sub_lt hpos Nat.one_pos)
  have hy' : y < 2 ^ m := Nat.lt_of_le_of_lt hy (Nat.sub_lt hpos Nat.one_pos)
  obtain ⟨i, hi⟩ : ∃ i, Nat.testBit x i ≠ Nat.testBit y i := by
    by_contra hcon
    push_neg at hcon
    exact hxy (Nat.eq_of_testBit_eq hcon)
  have him : i < m := by
    by_contra hcon
    push_neg at hcon
    have h2 : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hcon
    apply hi
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx' h2),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy' h2)]
  refine ⟨⟨i, him⟩, ?_⟩
  have h1 : ¬ (n - 2 ≤ n - 3) := by omega
  show (n - 2 ≤ n - 3 ∨ (n - 2 = n - 2 ∧ Nat.testBit x i = true)) ↔
    ¬ (n - 2 ≤ n - 3 ∨ (n - 2 = n - 2 ∧ Nat.testBit y i = true))
  rw [or_iff_right h1, or_iff_right h1, and_iff_right (rfl : n - 2 = n - 2),
    and_iff_right (rfl : n - 2 = n - 2)]
  cases hbx : Nat.testBit x i <;> cases hby : Nat.testBit y i
  all_goals first
    | exact absurd (hbx.trans hby.symm) hi
    | decide

theorem goodV_upper (n m : ℕ) :
    ∀ i j : ℕ, (i, j) ∈ lanternSet n m → i ≤ n - 3 → ∀ t : Fin m, goodV n m t (i, j) :=
  fun _ _ _ hi _ => goodV_apply.mpr (Or.inl hi)

theorem goodV_root (n m : ℕ) (hn : 3 ≤ n) : ∀ t : Fin m, ¬ goodV n m t (n - 1, 0) := by
  intro t h
  rcases goodV_apply.mp h with h | ⟨h, _⟩ <;> omega

/-- `¬¬p_t` is true at every node under `goodV` (Jeřábek). -/
theorem negneg_true (n m : ℕ) (hn : 3 ≤ n) (t : Fin m) :
    ModelValid (lanternSet n m) (goodV n m) (fneg (fneg (Formula.var t))) := by
  intro w _
  rw [forces_neg]
  intro w' hw' _ hneg
  rw [forces_neg] at hneg
  obtain ⟨i', j'⟩ := w'
  by_cases hi : i' = 0
  · exact hneg (i', j') hw' (lanternLe_iff.mpr (Or.inl rfl))
      (forces_var.mpr (goodV_apply.mpr (Or.inl (by omega))))
  · exact hneg (0, 0) (mem00 n m) (lanternLe_iff.mpr (Or.inr (show 0 < i' by omega)))
      (forces_var.mpr (goodV_apply.mpr (Or.inl (Nat.zero_le _))))

/-- `¬¬p_t` is not valid on the frame: the empty valuation refutes it at `(0, 0)`. -/
theorem negneg_not_valid (n m : ℕ) (t : Fin m) :
    ¬ FrameValid (lanternSet n m) (fneg (fneg (Formula.var t))) := by
  intro hval
  have h := hval (fun _ _ => False) (fun _ _ _ _ _ _ hv => hv) (0, 0) (mem00 n m)
  rw [forces_neg] at h
  apply h (0, 0) (mem00 n m) (lanternLe_iff.mpr (Or.inl rfl))
  rw [forces_neg]
  intro w _ _ hv
  exact forces_var.mp hv

/-! ## Controls -/

/-- The nodes of `F(3, 2^1)`: two top nodes, two middle nodes, one root. -/
theorem control_F31_mem :
    ((0, 0) : ℕ × ℕ) ∈ lanternSet 3 1 ∧ ((0, 1) : ℕ × ℕ) ∈ lanternSet 3 1 ∧
      ((1, 0) : ℕ × ℕ) ∈ lanternSet 3 1 ∧ ((1, 1) : ℕ × ℕ) ∈ lanternSet 3 1 ∧
      ((2, 0) : ℕ × ℕ) ∈ lanternSet 3 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact mem_lanternSet.mpr (by decide)

theorem control_F31_not_mem :
    ((2, 1) : ℕ × ℕ) ∉ lanternSet 3 1 ∧ ((0, 2) : ℕ × ℕ) ∉ lanternSet 3 1 ∧
      ((1, 2) : ℕ × ℕ) ∉ lanternSet 3 1 ∧ ((3, 0) : ℕ × ℕ) ∉ lanternSet 3 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> exact absurd (mem_lanternSet.mp h) (by decide)

/-- In `F(4, 2^2)` the level `2` has exactly the four nodes `(2, 0), ..., (2, 3)`. -/
theorem control_F42 :
    ((2, 3) : ℕ × ℕ) ∈ lanternSet 4 2 ∧ ((2, 4) : ℕ × ℕ) ∉ lanternSet 4 2 ∧
      ((1, 1) : ℕ × ℕ) ∈ lanternSet 4 2 ∧ ((1, 2) : ℕ × ℕ) ∉ lanternSet 4 2 ∧
      ((3, 0) : ℕ × ℕ) ∈ lanternSet 4 2 ∧ ((3, 1) : ℕ × ℕ) ∉ lanternSet 4 2 := by
  refine ⟨mem_lanternSet.mpr (by decide), ?_, mem_lanternSet.mpr (by decide), ?_,
    mem_lanternSet.mpr (by decide), ?_⟩ <;>
    intro h <;> exact absurd (mem_lanternSet.mp h) (by decide)

/-- The root `(n - 1, 0)` lies below every node. -/
theorem control_root_le (n m : ℕ) (hn : 3 ≤ n) :
    ∀ w ∈ lanternSet n m, lanternLe (n - 1, 0) w := by
  intro w hw
  obtain ⟨i, j⟩ := w
  rcases mem_lanternSet.mp hw with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact lanternLe_iff.mpr (Or.inr (show i < n - 1 by omega))
  · exact lanternLe_iff.mpr (Or.inr (show i < n - 1 by omega))
  · subst h1
    subst h2
    exact lanternLe_iff.mpr (Or.inl rfl)

/-- The nodes `(0, j)` are maximal. -/
theorem control_top_maximal (w : ℕ × ℕ) (j : ℕ) (h : lanternLe (0, j) w) : w = (0, j) := by
  rcases lanternLe_iff.mp h with h | h
  · exact h.symm
  · have : w.1 < 0 := h
    omega

/-- Frame validity is not vacuous: `p → p` is valid. -/
theorem control_imp_self_valid {α : Type} (S : Set (ℕ × ℕ)) (a : α) :
    FrameValid S (Formula.imp (Formula.var a) (Formula.var a)) := by
  intro V _ w _
  rw [forces_imp]
  intro w' _ _ h
  exact h

/-- On a nonempty frame, `⊥` is not true in any model. -/
theorem control_bot_not_true (n m : ℕ) (V : Fin m → ℕ × ℕ → Prop) :
    ¬ ModelValid (lanternSet n m) V Formula.bot := by
  intro h
  exact forces_bot.mp (h (0, 0) (mem00 n m))

/-- The valuation `goodV` on `F(3, 2^1)`: bit `0` of `j` at `(1, j)`, true on top, false at root. -/
theorem control_goodV_31 :
    goodV 3 1 ⟨0, Nat.one_pos⟩ (1, 1) ∧ ¬ goodV 3 1 ⟨0, Nat.one_pos⟩ (1, 0) ∧
      goodV 3 1 ⟨0, Nat.one_pos⟩ (0, 1) ∧ ¬ goodV 3 1 ⟨0, Nat.one_pos⟩ (2, 0) := by
  refine ⟨goodV_apply.mpr (by decide), ?_, goodV_apply.mpr (by decide), ?_⟩ <;>
    intro h <;> exact absurd (goodV_apply.mp h) (by decide)

/-- Jeřábek's second witness: `¬p ∨ ¬¬p` is true under `goodV`. -/
theorem control_wem_true (n m : ℕ) (hn : 3 ≤ n) (t : Fin m) :
    ModelValid (lanternSet n m) (goodV n m) (fwem (Formula.var t)) := by
  intro w hw
  exact forces_wem.mpr (Or.inr (negneg_true n m hn t w hw))

/-- ... but `¬p ∨ ¬¬p` is not valid: make `p` true only at `(0, 0)`; it fails at the root. -/
theorem control_wem_not_valid (n m : ℕ) (hn : 3 ≤ n) (t : Fin m) :
    ¬ FrameValid (lanternSet n m) (fwem (Formula.var t)) := by
  intro hval
  have hpers : IsPersistent (lanternSet n m) (fun (_ : Fin m) (w : ℕ × ℕ) => w = (0, 0)) := by
    intro a w _ w' _ hle hv
    have hv' : w = (0, 0) := hv
    subst hv'
    rcases lanternLe_iff.mp hle with h | h
    · exact h.symm
    · have : w'.1 < 0 := h
      omega
  have hroot : ((n - 1, 0) : ℕ × ℕ) ∈ lanternSet n m :=
    mem_lanternSet.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have h := hval _ hpers (n - 1, 0) hroot
  rcases forces_wem.mp h with h1 | h1
  · rw [forces_neg] at h1
    exact h1 (0, 0) (mem00 n m) (lanternLe_iff.mpr (Or.inr (show 0 < n - 1 by omega)))
      (forces_var.mpr rfl)
  · rw [forces_neg] at h1
    apply h1 (0, 1) (mem_lanternSet.mpr (Or.inl ⟨Nat.zero_le _, le_refl _⟩))
      (lanternLe_iff.mpr (Or.inr (show 0 < n - 1 by omega)))
    rw [forces_neg]
    intro w'' _ hle hv
    have hv' : w'' = (0, 0) := by first | exact hv | exact (forces_var (V := fun (_ : Fin m) (w : ℕ × ℕ) => w = (0, 0))).mp hv | simpa [forces] using hv
    subst hv'
    rcases lanternLe_iff.mp hle with h2 | h2
    · exact absurd (congrArg Prod.snd h2) (by decide)
    · have : (0 : ℕ) < 0 := h2
      omega

end OMA.P_mo_449617

open OMA.P_mo_449617

theorem OMA.solution : type_of% @OMA.S_mo_449617.main := by
  intro n m hn hm
  refine ⟨fneg (fneg (Formula.var ⟨0, by omega⟩)), goodV n m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact negneg_not_valid n m _
  · exact goodV_persistent n m
  · exact goodV_separates n m hn
  · exact goodV_upper n m
  · exact goodV_root n m hn
  · exact negneg_true n m hn _
