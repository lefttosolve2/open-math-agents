import OMAStatements.S_oeis_a258338

/-!
# Proof of OEIS A258338 (Ternary menage problem growth conjecture)

We prove that `(a(n) / n!^2)^(1/n)` is asymptotically equivalent to `(3 + sqrt 5) / 2 = phi^2`,
where `phi = (1 + sqrt 5) / 2`.

1. **Sex-pattern decomposition**: A valid seating `p : Fin (2 * n) ≃ Fin n × Bool` induces a
   balanced sex pattern `s : Fin (2 * n) → Bool` with no three cyclically consecutive equal bits.
   For each such `s`, the valid seatings with sex pattern `s` correspond to pairs `(beta, pi)`
   where `beta` assigns the `false` seats to `Fin n` (`n!` choices) and `pi` is a bijection
   between `true` seats and `false` seats avoiding cyclic adjacency (`M s` choices).
2. **Bounds on valid sex patterns `W n`**: Using compositions of `n` into `{1, 2}` (counted by
   `Nat.fib (n + 1)`), we prove `(Nat.fib (n + 1))^2 ≤ n * W n` (via interleaving equal-length
   compositions and Cauchy-Schwarz) and `W n ≤ 4 * (Nat.fib (n + 1))^2` (by rotating to a run
   boundary and reading off the alternating runs).
3. **Lower bound on `M s` via 2-swap repair**: For `n ≥ 10` and any forbidden relation on `Fin n`
   with at most 2 forbidden entries per row and per column, every valid partial injection
   `Fin (n - 2) ↪ Fin n` (of which there are at least `(n - 2)!`) can be repaired into a full
   valid permutation via two swaps, yielding `(n - 2)! ≤ n^2 * M s`.
4. **Squeeze**: Combining the bounds yields
   `(Nat.fib (n + 1))^2 / n^5 ≤ a n / (n!)^2 ≤ 4 * (Nat.fib (n + 1))^2` for `n ≥ 10`.
   Taking `n`-th roots and squeezing gives convergence to `phi^2 = (3 + sqrt 5) / 2`.
-/

namespace OMA.P_oeis_a258338

open scoped BigOperators
open OMA.S_oeis_a258338

/-! ## Section 1: Sex pattern decomposition -/

section SexPattern

/-- A sex pattern on `2 * n` circular seats is good if it is balanced (`n` trues) and has
no three cyclically consecutive equal bits. -/
def GoodSex (n : ℕ) (s : Fin (2 * n) → Bool) : Prop :=
  (Finset.univ.filter (fun i => s i = true)).card = n ∧
  ∀ i j k : Fin (2 * n), j.val = (i.val + 1) % (2 * n) → k.val = (j.val + 1) % (2 * n) →
    ¬ (s i = s j ∧ s j = s k)

/-- Cyclic adjacency on `Fin (2 * n)`. -/
def Adj (n : ℕ) (i j : Fin (2 * n)) : Prop :=
  j.val = (i.val + 1) % (2 * n) ∨ i.val = (j.val + 1) % (2 * n)

/-- Number of good sex patterns on `2 * n` seats. -/
noncomputable def W (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (GoodSex n)).card

/-- For a fixed sex pattern `s`, number of bijections from `true` seats to `false` seats
avoiding cyclic adjacency. -/
noncomputable def M (n : ℕ) (s : Fin (2 * n) → Bool) : ℕ :=
  Nat.card {π : {i : Fin (2 * n) // s i = true} ≃ {i : Fin (2 * n) // s i = false} //
    ∀ i, ¬ Adj n i.1 (π i).1}

lemma card_true_eq_of_equiv {n : ℕ} (p : Fin (2 * n) ≃ Fin n × Bool) :
    (Finset.univ.filter (fun i : Fin (2 * n) => (p i).2 = true)).card = n := by
  have hbij :
      (Finset.univ.filter (fun i : Fin (2 * n) => (p i).2 = true)).card =
      (Finset.univ.filter (fun x : Fin n × Bool => x.2 = true)).card := by
    refine Finset.card_bij (fun i _ => p i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact p.injective h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨p.symm x, by simp [hx], p.apply_symm_apply x⟩
  rw [hbij]
  have h2 :
      (Finset.univ.filter (fun x : Fin n × Bool => x.2 = true)).card =
      (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      exact Prod.ext h (hx₁.trans hx₂.symm)
    · intro a _
      exact ⟨(a, true), by simp, rfl⟩
  rw [h2, Finset.card_fin]

lemma card_false_eq_of_goodSex {n : ℕ} {s : Fin (2 * n) → Bool} (hs : GoodSex n s) :
    (Finset.univ.filter (fun i : Fin (2 * n) => s i = false)).card = n := by
  have hsum :
      (Finset.univ.filter (fun i : Fin (2 * n) => s i = true)).card +
      (Finset.univ.filter (fun i : Fin (2 * n) => s i = false)).card = 2 * n := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin (2 * n) => s i = true))
        (Finset.univ.filter (fun i : Fin (2 * n) => s i = false)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      rw [h1] at h2
      exact Bool.noConfusion h2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion :
        Finset.univ.filter (fun i : Fin (2 * n) => s i = true) ∪
        Finset.univ.filter (fun i : Fin (2 * n) => s i = false) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases s i <;> simp
    rw [hunion, Finset.card_fin]
  have ht := hs.1
  omega

lemma goodSex_of_valid {n : ℕ} {p : Fin (2 * n) ≃ Fin n × Bool} (hp : Valid n p) :
    GoodSex n (fun i => (p i).2) :=
  ⟨card_true_eq_of_equiv p, hp.2⟩

/-- Fiber of valid seatings over a fixed good sex pattern `s` is equivalent to
`(Fs ≃ Fin n) × {π : Ts ≃ Fs // ∀ i, ¬ Adj n i.1 (π i).1}`. -/
noncomputable def fiberEquiv {n : ℕ} (hn : 1 ≤ n) {s : Fin (2 * n) → Bool} (hs_good : GoodSex n s) :
    {p : Fin (2 * n) ≃ Fin n × Bool // Valid n p ∧ (fun i => (p i).2) = s} ≃
    ({i : Fin (2 * n) // s i = false} ≃ Fin n) ×
    {π : {i : Fin (2 * n) // s i = true} ≃ {i : Fin (2 * n) // s i = false} //
      ∀ i, ¬ Adj n i.1 (π i).1} := by
  let Ts := {i : Fin (2 * n) // s i = true}
  let Fs := {i : Fin (2 * n) // s i = false}
  have hne : ∀ i j : Fin (2 * n), j.val = (i.val + 1) % (2 * n) → i ≠ j := by
    intro i j hij h
    subst h
    have hi := i.isLt
    have h2 : 2 ≤ 2 * n := by omega
    by_cases hlt : i.val + 1 < 2 * n
    · rw [Nat.mod_eq_of_lt hlt] at hij; omega
    · have : i.val + 1 = 2 * n := by omega
      rw [this, Nat.mod_self] at hij; omega
  let toPair :
      {p : Fin (2 * n) ≃ Fin n × Bool // Valid n p ∧ (fun i => (p i).2) = s} →
      (Fs ≃ Fin n) × {π : Ts ≃ Fs // ∀ i, ¬ Adj n i.1 (π i).1} := fun ⟨p, hp, hs⟩ =>
    let α : Ts ≃ Fin n :=
      { toFun := fun i => (p i.1).1
        invFun := fun a => ⟨p.symm (a, true), by
          have := congr_fun hs (p.symm (a, true))
          simpa using this.symm⟩
        left_inv := fun i => by
          apply Subtype.ext
          dsimp
          have h2 : (p i.1).2 = true := by
            have := congr_fun hs i.1
            rw [this, i.2]
          have hpair : ((p i.1).1, true) = p i.1 := by
            ext
            · rfl
            · exact h2.symm
          rw [hpair, p.symm_apply_apply]
        right_inv := fun a => by simp }
    let β : Fs ≃ Fin n :=
      { toFun := fun i => (p i.1).1
        invFun := fun a => ⟨p.symm (a, false), by
          have := congr_fun hs (p.symm (a, false))
          simpa using this.symm⟩
        left_inv := fun i => by
          apply Subtype.ext
          dsimp
          have h2 : (p i.1).2 = false := by
            have := congr_fun hs i.1
            rw [this, i.2]
          have hpair : ((p i.1).1, false) = p i.1 := by
            ext
            · rfl
            · exact h2.symm
          rw [hpair, p.symm_apply_apply]
        right_inv := fun a => by simp }
    let π : Ts ≃ Fs := α.trans β.symm
    have hπ : ∀ i : Ts, ¬ Adj n i.1 (π i).1 := by
      intro i hadj
      have heq : (p i.1).1 = (p (π i).1).1 := by
        show α i = β (α.trans β.symm i)
        simp
      rcases hadj with h1 | h2
      · exact hp.1 i.1 (π i).1 h1 heq
      · exact hp.1 (π i).1 i.1 h2 heq.symm
    (β, ⟨π, hπ⟩)
  let fromPair :
      (Fs ≃ Fin n) × {π : Ts ≃ Fs // ∀ i, ¬ Adj n i.1 (π i).1} →
      {p : Fin (2 * n) ≃ Fin n × Bool // Valid n p ∧ (fun i => (p i).2) = s} :=
    fun ⟨β, ⟨π, hπ⟩⟩ =>
    let α : Ts ≃ Fin n := π.trans β
    let f : Fin (2 * n) → Fin n × Bool := fun i =>
      if h : s i = true then (α ⟨i, h⟩, true)
      else (β ⟨i, Bool.eq_false_iff.mpr h⟩, false)
    let g : Fin n × Bool → Fin (2 * n) := fun x =>
      match x.2 with
      | true => (α.symm x.1).1
      | false => (β.symm x.1).1
    let p : Fin (2 * n) ≃ Fin n × Bool :=
      { toFun := f
        invFun := g
        left_inv := fun i => by
          dsimp [f, g]
          split_ifs with h
          · simp
          · simp
        right_inv := fun ⟨a, b⟩ => by
          cases b
          · dsimp [f, g]
            have h : s (β.symm a).1 = false := (β.symm a).2
            rw [dif_neg (by rw [h]; decide)]
            simp
          · dsimp [f, g]
            have h : s (α.symm a).1 = true := (α.symm a).2
            rw [dif_pos h]
            simp }
    have hs : (fun i => (p i).2) = s := by
      funext i
      dsimp [p, f]
      split_ifs with h
      · exact h.symm
      · exact (Bool.eq_false_iff.mpr h).symm
    have hvalid1 : ∀ i j : Fin (2 * n), j.val = (i.val + 1) % (2 * n) → (p i).1 ≠ (p j).1 := by
      intro i j hij heq
      dsimp [p, f] at heq
      by_cases hi : s i = true <;> by_cases hj : s j = true
      · simp only [hi, hj, ↓reduceDIte] at heq
        have : (⟨i, hi⟩ : Ts) = ⟨j, hj⟩ := α.injective heq
        exact hne i j hij (congr_arg Subtype.val this)
      · simp only [hi, hj, ↓reduceDIte] at heq
        have hpi : π ⟨i, hi⟩ = ⟨j, Bool.eq_false_iff.mpr hj⟩ := by
          apply β.injective
          exact heq
        have hadj : Adj n i (π ⟨i, hi⟩).1 := by
          rw [hpi]
          exact Or.inl hij
        exact hπ ⟨i, hi⟩ hadj
      · simp only [hi, hj, ↓reduceDIte] at heq
        have hpi : π ⟨j, hj⟩ = ⟨i, Bool.eq_false_iff.mpr hi⟩ := by
          apply β.injective
          exact heq.symm
        have hadj : Adj n j (π ⟨j, hj⟩).1 := by
          rw [hpi]
          exact Or.inr hij
        exact hπ ⟨j, hj⟩ hadj
      · simp only [hi, hj] at heq
        have : (⟨i, Bool.eq_false_iff.mpr hi⟩ : Fs) = ⟨j, Bool.eq_false_iff.mpr hj⟩ :=
          β.injective heq
        exact hne i j hij (congr_arg Subtype.val this)
    have hvalid2 :
        ∀ i j k : Fin (2 * n), j.val = (i.val + 1) % (2 * n) → k.val = (j.val + 1) % (2 * n) →
        ¬ ((p i).2 = (p j).2 ∧ (p j).2 = (p k).2) := by
      intro i j k hij hjk
      have hi : (p i).2 = s i := congr_fun hs i
      have hj : (p j).2 = s j := congr_fun hs j
      have hk : (p k).2 = s k := congr_fun hs k
      rw [hi, hj, hk]
      exact hs_good.2 i j k hij hjk
    ⟨p, ⟨hvalid1, hvalid2⟩, hs⟩
  refine
    { toFun := toPair
      invFun := fromPair
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨p, hp, hs⟩
    apply Subtype.ext
    ext i
    · simp only [toPair, fromPair, Equiv.coe_fn_mk]
      split_ifs with h <;> simp
    · simp only [toPair, fromPair, Equiv.coe_fn_mk]
      have hi : (p i).2 = s i := congr_fun hs i
      rw [hi]
      split_ifs with h
      · exact h.symm
      · exact (Bool.eq_false_iff.mpr h).symm
  · rintro ⟨β, ⟨π, hπ⟩⟩
    apply Prod.ext
    · ext i
      simp only [toPair, fromPair, Equiv.coe_fn_mk]
      rw [dif_neg (by rw [i.2]; decide)]
    · apply Subtype.ext
      ext i
      simp only [toPair, fromPair, Equiv.coe_fn_mk, Equiv.trans_apply]
      rw [dif_pos i.2]
      simp

lemma card_equiv_eq_factorial {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (h : Fintype.card α = Fintype.card β) :
    Fintype.card (α ≃ β) = (Fintype.card β).factorial := by
  have e : α ≃ β := Fintype.equivOfCardEq h
  have e2 : (α ≃ β) ≃ Equiv.Perm β :=
    { toFun := fun f => e.symm.trans f
      invFun := fun g => e.trans g
      left_inv := fun f => by ext x; simp
      right_inv := fun g => by ext x; simp }
  rw [Fintype.card_congr e2, Fintype.card_perm]

lemma a_eq_sum_M {n : ℕ} (hn : 1 ≤ n) :
    a n = by
      classical
      exact ∑ s ∈ Finset.univ.filter (GoodSex n), Nat.factorial n * M n s := by
  classical
  have h1 :
      {p : Fin (2 * n) ≃ Fin n × Bool // Valid n p} ≃
      Σ s : {s : Fin (2 * n) → Bool // GoodSex n s},
        {p : Fin (2 * n) ≃ Fin n × Bool // Valid n p ∧ (fun i => (p i).2) = s.1} :=
    { toFun := fun ⟨p, hp⟩ => ⟨⟨fun i => (p i).2, goodSex_of_valid hp⟩, ⟨p, hp, rfl⟩⟩
      invFun := fun ⟨_, ⟨p, hp, _⟩⟩ => ⟨p, hp⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨s, hs⟩, ⟨p, hp, hps⟩⟩ => by
        dsimp at hps
        cases hps
        rfl }
  rw [a, Nat.card_eq_fintype_card, Fintype.card_congr h1, Fintype.card_sigma]
  refine Finset.sum_bij (fun s _ => s.1) ?_ ?_ ?_ ?_
  · intro s _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩
  · intro s₁ _ s₂ _ h
    exact Subtype.ext h
  · intro s hs
    exact ⟨⟨s, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩
  · intro s _
    rw [Fintype.card_congr (fiberEquiv hn s.2), Fintype.card_prod]
    have hFs : Fintype.card {i : Fin (2 * n) // s.1 i = false} = n := by
      rw [Fintype.card_subtype]
      exact card_false_eq_of_goodSex s.2
    rw [card_equiv_eq_factorial (by rw [hFs, Fintype.card_fin]), Fintype.card_fin]
    rw [M, Nat.card_eq_fintype_card]

lemma M_le_factorial {n : ℕ} {s : Fin (2 * n) → Bool} (hs : GoodSex n s) :
    M n s ≤ Nat.factorial n := by
  classical
  rw [M, Nat.card_eq_fintype_card]
  have hle : Fintype.card
      {π : {i : Fin (2 * n) // s i = true} ≃ {i : Fin (2 * n) // s i = false} //
        ∀ i, ¬ Adj n i.1 (π i).1} ≤
      Fintype.card ({i : Fin (2 * n) // s i = true} ≃ {i : Fin (2 * n) // s i = false}) :=
    Fintype.card_subtype_le _
  have hT : Fintype.card {i : Fin (2 * n) // s i = true} = n := by
    rw [Fintype.card_subtype]; exact hs.1
  have hF : Fintype.card {i : Fin (2 * n) // s i = false} = n := by
    rw [Fintype.card_subtype]; exact card_false_eq_of_goodSex hs
  rw [card_equiv_eq_factorial (hT.trans hF.symm), hF] at hle
  exact hle

lemma a_le_W_mul_factorial_sq {n : ℕ} (hn : 1 ≤ n) :
    a n ≤ W n * (Nat.factorial n) ^ 2 := by
  classical
  rw [a_eq_sum_M hn, W]
  calc
    ∑ s ∈ Finset.univ.filter (GoodSex n), Nat.factorial n * M n s
        ≤ ∑ _s ∈ Finset.univ.filter (GoodSex n), Nat.factorial n * Nat.factorial n := by
          refine Finset.sum_le_sum fun s hs => ?_
          exact Nat.mul_le_mul_left _ (M_le_factorial (Finset.mem_filter.mp hs).2)
    _ = (Finset.univ.filter (GoodSex n)).card * (Nat.factorial n) ^ 2 := by
          rw [Finset.sum_const, smul_eq_mul, sq]

end SexPattern

/-! ## Section 2: Bounds on `W n` via `{1, 2}`-compositions -/

section Compositions

/-- Helper: count of `b` in `List.ofFn f` equals the cardinality of the filter on `Fin m`. -/
lemma count_ofFn_eq_card_filter {m : ℕ} (f : Fin m → Bool) (b : Bool) :
    (List.ofFn f).count b = (Finset.univ.filter (fun i : Fin m => f i = b)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun i => f i.succ)]
    have hsplit :
        (Finset.univ.filter (fun i : Fin (m + 1) => f i = b)).card =
        (if f 0 = b then 1 else 0) +
          (Finset.univ.filter (fun i : Fin m => f i.succ = b)).card := by
      have h1 : (Finset.univ.filter (fun i : Fin (m + 1) => f i = b)).card =
          ∑ i : Fin (m + 1), if f i = b then 1 else 0 := by
        rw [Finset.card_filter]
      have h2 : (Finset.univ.filter (fun i : Fin m => f i.succ = b)).card =
          ∑ i : Fin m, if f i.succ = b then 1 else 0 := by
        rw [Finset.card_filter]
      rw [h1, h2, Fin.sum_univ_succ]
    rw [hsplit]
    by_cases h0 : f 0 = b
    · simp [h0, add_comm]
    · have hbeq : (f 0 == b) = false := by
        cases hf : f 0 <;> cases b <;> simp_all
      simp [h0, hbeq]

/-- Finset of all compositions of `n` into parts in `{1, 2}`. -/
def comps : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | 1 => {[1]}
  | n + 2 => (comps (n + 1)).image (1 :: ·) ∪ (comps n).image (2 :: ·)

lemma comps_card (n : ℕ) : (comps n).card = Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [comps]
    | 1 => simp [comps]
    | n + 2 =>
      rw [comps]
      have hdisj : Disjoint ((comps (n + 1)).image (1 :: ·)) ((comps n).image (2 :: ·)) := by
        rw [Finset.disjoint_left]
        intro l h1 h2
        rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨v, _, h⟩
        exact absurd (List.cons.inj h).1 (by decide)
      rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
          Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
          ih (n + 1) (by omega), ih n (by omega)]
      conv_rhs => rw [show n + 2 + 1 = (n + 1) + 2 by omega, Nat.fib_add_two]
      ring

lemma mem_comps_imp {n : ℕ} {l : List ℕ} (hl : l ∈ comps n) :
    (∀ x ∈ l, x = 1 ∨ x = 2) ∧ l.sum = n := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    match n with
    | 0 =>
      simp only [comps, Finset.mem_singleton] at hl
      subst hl; simp
    | 1 =>
      simp only [comps, Finset.mem_singleton] at hl
      subst hl; simp
    | n + 2 =>
      simp only [comps, Finset.mem_union, Finset.mem_image] at hl
      rcases hl with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
      · have ⟨h1, h2⟩ := ih (n + 1) (by omega) hu
        refine ⟨?_, by simp [h2]; omega⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl rfl
        · exact h1 x hx'
      · have ⟨h1, h2⟩ := ih n (by omega) hv
        refine ⟨?_, by simp [h2]; omega⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inr rfl
        · exact h1 x hx'

lemma mem_comps_of {l : List ℕ} (h1 : ∀ x ∈ l, x = 1 ∨ x = 2) :
    l ∈ comps l.sum := by
  induction l with
  | nil => simp [comps]
  | cons x xs ih =>
    have hxs : ∀ y ∈ xs, y = 1 ∨ y = 2 := fun y hy => h1 y (List.mem_cons_of_mem x hy)
    have hx := h1 x List.mem_cons_self
    have hih := ih hxs
    rcases hx with rfl | rfl
    · cases hsum : xs.sum with
      | zero =>
        have hnil : xs = [] := by
          cases xs with
          | nil => rfl
          | cons y ys =>
            have hy := hxs y List.mem_cons_self
            simp only [List.sum_cons] at hsum
            omega
        subst hnil
        simp [comps]
      | succ m =>
        rw [List.sum_cons, hsum, show 1 + (m + 1) = m + 2 by omega, comps]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨xs, hsum ▸ hih, rfl⟩)
    · rw [List.sum_cons, show 2 + xs.sum = xs.sum + 2 by omega, comps]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨xs, hih, rfl⟩)

/-- Interleave runs of `b` (with lengths from `u`) and `!b` (with lengths from `v`). -/
def interleave (b : Bool) : List ℕ → List ℕ → List Bool
  | [], _ => []
  | _, [] => []
  | x :: us, y :: vs => List.replicate x b ++ List.replicate y (!b) ++ interleave b us vs

lemma interleave_length {b : Bool} {u v : List ℕ} (hlen : u.length = v.length) :
    (interleave b u v).length = u.sum + v.sum := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [interleave]
    | cons _ _ => simp at hlen
  | cons x us ih =>
    cases v with
    | nil => simp at hlen
    | cons y vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [interleave, List.length_append, List.length_replicate, List.sum_cons, ih hlen]
      omega

lemma interleave_count {b : Bool} {u v : List ℕ} (hlen : u.length = v.length) :
    (interleave b u v).count b = u.sum ∧ (interleave b u v).count (!b) = v.sum := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [interleave]
    | cons _ _ => simp at hlen
  | cons x us ih =>
    cases v with
    | nil => simp at hlen
    | cons y vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have ⟨h1, h2⟩ := ih hlen
      simp only [interleave, List.count_append, List.count_replicate, List.sum_cons]
      have hne1 : ((!b) == b) = false := by cases b <;> decide
      have hne2 : (b == (!b)) = false := by cases b <;> decide
      simp [hne1, hne2, h1, h2]

/-- A list of booleans has no three consecutive equal elements. -/
def NoThree (l : List Bool) : Prop :=
  ∀ i : ℕ, (h : i + 2 < l.length) →
    ¬ (l[i] = l[i + 1] ∧ l[i + 1] = l[i + 2])

lemma noThree_of_cons_ne {a : Bool} {l : List Bool}
    (hl : NoThree l)
    (h1 : ∀ h : 1 < l.length, ¬ (a = l[0] ∧ l[0] = l[1])) :
    NoThree (a :: l) := by
  intro i hi
  cases i with
  | zero =>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    exact h1 (by simp at hi; omega)
  | succ j =>
    simp only [List.getElem_cons_succ]
    exact hl j (by simp at hi; omega)

lemma interleave_head_eq {b : Bool} {x y : ℕ} {us vs : List ℕ} (hx : 1 ≤ x) :
    (interleave b (x :: us) (y :: vs))[0]'(by
      simp only [interleave, List.length_append, List.length_replicate]; omega) = b := by
  cases x with
  | zero => omega
  | succ x' => simp [interleave]

lemma interleave_last_eq {b : Bool} {u v : List ℕ}
    (hlen : u.length = v.length) (hne : u ≠ [])
    (hu : ∀ x ∈ u, 1 ≤ x) (hv : ∀ y ∈ v, 1 ≤ y) :
    ∀ h : 0 < (interleave b u v).length,
      (interleave b u v)[(interleave b u v).length - 1] = !b := by
  induction u generalizing v with
  | nil => exact absurd rfl hne
  | cons x us ih =>
    cases v with
    | nil => simp at hlen
    | cons y vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      intro hpos
      cases us with
      | nil =>
        cases vs with
        | nil =>
          have hy : 1 ≤ y := hv y List.mem_cons_self
          have hrep : interleave b [x] [y] = List.replicate x b ++ List.replicate y (!b) := by
            simp [interleave]
          simp only [hrep]
          rw [List.getElem_append_right]
          · simp
          · simp; omega
        | cons _ _ => simp at hlen
      | cons x' us' =>
        have hrec_pos : 0 < (interleave b (x' :: us') vs).length := by
          rw [interleave_length hlen]
          have hx' : 1 ≤ x' := hu x' (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [List.sum_cons]; omega
        simp only [interleave]
        rw [List.getElem_append_right]
        · have hidx :
            (List.replicate x b ++ List.replicate y (!b) ++ interleave b (x' :: us') vs).length - 1 -
              (List.replicate x b ++ List.replicate y (!b)).length =
            (interleave b (x' :: us') vs).length - 1 := by
            simp only [List.length_append]; omega
          simp only [hidx]
          exact ih hlen (by simp)
            (fun z hz => hu z (List.mem_cons_of_mem _ hz))
            (fun z hz => hv z (List.mem_cons_of_mem _ hz)) hrec_pos
        · simp only [List.length_append]; omega

lemma interleave_noThree {b : Bool} {u v : List ℕ}
    (hlen : u.length = v.length)
    (hu : ∀ x ∈ u, x = 1 ∨ x = 2) (hv : ∀ y ∈ v, y = 1 ∨ y = 2) :
    NoThree (interleave b u v) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil =>
      intro i hi; simp [interleave] at hi
    | cons _ _ => simp at hlen
  | cons x us ih =>
    cases v with
    | nil => simp at hlen
    | cons y vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hx := hu x List.mem_cons_self
      have hy := hv y List.mem_cons_self
      have hus : ∀ z ∈ us, z = 1 ∨ z = 2 := fun z hz => hu z (List.mem_cons_of_mem _ hz)
      have hvs : ∀ z ∈ vs, z = 1 ∨ z = 2 := fun z hz => hv z (List.mem_cons_of_mem _ hz)
      have hrest := ih hlen hus hvs
      have hhead : ∀ (h : 0 < (interleave b us vs).length), (interleave b us vs)[0] = b := by
        intro h0
        cases us with
        | nil => simp [interleave] at h0
        | cons x' us' =>
          cases vs with
          | nil => simp at hlen
          | cons y' vs' =>
            have hx' := hus x' List.mem_cons_self
            exact interleave_head_eq (by omega)
      have hne_b : b ≠ !b := by cases b <;> decide
      have hne_nb : (!b) ≠ b := by cases b <;> decide
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp only [interleave, List.replicate_succ, List.replicate_zero,
          List.cons_append, List.nil_append]
      · -- x = 1, y = 1
        refine noThree_of_cons_ne (noThree_of_cons_ne hrest ?_) ?_
        · intro h1 ⟨h0, _⟩
          have := hhead (by omega)
          rw [this] at h0
          exact hne_nb h0
        · intro _ ⟨h0, _⟩
          exact hne_b h0
      · -- x = 1, y = 2
        refine noThree_of_cons_ne (noThree_of_cons_ne (noThree_of_cons_ne hrest ?_) ?_) ?_
        · intro h1 ⟨h0, _⟩
          have := hhead (by omega)
          rw [this] at h0
          exact hne_nb h0
        · intro h1 ⟨_, h2⟩
          have := hhead (by simp at h1; omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h2
          rw [this] at h2
          exact hne_nb h2
        · intro _ ⟨h0, _⟩
          exact hne_b h0
      · -- x = 2, y = 1
        refine noThree_of_cons_ne (noThree_of_cons_ne (noThree_of_cons_ne hrest ?_) ?_) ?_
        · intro h1 ⟨h0, _⟩
          have := hhead (by omega)
          rw [this] at h0
          exact hne_nb h0
        · intro _ ⟨h0, _⟩
          exact hne_b h0
        · intro _ ⟨_, h2⟩
          exact hne_b h2
      · -- x = 2, y = 2
        refine noThree_of_cons_ne (noThree_of_cons_ne (noThree_of_cons_ne (noThree_of_cons_ne hrest ?_) ?_) ?_) ?_
        · intro h1 ⟨h0, _⟩
          have := hhead (by omega)
          rw [this] at h0
          exact hne_nb h0
        · intro h1 ⟨_, h2⟩
          have := hhead (by simp at h1; omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h2
          rw [this] at h2
          exact hne_nb h2
        · intro _ ⟨h0, _⟩
          exact hne_b h0
        · intro _ ⟨_, h2⟩
          exact hne_b h2

/-- Helper: `interleave` is injective on equal-length `{1, 2}`-compositions. -/
lemma interleave_inj {b : Bool} {u₁ v₁ u₂ v₂ : List ℕ}
    (hlen₁ : u₁.length = v₁.length) (hlen₂ : u₂.length = v₂.length)
    (hu₁ : ∀ x ∈ u₁, x = 1 ∨ x = 2) (hv₁ : ∀ y ∈ v₁, y = 1 ∨ y = 2)
    (hu₂ : ∀ x ∈ u₂, x = 1 ∨ x = 2) (hv₂ : ∀ y ∈ v₂, y = 1 ∨ y = 2)
    (heq : interleave b u₁ v₁ = interleave b u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hne_b : b ≠ !b := by cases b <;> decide
  induction u₁ generalizing v₁ u₂ v₂ with
  | nil =>
    cases v₁ with
    | nil =>
      cases u₂ with
      | nil =>
        cases v₂ with
        | nil => exact ⟨rfl, rfl⟩
        | cons _ _ => simp at hlen₂
      | cons x₂ us₂ =>
        cases v₂ with
        | nil => simp at hlen₂
        | cons y₂ vs₂ =>
          have hx₂ := hu₂ x₂ List.mem_cons_self
          have hlen_eq := congr_arg List.length heq
          simp only [interleave, List.length_nil, List.length_append, List.length_replicate] at hlen_eq
          omega
    | cons _ _ => simp at hlen₁
  | cons x₁ us₁ ih =>
    cases v₁ with
    | nil => simp at hlen₁
    | cons y₁ vs₁ =>
      cases u₂ with
      | nil =>
        cases v₂ with
        | nil =>
          have hx₁ := hu₁ x₁ List.mem_cons_self
          have hlen_eq := congr_arg List.length heq
          simp only [interleave, List.length_nil, List.length_append, List.length_replicate] at hlen_eq
          omega
        | cons _ _ => simp at hlen₂
      | cons x₂ us₂ =>
        cases v₂ with
        | nil => simp at hlen₂
        | cons y₂ vs₂ =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen₁ hlen₂
          have hx₁ := hu₁ x₁ List.mem_cons_self
          have hy₁ := hv₁ y₁ List.mem_cons_self
          have hx₂ := hu₂ x₂ List.mem_cons_self
          have hy₂ := hv₂ y₂ List.mem_cons_self
          have hus₁ : ∀ z ∈ us₁, z = 1 ∨ z = 2 := fun z hz => hu₁ z (List.mem_cons_of_mem _ hz)
          have hvs₁ : ∀ z ∈ vs₁, z = 1 ∨ z = 2 := fun z hz => hv₁ z (List.mem_cons_of_mem _ hz)
          have hus₂ : ∀ z ∈ us₂, z = 1 ∨ z = 2 := fun z hz => hu₂ z (List.mem_cons_of_mem _ hz)
          have hvs₂ : ∀ z ∈ vs₂, z = 1 ∨ z = 2 := fun z hz => hv₂ z (List.mem_cons_of_mem _ hz)
          have hx_eq : x₁ = x₂ := by
            rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
            · rfl
            · rcases hy₁ with rfl | rfl <;> simp [interleave] at heq
            · rcases hy₂ with rfl | rfl <;> simp [interleave] at heq
            · rfl
          subst hx_eq
          simp only [interleave, List.append_assoc] at heq
          have heq1 := List.append_cancel_left heq
          have hy_eq : y₁ = y₂ := by
            rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl
            · rfl
            · simp only [List.replicate_succ, List.replicate_zero,
                List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq1
              cases us₁ with
              | nil =>
                simp [interleave] at heq1
              | cons x₁' us₁' =>
                cases vs₁ with
                | nil => simp at hlen₁
                | cons y₁' vs₁' =>
                  have hx₁' := hus₁ x₁' List.mem_cons_self
                  rcases hx₁' with rfl | rfl <;> simp [interleave] at heq1
            · simp only [List.replicate_succ, List.replicate_zero,
                List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq1
              cases us₂ with
              | nil =>
                simp [interleave] at heq1
              | cons x₂' us₂' =>
                cases vs₂ with
                | nil => simp at hlen₂
                | cons y₂' vs₂' =>
                  have hx₂' := hus₂ x₂' List.mem_cons_self
                  rcases hx₂' with rfl | rfl <;> simp [interleave] at heq1
            · rfl
          subst hy_eq
          have heq2 := List.append_cancel_left heq1
          have ⟨hu, hv⟩ := ih hlen₁ hlen₂ hus₁ hvs₁ hus₂ hvs₂ heq2
          exact ⟨by rw [hu], by rw [hv]⟩

/-- Lower bound: `(Nat.fib (n + 1)) ^ 2 ≤ n * W n` for `n ≥ 1`. -/
lemma fib_sq_le_mul_W {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib (n + 1)) ^ 2 ≤ n * W n := by
  classical
  let P := (comps n ×ˢ comps n).filter (fun uv => uv.1.length = uv.2.length)
  have hP_le_W : P.card ≤ W n := by
    rw [W]
    let toSex : List ℕ × List ℕ → (Fin (2 * n) → Bool) := fun uv i =>
      (interleave true uv.1 uv.2).getD i.val false
    have hmem : ∀ uv ∈ P, toSex uv ∈ Finset.univ.filter (GoodSex n) := by
      intro ⟨u, v⟩ huv
      simp only [P, Finset.mem_filter, Finset.mem_product] at huv
      rcases huv with ⟨⟨hu, hv⟩, hlen⟩
      have ⟨hu1, hu2⟩ := mem_comps_imp hu
      have ⟨hv1, hv2⟩ := mem_comps_imp hv
      have hl_len : (interleave true u v).length = 2 * n := by
        rw [interleave_length hlen, hu2, hv2]; omega
      have hget : ∀ i : Fin (2 * n), toSex (u, v) i = (interleave true u v)[i.val]'(by omega) := by
        intro i
        have hi : i.val < (interleave true u v).length := by omega
        simp [toSex, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · have hofFn : List.ofFn (toSex (u, v)) = interleave true u v := by
          apply List.ext_getElem
          · simp [hl_len]
          · intro i h1 h2
            simp only [List.getElem_ofFn]
            exact hget ⟨i, by omega⟩
        rw [← count_ofFn_eq_card_filter, hofFn, (interleave_count hlen).1, hu2]
      · have hno3 := interleave_noThree (b := true) hlen hu1 hv1
        have hu_ne : u ≠ [] := by
          intro h; rw [h] at hu2; simp at hu2; omega
        have hfirst : (interleave true u v)[0]'(by omega) = true := by
          cases u with
          | nil => exact absurd rfl hu_ne
          | cons x us =>
            cases v with
            | nil => simp at hlen
            | cons y vs =>
              have hx := hu1 x List.mem_cons_self
              exact interleave_head_eq (by omega)
        have hlast : (interleave true u v)[2 * n - 1]'(by omega) = false := by
          have := interleave_last_eq (b := true) hlen hu_ne
            (fun x hx => by have := hu1 x hx; omega)
            (fun y hy => by have := hv1 y hy; omega) (by omega)
          simpa [hl_len] using this
        intro i j k hij hjk ⟨h1, h2⟩
        rw [hget i, hget j] at h1
        rw [hget j, hget k] at h2
        by_cases hlt : i.val + 2 < 2 * n
        · have hjval : j.val = i.val + 1 := by
            rw [hij, Nat.mod_eq_of_lt (by omega)]
          have hkval : k.val = i.val + 2 := by
            rw [hjk, hjval, Nat.mod_eq_of_lt (by omega)]
          have := hno3 i.val (by omega)
          apply this
          refine ⟨?_, ?_⟩
          · simpa [hjval] using h1
          · simpa [hjval, hkval] using h2
        · by_cases hi1 : i.val = 2 * n - 2
          · have hjval : j.val = 2 * n - 1 := by
              rw [hij, hi1, Nat.mod_eq_of_lt (by omega)]; omega
            have hkval : k.val = 0 := by
              rw [hjk, hjval]
              have : 2 * n - 1 + 1 = 2 * n := by omega
              rw [this, Nat.mod_self]
            have h2' : (interleave true u v)[2 * n - 1]'(by omega) =
                (interleave true u v)[0]'(by omega) := by
              simpa [hjval, hkval] using h2
            rw [hlast, hfirst] at h2'
            exact Bool.noConfusion h2'
          · have hi2 : i.val = 2 * n - 1 := by omega
            have hjval : j.val = 0 := by
              rw [hij, hi2]
              have : 2 * n - 1 + 1 = 2 * n := by omega
              rw [this, Nat.mod_self]
            have h1' : (interleave true u v)[2 * n - 1]'(by omega) =
                (interleave true u v)[0]'(by omega) := by
              simpa [hi2, hjval] using h1
            rw [hlast, hfirst] at h1'
            exact Bool.noConfusion h1'
    refine Finset.card_le_card_of_injOn toSex hmem ?_
    intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h₁ h₂
    have ⟨hu₁1, hu₁2⟩ := mem_comps_imp h₁.1.1
    have ⟨hv₁1, hv₁2⟩ := mem_comps_imp h₁.1.2
    have ⟨hu₂1, hu₂2⟩ := mem_comps_imp h₂.1.1
    have ⟨hv₂1, hv₂2⟩ := mem_comps_imp h₂.1.2
    have hl₁ : (interleave true u₁ v₁).length = 2 * n := by
      rw [interleave_length h₁.2, hu₁2, hv₁2]; omega
    have hl₂ : (interleave true u₂ v₂).length = 2 * n := by
      rw [interleave_length h₂.2, hu₂2, hv₂2]; omega
    have hlist : interleave true u₁ v₁ = interleave true u₂ v₂ := by
      apply List.ext_getElem (hl₁.trans hl₂.symm)
      intro i hi1 hi2
      have hfun := congr_fun heq ⟨i, by omega⟩
      dsimp [toSex] at hfun
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
        List.getElem?_eq_getElem hi2] using hfun
    have ⟨hu, hv⟩ := interleave_inj h₁.2 h₂.2 hu₁1 hv₁1 hu₂1 hv₂1 hlist
    exact Prod.ext hu hv
  let c : ℕ → ℕ := fun k => ((comps n).filter (fun u => u.length = k)).card
  have hlen_mem : ∀ u ∈ comps n, u.length ∈ Finset.Icc 1 n := by
    intro u hu
    have ⟨h1, h2⟩ := mem_comps_imp hu
    rw [Finset.mem_Icc]
    constructor
    · cases u with
      | nil => simp at h2; omega
      | cons _ _ => simp
    · have hle : u.length ≤ u.sum := by
        clear h2 hu
        induction u with
        | nil => simp
        | cons x xs ih =>
          have hx := h1 x List.mem_cons_self
          have hxs := ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
          simp only [List.length_cons, List.sum_cons]
          omega
      omega
  have hsum_c : ∑ k ∈ Finset.Icc 1 n, c k = Nat.fib (n + 1) := by
    rw [← comps_card n]
    symm
    exact Finset.card_eq_sum_card_fiberwise hlen_mem
  have hP_eq : P.card = ∑ k ∈ Finset.Icc 1 n, (c k) ^ 2 := by
    have hpart : P = (Finset.Icc 1 n).biUnion (fun k =>
        ((comps n).filter (fun u => u.length = k)) ×ˢ
        ((comps n).filter (fun v => v.length = k))) := by
      ext ⟨u, v⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨hu, hv⟩, hlen⟩
        exact ⟨u.length, hlen_mem u hu, ⟨hu, rfl⟩, ⟨hv, hlen.symm⟩⟩
      · rintro ⟨k, _, ⟨hu, rfl⟩, ⟨hv, h2⟩⟩
        exact ⟨⟨hu, hv⟩, h2.symm⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.card_product, sq]
    · intro k₁ _ k₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
      exact hne (h1.1.2.symm.trans h2.1.2)
  have hcs : ((∑ k ∈ Finset.Icc 1 n, (c k : ℤ)) ^ 2) ≤
      ((Finset.Icc 1 n).card : ℤ) * ∑ k ∈ Finset.Icc 1 n, ((c k : ℤ) ^ 2) :=
    sq_sum_le_card_mul_sum_sq
  have hcs_nat : (∑ k ∈ Finset.Icc 1 n, c k) ^ 2 ≤ (Finset.Icc 1 n).card * ∑ k ∈ Finset.Icc 1 n, (c k) ^ 2 := by
    exact_mod_cast hcs
  rw [hsum_c, ← hP_eq, Nat.card_Icc] at hcs_nat
  have hcard : n + 1 - 1 = n := by omega
  rw [hcard] at hcs_nat
  exact le_trans hcs_nat (Nat.mul_le_mul_left n hP_le_W)

private lemma bool_eq_not_of_ne {x y : Bool} (h : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

/-- Any list of booleans with no 3 consecutive equal elements, starting with `b` and ending with `!b`
(or empty), can be written as `interleave b u v` for equal-length `{1, 2}`-lists `u, v`. -/
lemma exists_interleave_of_noThree_aux :
    ∀ (m : ℕ) (l : List Bool) (b : Bool),
      l.length = m →
      NoThree l →
      (∀ h : 0 < l.length, l[0] = b) →
      (∀ h : 0 < l.length, l[l.length - 1] = !b) →
      ∃ u v : List ℕ, u.length = v.length ∧
        (∀ x ∈ u, x = 1 ∨ x = 2) ∧ (∀ y ∈ v, y = 1 ∨ y = 2) ∧
        interleave b u v = l := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro l b hlen hno3 hfirst hlast
    cases l with
    | nil =>
      exact ⟨[], [], rfl, by simp, by simp, rfl⟩
    | cons a₁ l₁ =>
      have ha₁ : a₁ = b := hfirst (by simp)
      subst a₁
      cases l₁ with
      | nil =>
        have := hlast (by simp)
        simp at this
      | cons a₂ l₂ =>
        have peel : ∀ (x : ℕ) (hx : x = 1 ∨ x = 2) (rest : List Bool),
            rest ≠ [] →
            rest.length < m →
            NoThree rest →
            (∀ h : 0 < rest.length, rest[0] = !b) →
            (∀ h : 0 < rest.length, rest[rest.length - 1] = !b) →
            ∃ u v : List ℕ, u.length = v.length ∧
              (∀ z ∈ u, z = 1 ∨ z = 2) ∧ (∀ z ∈ v, z = 1 ∨ z = 2) ∧
              interleave b u v = List.replicate x b ++ rest := by
          intro x hx rest hne_r hrm hno3_r hfirst_r hlast_r
          cases rest with
          | nil => exact absurd rfl hne_r
          | cons c₁ r₁ =>
            have hc₁ : c₁ = !b := hfirst_r (by simp)
            subst c₁
            cases r₁ with
            | nil =>
              exact ⟨[x], [1], rfl, by simp [hx], by simp, by simp [interleave]⟩
            | cons c₂ r₂ =>
              by_cases hc₂ : c₂ = b
              · subst c₂
                have hno3_sub : NoThree (b :: r₂) := by
                  intro i hi
                  exact hno3_r (i + 1) (by simp at hi ⊢; omega)
                have hlast_sub : ∀ h : 0 < (b :: r₂).length, (b :: r₂)[(b :: r₂).length - 1] = !b := by
                  intro _
                  have := hlast_r (by simp)
                  simpa using this
                rcases ih (b :: r₂).length (by simp at hrm ⊢; omega) (b :: r₂) b rfl
                    hno3_sub (by intro _; simp) hlast_sub with ⟨u, v, huv, hu, hv, hint⟩
                refine ⟨x :: u, 1 :: v, by simp [huv], ?_, ?_, ?_⟩
                · intro z hz; rcases List.mem_cons.mp hz with rfl | hz'; exact hx; exact hu z hz'
                · intro z hz; rcases List.mem_cons.mp hz with rfl | hz'; exact Or.inl rfl; exact hv z hz'
                · simp [interleave, hint]
              · have hc₂' : c₂ = !b := bool_eq_not_of_ne hc₂
                subst c₂
                cases r₂ with
                | nil =>
                  exact ⟨[x], [2], rfl, by simp [hx], by simp, by simp [interleave]⟩
                | cons c₃ r₃ =>
                  have hc₃ : c₃ = b := by
                    by_contra h
                    have hc₃' : c₃ = !b := bool_eq_not_of_ne h
                    subst c₃
                    exact hno3_r 0 (by simp) ⟨rfl, rfl⟩
                  subst c₃
                  have hno3_sub : NoThree (b :: r₃) := by
                    intro i hi
                    exact hno3_r (i + 2) (by simp at hi ⊢; omega)
                  have hlast_sub : ∀ h : 0 < (b :: r₃).length, (b :: r₃)[(b :: r₃).length - 1] = !b := by
                    intro _
                    have := hlast_r (by simp)
                    simpa using this
                  rcases ih (b :: r₃).length (by simp at hrm ⊢; omega) (b :: r₃) b rfl
                      hno3_sub (by intro _; simp) hlast_sub with ⟨u, v, huv, hu, hv, hint⟩
                  refine ⟨x :: u, 2 :: v, by simp [huv], ?_, ?_, ?_⟩
                  · intro z hz; rcases List.mem_cons.mp hz with rfl | hz'; exact hx; exact hu z hz'
                  · intro z hz; rcases List.mem_cons.mp hz with rfl | hz'; exact Or.inr rfl; exact hv z hz'
                  · simp [interleave, hint]
        by_cases ha₂ : a₂ = !b
        · subst a₂
          have hno3_r : NoThree ((!b) :: l₂) := fun i hi => hno3 (i + 1) (by simp at hi ⊢; omega)
          have hlast_r : ∀ h : 0 < ((!b) :: l₂).length, ((!b) :: l₂)[((!b) :: l₂).length - 1] = !b := by
            intro _
            have := hlast (by simp)
            simpa using this
          simpa using peel 1 (Or.inl rfl) ((!b) :: l₂) (by simp) (by simp at hlen ⊢; omega)
            hno3_r (by intro _; simp) hlast_r
        · have ha₂' : a₂ = b := by simpa using bool_eq_not_of_ne ha₂
          subst a₂
          cases l₂ with
          | nil =>
            have := hlast (by simp)
            simp at this
          | cons a₃ l₃ =>
            have ha₃ : a₃ = !b := by
              by_contra h
              have ha₃' : a₃ = b := by simpa using bool_eq_not_of_ne h
              subst a₃
              exact hno3 0 (by simp) ⟨rfl, rfl⟩
            subst a₃
            have hno3_r : NoThree ((!b) :: l₃) := fun i hi => hno3 (i + 2) (by simp at hi ⊢; omega)
            have hlast_r : ∀ h : 0 < ((!b) :: l₃).length, ((!b) :: l₃)[((!b) :: l₃).length - 1] = !b := by
              intro _
              have := hlast (by simp)
              simpa using this
            simpa using peel 2 (Or.inr rfl) ((!b) :: l₃) (by simp) (by simp at hlen ⊢; omega)
              hno3_r (by intro _; simp) hlast_r

lemma exists_interleave_of_noThree (l : List Bool) (b : Bool)
    (hno3 : NoThree l)
    (hfirst : ∀ h : 0 < l.length, l[0] = b)
    (hlast : ∀ h : 0 < l.length, l[l.length - 1] = !b) :
    ∃ u v : List ℕ, u.length = v.length ∧
      (∀ x ∈ u, x = 1 ∨ x = 2) ∧ (∀ y ∈ v, y = 1 ∨ y = 2) ∧
      interleave b u v = l :=
  exists_interleave_of_noThree_aux l.length l b rfl hno3 hfirst hlast

/-- Upper bound: `W n ≤ 4 * (Nat.fib (n + 1)) ^ 2` for `n ≥ 1`. -/
lemma W_le_four_mul_fib_sq {n : ℕ} (hn : 1 ≤ n) :
    W n ≤ 4 * (Nat.fib (n + 1)) ^ 2 := by
  classical
  have h2n : 2 ≤ 2 * n := by omega
  let rot : (Fin (2 * n) → Bool) → (Fin (2 * n) → Bool) := fun s i =>
    s ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
  let unrot : (Fin (2 * n) → Bool) → (Fin (2 * n) → Bool) := fun s i =>
    s ⟨(i.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
  have hidx_cancel : ∀ i : Fin (2 * n),
      ((i.val + 2 * n - 1) % (2 * n) + 1) % (2 * n) = i.val := by
    intro i
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0]
      have h1 : 0 + 2 * n - 1 = 2 * n - 1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega : 2 * n - 1 < 2 * n)]
      have h2 : 2 * n - 1 + 1 = 2 * n := by omega
      rw [h2, Nat.mod_self]
    · have h1 : i.val + 2 * n - 1 = (i.val - 1) + 2 * n := by omega
      have hlt : i.val - 1 < 2 * n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      have h2 : i.val - 1 + 1 = i.val := by omega
      rw [h2, Nat.mod_eq_of_lt hi]
  have hunrot_rot : ∀ s, unrot (rot s) = s := by
    intro s; funext i
    dsimp [rot, unrot]
    congr 1; apply Fin.ext; exact hidx_cancel i
  have hex : ∀ s : Fin (2 * n) → Bool, GoodSex n s →
      ∃ (r b : Bool) (u v : List ℕ), u ∈ comps n ∧ v ∈ comps n ∧
        (let s' := if r then rot s else s
         List.ofFn s' = interleave b u v) := by
    intro s hs
    let idx0 : Fin (2 * n) := ⟨0, by omega⟩
    let idx1 : Fin (2 * n) := ⟨1, by omega⟩
    let idxL : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
    let r : Bool := decide (s idxL = s idx0)
    let s' : Fin (2 * n) → Bool := if r then rot s else s
    have hs'_good : GoodSex n s' := by
      by_cases hr : r = true
      · simp only [s', hr, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · have hbij :
              (Finset.univ.filter (fun i : Fin (2 * n) => rot s i = true)).card =
              (Finset.univ.filter (fun i : Fin (2 * n) => s i = true)).card := by
            refine Finset.card_bij (fun i _ => ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact hi
            · intro i₁ _ i₂ _ h
              have hval := congr_arg Fin.val h
              dsimp at hval
              have hi₁ := i₁.isLt; have hi₂ := i₂.isLt
              apply Fin.ext
              by_cases h1 : i₁.val + 1 < 2 * n <;> by_cases h2 : i₂.val + 1 < 2 * n
              · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
              · rw [Nat.mod_eq_of_lt h1, show i₂.val + 1 = 2 * n by omega, Nat.mod_self] at hval; omega
              · rw [Nat.mod_eq_of_lt h2, show i₁.val + 1 = 2 * n by omega, Nat.mod_self] at hval; omega
              · omega
            · intro j hj
              refine ⟨⟨(j.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                have hrot := congr_fun (hunrot_rot s) j
                dsimp [unrot] at hrot
                rw [hrot]
                exact hj
              · apply Fin.ext; exact hidx_cancel j
          rw [hbij, hs.1]
        · intro i j k hij hjk
          let i' : Fin (2 * n) := ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
          let j' : Fin (2 * n) := ⟨(j.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
          let k' : Fin (2 * n) := ⟨(k.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
          have hij' : j'.val = (i'.val + 1) % (2 * n) := by
            dsimp [i', j']
            rw [hij, Nat.mod_add_mod]
          have hjk' : k'.val = (j'.val + 1) % (2 * n) := by
            dsimp [j', k']
            rw [hjk, Nat.mod_add_mod]
          exact hs.2 i' j' k' hij' hjk'
      · simp only [s', hr, Bool.false_eq_true, ↓reduceIte]
        exact hs
    have hdiff : s' idxL ≠ s' idx0 := by
      by_cases hr : r = true
      · have heq : s idxL = s idx0 := of_decide_eq_true hr
        simp only [s', hr, ↓reduceIte, rot]
        have hL : (⟨(idxL.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) = idx0 := by
          apply Fin.ext; dsimp [idxL, idx0]
          have : 2 * n - 1 + 1 = 2 * n := by omega
          rw [this, Nat.mod_self]
        have h0 : (⟨(idx0.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) = idx1 := by
          apply Fin.ext; dsimp [idx0, idx1]
          rw [Nat.mod_eq_of_lt (by omega)]
        rw [hL, h0]
        intro hbad
        have hij : idx0.val = (idxL.val + 1) % (2 * n) := (congr_arg Fin.val hL).symm
        have hjk : idx1.val = (idx0.val + 1) % (2 * n) := (congr_arg Fin.val h0).symm
        exact hs.2 idxL idx0 idx1 hij hjk ⟨heq, hbad⟩
      · have hne : s idxL ≠ s idx0 := of_decide_eq_false (Bool.eq_false_iff.mpr hr)
        simp only [s', hr, Bool.false_eq_true, ↓reduceIte]
        exact hne
    let b := s' idx0
    have hno3 : NoThree (List.ofFn s') := by
      intro i hi
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn]
      have hij : (⟨i + 1, by omega⟩ : Fin (2 * n)).val = ((⟨i, by omega⟩ : Fin (2 * n)).val + 1) % (2 * n) := by
        dsimp; rw [Nat.mod_eq_of_lt (by omega)]
      have hjk : (⟨i + 2, by omega⟩ : Fin (2 * n)).val = ((⟨i + 1, by omega⟩ : Fin (2 * n)).val + 1) % (2 * n) := by
        dsimp; rw [Nat.mod_eq_of_lt (by omega)]
      exact hs'_good.2 ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ hij hjk
    have hfirst : ∀ h : 0 < (List.ofFn s').length, (List.ofFn s')[0] = b := by
      intro _; simp [b, idx0]
    have hlast : ∀ h : 0 < (List.ofFn s').length, (List.ofFn s')[(List.ofFn s').length - 1] = !b := by
      intro _
      simp only [List.length_ofFn, List.getElem_ofFn]
      have : s' idxL = !b := by
        cases hb : b <;> cases hL : s' idxL <;> simp_all [b]
      exact this
    rcases exists_interleave_of_noThree (List.ofFn s') b hno3 hfirst hlast with
      ⟨u, v, huv, hu, hv, hint⟩
    have hcnt_true : (List.ofFn s').count true = n := by
      rw [count_ofFn_eq_card_filter]
      exact hs'_good.1
    have hcnt_false : (List.ofFn s').count false = n := by
      rw [count_ofFn_eq_card_filter]
      exact card_false_eq_of_goodSex hs'_good
    have ⟨hcu, hcv⟩ := interleave_count (b := b) huv
    rw [hint] at hcu hcv
    have husum : u.sum = n := by
      cases hb : b
      · rw [hb] at hcu; exact hcu.symm.trans hcnt_false
      · rw [hb] at hcu; exact hcu.symm.trans hcnt_true
    have hvsum : v.sum = n := by
      cases hb : b
      · rw [hb] at hcv; exact hcv.symm.trans hcnt_true
      · rw [hb] at hcv; exact hcv.symm.trans hcnt_false
    exact ⟨r, b, u, v, husum ▸ mem_comps_of hu, hvsum ▸ mem_comps_of hv, hint.symm⟩
  let S := (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool) ×ˢ comps n ×ˢ comps n
  let decode : Bool × Bool × List ℕ × List ℕ → (Fin (2 * n) → Bool) := fun ⟨r, b, u, v⟩ =>
    let s' : Fin (2 * n) → Bool := fun i => (interleave b u v).getD i.val false
    if r then unrot s' else s'
  have hsub : Finset.univ.filter (GoodSex n) ⊆ S.image decode := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rcases hex s hs with ⟨r, b, u, v, hu, hv, hint⟩
    rw [Finset.mem_image]
    refine ⟨(r, b, u, v), ?_, ?_⟩
    · simp [S, hu, hv]
    · dsimp [decode]
      have hs'_eq : (fun i : Fin (2 * n) => (interleave b u v).getD i.val false) =
          (if r then rot s else s) := by
        funext i
        rw [← hint]
        simp [List.getD_eq_getElem?_getD]
      rw [hs'_eq]
      cases r
      · simp
      · simp [hunrot_rot]
  rw [W]
  calc
    (Finset.univ.filter (GoodSex n)).card
        ≤ (S.image decode).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = 4 * (Nat.fib (n + 1)) ^ 2 := by
        simp only [S, Finset.card_product, Finset.card_univ, Fintype.card_bool, comps_card]
        ring

end Compositions

/-! ## Section 3: Lower bound on `M s` via 2-swap repair -/

section Repair

variable {m : ℕ}

/-- Partial injections `Fin k ↪ Fin (m + 2)` avoiding `Forb`. -/
abbrev PartialGood (Forb : Fin (m + 2) → Fin (m + 2) → Prop) (k : ℕ) (hk : k ≤ m + 2) :=
  {f : Fin k ↪ Fin (m + 2) // ∀ i : Fin k, ¬ Forb (Fin.castLE hk i) (f i)}

lemma card_partialGood_ge (Forb : Fin (m + 2) → Fin (m + 2) → Prop)
    (hrow : ∀ r : Fin (m + 2), by classical exact (Finset.univ.filter (fun c => Forb r c)).card ≤ 2) :
    ∀ (k : ℕ) (hk : k ≤ m),
      ∏ i ∈ Finset.range k, (m + 2 - i - 2) ≤
        by classical exact Fintype.card (PartialGood Forb k (by omega)) := by
  classical
  intro k hk
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    have hne : Nonempty (PartialGood Forb 0 (by omega)) :=
      ⟨⟨⟨Fin.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩⟩
    exact Fintype.card_pos
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hih := ih (by omega)
    let validExt (f : PartialGood Forb k (by omega)) : Finset (Fin (m + 2)) :=
      Finset.univ.filter (fun y => y ∉ Finset.univ.image f.1 ∧ ¬ Forb ⟨k, by omega⟩ y)
    have hcard_ext : ∀ f, m + 2 - k - 2 ≤ (validExt f).card := by
      intro f
      let bad1 := Finset.univ.image f.1
      let bad2 := Finset.univ.filter (fun y => Forb ⟨k, by omega⟩ y)
      have hbad1 : bad1.card ≤ k := by
        calc bad1.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := Finset.card_fin k
      have hbad2 : bad2.card ≤ 2 := hrow ⟨k, by omega⟩
      have hsub : Finset.univ \ (bad1 ∪ bad2) ⊆ validExt f := by
        intro y hy
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or,
          bad1, bad2, Finset.mem_filter] at hy
        simp only [validExt, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hy
      have hle : (Finset.univ : Finset (Fin (m + 2))).card - (bad1 ∪ bad2).card ≤
          (Finset.univ \ (bad1 ∪ bad2)).card := Finset.le_card_sdiff _ _
      have hunion : (bad1 ∪ bad2).card ≤ bad1.card + bad2.card := Finset.card_union_le _ _
      have hfin : (Finset.univ : Finset (Fin (m + 2))).card = m + 2 := Finset.card_fin _
      have hsub_card := Finset.card_le_card hsub
      omega
    let extMap : (Σ f : PartialGood Forb k (by omega), {y // y ∈ validExt f}) →
        PartialGood Forb (k + 1) (by omega) := fun ⟨f, ⟨y, hy⟩⟩ =>
      let hy' := (Finset.mem_filter.mp hy).2
      let g : Fin (k + 1) → Fin (m + 2) := Fin.lastCases y f.1
      have hginj : Function.Injective g := by
        intro i j hij
        revert hij
        refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
        · intro _; rfl
        · intro j' hij
          simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
          exact absurd (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hij.symm⟩) hy'.1
        · intro i' hij
          simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
          exact absurd (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hij⟩) hy'.1
        · intro i' j' hij
          simp only [g, Fin.lastCases_castSucc] at hij
          exact congr_arg Fin.castSucc (f.1.injective hij)
      have hgood : ∀ i : Fin (k + 1), ¬ Forb (Fin.castLE (by omega) i) (g i) := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [g, Fin.lastCases_last]
          exact hy'.2
        · intro i'
          simp only [g, Fin.lastCases_castSucc]
          exact f.2 i'
      ⟨⟨g, hginj⟩, hgood⟩
    have hinj : Function.Injective extMap := by
      rintro ⟨f₁, ⟨y₁, hy₁⟩⟩ ⟨f₂, ⟨y₂, hy₂⟩⟩ heq
      have hfun : ∀ i, (extMap ⟨f₁, ⟨y₁, hy₁⟩⟩).1 i = (extMap ⟨f₂, ⟨y₂, hy₂⟩⟩).1 i :=
        fun i => congr_fun (congr_arg (fun x => (x.1 : Fin (k + 1) → Fin (m + 2))) heq) i
      have hf : f₁ = f₂ := by
        apply Subtype.ext
        ext i
        have h := hfun (Fin.castSucc i)
        have h1 : (extMap ⟨f₁, ⟨y₁, hy₁⟩⟩).1 (Fin.castSucc i) = f₁.1 i :=
          @Fin.lastCases_castSucc k (fun _ => Fin (m + 2)) y₁ f₁.1 i
        have h2 : (extMap ⟨f₂, ⟨y₂, hy₂⟩⟩).1 (Fin.castSucc i) = f₂.1 i :=
          @Fin.lastCases_castSucc k (fun _ => Fin (m + 2)) y₂ f₂.1 i
        rw [h1, h2] at h
        exact congr_arg Fin.val h
      subst hf
      have hy : y₁ = y₂ := by
        have h := hfun (Fin.last k)
        have h1 : (extMap ⟨f₁, ⟨y₁, hy₁⟩⟩).1 (Fin.last k) = y₁ :=
          @Fin.lastCases_last k (fun _ => Fin (m + 2)) y₁ f₁.1
        have h2 : (extMap ⟨f₁, ⟨y₂, hy₂⟩⟩).1 (Fin.last k) = y₂ :=
          @Fin.lastCases_last k (fun _ => Fin (m + 2)) y₂ f₁.1
        rw [h1, h2] at h
        exact h
      subst hy
      rfl
    have hcard_le := Fintype.card_le_of_injective extMap hinj
    rw [Fintype.card_sigma] at hcard_le
    have hsum :
        (Fintype.card (PartialGood Forb k (by omega))) * (m + 2 - k - 2) ≤
        ∑ f : PartialGood Forb k (by omega), Fintype.card {y // y ∈ validExt f} := by
      calc
        Fintype.card (PartialGood Forb k (by omega)) * (m + 2 - k - 2)
            = ∑ _f : PartialGood Forb k (by omega), (m + 2 - k - 2) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ ∑ f : PartialGood Forb k (by omega), Fintype.card {y // y ∈ validExt f} := by
              refine Finset.sum_le_sum fun f _ => ?_
              rw [Fintype.card_coe]
              exact hcard_ext f
    exact le_trans (Nat.mul_le_mul_right _ hih) (le_trans hsum hcard_le)

lemma prod_sub_eq_factorial (m : ℕ) :
    ∏ i ∈ Finset.range m, (m + 2 - i - 2) = Nat.factorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ∀ i ∈ Finset.range (m + 1), m + 1 + 2 - i - 2 = m + 1 - i := by
      intro i _; omega
    rw [Finset.prod_congr rfl h1]
    have h2 : ∏ i ∈ Finset.range (m + 1), (m + 1 - i) =
        (m + 1) * ∏ i ∈ Finset.range m, (m - i) := by
      rw [Finset.prod_range_succ']
      simp [mul_comm]
    rw [h2]
    have h3 : ∏ i ∈ Finset.range m, (m - i) = ∏ i ∈ Finset.range m, (m + 2 - i - 2) := by
      refine Finset.prod_congr rfl fun i _ => by omega
    rw [h3, ih, Nat.factorial_succ]

/-- Core 2-swap repair lemma: for `m ≥ 8` (`n = m + 2 ≥ 10`), any forbidden relation on
`Fin (m + 2)` with at most 2 forbidden entries per row and column has at least
`m! / (m + 2)^2` valid permutations. -/
lemma factorial_le_sq_mul_card_goodPerm (hm : 8 ≤ m)
    (Forb : Fin (m + 2) → Fin (m + 2) → Prop)
    (hrow : ∀ r : Fin (m + 2), by classical exact (Finset.univ.filter (fun c => Forb r c)).card ≤ 2)
    (hcol : ∀ c : Fin (m + 2), by classical exact (Finset.univ.filter (fun r => Forb r c)).card ≤ 2) :
    Nat.factorial m ≤
      (m + 2) ^ 2 * (by classical exact Fintype.card {π : Equiv.Perm (Fin (m + 2)) // ∀ i, ¬ Forb i (π i)}) := by
  classical
  let GoodPerm := {π : Equiv.Perm (Fin (m + 2)) // ∀ i, ¬ Forb i (π i)}
  let u : Fin (m + 2) := ⟨m, by omega⟩
  let v : Fin (m + 2) := ⟨m + 1, by omega⟩
  have hrepair : ∀ f : PartialGood Forb m (by omega),
      ∃ (π : GoodPerm) (i₁ : Fin m) (i₂ : Fin (m + 1)),
        (∀ j : Fin m,
          f.1 j =
            let f' : Fin (m + 1) → Fin (m + 2) := fun k =>
              if k = i₂ then π.1 (Fin.last (m + 1)) else π.1 (Fin.castSucc k)
            if j = i₁ then f' (Fin.last m) else f' (Fin.castSucc j)) := by
    intro f
    let U : Finset (Fin (m + 2)) := Finset.univ \ Finset.univ.image f.1
    have hUcard : U.card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ f.1.injective, Finset.card_univ, Fintype.card_fin]
      omega
    rcases Finset.card_eq_two.mp hUcard with ⟨a, b, hab, hUeq⟩
    have haU : a ∉ Finset.univ.image f.1 := by
      have : a ∈ U := by rw [hUeq]; simp
      exact (Finset.mem_sdiff.mp this).2
    have hbU : b ∉ Finset.univ.image f.1 := by
      have : b ∈ U := by rw [hUeq]; simp
      exact (Finset.mem_sdiff.mp this).2
    let S₁ : Finset (Fin m) :=
      Finset.univ.filter (fun i => ¬ Forb u (f.1 i) ∧ ¬ Forb (Fin.castLE (by omega) i) a)
    have hS₁ : S₁.Nonempty := by
      let B₁ := Finset.univ.filter (fun i : Fin m => Forb u (f.1 i))
      let B₂ := Finset.univ.filter (fun i : Fin m => Forb (Fin.castLE (by omega) i) a)
      have hB₁ : B₁.card ≤ 2 := by
        have hsub : B₁.image f.1 ⊆ Finset.univ.filter (fun c => Forb u c) := by
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨i, hi, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        rw [← Finset.card_image_of_injective B₁ f.1.injective]
        exact le_trans (Finset.card_le_card hsub) (hrow u)
      have hB₂ : B₂.card ≤ 2 := by
        have hsub : B₂.image (Fin.castLE (by omega)) ⊆ Finset.univ.filter (fun r => Forb r a) := by
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        rw [← Finset.card_image_of_injective B₂ (Fin.castLE_injective (by omega : m ≤ m + 2))]
        exact le_trans (Finset.card_le_card hsub) (hcol a)
      have hsub : Finset.univ \ (B₁ ∪ B₂) ⊆ S₁ := by
        intro i hi
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or,
          B₁, B₂, Finset.mem_filter] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hpos : 0 < S₁.card := by
        have h1 := Finset.le_card_sdiff (B₁ ∪ B₂) (Finset.univ : Finset (Fin m))
        have h2 := Finset.card_union_le B₁ B₂
        have h3 := Finset.card_le_card hsub
        have h4 : (Finset.univ : Finset (Fin m)).card = m := Finset.card_fin m
        omega
      exact Finset.card_pos.mp hpos
    rcases hS₁ with ⟨i₁, hi₁⟩
    have hi₁' := (Finset.mem_filter.mp hi₁).2
    let f' : Fin (m + 1) → Fin (m + 2) :=
      Fin.lastCases (f.1 i₁) (fun j => if j = i₁ then a else f.1 j)
    have hf'_inj : Function.Injective f' := by
      intro x y hxy
      revert hxy
      refine Fin.lastCases ?_ ?_ x <;> refine Fin.lastCases ?_ ?_ y
      · intro _; rfl
      · intro j hxy
        simp only [f', Fin.lastCases_last, Fin.lastCases_castSucc] at hxy
        split_ifs at hxy with hj
        · exfalso; exact haU (Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, hxy⟩)
        · exact absurd (f.1.injective hxy).symm hj
      · intro i hxy
        simp only [f', Fin.lastCases_last, Fin.lastCases_castSucc] at hxy
        split_ifs at hxy with hi
        · exfalso; exact haU (Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, hxy.symm⟩)
        · exact absurd (f.1.injective hxy) hi
      · intro i j hxy
        simp only [f', Fin.lastCases_castSucc] at hxy
        by_cases hi : i = i₁ <;> by_cases hj : j = i₁ <;> simp only [hi, hj, ↓reduceIte] at hxy
        · rw [hi, hj]
        · exfalso; exact haU (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hxy⟩)
        · exfalso; exact haU (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hxy.symm⟩)
        · exact congr_arg Fin.castSucc (f.1.injective hxy)
    have hf'_good : ∀ k : Fin (m + 1), ¬ Forb (Fin.castLE (by omega) k) (f' k) := by
      intro k
      refine Fin.lastCases ?_ ?_ k
      · simp only [f', Fin.lastCases_last]
        exact hi₁'.1
      · intro j
        simp only [f', Fin.lastCases_castSucc]
        split_ifs with hj
        · subst hj; exact hi₁'.2
        · exact f.2 j
    have hb_not_f' : ∀ k : Fin (m + 1), f' k ≠ b := by
      intro k
      refine Fin.lastCases ?_ ?_ k
      · intro hk
        simp only [f', Fin.lastCases_last] at hk
        exact hbU (Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, hk⟩)
      · intro j hk
        simp only [f', Fin.lastCases_castSucc] at hk
        split_ifs at hk with hj
        · exact hab hk
        · exact hbU (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hk⟩)
    let S₂ : Finset (Fin (m + 1)) :=
      Finset.univ.filter (fun k => ¬ Forb v (f' k) ∧ ¬ Forb (Fin.castSucc k) b)
    have hS₂ : S₂.Nonempty := by
      let B₁ := Finset.univ.filter (fun k : Fin (m + 1) => Forb v (f' k))
      let B₂ := Finset.univ.filter (fun k : Fin (m + 1) => Forb (Fin.castSucc k) b)
      have hB₁ : B₁.card ≤ 2 := by
        have hsub : B₁.image f' ⊆ Finset.univ.filter (fun c => Forb v c) := by
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨k, hk, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
        rw [← Finset.card_image_of_injective B₁ hf'_inj]
        exact le_trans (Finset.card_le_card hsub) (hrow v)
      have hB₂ : B₂.card ≤ 2 := by
        have hsub : B₂.image Fin.castSucc ⊆ Finset.univ.filter (fun r => Forb r b) := by
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
        rw [← Finset.card_image_of_injective B₂ (Fin.castSucc_injective _)]
        exact le_trans (Finset.card_le_card hsub) (hcol b)
      have hsub : Finset.univ \ (B₁ ∪ B₂) ⊆ S₂ := by
        intro k hk
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or,
          B₁, B₂, Finset.mem_filter] at hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      have hpos : 0 < S₂.card := by
        have h1 := Finset.le_card_sdiff (B₁ ∪ B₂) (Finset.univ : Finset (Fin (m + 1)))
        have h2 := Finset.card_union_le B₁ B₂
        have h3 := Finset.card_le_card hsub
        have h4 : (Finset.univ : Finset (Fin (m + 1))).card = m + 1 := Finset.card_fin _
        omega
      exact Finset.card_pos.mp hpos
    rcases hS₂ with ⟨i₂, hi₂⟩
    have hi₂' := (Finset.mem_filter.mp hi₂).2
    let π_fn : Fin (m + 2) → Fin (m + 2) :=
      Fin.lastCases (f' i₂) (fun k => if k = i₂ then b else f' k)
    have hπ_inj : Function.Injective π_fn := by
      intro x y hxy
      revert hxy
      refine Fin.lastCases ?_ ?_ x <;> refine Fin.lastCases ?_ ?_ y
      · intro _; rfl
      · intro k hxy
        simp only [π_fn, Fin.lastCases_last, Fin.lastCases_castSucc] at hxy
        split_ifs at hxy with hk
        · exact absurd hxy (hb_not_f' i₂)
        · exact absurd (hf'_inj hxy).symm hk
      · intro k hxy
        simp only [π_fn, Fin.lastCases_last, Fin.lastCases_castSucc] at hxy
        split_ifs at hxy with hk
        · exact absurd hxy.symm (hb_not_f' i₂)
        · exact absurd (hf'_inj hxy) hk
      · intro k₁ k₂ hxy
        simp only [π_fn, Fin.lastCases_castSucc] at hxy
        by_cases h1 : k₁ = i₂ <;> by_cases h2 : k₂ = i₂ <;> simp only [h1, h2, ↓reduceIte] at hxy
        · rw [h1, h2]
        · exact absurd hxy (hb_not_f' k₂)
        · exact absurd hxy.symm (hb_not_f' k₁)
        · exact congr_arg Fin.castSucc (hf'_inj hxy)
    let π : Equiv.Perm (Fin (m + 2)) :=
      Equiv.ofBijective π_fn (Finite.injective_iff_bijective.mp hπ_inj)
    have hπ_good : ∀ i : Fin (m + 2), ¬ Forb i (π i) := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · show ¬ Forb v (π_fn (Fin.last (m + 1)))
        simp only [π_fn, Fin.lastCases_last]
        exact hi₂'.1
      · intro k
        show ¬ Forb (Fin.castSucc k) (π_fn (Fin.castSucc k))
        simp only [π_fn, Fin.lastCases_castSucc]
        split_ifs with hk
        · subst hk; exact hi₂'.2
        · exact hf'_good k
    refine ⟨⟨π, hπ_good⟩, i₁, i₂, ?_⟩
    intro j
    have hrec_f' : ∀ k : Fin (m + 1),
        (if k = i₂ then π (Fin.last (m + 1)) else π (Fin.castSucc k)) = f' k := by
      intro k
      split_ifs with hk
      · subst hk; simp [π, π_fn]
      · simp [π, π_fn, hk]
    simp only [hrec_f']
    split_ifs with hj
    · subst hj; simp [f']
    · simp [f', hj]
  let recover : GoodPerm × Fin m × Fin (m + 1) → Fin m → Fin (m + 2) := fun ⟨π, i₁, i₂⟩ j =>
    let f' : Fin (m + 1) → Fin (m + 2) := fun k =>
      if k = i₂ then π.1 (Fin.last (m + 1)) else π.1 (Fin.castSucc k)
    if j = i₁ then f' (Fin.last m) else f' (Fin.castSucc j)
  let repairMap : PartialGood Forb m (by omega) → GoodPerm × Fin m × Fin (m + 1) := fun f =>
    ((hrepair f).choose, (hrepair f).choose_spec.choose,
      (hrepair f).choose_spec.choose_spec.choose)
  have hrecover : ∀ (f : PartialGood Forb m (by omega)) (j : Fin m),
      f.1 j = recover (repairMap f) j :=
    fun f j => (hrepair f).choose_spec.choose_spec.choose_spec j
  have hinj : Function.Injective repairMap := by
    intro f₁ f₂ heq
    apply Subtype.ext
    ext j
    rw [hrecover f₁ j, hrecover f₂ j, heq]
  have hcard1 := card_partialGood_ge Forb hrow m le_rfl
  rw [prod_sub_eq_factorial] at hcard1
  have hcard2 := Fintype.card_le_of_injective repairMap hinj
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard2
  have hmul : Fintype.card GoodPerm * (m * (m + 1)) ≤ (m + 2) ^ 2 * Fintype.card GoodPerm := by
    have : m * (m + 1) ≤ (m + 2) ^ 2 := by nlinarith
    calc
      Fintype.card GoodPerm * (m * (m + 1))
          ≤ Fintype.card GoodPerm * (m + 2) ^ 2 := Nat.mul_le_mul_left _ this
      _ = (m + 2) ^ 2 * Fintype.card GoodPerm := Nat.mul_comm _ _
  exact le_trans hcard1 (le_trans hcard2 hmul)

/-- For every `n ≥ 10` and every good sex pattern `s`, `(n - 2)! ≤ n^2 * M n s`. -/
lemma factorial_sub_two_le_sq_mul_M {n : ℕ} (hn : 10 ≤ n) {s : Fin (2 * n) → Bool}
    (hs : GoodSex n s) :
    Nat.factorial (n - 2) ≤ n ^ 2 * M n s := by
  classical
  let m := n - 2
  have hm : 8 ≤ m := by omega
  have hnm : n = m + 2 := by omega
  let Ts := {i : Fin (2 * n) // s i = true}
  let Fs := {i : Fin (2 * n) // s i = false}
  have hT : Fintype.card Ts = m + 2 := by
    rw [Fintype.card_subtype, hs.1, hnm]
  have hF : Fintype.card Fs = m + 2 := by
    rw [Fintype.card_subtype, card_false_eq_of_goodSex hs, hnm]
  let eT : Fin (m + 2) ≃ Ts := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hT])
  let eF : Fin (m + 2) ≃ Fs := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hF])
  let Forb : Fin (m + 2) → Fin (m + 2) → Prop := fun r c => Adj n (eT r).1 (eF c).1
  have hadj_card : ∀ i : Fin (2 * n),
      (Finset.univ.filter (fun j : Fin (2 * n) => Adj n i j)).card ≤ 2 := by
    intro i
    let j₁ : Fin (2 * n) := ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
    let j₂ : Fin (2 * n) := ⟨(i.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
    have hsub : Finset.univ.filter (fun j : Fin (2 * n) => Adj n i j) ⊆ {j₁, j₂} := by
      intro j hj
      have hadj : Adj n i j := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hadj with h1 | h2
      · left; exact Fin.ext h1
      · right
        apply Fin.ext
        dsimp [j₂]
        have hi := i.isLt; have hjlt := j.isLt
        by_cases hj1 : j.val + 1 < 2 * n
        · rw [Nat.mod_eq_of_lt hj1] at h2
          have : i.val + 2 * n - 1 = j.val + 2 * n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
        · have hjval : j.val = 2 * n - 1 := by omega
          have : j.val + 1 = 2 * n := by omega
          rw [this, Nat.mod_self] at h2
          rw [h2, hjval]
          have : 0 + 2 * n - 1 = 2 * n - 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega : 2 * n - 1 < 2 * n)]
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  have hrow : ∀ r : Fin (m + 2), (Finset.univ.filter (fun c => Forb r c)).card ≤ 2 := by
    intro r
    have hsub : (Finset.univ.filter (fun c => Forb r c)).image (fun c => (eF c).1) ⊆
        Finset.univ.filter (fun j : Fin (2 * n) => Adj n (eT r).1 j) := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨c, hc, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩
    have hinj : Function.Injective (fun c : Fin (m + 2) => (eF c).1) :=
      Subtype.val_injective.comp eF.injective
    rw [← Finset.card_image_of_injective _ hinj]
    exact le_trans (Finset.card_le_card hsub) (hadj_card (eT r).1)
  have hcol : ∀ c : Fin (m + 2), (Finset.univ.filter (fun r => Forb r c)).card ≤ 2 := by
    intro c
    have hsub : (Finset.univ.filter (fun r => Forb r c)).image (fun r => (eT r).1) ⊆
        Finset.univ.filter (fun i : Fin (2 * n) => Adj n (eF c).1 i) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨r, hr, rfl⟩
      have hadj : Adj n (eT r).1 (eF c).1 := (Finset.mem_filter.mp hr).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩
    have hinj : Function.Injective (fun r : Fin (m + 2) => (eT r).1) :=
      Subtype.val_injective.comp eT.injective
    rw [← Finset.card_image_of_injective _ hinj]
    exact le_trans (Finset.card_le_card hsub) (hadj_card (eF c).1)
  have hmain := factorial_le_sq_mul_card_goodPerm hm Forb hrow hcol
  have heq :
      {π : Equiv.Perm (Fin (m + 2)) // ∀ r, ¬ Forb r (π r)} ≃
      {π : Ts ≃ Fs // ∀ i : Ts, ¬ Adj n i.1 (π i).1} :=
    { toFun := fun ⟨π, hπ⟩ =>
        ⟨eT.symm.trans (π.trans eF), fun i => by
          simpa [Forb] using hπ (eT.symm i)⟩
      invFun := fun ⟨π, hπ⟩ =>
        ⟨eT.trans (π.trans eF.symm), fun r => by
          simpa [Forb] using hπ (eT r)⟩
      left_inv := fun ⟨π, _⟩ => by apply Subtype.ext; ext r; simp
      right_inv := fun ⟨π, _⟩ => by apply Subtype.ext; ext i; simp }
  rw [Fintype.card_congr heq, ← Nat.card_eq_fintype_card] at hmain
  have hmn : m + 2 = n := hnm.symm
  rwa [hmn] at hmain

/-- Combined lower bound for `n ≥ 10`:
`(Nat.fib (n + 1)) ^ 2 / n ^ 5 ≤ a n / (n!) ^ 2`. -/
lemma lower_bound_real {n : ℕ} (hn : 10 ≤ n) :
    ((Nat.fib (n + 1) : ℝ) ^ 2) / ((n : ℝ) ^ 5) ≤
      (a n : ℝ) / ((Nat.factorial n : ℝ) ^ 2) := by
  classical
  have ha_ge : W n * (Nat.factorial n * Nat.factorial (n - 2)) ≤ n ^ 2 * a n := by
    rw [a_eq_sum_M (by omega), W, Finset.mul_sum]
    calc
      (Finset.univ.filter (GoodSex n)).card * (Nat.factorial n * Nat.factorial (n - 2))
          = ∑ _s ∈ Finset.univ.filter (GoodSex n), (Nat.factorial n * Nat.factorial (n - 2)) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ s ∈ Finset.univ.filter (GoodSex n), (n ^ 2 * (Nat.factorial n * M n s)) := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hM := factorial_sub_two_le_sq_mul_M hn (Finset.mem_filter.mp hs).2
            calc
              Nat.factorial n * Nat.factorial (n - 2)
                  ≤ Nat.factorial n * (n ^ 2 * M n s) := Nat.mul_le_mul_left _ hM
              _ = n ^ 2 * (Nat.factorial n * M n s) := by ring
  have hW := fib_sq_le_mul_W (n := n) (by omega)
  have hnat : (Nat.fib (n + 1)) ^ 2 * (Nat.factorial n * Nat.factorial (n - 2)) ≤ n ^ 3 * a n := by
    calc
      (Nat.fib (n + 1)) ^ 2 * (Nat.factorial n * Nat.factorial (n - 2))
          ≤ (n * W n) * (Nat.factorial n * Nat.factorial (n - 2)) :=
            Nat.mul_le_mul_right _ hW
      _ = n * (W n * (Nat.factorial n * Nat.factorial (n - 2))) := by ring
      _ ≤ n * (n ^ 2 * a n) := Nat.mul_le_mul_left n ha_ge
      _ = n ^ 3 * a n := by ring
  have hfac : Nat.factorial n = n * (n - 1) * Nat.factorial (n - 2) := by
    cases n with
    | zero => omega
    | succ n1 =>
      cases n1 with
      | zero => omega
      | succ n2 =>
        have hsub1 : n2 + 1 + 1 - 1 = n2 + 1 := by omega
        have hsub2 : n2 + 1 + 1 - 2 = n2 := by omega
        rw [hsub1, hsub2, Nat.factorial_succ, Nat.factorial_succ]
        ring
  have hsq : (Nat.factorial n) ^ 2 = Nat.factorial n * (n * (n - 1) * Nat.factorial (n - 2)) := by
    rw [sq]
    conv_lhs => rhs; rw [hfac]
  have hnat2 : (Nat.fib (n + 1)) ^ 2 * (Nat.factorial n) ^ 2 ≤ n ^ 5 * a n := by
    calc
      (Nat.fib (n + 1)) ^ 2 * (Nat.factorial n) ^ 2
          = (n * (n - 1)) * ((Nat.fib (n + 1)) ^ 2 * (Nat.factorial n * Nat.factorial (n - 2))) := by
            rw [hsq]
            ring
      _ ≤ (n * (n - 1)) * (n ^ 3 * a n) := Nat.mul_le_mul_left _ hnat
      _ ≤ (n * n) * (n ^ 3 * a n) := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
      _ = n ^ 5 * a n := by ring
  have hreal : ((Nat.fib (n + 1) : ℝ) ^ 2) * ((Nat.factorial n : ℝ) ^ 2) ≤
      ((n : ℝ) ^ 5) * (a n : ℝ) := by
    exact_mod_cast hnat2
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 5 := by positivity
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hn_pos hfac_pos]
  linarith

end Repair

/-! ## Section 4: Limits and Squeeze -/

section Limits

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

lemma phi_pos : 0 < phi := by
  unfold phi
  positivity

lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma phi_sq_eq_target : phi ^ 2 = (3 + Real.sqrt 5) / 2 := by
  rw [phi_sq]
  unfold phi
  ring

lemma fib_le_phi_pow (n : ℕ) : (Nat.fib (n + 1) : ℝ) ≤ phi ^ (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp only [zero_add, Nat.fib_one, Nat.cast_one, pow_one, phi]
      have h1 : (1 : ℝ) ≤ Real.sqrt 5 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    | 1 =>
      simp only [Nat.reduceAdd, Nat.fib_two, Nat.cast_one]
      rw [phi_sq_eq_target]
      have h5 : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
      linarith
    | n + 2 =>
      have hfib : (Nat.fib (n + 3) : ℝ) = (Nat.fib (n + 2) : ℝ) + (Nat.fib (n + 1) : ℝ) := by
        rw [Nat.fib_add_two]
        push_cast
        ring
      rw [hfib]
      have h1 := ih (n + 1) (by omega)
      have h2 := ih n (by omega)
      have hpow : phi ^ (n + 3) = phi ^ (n + 2) + phi ^ (n + 1) := by
        calc
          phi ^ (n + 3) = phi ^ 2 * phi ^ (n + 1) := by ring
          _ = (phi + 1) * phi ^ (n + 1) := by rw [phi_sq]
          _ = phi ^ (n + 2) + phi ^ (n + 1) := by ring
      linarith

lemma phi_pow_div_two_le_fib (n : ℕ) : phi ^ n / 2 ≤ (Nat.fib (n + 1) : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp
      norm_num
    | 1 =>
      simp only [pow_one, Nat.reduceAdd, Nat.fib_two, Nat.cast_one, phi]
      have h5 : Real.sqrt 5 ≤ 3 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      linarith
    | n + 2 =>
      have hfib : (Nat.fib (n + 3) : ℝ) = (Nat.fib (n + 2) : ℝ) + (Nat.fib (n + 1) : ℝ) := by
        rw [Nat.fib_add_two]
        push_cast
        ring
      rw [hfib]
      have h1 := ih (n + 1) (by omega)
      have h2 := ih n (by omega)
      have hpow : phi ^ (n + 2) / 2 = phi ^ (n + 1) / 2 + phi ^ n / 2 := by
        calc
          phi ^ (n + 2) / 2 = (phi ^ 2 * phi ^ n) / 2 := by ring
          _ = ((phi + 1) * phi ^ n) / 2 := by rw [phi_sq]
          _ = phi ^ (n + 1) / 2 + phi ^ n / 2 := by ring
      linarith

lemma tendsto_const_rpow_inv_nat {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ => c ^ ((1 : ℝ) / (n : ℝ))) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Filter.Tendsto (fun x : ℝ => c ^ x) (nhds 0) (nhds (c ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hc.ne').tendsto
  rw [Real.rpow_zero] at h2
  exact h2.comp h1

lemma tendsto_nat_rpow_inv_nat :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) Filter.atTop (nhds 1) := by
  have hlog : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    simpa [Real.rpow_one] using h
  have hlog_nat : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    hlog.comp tendsto_natCast_atTop_atTop
  have hexp : Filter.Tendsto (fun n : ℕ => Real.exp (Real.log (n : ℝ) / (n : ℝ))) Filter.atTop (nhds 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp hlog_nat
    rw [Real.exp_zero] at h
    exact h
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.rpow_def_of_pos hn_pos, mul_one_div]

lemma tendsto_fib_rpow_inv_nat :
    Filter.Tendsto (fun n : ℕ => (Nat.fib (n + 1) : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      Filter.atTop (nhds phi) := by
  have hphi : 0 < phi := phi_pos
  have hlo : Filter.Tendsto (fun n : ℕ => phi * ((1 / 2 : ℝ) ^ ((1 : ℝ) / (n : ℝ))))
      Filter.atTop (nhds phi) := by
    simpa using (tendsto_const_rpow_inv_nat (by norm_num : (0 : ℝ) < 1 / 2)).const_mul phi
  have hhi : Filter.Tendsto (fun n : ℕ => phi * (phi ^ ((1 : ℝ) / (n : ℝ))))
      Filter.atTop (nhds phi) := by
    simpa using (tendsto_const_rpow_inv_nat hphi).const_mul phi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 : (phi ^ n / 2) ^ ((1 : ℝ) / (n : ℝ)) =
        phi * ((1 / 2 : ℝ) ^ ((1 : ℝ) / (n : ℝ))) := by
      rw [div_eq_mul_inv, ← one_div, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast phi n, ← Real.rpow_mul hphi.le,
          mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) (phi_pow_div_two_le_fib n) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 : (phi ^ (n + 1)) ^ ((1 : ℝ) / (n : ℝ)) =
        phi * (phi ^ ((1 : ℝ) / (n : ℝ))) := by
      rw [pow_succ, Real.mul_rpow (by positivity) hphi.le,
          ← Real.rpow_natCast phi n, ← Real.rpow_mul hphi.le,
          mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) (fib_le_phi_pow n) (by positivity)

lemma tendsto_main :
    Filter.Tendsto
      (fun n : ℕ => ((a n : ℝ) / ((Nat.factorial n : ℝ) ^ 2)) ^ ((1 : ℝ) / (n : ℝ)))
      Filter.atTop (nhds ((3 + Real.sqrt 5) / 2)) := by
  rw [← phi_sq_eq_target]
  have hlo : Filter.Tendsto
      (fun n : ℕ =>
        ((Nat.fib (n + 1) : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ 2 /
          ((n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ 5)
      Filter.atTop (nhds (phi ^ 2)) := by
    have hnum := tendsto_fib_rpow_inv_nat.pow 2
    have hden := tendsto_nat_rpow_inv_nat.pow 5
    have hdiv := hnum.div hden (by norm_num)
    rw [one_pow, div_one] at hdiv
    exact hdiv
  have hhi : Filter.Tendsto
      (fun n : ℕ =>
        (4 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) *
          ((Nat.fib (n + 1) : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ 2)
      Filter.atTop (nhds (phi ^ 2)) := by
    have h4 := tendsto_const_rpow_inv_nat (by norm_num : (0 : ℝ) < 4)
    have hfib := tendsto_fib_rpow_inv_nat.pow 2
    have hmul := h4.mul hfib
    simpa [Pi.mul_apply] using hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 10] with n hn
    have hfib_nn : (0 : ℝ) ≤ (Nat.fib (n + 1) : ℝ) := by positivity
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hrew :
        (((Nat.fib (n + 1) : ℝ) ^ 2) / ((n : ℝ) ^ 5)) ^ ((1 : ℝ) / (n : ℝ)) =
        ((Nat.fib (n + 1) : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ 2 /
          ((n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ 5 := by
      rw [Real.div_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (Nat.fib (n + 1) : ℝ) 2,
          ← Real.rpow_mul hfib_nn, mul_comm ((2 : ℕ) : ℝ), Real.rpow_mul hfib_nn,
          Real.rpow_natCast,
          ← Real.rpow_natCast (n : ℝ) 5,
          ← Real.rpow_mul hn_nn, mul_comm ((5 : ℕ) : ℝ), Real.rpow_mul hn_nn,
          Real.rpow_natCast]
    rw [← hrew]
    exact Real.rpow_le_rpow (by positivity) (lower_bound_real hn) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hfib_nn : (0 : ℝ) ≤ (Nat.fib (n + 1) : ℝ) := by positivity
    have hup : (a n : ℝ) / ((Nat.factorial n : ℝ) ^ 2) ≤
        4 * (Nat.fib (n + 1) : ℝ) ^ 2 := by
      have ha1 := a_le_W_mul_factorial_sq hn
      have hW1 := W_le_four_mul_fib_sq hn
      have ha2 : a n ≤ 4 * (Nat.fib (n + 1)) ^ 2 * (Nat.factorial n) ^ 2 :=
        le_trans ha1 (Nat.mul_le_mul_right _ hW1)
      have ha2_real : (a n : ℝ) ≤ 4 * (Nat.fib (n + 1) : ℝ) ^ 2 * (Nat.factorial n : ℝ) ^ 2 := by
        exact_mod_cast ha2
      have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) ^ 2 := by positivity
      exact (div_le_iff₀ hfac_pos).mpr ha2_real
    have hrew :
        (4 * (Nat.fib (n + 1) : ℝ) ^ 2) ^ ((1 : ℝ) / (n : ℝ)) =
        (4 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) *
          ((Nat.fib (n + 1) : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ 2 := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_natCast (Nat.fib (n + 1) : ℝ) 2,
          ← Real.rpow_mul hfib_nn, mul_comm ((2 : ℕ) : ℝ), Real.rpow_mul hfib_nn,
          Real.rpow_natCast]
    rw [← hrew]
    exact Real.rpow_le_rpow (by positivity) hup (by positivity)

end Limits

end OMA.P_oeis_a258338

theorem OMA.solution : type_of% @OMA.S_oeis_a258338.main := by
  have hc : ((3 + Real.sqrt 5) / 2 : ℝ) ≠ 0 := by positivity
  show Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => ((OMA.S_oeis_a258338.a n : ℝ) / ((Nat.factorial n : ℝ) ^ 2)) ^ ((1 : ℝ) / (n : ℝ)))
    (Function.const ℕ ((3 + Real.sqrt 5) / 2))
  rw [Asymptotics.isEquivalent_const_iff_tendsto hc]
  exact OMA.P_oeis_a258338.tendsto_main
