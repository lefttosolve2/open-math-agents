import OMAReductions.R_mo_510979_R1

/-!
Product construction for optimal token-trading schedules.

Given complete swap schedules `u` on `Fin m` (`length = m.choose 2`) and `v` on `Fin n`
(`length = n.choose 2`), lift `v` onto each block `a : Fin m`, then for each swap `(x, y)`
of `u` apply a parallel cross-swap followed by running `v` on blocks `x` and `y`.
-/

namespace OMA.R_mo_510979_R1.Product

open OMA.S_mo_510979 Equiv

private abbrev Sw (N : ℕ) := Fin N × Fin N
private abbrev P (N : ℕ) := Perm (Fin N)
private abbrev fpe {m n : ℕ} := @finProdFinEquiv m n

private def permFold {N : ℕ} (σ : P N) (w : List (Sw N)) : P N :=
  w.foldl (fun τ p => τ * Equiv.swap p.1 p.2) σ

private lemma permFold_cons {N : ℕ} (σ : P N) (p : Sw N) (w : List (Sw N)) :
    permFold σ (p :: w) = permFold (σ * Equiv.swap p.1 p.2) w := rfl

private lemma permFold_append {N : ℕ} (σ : P N) (w₁ w₂ : List (Sw N)) :
    permFold σ (w₁ ++ w₂) = permFold (permFold σ w₁) w₂ := by
  simp [permFold, List.foldl_append]

private lemma permFold_mul {N : ℕ} (σ τ : P N) (w : List (Sw N)) :
    permFold (σ * τ) w = σ * permFold τ w := by
  induction w generalizing τ with
  | nil => rfl
  | cons p w ih =>
    rw [permFold_cons, permFold_cons, mul_assoc]
    exact ih (τ * Equiv.swap p.1 p.2)

private lemma permFold_one_left {N : ℕ} (σ : P N) (w : List (Sw N)) :
    permFold σ w = σ * permFold 1 w := by
  simpa using permFold_mul σ 1 w

private lemma foldl_eq_permFold {N : ℕ} (σ : P N) (w : List (Sw N)) :
    w.foldl (fun state p j => state (Equiv.swap p.1 p.2 j)) ⇑σ = ⇑(permFold σ w) := by
  induction w generalizing σ with
  | nil => rfl
  | cons p w ih =>
    rw [List.foldl_cons]
    exact ih (σ * Equiv.swap p.1 p.2)

private lemma tokenAt_eq_permFold {N : ℕ} (w : List (Sw N)) (t : ℕ) (i : Fin N) :
    tokenAt w t i = permFold 1 (w.take t) i :=
  congrArg (fun f => f i) (foldl_eq_permFold (1 : P N) (w.take t))

private lemma take_append_add {α : Type*} : ∀ (l₁ l₂ : List α) (t : ℕ),
    (l₁ ++ l₂).take (l₁.length + t) = l₁ ++ l₂.take t
  | [], _, _ => by simp
  | _ :: l₁, l₂, t => by simp [Nat.succ_add, take_append_add l₁ l₂ t]

private lemma take_append_le {α : Type*} : ∀ (l₁ l₂ : List α) {t : ℕ}, t ≤ l₁.length →
    (l₁ ++ l₂).take t = l₁.take t
  | _, _, 0, _ => by simp
  | [], _, _ + 1, h => by simp at h
  | _ :: l₁, l₂, t + 1, h => by simp [take_append_le l₁ l₂ (Nat.succ_le_succ_iff.mp h)]

section Builders

variable {m n : ℕ}

private def liftBlock (a : Fin m) (v : List (Sw n)) : List (Sw (m * n)) :=
  v.map fun p => (fpe (a, p.1), fpe (a, p.2))

private def crossList (x y : Fin m) (l : List (Fin n)) : List (Sw (m * n)) :=
  l.map fun j => (fpe (x, j), fpe (y, j))

private def crossSwap (x y : Fin m) : List (Sw (m * n)) :=
  crossList x y (List.finRange n)

private def runBlocks (v : List (Sw n)) : List (Fin m) → List (Sw (m * n))
  | [] => []
  | a :: l => liftBlock a v ++ runBlocks v l

private def stepBlock (v : List (Sw n)) (p : Sw m) : List (Sw (m * n)) :=
  crossSwap p.1 p.2 ++ liftBlock p.1 v ++ liftBlock p.2 v

private def runSteps (v : List (Sw n)) : List (Sw m) → List (Sw (m * n))
  | [] => []
  | p :: u => stepBlock v p ++ runSteps v u

private lemma liftBlock_ne (a : Fin m) {v : List (Sw n)} (hv : ∀ p ∈ v, p.1 ≠ p.2) :
    ∀ q ∈ liftBlock a v, q.1 ≠ q.2 := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  intro heq
  exact hv p hp (Prod.ext_iff.mp (fpe.injective heq)).2

private lemma crossSwap_ne {x y : Fin m} (hxy : x ≠ y) :
    ∀ q ∈ (crossSwap x y : List (Sw (m * n))), q.1 ≠ q.2 := by
  intro q hq
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
  intro heq
  exact hxy (Prod.ext_iff.mp (fpe.injective heq)).1

private lemma runBlocks_ne {v : List (Sw n)} (hv : ∀ p ∈ v, p.1 ≠ p.2) :
    ∀ l : List (Fin m), ∀ q ∈ runBlocks v l, q.1 ≠ q.2
  | [], _, hq => by simp [runBlocks] at hq
  | a :: l, q, hq => by
    rcases List.mem_append.mp hq with hq | hq
    · exact liftBlock_ne a hv q hq
    · exact runBlocks_ne hv l q hq

private lemma runSteps_ne {v : List (Sw n)} (hv : ∀ p ∈ v, p.1 ≠ p.2) :
    ∀ {u : List (Sw m)}, (∀ p ∈ u, p.1 ≠ p.2) → ∀ q ∈ runSteps v u, q.1 ≠ q.2
  | [], _, _, hq => by simp [runSteps] at hq
  | p :: u, hu, q, hq => by
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · rcases List.mem_append.mp hq with hq | hq
        · exact crossSwap_ne (hu p (by simp)) q hq
        · exact liftBlock_ne p.1 hv q hq
      · exact liftBlock_ne p.2 hv q hq
    · exact runSteps_ne hv (fun r hr => hu r (List.mem_cons_of_mem p hr)) q hq

private lemma runBlocks_length (v : List (Sw n)) :
    ∀ l : List (Fin m), (runBlocks v l).length = l.length * v.length
  | [] => by simp [runBlocks]
  | a :: l => by simp [runBlocks, liftBlock, runBlocks_length v l]; ring

private lemma stepBlock_length (v : List (Sw n)) (p : Sw m) :
    (stepBlock v p).length = n + 2 * v.length := by
  simp [stepBlock, crossSwap, crossList, liftBlock]; ring

private lemma runSteps_length (v : List (Sw n)) :
    ∀ u : List (Sw m), (runSteps v u).length = u.length * (n + 2 * v.length)
  | [] => by simp [runSteps]
  | p :: u => by simp [runSteps, stepBlock_length v p, runSteps_length v u]; ring

private lemma permFold_liftBlock_aux (a : Fin m) :
    ∀ (v : List (Sw n)) (σ : P (m * n)) (τ : P n),
      (∀ b j, σ (fpe (b, j)) = if b = a then fpe (a, τ j) else fpe (b, j)) →
      ∀ b j, permFold σ (liftBlock a v) (fpe (b, j)) =
        if b = a then fpe (a, permFold τ v j) else fpe (b, j)
  | [], _, _, h, b, j => h b j
  | p :: v, σ, τ, h, b, j => by
    have hcons : liftBlock a (p :: v) = (fpe (a, p.1), fpe (a, p.2)) :: liftBlock a v := rfl
    rw [hcons, permFold_cons, permFold_cons]
    refine permFold_liftBlock_aux a v _ (τ * Equiv.swap p.1 p.2) (fun b' j' => ?_) b j
    rw [Perm.mul_apply]
    by_cases hb : b' = a
    · subst hb
      have hsw : Equiv.swap (fpe (b', p.1)) (fpe (b', p.2)) (fpe (b', j')) =
          fpe (b', Equiv.swap p.1 p.2 j') := by
        by_cases h1 : j' = p.1 <;> by_cases h2 : j' = p.2 <;>
          simp [Equiv.swap_apply_def, h1, h2, fpe.injective.eq_iff]
      simp [hsw, h, Perm.mul_apply]
    · have hn1 : fpe (b', j') ≠ fpe (a, p.1) := fun heq =>
        hb (Prod.ext_iff.mp (fpe.injective heq)).1
      have hn2 : fpe (b', j') ≠ fpe (a, p.2) := fun heq =>
        hb (Prod.ext_iff.mp (fpe.injective heq)).1
      simp [Equiv.swap_apply_of_ne_of_ne hn1 hn2, h, hb]

private lemma permFold_liftBlock (a : Fin m) (v : List (Sw n)) (b : Fin m) (j : Fin n) :
    permFold 1 (liftBlock a v) (fpe (b, j)) =
      if b = a then fpe (a, permFold 1 v j) else fpe (b, j) :=
  permFold_liftBlock_aux a v 1 1 (fun _ _ => by split_ifs with h <;> simp [h, Perm.one_apply]) b j

private lemma permFold_crossList {x y : Fin m} (hxy : x ≠ y) :
    ∀ (l : List (Fin n)), l.Nodup → ∀ (a : Fin m) (j : Fin n),
      permFold 1 (crossList x y l) (fpe (a, j)) =
        if j ∈ l then fpe (Equiv.swap x y a, j) else fpe (a, j)
  | [], _, _, _ => by simp [crossList, permFold]
  | k :: l, hnd, a, j => by
    obtain ⟨hk, hl⟩ := List.nodup_cons.mp hnd
    have hcons : crossList x y (k :: l) = (fpe (x, k), fpe (y, k)) :: crossList x y l := rfl
    rw [hcons, permFold_cons, one_mul, permFold_one_left, Perm.mul_apply,
      permFold_crossList hxy l hl a j]
    by_cases hjk : j = k
    · subst hjk
      rw [if_neg hk, if_pos (by simp)]
      by_cases hax : a = x <;> by_cases hay : a = y <;>
        simp [Equiv.swap_apply_def, hax, hay, fpe.injective.eq_iff]
    · have hne1 : ∀ z : Fin m, fpe (z, j) ≠ fpe (x, k) := fun z heq =>
        hjk (Prod.ext_iff.mp (fpe.injective heq)).2
      have hne2 : ∀ z : Fin m, fpe (z, j) ≠ fpe (y, k) := fun z heq =>
        hjk (Prod.ext_iff.mp (fpe.injective heq)).2
      by_cases hjl : j ∈ l
      · rw [if_pos hjl, if_pos (List.mem_cons_of_mem k hjl),
          Equiv.swap_apply_of_ne_of_ne (hne1 _) (hne2 _)]
      · rw [if_neg hjl, if_neg (by simp [hjk, hjl]),
          Equiv.swap_apply_of_ne_of_ne (hne1 _) (hne2 _)]

private lemma permFold_crossSwap {x y : Fin m} (hxy : x ≠ y) (a : Fin m) (j : Fin n) :
    permFold 1 (crossSwap x y) (fpe (a, j)) = fpe (Equiv.swap x y a, j) := by
  rw [crossSwap, permFold_crossList hxy (List.finRange n) (List.nodup_finRange n) a j,
    if_pos (List.mem_finRange j)]

private def BlockState (w : List (Sw (m * n))) (blockOf : P m) : Prop :=
  ∃ τ : Fin m → P n, ∀ a j, permFold 1 w (fpe (a, j)) = fpe (blockOf a, τ a j)

private lemma blockState_append_liftBlock {pre : List (Sw (m * n))} {blockOf : P m}
    (hB : BlockState pre blockOf) (a : Fin m) (v : List (Sw n)) :
    BlockState (pre ++ liftBlock a v) blockOf := by
  classical
  obtain ⟨τ, hτ⟩ := hB
  refine ⟨fun b => if b = a then τ a * permFold 1 v else τ b, fun b j => ?_⟩
  rw [permFold_append, permFold_one_left, Perm.mul_apply, permFold_liftBlock]
  by_cases hb : b = a <;> simp [hb, hτ, Perm.mul_apply]

private lemma visit_liftBlock {pre : List (Sw (m * n))} {blockOf : P m}
    (hB : BlockState pre blockOf) {v : List (Sw n)} (hv : Complete v) (a : Fin m)
    (j j' : Fin n) :
    ∃ t < (liftBlock a v).length + 1,
      permFold 1 (pre ++ (liftBlock a v).take t) (fpe (a, j)) = fpe (blockOf a, j') := by
  obtain ⟨τ, hτ⟩ := hB
  obtain ⟨t, ht⟩ := hv.2 j ((τ a)⁻¹ j')
  refine ⟨t.val, by simpa [liftBlock] using t.isLt, ?_⟩
  have htake : (liftBlock a v).take t.val = liftBlock a (v.take t.val) := by
    simp [liftBlock, List.map_take]
  rw [htake, permFold_append, permFold_one_left, Perm.mul_apply, permFold_liftBlock,
    if_pos rfl, ← tokenAt_eq_permFold, ht, hτ a ((τ a)⁻¹ j'),
    ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]

private lemma blockState_append_runBlocks {pre : List (Sw (m * n))} {blockOf : P m}
    (v : List (Sw n)) :
    ∀ l : List (Fin m), BlockState pre blockOf → BlockState (pre ++ runBlocks v l) blockOf
  | [], hB => by simpa [runBlocks] using hB
  | a :: l, hB => by
    rw [runBlocks, ← List.append_assoc]
    exact blockState_append_runBlocks v l (blockState_append_liftBlock hB a v)

private lemma visit_runBlocks {v : List (Sw n)} (hv : Complete v) (a : Fin m) (j j' : Fin n) :
    ∀ (l : List (Fin m)) (pre : List (Sw (m * n))) (blockOf : P m),
      BlockState pre blockOf → a ∈ l →
      ∃ t < (runBlocks v l).length + 1,
        permFold 1 (pre ++ (runBlocks v l).take t) (fpe (a, j)) = fpe (blockOf a, j')
  | [], _, _, _, ha => by simp at ha
  | b :: l, pre, blockOf, hB, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · obtain ⟨t, ht, hhit⟩ := visit_liftBlock hB hv a j j'
      refine ⟨t, Nat.lt_of_lt_of_le ht (Nat.add_le_add_right ?_ 1), ?_⟩
      · rw [runBlocks, List.length_append]; exact Nat.le_add_right _ _
      · rw [runBlocks, take_append_le _ _ (Nat.lt_succ_iff.mp ht)]
        exact hhit
    · have hB' := blockState_append_liftBlock hB b v
      obtain ⟨t, ht, hhit⟩ := visit_runBlocks hv a j j' l (pre ++ liftBlock b v) blockOf hB' ha
      refine ⟨(liftBlock b v).length + t, ?_, ?_⟩
      · rw [runBlocks, List.length_append]; omega
      · rw [runBlocks, take_append_add, ← List.append_assoc]
        exact hhit

private lemma blockState_append_crossSwap {pre : List (Sw (m * n))} {blockOf : P m}
    (hB : BlockState pre blockOf) {x y : Fin m} (hxy : x ≠ y) :
    BlockState (pre ++ crossSwap x y) (blockOf * Equiv.swap x y) := by
  obtain ⟨τ, hτ⟩ := hB
  refine ⟨fun a => τ (Equiv.swap x y a), fun a j => ?_⟩
  rw [permFold_append, permFold_one_left, Perm.mul_apply, permFold_crossSwap hxy,
    hτ (Equiv.swap x y a) j, Perm.mul_apply]

private lemma blockState_append_stepBlock {pre : List (Sw (m * n))} {blockOf : P m}
    (hB : BlockState pre blockOf) (v : List (Sw n)) {p : Sw m} (hp : p.1 ≠ p.2) :
    BlockState (pre ++ stepBlock v p) (blockOf * Equiv.swap p.1 p.2) := by
  have h1 := blockState_append_crossSwap hB hp
  have h2 := blockState_append_liftBlock h1 p.1 v
  have h3 := blockState_append_liftBlock h2 p.2 v
  simpa [stepBlock, List.append_assoc] using h3

private lemma visit_runSteps {v : List (Sw n)} (hv : Complete v) (a c : Fin m) (j j' : Fin n) :
    ∀ (u : List (Sw m)) (pre : List (Sw (m * n))) (blockOf : P m),
      (∀ p ∈ u, p.1 ≠ p.2) → BlockState pre blockOf →
      ∀ {t : ℕ}, t ≤ u.length → blockOf (permFold 1 (u.take t) a) = c → blockOf a ≠ c →
      ∃ s < (runSteps v u).length + 1,
        permFold 1 (pre ++ (runSteps v u).take s) (fpe (a, j)) = fpe (c, j')
  | [], _, blockOf, _, _, t, ht, heq, hne => by
    have ht0 : t = 0 := by simpa using ht
    subst ht0
    simp [permFold] at heq
    exact absurd heq hne
  | (x, y) :: u, _, blockOf, _, _, 0, _, heq, hne => by
    simp [permFold] at heq
    exact absurd heq hne
  | (x, y) :: u, pre, blockOf, hu, hB, t + 1, ht, heq, hne => by
    have hxy : x ≠ y := hu (x, y) (by simp)
    have hu' : ∀ p ∈ u, p.1 ≠ p.2 := fun p hp => hu p (List.mem_cons_of_mem _ hp)
    let blockOf₁ := blockOf * Equiv.swap x y
    have hB1 : BlockState (pre ++ crossSwap x y) blockOf₁ :=
      blockState_append_crossSwap hB hxy
    have hB2 : BlockState ((pre ++ crossSwap x y) ++ liftBlock x v) blockOf₁ :=
      blockState_append_liftBlock hB1 x v
    by_cases h1 : blockOf₁ a = c
    · have hsw : Equiv.swap x y a ≠ a := fun hfix => by
        apply hne; rw [← h1]; simp [blockOf₁, Perm.mul_apply, hfix]
      have hax_or_ay : a = x ∨ a = y := by
        by_contra hneither
        push Not at hneither
        exact hsw (Equiv.swap_apply_of_ne_of_ne hneither.1 hneither.2)
      rcases hax_or_ay with hax | hay
      · obtain ⟨s0, hs0, hhit⟩ := visit_liftBlock hB1 hv x j j'
        refine ⟨(crossSwap x y : List (Sw (m * n))).length + s0, ?_, ?_⟩
        · simp only [liftBlock, List.length_map] at hs0
          rw [runSteps, List.length_append, stepBlock_length]
          simp [crossSwap, crossList]
          omega
        · have htake : (runSteps v ((x, y) :: u)).take
              ((crossSwap x y : List (Sw (m * n))).length + s0) =
              crossSwap x y ++ (liftBlock x v).take s0 := by
            rw [runSteps, stepBlock, List.append_assoc, List.append_assoc,
              take_append_add, take_append_le _ _ (Nat.lt_succ_iff.mp hs0)]
          rw [htake, ← List.append_assoc, hax, hhit, ← hax, h1]
      · obtain ⟨s0, hs0, hhit⟩ := visit_liftBlock hB2 hv y j j'
        refine ⟨(crossSwap x y : List (Sw (m * n))).length + (liftBlock x v).length + s0, ?_, ?_⟩
        · simp only [liftBlock, List.length_map] at hs0
          rw [runSteps, List.length_append, stepBlock_length]
          simp [crossSwap, crossList, liftBlock]
          omega
        · have htake : (runSteps v ((x, y) :: u)).take
              ((crossSwap x y : List (Sw (m * n))).length + (liftBlock x v).length + s0) =
              (crossSwap x y ++ liftBlock x v) ++ (liftBlock y v).take s0 := by
            rw [runSteps, stepBlock, List.append_assoc,
              show crossSwap x y ++ liftBlock x v ++ (liftBlock y v ++ runSteps v u) =
                (crossSwap x y ++ liftBlock x v) ++ (liftBlock y v ++ runSteps v u) by
                  simp [List.append_assoc],
              show (crossSwap x y : List (Sw (m * n))).length + (liftBlock x v).length =
                (crossSwap x y ++ liftBlock x v).length by simp,
              take_append_add, take_append_le _ _ (Nat.lt_succ_iff.mp hs0)]
          rw [htake, ← List.append_assoc, ← List.append_assoc, hay, hhit, ← hay, h1]
    · have hBstep : BlockState (pre ++ stepBlock v (x, y)) blockOf₁ :=
        blockState_append_stepBlock hB v hxy
      have heq' : blockOf₁ (permFold 1 (u.take t) a) = c := by
        rw [List.take_succ_cons, permFold_cons, one_mul, permFold_one_left, Perm.mul_apply] at heq
        simpa [blockOf₁, Perm.mul_apply] using heq
      obtain ⟨s', hs', hhit⟩ :=
        visit_runSteps hv a c j j' u (pre ++ stepBlock v (x, y)) blockOf₁ hu' hBstep
          (Nat.succ_le_succ_iff.mp ht) heq' h1
      refine ⟨(stepBlock v (x, y)).length + s', ?_, ?_⟩
      · rw [runSteps, List.length_append]; omega
      · rw [runSteps, take_append_add, ← List.append_assoc]
        exact hhit

end Builders

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    rcases k with _ | k <;> (simp; try ring)

private lemma prod_choose_two {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    m * n.choose 2 + m.choose 2 * (n + 2 * n.choose 2) = (m * n).choose 2 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : n' + 1 + 2 * (n' + 1).choose 2 = (n' + 1) * (n' + 1) := by
    rw [two_mul_choose_two]; simp; ring
  have h2 : (m' + 1) * (n' + 1) - 1 = m' * n' + m' + n' := by
    have : (m' + 1) * (n' + 1) = (m' * n' + m' + n') + 1 := by ring
    omega
  have hdbl : 2 * ((m' + 1) * (n' + 1).choose 2 + (m' + 1).choose 2 * (n' + 1 + 2 * (n' + 1).choose 2)) =
      2 * ((m' + 1) * (n' + 1)).choose 2 := by
    rw [h1, mul_add, mul_left_comm 2 (m' + 1) _, two_mul_choose_two (n' + 1),
      show 2 * ((m' + 1).choose 2 * ((n' + 1) * (n' + 1))) =
        (2 * (m' + 1).choose 2) * ((n' + 1) * (n' + 1)) by ring,
      two_mul_choose_two (m' + 1), two_mul_choose_two ((m' + 1) * (n' + 1)), h2]
    simp; ring
  omega

theorem h2Proof : OMA.R_mo_510979_R1.H2 := by
  intro m n ⟨u, huLen, huComp⟩ ⟨v, hvLen, hvComp⟩
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨[], by simp, fun _ h => by simp at h, fun i => Fin.elim0 (i.cast (by simp))⟩
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨[], by simp, fun _ h => by simp at h, fun i => Fin.elim0 (i.cast (by simp))⟩
  let wA : List (Sw (m * n)) := runBlocks v (List.finRange m)
  let wB : List (Sw (m * n)) := runSteps v u
  let w := wA ++ wB
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [List.length_append]
    simp only [wA, wB, runBlocks_length, runSteps_length, List.length_finRange, huLen, hvLen]
    exact prod_choose_two (Nat.pos_of_ne_zero hm0) (Nat.pos_of_ne_zero hn0)
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact runBlocks_ne hvComp.1 (List.finRange m) q hq
    · exact runSteps_ne hvComp.1 huComp.1 q hq
  · intro box tok
    obtain ⟨⟨a, j⟩, rfl⟩ := fpe.surjective box
    obtain ⟨⟨c, j'⟩, rfl⟩ := fpe.surjective tok
    have hB0 : BlockState ([] : List (Sw (m * n))) (1 : P m) := ⟨fun _ => 1, fun _ _ => rfl⟩
    have hBA : BlockState wA (1 : P m) := by
      simpa [wA] using blockState_append_runBlocks v (List.finRange m) hB0
    by_cases hac : a = c
    · subst hac
      obtain ⟨s, hs, hhit⟩ := visit_runBlocks hvComp a j j' (List.finRange m) [] 1 hB0
        (List.mem_finRange a)
      refine ⟨⟨s, Nat.lt_of_lt_of_le hs (Nat.add_le_add_right (by simp [w, wA]) 1)⟩, ?_⟩
      rw [tokenAt_eq_permFold, take_append_le wA wB (Nat.lt_succ_iff.mp hs)]
      simpa using hhit
    · obtain ⟨t, ht⟩ := huComp.2 a c
      have ht' : (1 : P m) (permFold 1 (u.take t.val) a) = c := by
        rw [Perm.one_apply, ← tokenAt_eq_permFold]
        exact ht
      have hne : (1 : P m) a ≠ c := by simpa using hac
      obtain ⟨s, hs, hhit⟩ := visit_runSteps hvComp a c j j' u wA 1 huComp.1 hBA
        (Nat.lt_succ_iff.mp t.isLt) ht' hne
      refine ⟨⟨wA.length + s, by simp [w, wB]; omega⟩, ?_⟩
      rw [tokenAt_eq_permFold, take_append_add wA wB s]
      exact hhit

end OMA.R_mo_510979_R1.Product

theorem OMA.solution : OMA.R_mo_510979_R1.H2 :=
  OMA.R_mo_510979_R1.Product.h2Proof
