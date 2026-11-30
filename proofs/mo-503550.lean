import OMAStatements.S_mo_503550

/-!
# Proof of `mo-503550`: The order-universality number `𝔬` is at least the bounding number `𝔟`

For any permutation `α : Equiv.Perm ℕ`, define the monotone bounding function
`H α n = max_{y ≤ max_{x ≤ n} α x} α⁻¹ y`.
Given a family `A` of permutations with `|A| < 𝔟` (or more generally, any family `A` for which
`{H α | α ∈ A}` is eventually dominated by some `g : ℕ → ℕ`), let `g' n = max_{k ≤ n} g k + n + 2`
and `t k = g'^[k + 1] (k + 2)`. Define an involution `b : Equiv.Perm ℕ` swapping `t k - 1` and
`t (k + 1)` for every `k : ℕ` and fixing all other naturals.

If `b = pattern α U` for some `α ∈ A` and infinite `U`, then for every `k`:
`e_U (t k - 1) < e_U (t k)` and `b (t (k + 1)) = t k - 1 < t (k + 1) = b (t k - 1)`,
whence `α (e_U (t (k + 1))) < α (e_U (t k - 1)) ≤ max_{x ≤ e_U (t k)} α x`,
so `e_U (t (k + 1)) ≤ H α (e_U (t k))`. For `k ≥ K₀` (chosen so `t K₀ ≥ N`),
`e_U (t (K₀ + m)) ≤ g'^[m] (e_U (t K₀))`, which contradicts
`t (K₀ + m) ≤ e_U (t (K₀ + m))` when `m = e_U (t K₀) + 2`.

Hence `{H α | α ∈ A}` is unbounded whenever `A` is order-universal, yielding `frakB ≤ frakO`.
-/

namespace OMA.Mo503550Proof

open OMA.S_mo_503550
open scoped Classical

private def boundFun (α : Equiv.Perm ℕ) (n : ℕ) : ℕ :=
  (Finset.range ((Finset.range (n + 1)).sup α + 1)).sup α.symm

private lemma le_boundFun_of_lt {α : Equiv.Perm ℕ} {a b c : ℕ}
    (hab : a ≤ b) (hca : α c < α a) : c ≤ boundFun α b := by
  have ha : α a ≤ (Finset.range (b + 1)).sup α :=
    Finset.le_sup (f := α) (Finset.mem_range.mpr (Nat.lt_succ_of_le hab))
  have hc_mem : α c ∈ Finset.range ((Finset.range (b + 1)).sup α + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (le_of_lt hca) ha))
  have hle : α.symm (α c) ≤ boundFun α b :=
    Finset.le_sup (f := α.symm) hc_mem
  simpa using hle

private lemma pattern_lt_imp_lt {α : Equiv.Perm ℕ} {U : Set ℕ} {i j : ℕ}
    (h : pattern α U i < pattern α U j) :
    α (Nat.nth (· ∈ U) i) < α (Nat.nth (· ∈ U) j) := by
  by_contra hle
  push Not at hle
  have hsub : (α '' U) ∩ Set.Iio (α (Nat.nth (· ∈ U) j)) ⊆
      (α '' U) ∩ Set.Iio (α (Nat.nth (· ∈ U) i)) := by
    intro x hx
    exact ⟨hx.1, lt_of_lt_of_le hx.2 hle⟩
  have hfin : ((α '' U) ∩ Set.Iio (α (Nat.nth (· ∈ U) i))).Finite :=
    (Set.finite_Iio _).subset Set.inter_subset_right
  have hcard : pattern α U j ≤ pattern α U i := Set.ncard_le_ncard hsub hfin
  omega

private def domStep (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup g + n + 2

private lemma le_domStep (g : ℕ → ℕ) (n : ℕ) : g n ≤ domStep g n := by
  have h1 : g n ≤ (Finset.range (n + 1)).sup g :=
    Finset.le_sup (f := g) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  unfold domStep
  omega

private lemma add_two_le_domStep (g : ℕ → ℕ) (n : ℕ) : n + 2 ≤ domStep g n := by
  unfold domStep
  omega

private lemma domStep_strictMono (g : ℕ → ℕ) : StrictMono (domStep g) := by
  intro a b hab
  have hsup : (Finset.range (a + 1)).sup g ≤ (Finset.range (b + 1)).sup g :=
    Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ (le_of_lt hab)))
  unfold domStep
  omega

private lemma iterate_domStep_strictMono (g : ℕ → ℕ) (k : ℕ) :
    StrictMono ((domStep g)^[k]) := by
  induction k with
  | zero => exact strictMono_id
  | succ k ih =>
    intro a b hab
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact domStep_strictMono g (ih hab)

private lemma iterate_domStep_le_of_le (g : ℕ → ℕ) {p q a b : ℕ} (hpq : p ≤ q) (hab : a ≤ b) :
    (domStep g)^[p] a ≤ (domStep g)^[q] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  have h1 : (domStep g)^[p] a ≤ (domStep g)^[p] b :=
    (iterate_domStep_strictMono g p).monotone hab
  refine le_trans h1 ?_
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    have hstep := add_two_le_domStep g ((domStep g)^[p + d] b)
    omega

private lemma iterate_domStep_lt_of_lt (g : ℕ → ℕ) {p q a b : ℕ} (hpq : p ≤ q) (hab : a < b) :
    (domStep g)^[p] a < (domStep g)^[q] b := by
  have h1 : (domStep g)^[p] a < (domStep g)^[p] b :=
    iterate_domStep_strictMono g p hab
  exact lt_of_lt_of_le h1 (iterate_domStep_le_of_le g hpq le_rfl)

private def fastSeq (g : ℕ → ℕ) (k : ℕ) : ℕ :=
  (domStep g)^[k + 1] (k + 2)

private lemma two_le_fastSeq (g : ℕ → ℕ) (k : ℕ) : 2 ≤ fastSeq g k := by
  unfold fastSeq
  rw [Function.iterate_succ_apply']
  have h := add_two_le_domStep g ((domStep g)^[k] (k + 2))
  omega

private lemma fastSeq_step (g : ℕ → ℕ) (k : ℕ) :
    fastSeq g k + 2 ≤ fastSeq g (k + 1) := by
  unfold fastSeq
  rw [Function.iterate_succ_apply' (domStep g) (k + 1)]
  have h1 : (domStep g)^[k + 1] (k + 2) ≤ (domStep g)^[k + 1] (k + 1 + 2) :=
    (iterate_domStep_strictMono g (k + 1)).monotone (by omega)
  have h2 := add_two_le_domStep g ((domStep g)^[k + 1] (k + 1 + 2))
  omega

private lemma fastSeq_strictMono (g : ℕ → ℕ) : StrictMono (fastSeq g) :=
  strictMono_nat_of_lt_succ fun k => by have := fastSeq_step g k; omega

private lemma fastSeq_sub_one_ne_succ (g : ℕ → ℕ) (i j : ℕ) :
    fastSeq g i - 1 ≠ fastSeq g (j + 1) := by
  intro h
  rcases le_or_gt i (j + 1) with hij | hij
  · have hle : fastSeq g i ≤ fastSeq g (j + 1) := (fastSeq_strictMono g).monotone hij
    have h2 := two_le_fastSeq g i
    omega
  · have hle : fastSeq g (j + 1) + 2 ≤ fastSeq g i := by
      have h1 : fastSeq g (j + 1) + 2 ≤ fastSeq g (j + 2) := fastSeq_step g (j + 1)
      have h2 : fastSeq g (j + 2) ≤ fastSeq g i := (fastSeq_strictMono g).monotone hij
      omega
    omega

private lemma fastSeq_sub_one_inj (g : ℕ → ℕ) {i j : ℕ}
    (h : fastSeq g i - 1 = fastSeq g j - 1) : i = j := by
  have hi := two_le_fastSeq g i
  have hj := two_le_fastSeq g j
  have heq : fastSeq g i = fastSeq g j := by omega
  exact (fastSeq_strictMono g).injective heq

private lemma fastSeq_succ_inj (g : ℕ → ℕ) {i j : ℕ}
    (h : fastSeq g (i + 1) = fastSeq g (j + 1)) : i = j :=
  Nat.succ.inj ((fastSeq_strictMono g).injective h)

private noncomputable def diagFun (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  if h1 : ∃ k, n = fastSeq g k - 1 then
    fastSeq g (Classical.choose h1 + 1)
  else if h2 : ∃ k, n = fastSeq g (k + 1) then
    fastSeq g (Classical.choose h2) - 1
  else
    n

private lemma diagFun_sub_one (g : ℕ → ℕ) (k : ℕ) :
    diagFun g (fastSeq g k - 1) = fastSeq g (k + 1) := by
  unfold diagFun
  have h1 : ∃ j, fastSeq g k - 1 = fastSeq g j - 1 := ⟨k, rfl⟩
  rw [dif_pos h1]
  have hk : Classical.choose h1 = k := (fastSeq_sub_one_inj g (Classical.choose_spec h1)).symm
  rw [hk]

private lemma diagFun_succ (g : ℕ → ℕ) (k : ℕ) :
    diagFun g (fastSeq g (k + 1)) = fastSeq g k - 1 := by
  unfold diagFun
  have hnot : ¬ ∃ j, fastSeq g (k + 1) = fastSeq g j - 1 := by
    rintro ⟨j, hj⟩
    exact fastSeq_sub_one_ne_succ g j k hj.symm
  have h2 : ∃ j, fastSeq g (k + 1) = fastSeq g (j + 1) := ⟨k, rfl⟩
  rw [dif_neg hnot, dif_pos h2]
  have hk : Classical.choose h2 = k := (fastSeq_succ_inj g (Classical.choose_spec h2)).symm
  rw [hk]

private lemma diagFun_involutive (g : ℕ → ℕ) : Function.Involutive (diagFun g) := by
  intro n
  by_cases h1 : ∃ k, n = fastSeq g k - 1
  · obtain ⟨k, rfl⟩ := h1
    rw [diagFun_sub_one, diagFun_succ]
  · by_cases h2 : ∃ k, n = fastSeq g (k + 1)
    · obtain ⟨k, rfl⟩ := h2
      rw [diagFun_succ, diagFun_sub_one]
    · have hn : diagFun g n = n := by
        unfold diagFun
        rw [dif_neg h1, dif_neg h2]
      rw [hn, hn]

private noncomputable def diagPerm (g : ℕ → ℕ) : Equiv.Perm ℕ where
  toFun := diagFun g
  invFun := diagFun g
  left_inv := diagFun_involutive g
  right_inv := diagFun_involutive g

private lemma not_pattern_diagPerm {g : ℕ → ℕ} {α : Equiv.Perm ℕ} {U : Set ℕ}
    (hdom : ∀ᶠ n in Filter.atTop, boundFun α n ≤ g n)
    (hU : U.Infinite)
    (hpat : ∀ n, diagPerm g n = pattern α U n) : False := by
  rw [Filter.eventually_atTop] at hdom
  obtain ⟨N, hN⟩ := hdom
  have heMono : StrictMono (Nat.nth (· ∈ U)) := Nat.nth_strictMono hU
  have hstep : ∀ k, Nat.nth (· ∈ U) (fastSeq g (k + 1)) ≤
      boundFun α (Nat.nth (· ∈ U) (fastSeq g k)) := by
    intro k
    have h2 := two_le_fastSeq g k
    have hlt_idx : fastSeq g k - 1 < fastSeq g k := by omega
    have hab : Nat.nth (· ∈ U) (fastSeq g k - 1) ≤ Nat.nth (· ∈ U) (fastSeq g k) :=
      le_of_lt (heMono hlt_idx)
    have hlt_val : pattern α U (fastSeq g (k + 1)) < pattern α U (fastSeq g k - 1) := by
      rw [← hpat, ← hpat]
      change diagFun g (fastSeq g (k + 1)) < diagFun g (fastSeq g k - 1)
      rw [diagFun_succ, diagFun_sub_one]
      have hs := fastSeq_step g k
      omega
    exact le_boundFun_of_lt hab (pattern_lt_imp_lt hlt_val)
  have hiter : ∀ m, Nat.nth (· ∈ U) (fastSeq g (N + m)) ≤
      (domStep g)^[m] (Nat.nth (· ∈ U) (fastSeq g N)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      have hgeN : N ≤ Nat.nth (· ∈ U) (fastSeq g (N + m)) := by
        have h1 : fastSeq g (N + m) ≤ Nat.nth (· ∈ U) (fastSeq g (N + m)) := heMono.id_le _
        have h2 : N + m ≤ fastSeq g (N + m) := (fastSeq_strictMono g).id_le _
        omega
      calc Nat.nth (· ∈ U) (fastSeq g (N + m + 1))
          ≤ boundFun α (Nat.nth (· ∈ U) (fastSeq g (N + m))) := hstep (N + m)
        _ ≤ g (Nat.nth (· ∈ U) (fastSeq g (N + m))) := hN _ hgeN
        _ ≤ domStep g (Nat.nth (· ∈ U) (fastSeq g (N + m))) := le_domStep g _
        _ ≤ domStep g ((domStep g)^[m] (Nat.nth (· ∈ U) (fastSeq g N))) :=
            (domStep_strictMono g).monotone ih
  let m := Nat.nth (· ∈ U) (fastSeq g N) + 2
  have hupper := hiter m
  have hlower : fastSeq g (N + m) ≤ Nat.nth (· ∈ U) (fastSeq g (N + m)) := heMono.id_le _
  have hstrict : (domStep g)^[m] (Nat.nth (· ∈ U) (fastSeq g N)) < fastSeq g (N + m) := by
    change (domStep g)^[m] (Nat.nth (· ∈ U) (fastSeq g N)) < (domStep g)^[N + m + 1] (N + m + 2)
    exact iterate_domStep_lt_of_lt g (by omega) (by dsimp [m]; omega)
  omega

private lemma pattern_univ (α : Equiv.Perm ℕ) (n : ℕ) : pattern α Set.univ n = α n := by
  unfold pattern
  have hcount : ∀ m, Nat.count (· ∈ (Set.univ : Set ℕ)) m = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => simp [Nat.count_succ, ih]
  have hnth : Nat.nth (· ∈ (Set.univ : Set ℕ)) n = n := by
    have h := Nat.nth_count (p := (· ∈ (Set.univ : Set ℕ))) (Set.mem_univ n)
    rwa [hcount n] at h
  rw [Set.image_univ, α.surjective.range_eq, Set.univ_inter, hnth]
  rw [Set.ncard_eq_toFinset_card']
  have : (Set.Iio (α n)).toFinset = Finset.range (α n) := by
    ext x
    simp
  rw [this, Finset.card_range]

end OMA.Mo503550Proof

theorem OMA.solution : type_of% @OMA.S_mo_503550.main := by
  unfold OMA.S_mo_503550.frakB OMA.S_mo_503550.frakO
  have hne : {κ : Cardinal | ∃ A : Set (Equiv.Perm ℕ), Cardinal.mk A = κ ∧
      ∀ b : Equiv.Perm ℕ, ∃ α ∈ A, ∃ U : Set ℕ, U.Infinite ∧
        ∀ n, b n = OMA.S_mo_503550.pattern α U n}.Nonempty := by
    refine ⟨Cardinal.mk (Set.univ : Set (Equiv.Perm ℕ)), Set.univ, rfl, fun b => ?_⟩
    exact ⟨b, Set.mem_univ b, Set.univ, Set.infinite_univ,
      fun n => (OMA.Mo503550Proof.pattern_univ b n).symm⟩
  refine le_csInf hne ?_
  rintro κ ⟨A, rfl, hA⟩
  let F : Set (ℕ → ℕ) := OMA.Mo503550Proof.boundFun '' A
  have hF_unb : ¬ ∃ g : ℕ → ℕ, ∀ f ∈ F, ∀ᶠ n in Filter.atTop, f n ≤ g n := by
    rintro ⟨g, hg⟩
    obtain ⟨α, hαA, U, hU, hpat⟩ := hA (OMA.Mo503550Proof.diagPerm g)
    have hdom : ∀ᶠ n in Filter.atTop, OMA.Mo503550Proof.boundFun α n ≤ g n :=
      hg _ ⟨α, hαA, rfl⟩
    exact OMA.Mo503550Proof.not_pattern_diagPerm hdom hU hpat
  have hmem : Cardinal.mk F ∈ {κ : Cardinal | ∃ F : Set (ℕ → ℕ), Cardinal.mk F = κ ∧
      ¬ ∃ g : ℕ → ℕ, ∀ f ∈ F, ∀ᶠ n in Filter.atTop, f n ≤ g n} :=
    ⟨F, rfl, hF_unb⟩
  exact le_trans (csInf_le (OrderBot.bddBelow _) hmem) Cardinal.mk_image_le
