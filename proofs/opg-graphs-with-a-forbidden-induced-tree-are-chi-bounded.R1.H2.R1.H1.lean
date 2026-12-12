import OMAReductions.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1_H2_R1

/-!
# Proof of Step H1 of `opg-graphs-with-a-forbidden-induced-tree-are-chi-bounded.R1.H2.R1`

Proves Gyárfás–Sumner `χ`-boundedness for every double-star tree `T` (a tree with
`5 ≤ |W|` dominated by an adjacent pair `a ~ b` and not a star), following the
Kierstead–Penrice multipartite template method specialized to double-stars `S(k, k)`:

1. Any double-star `T` on `W` embeds as an induced subgraph of the symmetric double-star
   `S(k, k)` with `k = |W|`, so `¬ T.IsIndContained G` implies `NoDS G k`.
2. By induction on the clique bound `ω`, and inside each `ω ≥ 2` by forward induction on
   `r ∈ [2, ω + 1]` forbidding induced complete `r`-partite graphs `K(r, t)` with `r`
   independent parts of size `t`:
   - Base `r = 2`: bipartite Ramsey plus Erdős–Szekeres Ramsey implies every edge `a ~ b`
     satisfies `min(|N(a) \ N[b]|, |N(b) \ N[a]|) < R`, so peeling `N[a]` for a
     maximum-degree vertex `a` yields `χ ≤ c * R + 1`.
   - Step `r → r + 1`: given an induced `K(r, s)` (`s = max(t * k, 2 * k)`), decompose the
     remaining vertices into almost-full `F` (`|F| < R(ω + 1, t)` by `¬ HasK (r + 1) t`),
     partial `W`, non-adjacent `U`, and `NFU = N(F) ∩ U`. Every vertex of
     `K' = M ∪ F ∪ W ∪ NFU` has `< R(ω, k)` neighbors in `U' = U \ NFU` (by `NoDS G k`),
     and `χ(K')` is bounded in terms of `c = f(ω - 1)`, allowing extension of a coloring of
     `U'` via disjoint palettes of size `R(ω, k)`.
   - At `r = ω + 1, t = 1`, `HasK (ω + 1) 1` would yield a clique of size `ω + 1`,
     closing the induction on `ω`.
-/

-- Step opg-graphs-with-a-forbidden-induced-tree-are-chi-bounded.R1.H2.R1.H1: hypothesis H1 of reduction opg-graphs-with-a-forbidden-induced-tree-are-chi-bounded.R1.H2.R1
-- Credit: @josephabickel

namespace OMA.DoubleStarChiB

open Finset

section Basic

variable {V : Type}

/-- `S` admits a proper vertex coloring with colors `< m`. -/
private def Col (G : SimpleGraph V) (S : Finset V) (m : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ u ∈ S, c u < m) ∧ ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v

/-- Every clique contained in `S` has cardinality at most `ω`. -/
private def CB (G : SimpleGraph V) (S : Finset V) (ω : ℕ) : Prop :=
  ∀ K ⊆ S, (∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v) → K.card ≤ ω

/-- `G` contains no induced symmetric double-star `S(k, k)`. -/
private def NoDS (G : SimpleGraph V) (k : ℕ) : Prop :=
  ¬ ∃ (a b : V) (X Y : Finset V),
      G.Adj a b ∧ b ∉ X ∧ a ∉ Y ∧ X.card = k ∧ Y.card = k ∧
      (∀ x ∈ X, G.Adj a x ∧ ¬ G.Adj b x) ∧
      (∀ y ∈ Y, G.Adj b y ∧ ¬ G.Adj a y) ∧
      (∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ G.Adj x₁ x₂) ∧
      (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ G.Adj y₁ y₂) ∧
      (∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y)

/-- `S` contains an induced complete `r`-partite graph with `r` independent parts of size `t`. -/
private def HasK (G : SimpleGraph V) (S : Finset V) (r t : ℕ) : Prop :=
  ∃ A : Fin r → Finset V,
    (∀ i, A i ⊆ S) ∧
    (∀ i, (A i).card = t) ∧
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    (∀ i, ∀ u ∈ A i, ∀ v ∈ A i, ¬ G.Adj u v) ∧
    (∀ i j, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, G.Adj u v)

private lemma cb_mono {G : SimpleGraph V} {S S' : Finset V} {ω : ℕ}
    (h : CB G S ω) (hsub : S' ⊆ S) : CB G S' ω :=
  fun K hK hcl => h K (hK.trans hsub) hcl

private lemma cb_zero_empty {G : SimpleGraph V} {S : Finset V} (h : CB G S 0) : S = ∅ := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · rfl
  · exfalso
    have hle := h {u} (Finset.singleton_subset_iff.mpr hu) (by
      intro x hx y hy hxy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy
      exact False.elim (hxy rfl))
    simp at hle

private lemma cb_nbr_pred {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {ω : ℕ}
    (hS : CB G S ω) {u : V} (hu : u ∈ S) : CB G (S.filter (G.Adj u)) (ω - 1) := by
  classical
  intro K hK hcl
  have huK : u ∉ K := fun hmem => G.loopless.irrefl u (Finset.mem_filter.mp (hK hmem)).2
  have hsub : insert u K ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxK
    · exact hu
    · exact (Finset.mem_filter.mp (hK hxK)).1
  have hcl' : ∀ x ∈ insert u K, ∀ y ∈ insert u K, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxK <;>
      rcases Finset.mem_insert.mp hy with rfl | hyK
    · exact False.elim (hxy rfl)
    · exact (Finset.mem_filter.mp (hK hyK)).2
    · exact ((Finset.mem_filter.mp (hK hxK)).2).symm
    · exact hcl x hxK y hyK hxy
  have hle := hS (insert u K) hsub hcl'
  rw [Finset.card_insert_of_notMem huK] at hle
  omega

private lemma col_mono {G : SimpleGraph V} {S S' : Finset V} {m : ℕ}
    (h : Col G S m) (hsub : S' ⊆ S) : Col G S' m := by
  rcases h with ⟨c, hlt, hprop⟩
  exact ⟨c, fun u hu => hlt u (hsub hu), fun u hu v hv => hprop u (hsub hu) v (hsub hv)⟩

private lemma col_of_le {G : SimpleGraph V} {S : Finset V} {m n : ℕ}
    (hmn : m ≤ n) (h : Col G S m) : Col G S n := by
  rcases h with ⟨c, hlt, hprop⟩
  exact ⟨c, fun u hu => lt_of_lt_of_le (hlt u hu) hmn, hprop⟩

private lemma col_union {G : SimpleGraph V} [DecidableEq V] {A B : Finset V} {a b : ℕ}
    (hA : Col G A a) (hB : Col G B b) : Col G (A ∪ B) (a + b) := by
  rcases hA with ⟨cA, hAlt, hAp⟩
  rcases hB with ⟨cB, hBlt, hBp⟩
  refine ⟨fun u => if u ∈ A then cA u else a + cB u, ?_, ?_⟩
  · intro u hu
    dsimp only
    by_cases huA : u ∈ A
    · rw [if_pos huA]; exact lt_of_lt_of_le (hAlt u huA) (Nat.le_add_right a b)
    · rw [if_neg huA]
      have huB : u ∈ B := (Finset.mem_union.mp hu).resolve_left huA
      exact Nat.add_lt_add_left (hBlt u huB) a
  · intro u hu v hv huv
    dsimp only
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · rw [if_pos huA, if_pos hvA]; exact hAp u huA v hvA huv
    · rw [if_pos huA, if_neg hvA]
      have := hAlt u huA
      omega
    · rw [if_neg huA, if_pos hvA]
      have := hAlt v hvA
      omega
    · rw [if_neg huA, if_neg hvA]
      have huB : u ∈ B := (Finset.mem_union.mp hu).resolve_left huA
      have hvB : v ∈ B := (Finset.mem_union.mp hv).resolve_left hvA
      have hne := hBp u huB v hvB huv
      omega

private lemma col_card (G : SimpleGraph V) (S : Finset V) : Col G S S.card := by
  classical
  let e : S ≃ Fin S.card := S.equivFin
  refine ⟨fun u => if h : u ∈ S then (e ⟨u, h⟩).val else 0, ?_, ?_⟩
  · intro u hu
    dsimp only
    rw [dif_pos hu]
    exact (e ⟨u, hu⟩).isLt
  · intro u hu v hv huv
    dsimp only
    rw [dif_pos hu, dif_pos hv]
    intro heq
    have hsub : (⟨u, hu⟩ : S) = ⟨v, hv⟩ := e.injective (Fin.ext heq)
    exact huv.ne (congrArg Subtype.val hsub)

private lemma col_biUnion {G : SimpleGraph V} [DecidableEq V] {ι : Type} [DecidableEq ι]
    (Z : Finset ι) (F : ι → Finset V) (c : ℕ) (hF : ∀ z ∈ Z, Col G (F z) c) :
    Col G (Z.biUnion F) (Z.card * c) := by
  induction Z using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact col_union (hF a (Finset.mem_insert_self a s))
      (ih (fun z hz => hF z (Finset.mem_insert_of_mem hz)))

private lemma col_extend_bounded_deg {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {S S' : Finset V} {Q C R : ℕ} (hsub : S' ⊆ S) (hQ : C * R ≤ Q)
    (hS' : ∃ φ' : V → ℕ, (∀ u ∈ S', φ' u < Q) ∧ ∀ u ∈ S', ∀ v ∈ S', G.Adj u v → φ' u ≠ φ' v)
    (hK : Col G (S \ S') C)
    (hdeg : ∀ v ∈ S \ S', (S'.filter (G.Adj v)).card < R) :
    ∃ φ : V → ℕ, (∀ u ∈ S, φ u < Q) ∧ (∀ u ∈ S \ S', φ u < C * R) ∧
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → φ u ≠ φ v := by
  classical
  rcases hS' with ⟨φ', hφ'_lt, hφ'_p⟩
  rcases hK with ⟨ψ, hψ_lt, hψ_p⟩
  have hpick_ex : ∀ v : V, v ∈ S \ S' →
      ∃ j < R, ∀ w ∈ S', G.Adj v w → ψ v * R + j ≠ φ' w := by
    intro v hv
    let P : Finset ℕ := (Finset.range R).image (fun j => ψ v * R + j)
    let bad : Finset ℕ := (S'.filter (G.Adj v)).image φ'
    have hP_card : P.card = R := by
      rw [Finset.card_image_of_injective _ (fun x y hxy => by omega), Finset.card_range]
    have hbad_lt : bad.card < P.card := by
      rw [hP_card]
      exact lt_of_le_of_lt Finset.card_image_le (hdeg v hv)
    have hne : (P \ bad).Nonempty := Finset.nonempty_of_ne_empty (by
      intro hemp
      have hsub' : P ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub'
      omega)
    obtain ⟨col, hcol⟩ := hne
    rw [Finset.mem_sdiff] at hcol
    rcases Finset.mem_image.mp hcol.1 with ⟨j, hj, rfl⟩
    refine ⟨j, Finset.mem_range.mp hj, ?_⟩
    intro w hw hvw heq
    apply hcol.2
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hvw⟩, heq.symm⟩
  let pickJ : V → ℕ := fun v =>
    if hv : v ∈ S \ S' then Classical.choose (hpick_ex v hv) else 0
  have hpickJ_lt : ∀ v (hv : v ∈ S \ S'), pickJ v < R := by
    intro v hv
    dsimp only [pickJ]
    rw [dif_pos hv]
    exact (Classical.choose_spec (hpick_ex v hv)).1
  have hpickJ_av : ∀ v (hv : v ∈ S \ S'), ∀ w ∈ S', G.Adj v w → ψ v * R + pickJ v ≠ φ' w := by
    intro v hv
    dsimp only [pickJ]
    rw [dif_pos hv]
    exact (Classical.choose_spec (hpick_ex v hv)).2
  let φ : V → ℕ := fun v => if v ∈ S' then φ' v else ψ v * R + pickJ v
  have hK_lt : ∀ u ∈ S \ S', φ u < C * R := by
    intro u hu
    have hu' : u ∉ S' := (Finset.mem_sdiff.mp hu).2
    dsimp only [φ]
    rw [if_neg hu']
    have h1 : ψ u + 1 ≤ C := hψ_lt u hu
    have h2 : pickJ u < R := hpickJ_lt u hu
    calc ψ u * R + pickJ u < ψ u * R + R := Nat.add_lt_add_left h2 _
      _ = (ψ u + 1) * R := by ring
      _ ≤ C * R := Nat.mul_le_mul_right R h1
  refine ⟨φ, ?_, hK_lt, ?_⟩
  · intro u hu
    by_cases hu' : u ∈ S'
    · dsimp only [φ]; rw [if_pos hu']; exact hφ'_lt u hu'
    · exact lt_of_lt_of_le (hK_lt u (Finset.mem_sdiff.mpr ⟨hu, hu'⟩)) hQ
  · intro u hu v hv huv
    by_cases hu' : u ∈ S' <;> by_cases hv' : v ∈ S'
    · dsimp only [φ]; rw [if_pos hu', if_pos hv']; exact hφ'_p u hu' v hv' huv
    · dsimp only [φ]; rw [if_pos hu', if_neg hv']
      exact (hpickJ_av v (Finset.mem_sdiff.mpr ⟨hv, hv'⟩) u hu' huv.symm).symm
    · dsimp only [φ]; rw [if_neg hu', if_pos hv']
      exact hpickJ_av u (Finset.mem_sdiff.mpr ⟨hu, hu'⟩) v hv' huv
    · dsimp only [φ]; rw [if_neg hu', if_neg hv']
      have huK : u ∈ S \ S' := Finset.mem_sdiff.mpr ⟨hu, hu'⟩
      have hvK : v ∈ S \ S' := Finset.mem_sdiff.mpr ⟨hv, hv'⟩
      have hψne : ψ u ≠ ψ v := hψ_p u huK v hvK huv
      have hju : pickJ u < R := hpickJ_lt u huK
      have hjv : pickJ v < R := hpickJ_lt v hvK
      intro heq
      have hdiv : (ψ u * R + pickJ u) / R = (ψ v * R + pickJ v) / R := congrArg (· / R) heq
      have hRpos : 0 < R := lt_of_le_of_lt (Nat.zero_le _) hju
      rw [Nat.mul_comm (ψ u) R, Nat.mul_comm (ψ v) R,
          Nat.mul_add_div hRpos, Nat.div_eq_of_lt hju, Nat.add_zero,
          Nat.mul_add_div hRpos, Nat.div_eq_of_lt hjv, Nat.add_zero] at hdiv
      exact hψne hdiv

/-- Finite Erdős–Szekeres Ramsey bound on a vertex subset `A`. -/
private lemma ramsey_finset_card_lt [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (s ω : ℕ) (A : Finset V),
      (¬ ∃ I ⊆ A, I.card = s ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
      (¬ ∃ K ⊆ A, K.card = ω ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v) →
      A.card < (s + ω).choose s := by
  intro s
  induction s with
  | zero =>
    intro ω A hI _
    exact False.elim (hI ⟨∅, Finset.empty_subset A, Finset.card_empty, by simp⟩)
  | succ s ih_s =>
    intro ω
    induction ω with
    | zero =>
      intro A _ hK
      exact False.elim (hK ⟨∅, Finset.empty_subset A, Finset.card_empty, by simp⟩)
    | succ ω ih_ω =>
      intro A hI hK
      by_contra hnot
      have hge : (s + 1 + (ω + 1)).choose (s + 1) ≤ A.card := Nat.le_of_not_lt hnot
      have hpos : 0 < (s + 1 + (ω + 1)).choose (s + 1) := Nat.choose_pos (by omega)
      obtain ⟨x, hxA⟩ := Finset.card_pos.mp (lt_of_lt_of_le hpos hge)
      let B := A.erase x
      have hxB : x ∉ B := Finset.notMem_erase x A
      have hB_sub : B ⊆ A := Finset.erase_subset x A
      have hB_card : B.card = A.card - 1 := Finset.card_erase_of_mem hxA
      let N₁ := B.filter (G.Adj x)
      let N₂ := B.filter (fun y => ¬ G.Adj x y)
      have hpart : N₁.card + N₂.card = B.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext y
          simp only [N₁, N₂, Finset.mem_union, Finset.mem_filter]
          by_cases h : G.Adj x y <;> tauto
        · rw [Finset.disjoint_left]
          intro y hy1 hy2
          exact (Finset.mem_filter.mp hy2).2 (Finset.mem_filter.mp hy1).2
      have h1 : N₁.card < (s + 1 + ω).choose (s + 1) := by
        refine ih_ω N₁ ?_ ?_
        · rintro ⟨I, hIsub, hIc, hIind⟩
          exact hI ⟨I, hIsub.trans ((Finset.filter_subset _ B).trans hB_sub), hIc, hIind⟩
        · rintro ⟨K, hKsub, hKc, hKcl⟩
          have hxK : x ∉ K := fun hm => hxB (Finset.filter_subset _ B (hKsub hm))
          refine hK ⟨insert x K, ?_, ?_, ?_⟩
          · intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hyK
            · exact hxA
            · exact hB_sub (Finset.filter_subset _ B (hKsub hyK))
          · rw [Finset.card_insert_of_notMem hxK, hKc]
          · intro u hu v hv huv
            rcases Finset.mem_insert.mp hu with rfl | huK <;>
              rcases Finset.mem_insert.mp hv with rfl | hvK
            · exact False.elim (huv rfl)
            · exact (Finset.mem_filter.mp (hKsub hvK)).2
            · exact ((Finset.mem_filter.mp (hKsub huK)).2).symm
            · exact hKcl u huK v hvK huv
      have h2 : N₂.card < (s + (ω + 1)).choose s := by
        refine ih_s (ω + 1) N₂ ?_ ?_
        · rintro ⟨I, hIsub, hIc, hIind⟩
          have hxI : x ∉ I := fun hm => hxB (Finset.filter_subset _ B (hIsub hm))
          refine hI ⟨insert x I, ?_, ?_, ?_⟩
          · intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hyI
            · exact hxA
            · exact hB_sub (Finset.filter_subset _ B (hIsub hyI))
          · rw [Finset.card_insert_of_notMem hxI, hIc]
          · intro u hu v hv
            rcases Finset.mem_insert.mp hu with rfl | huI <;>
              rcases Finset.mem_insert.mp hv with rfl | hvI
            · exact G.loopless.irrefl _
            · exact (Finset.mem_filter.mp (hIsub hvI)).2
            · exact fun hadj => (Finset.mem_filter.mp (hIsub huI)).2 hadj.symm
            · exact hIind u huI v hvI
        · rintro ⟨K, hKsub, hKc, hKcl⟩
          exact hK ⟨K, hKsub.trans ((Finset.filter_subset _ B).trans hB_sub), hKc, hKcl⟩
      have hpas : (s + 1 + (ω + 1)).choose (s + 1) =
          (s + (ω + 1)).choose s + (s + 1 + ω).choose (s + 1) := by
        have hEq : s + 1 + (ω + 1) = (s + (ω + 1)) + 1 := by omega
        have hEq2 : s + 1 + ω = s + (ω + 1) := by omega
        rw [hEq, Nat.choose_succ_succ, hEq2]
      omega

/-- Asymmetric bipartite Ramsey lemma by induction on `a + b`. -/
private lemma bipartite_ramsey [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k t : ℕ) :
    ∀ (n a b : ℕ), a + b = n →
      ∀ (A B : Finset V), a + b ≤ A.card → 2 ^ (a + b) * (k + t) ≤ B.card →
        (∃ X ⊆ A, ∃ Y ⊆ B, X.card = a ∧ Y.card = k ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) ∨
        (∃ X ⊆ A, ∃ Y ⊆ B, X.card = b ∧ Y.card = t ∧ ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) := by
  intro n
  induction n with
  | zero =>
    intro a b hab A B _ hB
    have ha : a = 0 := by omega
    subst ha
    have hkB : k ≤ B.card := by
      have : 1 * (k + t) ≤ B.card := by simpa [hab] using hB
      omega
    obtain ⟨Y, hYB, hYc⟩ := Finset.exists_subset_card_eq hkB
    exact Or.inl ⟨∅, Finset.empty_subset A, Y, hYB, rfl, hYc, by simp⟩
  | succ n ih =>
    intro a b hab A B hA hB
    cases a with
    | zero =>
      have hkB : k ≤ B.card := by
        have h1 : 1 ≤ 2 ^ (0 + b) := Nat.one_le_two_pow
        nlinarith
      obtain ⟨Y, hYB, hYc⟩ := Finset.exists_subset_card_eq hkB
      exact Or.inl ⟨∅, Finset.empty_subset A, Y, hYB, rfl, hYc, by simp⟩
    | succ a =>
      cases b with
      | zero =>
        have htB : t ≤ B.card := by
          have h1 : 1 ≤ 2 ^ (a + 1 + 0) := Nat.one_le_two_pow
          nlinarith
        obtain ⟨Y, hYB, hYc⟩ := Finset.exists_subset_card_eq htB
        exact Or.inr ⟨∅, Finset.empty_subset A, Y, hYB, rfl, hYc, by simp⟩
      | succ b =>
        have hApos : 0 < A.card := by omega
        obtain ⟨x, hxA⟩ := Finset.card_pos.mp hApos
        let A' := A.erase x
        have hxA' : x ∉ A' := Finset.notMem_erase x A
        have hA'_sub : A' ⊆ A := Finset.erase_subset x A
        have hA'_card : A'.card = A.card - 1 := Finset.card_erase_of_mem hxA
        let B₀ := B.filter (fun y => ¬ G.Adj x y)
        let B₁ := B.filter (fun y => G.Adj x y)
        have hBpart : B₀.card + B₁.card = B.card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1
            ext y
            simp only [B₀, B₁, Finset.mem_union, Finset.mem_filter]
            by_cases h : G.Adj x y <;> tauto
          · rw [Finset.disjoint_left]
            intro y hy0 hy1
            exact (Finset.mem_filter.mp hy0).2 (Finset.mem_filter.mp hy1).2
        have hpow : 2 ^ (a + 1 + (b + 1)) * (k + t) = 2 * (2 ^ n * (k + t)) := by
          have h1 : a + 1 + (b + 1) = n + 1 := hab
          rw [h1, pow_succ]
          ring
        by_cases h0 : 2 ^ n * (k + t) ≤ B₀.card
        · have hrec := ih a (b + 1) (by omega) A' B₀ (by omega) (by
            have : a + (b + 1) = n := by omega
            rw [this]; exact h0)
          rcases hrec with ⟨X, hXA', Y, hYB₀, hXc, hYc, hno⟩ | ⟨X, hXA', Y, hYB₀, hXc, hYc, hyes⟩
          · refine Or.inl ⟨insert x X, ?_, Y, hYB₀.trans (Finset.filter_subset _ B), ?_, hYc, ?_⟩
            · intro u hu
              rcases Finset.mem_insert.mp hu with rfl | huX
              · exact hxA
              · exact hA'_sub (hXA' huX)
            · rw [Finset.card_insert_of_notMem (fun hm => hxA' (hXA' hm)), hXc]
            · intro u hu y hy
              rcases Finset.mem_insert.mp hu with rfl | huX
              · exact (Finset.mem_filter.mp (hYB₀ hy)).2
              · exact hno u huX y hy
          · exact Or.inr ⟨X, hXA'.trans hA'_sub, Y, hYB₀.trans (Finset.filter_subset _ B), hXc, hYc, hyes⟩
        · have h1 : 2 ^ n * (k + t) ≤ B₁.card := by omega
          have hrec := ih (a + 1) b (by omega) A' B₁ (by omega) (by
            have : a + 1 + b = n := by omega
            rw [this]; exact h1)
          rcases hrec with ⟨X, hXA', Y, hYB₁, hXc, hYc, hno⟩ | ⟨X, hXA', Y, hYB₁, hXc, hYc, hyes⟩
          · exact Or.inl ⟨X, hXA'.trans hA'_sub, Y, hYB₁.trans (Finset.filter_subset _ B), hXc, hYc, hno⟩
          · refine Or.inr ⟨insert x X, ?_, Y, hYB₁.trans (Finset.filter_subset _ B), ?_, hYc, ?_⟩
            · intro u hu
              rcases Finset.mem_insert.mp hu with rfl | huX
              · exact hxA
              · exact hA'_sub (hXA' huX)
            · rw [Finset.card_insert_of_notMem (fun hm => hxA' (hXA' hm)), hXc]
            · intro u hu y hy
              rcases Finset.mem_insert.mp hu with rfl | huX
              · exact (Finset.mem_filter.mp (hYB₁ hy)).2
              · exact hyes u huX y hy

/-- Base case `r = 2`: `S(k, k)`-free and `K(2, t)`-free graphs with `CB G S ω` are
`(c * R + 1)`-colorable where `c` bounds the chromatic number of `CB (ω - 1)` subsets. -/
private lemma col_noK2 [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k ω t c : ℕ} (hω : 1 ≤ ω) (hDS : NoDS G k)
    (ihω : ∀ S' : Finset V, CB G S' (ω - 1) → Col G S' c) :
    ∀ S : Finset V, CB G S ω → ¬ HasK G S 2 t →
      Col G S (c * ((2 ^ (k + t) * (k + t) + ω).choose (2 ^ (k + t) * (k + t))) + 1) := by
  let M := 2 ^ (k + t) * (k + t)
  let R := (M + ω).choose M
  intro S
  induction S using Finset.strongInduction with
  | H S ihS =>
    intro hCB hnoK2
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨fun _ => 0, by simp, by simp⟩
    obtain ⟨a, haS, hamax⟩ := Finset.exists_max_image S (fun u => (S.filter (G.Adj u)).card) hSne
    let Na := S.filter (G.Adj a)
    let S1 := S.erase a
    let S' := S \ insert a Na
    have hS'_sub_S1 : S' ⊆ S1 := by
      intro u hu
      rw [Finset.mem_sdiff, Finset.mem_insert] at hu
      exact Finset.mem_erase.mpr ⟨fun h => hu.2 (Or.inl h), hu.1⟩
    have hS'_ssub : S' ⊂ S := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.sdiff_subset, ?_⟩
      intro heq
      have : a ∈ S' := heq.symm ▸ haS
      exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_self a Na)
    have hS1_sdiff : S1 \ S' = Na := by
      ext u
      simp only [S1, S', Na, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_filter]
      constructor
      · rintro ⟨⟨hne, huS⟩, hnot⟩
        by_contra hnotadj
        exact hnot ⟨huS, fun h => h.elim hne (fun h' => hnotadj h')⟩
      · rintro ⟨huS, hadj⟩
        refine ⟨⟨hadj.ne', huS⟩, ?_⟩
        rintro ⟨_, hnot⟩
        exact hnot (Or.inr ⟨huS, hadj⟩)
    have hdeg_b : ∀ b ∈ Na, (S'.filter (G.Adj b)).card < R := by
      intro b hbNa
      have hbS : b ∈ S := (Finset.mem_filter.mp hbNa).1
      have hab : G.Adj a b := (Finset.mem_filter.mp hbNa).2
      let Nb := S.filter (G.Adj b)
      let B := S'.filter (G.Adj b)
      let A := (Na \ insert b Nb)
      have hB_eq : B = Nb \ insert a Na := by
        ext u
        simp only [B, S', Nb, Na, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert]
        tauto
      have hcard_le : B.card ≤ A.card := by
        have hba : Nb.card ≤ Na.card := hamax b hbS
        have hNa_split : Na.card = (Na ∩ insert b Nb).card + A.card := by
          rw [← Finset.card_inter_add_card_sdiff Na (insert b Nb)]
        have hNb_split : Nb.card = (Nb ∩ insert a Na).card + B.card := by
          rw [hB_eq, ← Finset.card_inter_add_card_sdiff Nb (insert a Na)]
        have hsame : (Na ∩ insert b Nb).card = (Nb ∩ insert a Na).card := by
          have h1 : Na ∩ insert b Nb = insert b (Na ∩ Nb) := by
            ext u
            simp only [Finset.mem_inter, Finset.mem_insert, Na, Nb, Finset.mem_filter]
            constructor
            · rintro ⟨⟨huS, hau⟩, rfl | ⟨_, hbu⟩⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨⟨huS, hau⟩, ⟨huS, hbu⟩⟩
            · rintro (rfl | ⟨⟨huS, hau⟩, ⟨_, hbu⟩⟩)
              · exact ⟨⟨hbS, hab⟩, Or.inl rfl⟩
              · exact ⟨⟨huS, hau⟩, Or.inr ⟨huS, hbu⟩⟩
          have h2 : Nb ∩ insert a Na = insert a (Na ∩ Nb) := by
            ext u
            simp only [Finset.mem_inter, Finset.mem_insert, Na, Nb, Finset.mem_filter]
            constructor
            · rintro ⟨⟨huS, hbu⟩, rfl | ⟨_, hau⟩⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨⟨huS, hau⟩, ⟨huS, hbu⟩⟩
            · rintro (rfl | ⟨⟨huS, hau⟩, ⟨_, hbu⟩⟩)
              · exact ⟨⟨haS, hab.symm⟩, Or.inl rfl⟩
              · exact ⟨⟨huS, hbu⟩, Or.inr ⟨huS, hau⟩⟩
          have hbNot : b ∉ Na ∩ Nb := fun hm =>
            G.loopless.irrefl b (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
          have haNot : a ∉ Na ∩ Nb := fun hm =>
            G.loopless.irrefl a (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2
          rw [h1, h2, Finset.card_insert_of_notMem hbNot, Finset.card_insert_of_notMem haNot]
        omega
      by_contra hnot
      have hBge : R ≤ B.card := Nat.le_of_not_lt hnot
      have hAge : R ≤ A.card := le_trans hBge hcard_le
      have hA_noK : ¬ ∃ K ⊆ A, K.card = ω ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v := by
        rintro ⟨K, hKA, hKc, hKcl⟩
        have hle := cb_nbr_pred hCB haS K (hKA.trans Finset.sdiff_subset) hKcl
        omega
      have hB_noK : ¬ ∃ K ⊆ B, K.card = ω ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v := by
        rintro ⟨K, hKB, hKc, hKcl⟩
        have hBsubNb : B ⊆ Nb := by rw [hB_eq]; exact Finset.sdiff_subset
        have hle := cb_nbr_pred hCB hbS K (hKB.trans hBsubNb) hKcl
        omega
      have hA_ind : ∃ A₀ ⊆ A, A₀.card = M ∧ ∀ u ∈ A₀, ∀ v ∈ A₀, ¬ G.Adj u v := by
        by_contra hno
        have hlt := ramsey_finset_card_lt G M ω A hno hA_noK
        omega
      have hB_ind : ∃ B₀ ⊆ B, B₀.card = M ∧ ∀ u ∈ B₀, ∀ v ∈ B₀, ¬ G.Adj u v := by
        by_contra hno
        have hlt := ramsey_finset_card_lt G M ω B hno hB_noK
        omega
      rcases hA_ind with ⟨A₀, hA₀A, hA₀c, hA₀i⟩
      rcases hB_ind with ⟨B₀, hB₀B, hB₀c, hB₀i⟩
      have hMle : k + t ≤ M := by
        have h1 : 1 ≤ 2 ^ (k + t) := Nat.one_le_two_pow
        dsimp only [M]
        nlinarith
      have hbip := bipartite_ramsey G k t (k + t) k t rfl A₀ B₀ (by omega) (by rw [hB₀c])
      rcases hbip with ⟨X, hXA₀, Y, hYB₀, hXc, hYc, hno⟩ | ⟨X, hXA₀, Y, hYB₀, hXc, hYc, hyes⟩
      · apply hDS
        refine ⟨a, b, X, Y, hab, ?_, ?_, hXc, hYc, ?_, ?_, ?_, ?_, hno⟩
        · intro hbX
          exact (Finset.mem_sdiff.mp (hA₀A (hXA₀ hbX))).2 (Finset.mem_insert_self b Nb)
        · intro haY
          have haB : a ∈ B := hB₀B (hYB₀ haY)
          rw [hB_eq] at haB
          exact (Finset.mem_sdiff.mp haB).2 (Finset.mem_insert_self a Na)
        · intro x hx
          have hxA := hA₀A (hXA₀ hx)
          rw [Finset.mem_sdiff, Finset.mem_insert] at hxA
          refine ⟨(Finset.mem_filter.mp hxA.1).2, ?_⟩
          intro hbx
          exact hxA.2 (Or.inr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxA.1).1, hbx⟩))
        · intro y hy
          have hyB := hB₀B (hYB₀ hy)
          rw [hB_eq, Finset.mem_sdiff, Finset.mem_insert] at hyB
          refine ⟨(Finset.mem_filter.mp hyB.1).2, ?_⟩
          intro hay
          exact hyB.2 (Or.inr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyB.1).1, hay⟩))
        · intro x₁ hx₁ x₂ hx₂; exact hA₀i x₁ (hXA₀ hx₁) x₂ (hXA₀ hx₂)
        · intro y₁ hy₁ y₂ hy₂; exact hB₀i y₁ (hYB₀ hy₁) y₂ (hYB₀ hy₂)
      · apply hnoK2
        let parts : Fin 2 → Finset V := ![X, Y]
        have hXsubS : X ⊆ S := hXA₀.trans (hA₀A.trans (Finset.sdiff_subset.trans (Finset.filter_subset _ S)))
        have hYsubS : Y ⊆ S := hYB₀.trans (hB₀B.trans ((Finset.filter_subset _ S').trans Finset.sdiff_subset))
        have hdisjXY : Disjoint X Y := by
          rw [Finset.disjoint_left]
          intro u huX huY
          have huA := (Finset.mem_sdiff.mp (hA₀A (hXA₀ huX))).1
          have huB := hB₀B (hYB₀ huY)
          rw [hB_eq] at huB
          exact (Finset.mem_sdiff.mp huB).2 (Finset.mem_insert_of_mem huA)
        refine ⟨parts, ?_, ?_, ?_, ?_, ?_⟩
        · intro i; fin_cases i
          · exact hXsubS
          · exact hYsubS
        · intro i; fin_cases i
          · exact hXc
          · exact hYc
        · intro i j hij; fin_cases i <;> fin_cases j
          · exact False.elim (hij rfl)
          · exact hdisjXY
          · exact hdisjXY.symm
          · exact False.elim (hij rfl)
        · intro i; fin_cases i
          · intro u hu v hv; exact hA₀i u (hXA₀ hu) v (hXA₀ hv)
          · intro u hu v hv; exact hB₀i u (hYB₀ hu) v (hYB₀ hv)
        · intro i j hij; fin_cases i <;> fin_cases j
          · exact False.elim (hij rfl)
          · intro u hu v hv; exact hyes u hu v hv
          · intro u hu v hv; exact (hyes v hv u hu).symm
          · exact False.elim (hij rfl)
    have hnoK2' : ¬ HasK G S' 2 t := by
      rintro ⟨A, hAsub, hAc, hAd, hAi, hAe⟩
      exact hnoK2 ⟨A, fun i => (hAsub i).trans Finset.sdiff_subset, hAc, hAd, hAi, hAe⟩
    have hColS' : Col G S' (c * R + 1) :=
      ihS S' hS'_ssub (cb_mono hCB Finset.sdiff_subset) hnoK2'
    have hColNa : Col G (S1 \ S') c := by
      rw [hS1_sdiff]
      exact ihω Na (cb_nbr_pred hCB haS)
    have hdeg' : ∀ v ∈ S1 \ S', (S'.filter (G.Adj v)).card < R := by
      rw [hS1_sdiff]; exact hdeg_b
    obtain ⟨φ, hφ_lt, hφ_Klt, hφ_p⟩ :=
      col_extend_bounded_deg hS'_sub_S1 (Nat.le_succ (c * R)) hColS' hColNa hdeg'
    refine ⟨fun u => if u = a then c * R else φ u, ?_, ?_⟩
    · intro u hu
      dsimp only
      by_cases hua : u = a
      · rw [if_pos hua]; exact Nat.lt_succ_self (c * R)
      · rw [if_neg hua]; exact hφ_lt u (Finset.mem_erase.mpr ⟨hua, hu⟩)
    · intro u hu v hv huv
      dsimp only
      by_cases hua : u = a <;> by_cases hva : v = a
      · subst hua hva; exact False.elim (G.loopless.irrefl _ huv)
      · subst hua
        rw [if_pos rfl, if_neg hva]
        have hvNa : v ∈ S1 \ S' := by
          rw [hS1_sdiff]; exact Finset.mem_filter.mpr ⟨hv, huv⟩
        have := hφ_Klt v hvNa
        omega
      · subst hva
        rw [if_neg hua, if_pos rfl]
        have huNa : u ∈ S1 \ S' := by
          rw [hS1_sdiff]; exact Finset.mem_filter.mpr ⟨hu, huv.symm⟩
        have := hφ_Klt u huNa
        omega
      · rw [if_neg hua, if_neg hva]
        exact hφ_p u (Finset.mem_erase.mpr ⟨hua, hu⟩) v (Finset.mem_erase.mpr ⟨hva, hv⟩) huv

/-- Explicit color bound `B k ω c r t` for `S(k, k)`-free, `K(r, t)`-free graphs with `CB ω`. -/
private def B (k ω c : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | 2, t => c * ((2 ^ (k + t) * (k + t) + ω).choose (2 ^ (k + t) * (k + t))) + 1
  | r + 3, t =>
      let s := max (t * k) (2 * k)
      let RF := (t + (ω + 1)).choose t
      let Rk := (k + ω).choose k
      let Cr := (r + 2) + RF + ((r + 2) * s) * c + RF * c
      max (B k ω c (r + 2) s) (Cr * Rk)

/-- Helper: if `m` has `k` independent neighbors `Y` non-adjacent to `v` and `U`,
and `v ~ m` while `U` has no neighbors of `m` or `Y`, then `|N(v) ∩ U| < (k + ω).choose k`. -/
private lemma nbr_in_U_card_lt [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k ω : ℕ} {S U Y : Finset V} {v m : V}
    (hω : 1 ≤ ω) (hDS : NoDS G k) (hCB : CB G S ω) (hvS : v ∈ S)
    (hUS : U ⊆ S) (hvm : G.Adj v m) (hmY : ∀ y ∈ Y, G.Adj m y)
    (hvY : ∀ y ∈ Y, ¬ G.Adj v y) (hYc : Y.card = k)
    (hYi : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ G.Adj y₁ y₂)
    (hUm : ∀ u ∈ U, ¬ G.Adj u m) (hUY : ∀ u ∈ U, ∀ y ∈ Y, ¬ G.Adj u y)
    (hmU : m ∉ U) (hvY_not : v ∉ Y) :
    (U.filter (G.Adj v)).card < (k + ω).choose k := by
  let Xall := U.filter (G.Adj v)
  have hXall_sub : Xall ⊆ S.filter (G.Adj v) := by
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hUS hu.1, hu.2⟩
  have hnoK : ¬ ∃ K ⊆ Xall, K.card = ω ∧ ∀ u ∈ K, ∀ w ∈ K, u ≠ w → G.Adj u w := by
    rintro ⟨K, hK, hKc, hKcl⟩
    have hle := cb_nbr_pred hCB hvS K (hK.trans hXall_sub) hKcl
    omega
  refine ramsey_finset_card_lt G k ω Xall ?_ hnoK
  rintro ⟨X, hXsub, hXc, hXi⟩
  apply hDS
  refine ⟨v, m, X, Y, hvm, ?_, hvY_not, hXc, hYc, ?_, ?_, hXi, hYi, ?_⟩
  · intro hmX
    exact hmU (Finset.mem_filter.mp (hXsub hmX)).1
  · intro x hx
    have hxF := Finset.mem_filter.mp (hXsub hx)
    exact ⟨hxF.2, fun hmx => hUm x hxF.1 hmx.symm⟩
  · intro y hy
    exact ⟨hmY y hy, hvY y hy⟩
  · intro x hx y hy
    exact hUY x (Finset.mem_filter.mp (hXsub hx)).1 y hy

/-- Forward induction on `r ≥ 2`: `S(k, k)`-free and `K(r, t)`-free graphs have
`Col G S (B k ω c r t)`. -/
private lemma col_noKr [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k ω c : ℕ} (hk : 1 ≤ k) (hω : 1 ≤ ω) (hDS : NoDS G k)
    (ihω : ∀ S' : Finset V, CB G S' (ω - 1) → Col G S' c) :
    ∀ (r0 : ℕ), ∀ (t : ℕ), 1 ≤ t → ∀ S : Finset V,
      CB G S ω → ¬ HasK G S (r0 + 2) t → Col G S (B k ω c (r0 + 2) t) := by
  intro r0
  induction r0 with
  | zero =>
    intro t _ S hCB hno
    simpa [B] using col_noK2 G hω hDS ihω S hCB hno
  | succ r0 ih_r =>
    intro t ht S
    induction S using Finset.strongInduction with
    | H S ihS =>
      intro hCB hnoK
      let r := r0 + 2
      let s := max (t * k) (2 * k)
      let RF := (t + (ω + 1)).choose t
      let Rk := (k + ω).choose k
      let Cr := r + RF + (r * s) * c + RF * c
      let Q := max (B k ω c r s) (Cr * Rk)
      have hB_eq : B k ω c (r0 + 1 + 2) t = Q := by
        have hEq : r0 + 1 + 2 = r0 + 3 := by omega
        rw [hEq]
        rfl
      rw [hB_eq]
      have hs_ge_tk : t * k ≤ s := le_max_left _ _
      have hs_ge_2k : 2 * k ≤ s := le_max_right _ _
      have hs_pos : 1 ≤ s := by omega
      by_cases hHas : HasK G S r s
      · rcases hHas with ⟨A, hAsub, hAc, hAdisj, hAind, hAadj⟩
        let M : Finset V := Finset.univ.biUnion A
        have hMsub : M ⊆ S := by
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
          exact hAsub i hxi
        have hMcard : M.card = r * s := by
          rw [Finset.card_biUnion (fun i _ j _ hij => hAdisj i j hij)]
          simp [hAc, r]
        let F : Finset V :=
          (S \ M).filter (fun v => ∀ i : Fin r, ((A i).filter (fun m => ¬ G.Adj v m)).card < k)
        let U : Finset V := (S \ M).filter (fun v => ∀ m ∈ M, ¬ G.Adj v m)
        let W : Finset V := (S \ M) \ (F ∪ U)
        let NFU : Finset V := U.filter (fun v => ∃ f ∈ F, G.Adj f v)
        let U' : Finset V := U \ NFU
        have hU'_sub_U : U' ⊆ U := Finset.sdiff_subset
        have hU_sub_S : U ⊆ S := (Finset.filter_subset _ _).trans Finset.sdiff_subset
        have hU'_sub_S : U' ⊆ S := hU'_sub_U.trans hU_sub_S
        have hF_sub_S : F ⊆ S := (Finset.filter_subset _ _).trans Finset.sdiff_subset
        have hM_ne : M.Nonempty := by
          have hA0ne : (A ⟨0, by omega⟩).Nonempty := Finset.card_pos.mp (by rw [hAc]; omega)
          obtain ⟨m0, hm0⟩ := hA0ne
          exact ⟨m0, Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hm0⟩⟩
        have hU'_ssub : U' ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hU'_sub_S, ?_⟩
          intro heq
          obtain ⟨m0, hm0⟩ := hM_ne
          have hm0U' : m0 ∈ U' := heq.symm ▸ hMsub hm0
          have hm0U : m0 ∈ U := hU'_sub_U hm0U'
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm0U).1).2 hm0
        have hF_lt : F.card < RF := by
          have hF_noK : ¬ ∃ K ⊆ F, K.card = ω + 1 ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v := by
            rintro ⟨K, hKF, hKc, hKcl⟩
            have hle := hCB K (hKF.trans hF_sub_S) hKcl
            omega
          refine ramsey_finset_card_lt G t (ω + 1) F ?_ hF_noK
          rintro ⟨I, hIF, hIc, hIind⟩
          have hgood_card : ∀ i : Fin r, t ≤ ((A i).filter (fun m => ∀ v ∈ I, G.Adj v m)).card := by
            intro i
            let bad := I.biUnion (fun v => (A i).filter (fun m => ¬ G.Adj v m))
            have hbad_le : bad.card ≤ I.card * (k - 1) := by
              calc bad.card ≤ ∑ v ∈ I, ((A i).filter (fun m => ¬ G.Adj v m)).card :=
                    Finset.card_biUnion_le
                _ ≤ ∑ _v ∈ I, (k - 1) := by
                    refine Finset.sum_le_sum (fun v hv => ?_)
                    have hvF := (Finset.mem_filter.mp (hIF hv)).2 i
                    omega
                _ = I.card * (k - 1) := by simp
            have hsub_union : A i ⊆ ((A i).filter (fun m => ∀ v ∈ I, G.Adj v m)) ∪ bad := by
              intro m hm
              by_cases hall : ∀ v ∈ I, G.Adj v m
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hall⟩)
              · push Not at hall
                rcases hall with ⟨v, hvI, hnv⟩
                exact Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨v, hvI, Finset.mem_filter.mpr ⟨hm, hnv⟩⟩)
            have hle_sum : (A i).card ≤
                ((A i).filter (fun m => ∀ v ∈ I, G.Adj v m)).card + bad.card :=
              le_trans (Finset.card_le_card hsub_union) (Finset.card_union_le _ _)
            have hAc_i : (A i).card = s := hAc i
            have htk_eq : t * (k - 1) + t = t * k := by
              calc t * (k - 1) + t = t * (k - 1 + 1) := by ring
                _ = t * k := by rw [Nat.sub_add_cancel hk]
            rw [hIc] at hbad_le
            omega
          have hpick : ∀ i : Fin r,
              ∃ B' ⊆ (A i).filter (fun m => ∀ v ∈ I, G.Adj v m), B'.card = t :=
            fun i => Finset.exists_subset_card_eq (hgood_card i)
          let A' : Fin (r0 + 1 + 2) → Finset V := fun j =>
            if hj : j.val < r then Classical.choose (hpick ⟨j.val, hj⟩) else I
          have hA'_sub_A : ∀ (j : Fin (r0 + 1 + 2)) (hj : j.val < r),
              A' j ⊆ (A ⟨j.val, hj⟩).filter (fun m => ∀ v ∈ I, G.Adj v m) := by
            intro j hj
            dsimp only [A']
            rw [dif_pos hj]
            exact (Classical.choose_spec (hpick ⟨j.val, hj⟩)).1
          have hA'_card_lt : ∀ (j : Fin (r0 + 1 + 2)) (hj : j.val < r), (A' j).card = t := by
            intro j hj
            dsimp only [A']
            rw [dif_pos hj]
            exact (Classical.choose_spec (hpick ⟨j.val, hj⟩)).2
          apply hnoK
          refine ⟨A', ?_, ?_, ?_, ?_, ?_⟩
          · intro j
            by_cases hj : j.val < r
            · exact (hA'_sub_A j hj).trans ((Finset.filter_subset _ _).trans (hAsub ⟨j.val, hj⟩))
            · dsimp only [A']; rw [dif_neg hj]; exact hIF.trans hF_sub_S
          · intro j
            by_cases hj : j.val < r
            · exact hA'_card_lt j hj
            · dsimp only [A']; rw [dif_neg hj]; exact hIc
          · intro i j hij
            by_cases hi : i.val < r <;> by_cases hj : j.val < r
            · have hne : (⟨i.val, hi⟩ : Fin r) ≠ ⟨j.val, hj⟩ := by
                intro h; apply hij; exact Fin.ext (congrArg (fun x : Fin r => x.val) h)
              exact (hAdisj _ _ hne).mono
                ((hA'_sub_A i hi).trans (Finset.filter_subset _ _))
                ((hA'_sub_A j hj).trans (Finset.filter_subset _ _))
            · dsimp only [A']; rw [dif_neg hj]
              rw [Finset.disjoint_left]
              intro u hu1 hu2
              have huM : u ∈ M := Finset.mem_biUnion.mpr
                ⟨⟨i.val, hi⟩, Finset.mem_univ _, (Finset.mem_filter.mp (hA'_sub_A i hi hu1)).1⟩
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hIF hu2)).1).2 huM
            · dsimp only [A']; rw [dif_neg hi]
              rw [Finset.disjoint_left]
              intro u hu1 hu2
              have huM : u ∈ M := Finset.mem_biUnion.mpr
                ⟨⟨j.val, hj⟩, Finset.mem_univ _, (Finset.mem_filter.mp (hA'_sub_A j hj hu2)).1⟩
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hIF hu1)).1).2 huM
            · exfalso
              have hi_eq : i.val = r := by omega
              have hj_eq : j.val = r := by omega
              exact hij (Fin.ext (hi_eq.trans hj_eq.symm))
          · intro i
            by_cases hi : i.val < r
            · intro u hu v hv
              exact hAind ⟨i.val, hi⟩ u (Finset.mem_filter.mp (hA'_sub_A i hi hu)).1
                v (Finset.mem_filter.mp (hA'_sub_A i hi hv)).1
            · dsimp only [A']; rw [dif_neg hi]; exact hIind
          · intro i j hij u hu v hv
            by_cases hi : i.val < r <;> by_cases hj : j.val < r
            · have hne : (⟨i.val, hi⟩ : Fin r) ≠ ⟨j.val, hj⟩ := by
                intro h; apply hij; exact Fin.ext (congrArg (fun x : Fin r => x.val) h)
              exact hAadj _ _ hne u (Finset.mem_filter.mp (hA'_sub_A i hi hu)).1
                v (Finset.mem_filter.mp (hA'_sub_A j hj hv)).1
            · dsimp only [A'] at hv; rw [dif_neg hj] at hv
              exact ((Finset.mem_filter.mp (hA'_sub_A i hi hu)).2 v hv).symm
            · dsimp only [A'] at hu; rw [dif_neg hi] at hu
              exact (Finset.mem_filter.mp (hA'_sub_A j hj hv)).2 u hu
            · exfalso
              have hi_eq : i.val = r := by omega
              have hj_eq : j.val = r := by omega
              exact hij (Fin.ext (hi_eq.trans hj_eq.symm))
        have hK'_sub : S \ U' ⊆ M ∪ F ∪ W ∪ NFU := by
          intro v hv
          rw [Finset.mem_sdiff] at hv
          by_cases hvM : v ∈ M
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvM))
          · by_cases hvF : v ∈ F
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hvF))
            · by_cases hvU : v ∈ U
              · have hvNFU : v ∈ NFU := by
                  by_contra hnot
                  exact hv.2 (Finset.mem_sdiff.mpr ⟨hvU, hnot⟩)
                exact Finset.mem_union_right _ hvNFU
              · have hvW : v ∈ W := Finset.mem_sdiff.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨hv.1, hvM⟩, fun h => (Finset.mem_union.mp h).elim hvF hvU⟩
                exact Finset.mem_union_left _ (Finset.mem_union_right _ hvW)
        have hColM : Col G M r := by
          refine ⟨fun u => if h : ∃ i : Fin r, u ∈ A i then (Classical.choose h).val else 0, ?_, ?_⟩
          · intro u hu
            have hex : ∃ i : Fin r, u ∈ A i := by
              rcases Finset.mem_biUnion.mp hu with ⟨i, _, hiu⟩
              exact ⟨i, hiu⟩
            dsimp only
            rw [dif_pos hex]
            exact (Classical.choose hex).isLt
          · intro u hu v hv huv
            have hexu : ∃ i : Fin r, u ∈ A i := by
              rcases Finset.mem_biUnion.mp hu with ⟨i, _, hiu⟩
              exact ⟨i, hiu⟩
            have hexv : ∃ i : Fin r, v ∈ A i := by
              rcases Finset.mem_biUnion.mp hv with ⟨i, _, hiv⟩
              exact ⟨i, hiv⟩
            dsimp only
            rw [dif_pos hexu, dif_pos hexv]
            intro heq
            have hi : Classical.choose hexu = Classical.choose hexv := Fin.ext heq
            have huA : u ∈ A (Classical.choose hexu) := Classical.choose_spec hexu
            have hvA : v ∈ A (Classical.choose hexu) := hi ▸ Classical.choose_spec hexv
            exact hAind _ u huA v hvA huv
        have hColF : Col G F RF := col_of_le (le_of_lt hF_lt) (col_card G F)
        have hW_sub_bi : W ⊆ M.biUnion (fun m => S.filter (G.Adj m)) := by
          intro v hv
          have hvSM : v ∈ S \ M := (Finset.mem_sdiff.mp hv).1
          have hvNotU : v ∉ U := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ h)
          have hexm : ∃ m ∈ M, G.Adj v m := by
            by_contra hno
            push Not at hno
            exact hvNotU (Finset.mem_filter.mpr ⟨hvSM, hno⟩)
          rcases hexm with ⟨m, hmM, hvm⟩
          exact Finset.mem_biUnion.mpr ⟨m, hmM, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvSM).1, hvm.symm⟩⟩
        have hColW : Col G W ((r * s) * c) := by
          rw [← hMcard]
          exact col_mono (col_biUnion M (fun m => S.filter (G.Adj m)) c
            (fun m hm => ihω _ (cb_nbr_pred hCB (hMsub hm)))) hW_sub_bi
        have hNFU_sub_bi : NFU ⊆ F.biUnion (fun f => S.filter (G.Adj f)) := by
          intro v hv
          have hvU : v ∈ U := (Finset.mem_filter.mp hv).1
          rcases (Finset.mem_filter.mp hv).2 with ⟨f, hfF, hfv⟩
          exact Finset.mem_biUnion.mpr ⟨f, hfF, Finset.mem_filter.mpr ⟨hU_sub_S hvU, hfv⟩⟩
        have hColNFU : Col G NFU (RF * c) := by
          exact col_of_le (Nat.mul_le_mul_right c (le_of_lt hF_lt))
            (col_mono (col_biUnion F (fun f => S.filter (G.Adj f)) c
              (fun f hf => ihω _ (cb_nbr_pred hCB (hF_sub_S hf)))) hNFU_sub_bi)
        have hColK' : Col G (S \ U') Cr :=
          col_mono (col_union (col_union (col_union hColM hColF) hColW) hColNFU) hK'_sub
        have hRk_pos : 0 < Rk := Nat.choose_pos (by omega)
        have hdegU' : ∀ v ∈ S \ U', (U'.filter (G.Adj v)).card < Rk := by
          intro v hv
          have hvS : v ∈ S := (Finset.mem_sdiff.mp hv).1
          have hvM_or := hK'_sub hv
          rcases Finset.mem_union.mp hvM_or with hvMFW | hvNFU
          · rcases Finset.mem_union.mp hvMFW with hvMF | hvW
            · rcases Finset.mem_union.mp hvMF with hvM | hvF
              · have hemp : U'.filter (G.Adj v) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro u hu hadj
                  exact (Finset.mem_filter.mp (hU'_sub_U hu)).2 v hvM hadj.symm
                rw [hemp, Finset.card_empty]; exact hRk_pos
              · have hemp : U'.filter (G.Adj v) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro u hu hadj
                  have huU := hU'_sub_U hu
                  exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨huU, ⟨v, hvF, hadj⟩⟩)
                rw [hemp, Finset.card_empty]; exact hRk_pos
            · have hvSM : v ∈ S \ M := (Finset.mem_sdiff.mp hvW).1
              have hvNotF : v ∉ F := fun h => (Finset.mem_sdiff.mp hvW).2 (Finset.mem_union_left _ h)
              have hvNotU : v ∉ U := fun h => (Finset.mem_sdiff.mp hvW).2 (Finset.mem_union_right _ h)
              have hexj : ∃ j : Fin r, k ≤ ((A j).filter (fun m => ¬ G.Adj v m)).card := by
                by_contra hno
                push Not at hno
                exact hvNotF (Finset.mem_filter.mpr ⟨hvSM, hno⟩)
              rcases hexj with ⟨j, hjcard⟩
              have hex_mY : ∃ (m : V) (Y : Finset V), m ∈ M ∧ Y ⊆ M ∧
                  G.Adj v m ∧ Y.card = k ∧
                  (∀ y ∈ Y, G.Adj m y) ∧ (∀ y ∈ Y, ¬ G.Adj v y) ∧
                  (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ G.Adj y₁ y₂) := by
                by_cases hother : ∃ i : Fin r, i ≠ j ∧ ∃ m ∈ A i, G.Adj v m
                · rcases hother with ⟨i, hij, m, hmAi, hvm⟩
                  obtain ⟨Y, hYsub, hYc⟩ := Finset.exists_subset_card_eq hjcard
                  refine ⟨m, Y, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hmAi⟩,
                    fun y hy => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, (Finset.mem_filter.mp (hYsub hy)).1⟩,
                    hvm, hYc, ?_, ?_, ?_⟩
                  · intro y hy; exact hAadj i j hij m hmAi y (Finset.mem_filter.mp (hYsub hy)).1
                  · intro y hy; exact (Finset.mem_filter.mp (hYsub hy)).2
                  · intro y₁ hy₁ y₂ hy₂
                    exact hAind j y₁ (Finset.mem_filter.mp (hYsub hy₁)).1 y₂ (Finset.mem_filter.mp (hYsub hy₂)).1
                · push Not at hother
                  have hexm : ∃ m ∈ M, G.Adj v m := by
                    by_contra hno; push Not at hno
                    exact hvNotU (Finset.mem_filter.mpr ⟨hvSM, hno⟩)
                  rcases hexm with ⟨m, hmM, hvm⟩
                  rcases Finset.mem_biUnion.mp hmM with ⟨im, _, hmAim⟩
                  have him_eq : im = j := by
                    by_contra hne
                    exact hother im hne m hmAim hvm
                  subst him_eq
                  let i' : Fin r := if im.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
                  have hi'j : i' ≠ im := by
                    intro heq
                    dsimp only [i'] at heq
                    split_ifs at heq with hj0
                    · have := congrArg Fin.val heq; simp at this; omega
                    · have := congrArg Fin.val heq; simp at this; exact hj0 this.symm
                  have hAi'c : k ≤ (A i').card := by rw [hAc]; omega
                  obtain ⟨Y, hYsub, hYc⟩ := Finset.exists_subset_card_eq hAi'c
                  refine ⟨m, Y, hmM,
                    fun y hy => Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _, hYsub hy⟩,
                    hvm, hYc, ?_, ?_, ?_⟩
                  · intro y hy; exact hAadj im i' hi'j.symm m hmAim y (hYsub hy)
                  · intro y hy; exact hother i' hi'j y (hYsub hy)
                  · intro y₁ hy₁ y₂ hy₂; exact hAind i' y₁ (hYsub hy₁) y₂ (hYsub hy₂)
              rcases hex_mY with ⟨m, Y, hmM, hYM, hvm, hYc, hmY, hvY, hYi⟩
              exact nbr_in_U_card_lt G hω hDS hCB hvS hU'_sub_S hvm hmY hvY hYc hYi
                (fun u hu => (Finset.mem_filter.mp (hU'_sub_U hu)).2 m hmM)
                (fun u hu y hy => (Finset.mem_filter.mp (hU'_sub_U hu)).2 y (hYM hy))
                (fun hmU' => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hU'_sub_U hmU')).1).2 hmM)
                (fun hvY' => (Finset.mem_sdiff.mp hvSM).2 (hYM hvY'))
          · have hvU : v ∈ U := (Finset.mem_filter.mp hvNFU).1
            rcases (Finset.mem_filter.mp hvNFU).2 with ⟨f, hfF, hfv⟩
            let i0 : Fin r := ⟨0, by omega⟩
            have hgood0 : k ≤ ((A i0).filter (G.Adj f)).card := by
              have hbad := (Finset.mem_filter.mp hfF).2 i0
              have hpart : ((A i0).filter (G.Adj f)).card +
                  ((A i0).filter (fun m => ¬ G.Adj f m)).card = (A i0).card := by
                rw [← Finset.card_union_of_disjoint]
                · congr 1
                  ext m
                  simp only [Finset.mem_union, Finset.mem_filter]
                  by_cases h : G.Adj f m <;> tauto
                · rw [Finset.disjoint_left]
                  intro m h1 h2
                  exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
              have hAc0 : (A i0).card = s := hAc i0
              omega
            obtain ⟨Y, hYsub, hYc⟩ := Finset.exists_subset_card_eq hgood0
            have hYM : Y ⊆ M := fun y hy =>
              Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, (Finset.mem_filter.mp (hYsub hy)).1⟩
            exact nbr_in_U_card_lt G hω hDS hCB hvS hU'_sub_S hfv.symm
              (fun y hy => (Finset.mem_filter.mp (hYsub hy)).2)
              (fun y hy => (Finset.mem_filter.mp hvU).2 y (hYM hy))
              hYc
              (fun y₁ hy₁ y₂ hy₂ =>
                hAind i0 y₁ (Finset.mem_filter.mp (hYsub hy₁)).1 y₂ (Finset.mem_filter.mp (hYsub hy₂)).1)
              (fun u hu hadj =>
                (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨hU'_sub_U hu, ⟨f, hfF, hadj.symm⟩⟩))
              (fun u hu y hy => (Finset.mem_filter.mp (hU'_sub_U hu)).2 y (hYM hy))
              (fun hfU' => by
                obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by rw [hYc]; exact hk)
                exact (Finset.mem_filter.mp (hU'_sub_U hfU')).2 y0 (hYM hy0)
                  (Finset.mem_filter.mp (hYsub hy0)).2)
              (fun hvY => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvU).1).2 (hYM hvY))
        have hnoK' : ¬ HasK G U' (r0 + 1 + 2) t := by
          rintro ⟨B', hB'sub, hB'c, hB'd, hB'i, hB'e⟩
          exact hnoK ⟨B', fun i => (hB'sub i).trans hU'_sub_S, hB'c, hB'd, hB'i, hB'e⟩
        have hColU' : Col G U' Q := by
          have := ihS U' hU'_ssub (cb_mono hCB hU'_sub_S) hnoK'
          rwa [hB_eq] at this
        obtain ⟨φ, hφ_lt, _, hφ_p⟩ :=
          col_extend_bounded_deg hU'_sub_S (le_max_right _ _) hColU' hColK' hdegU'
        exact ⟨φ, hφ_lt, hφ_p⟩
      · exact col_of_le (le_max_left _ _) (ih_r s hs_pos S hCB hHas)

/-- Outer `χ`-bounding function `Fbound k ω` for `S(k, k)`-free graphs. -/
private def Fbound (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | ω + 2 => B k (ω + 2) (Fbound k (ω + 1)) (ω + 3) 1

/-- Every `S(k, k)`-free finite graph subset `S` with `CB G S ω` is `Fbound k ω`-colorable. -/
private lemma col_of_noDS [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hDS : NoDS G k) :
    ∀ (ω : ℕ) (S : Finset V), CB G S ω → Col G S (Fbound k ω) := by
  intro ω
  induction ω with
  | zero =>
    intro S hCB
    rw [cb_zero_empty hCB]
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ ω ih =>
    cases ω with
    | zero =>
      intro S hCB
      refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, ?_⟩
      intro u hu v hv huv
      exfalso
      have hle := hCB {u, v} (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hu
        · rw [Finset.mem_singleton.mp hx']; exact hv) (by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact False.elim (hxy rfl)
        · rw [Finset.mem_singleton.mp hy']; exact huv
        · rw [Finset.mem_singleton.mp hx']; exact huv.symm
        · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy'] at hxy
          exact False.elim (hxy rfl))
      rw [Finset.card_pair huv.ne] at hle
      omega
    | succ ω =>
      intro S hCB
      have hnoK : ¬ HasK G S (ω + 3) 1 := by
        rintro ⟨A, hAsub, hAc, hAdisj, _, hAadj⟩
        have hne : ∀ i : Fin (ω + 3), (A i).Nonempty :=
          fun i => Finset.card_pos.mp (by rw [hAc i]; exact Nat.zero_lt_one)
        let f : Fin (ω + 3) → V := fun i => Classical.choose (hne i)
        have hf_mem : ∀ i, f i ∈ A i := fun i => Classical.choose_spec (hne i)
        have hf_inj : Function.Injective f := by
          intro i j hij
          by_contra hne'
          exact Finset.disjoint_left.mp (hAdisj i j hne') (hf_mem i) (hij ▸ hf_mem j)
        let K : Finset V := Finset.univ.image f
        have hle : K.card ≤ ω + 2 := hCB K (by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
          exact hAsub i (hf_mem i)) (by
          intro u hu v hv huv
          rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
          have hij : i ≠ j := fun h => huv (congrArg f h)
          exact hAadj i j hij (f i) (hf_mem i) (f j) (hf_mem j))
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin] at hle
        omega
      simpa [Fbound] using col_noKr G hk (by omega) hDS (fun S' h' => ih S' (by simpa using h'))
        (ω + 1) 1 le_rfl S hCB hnoK

end Basic

section TreeBridge

/-- In a tree, no three vertices form a triangle. -/
private lemma tree_no_triangle {W : Type} {T : SimpleGraph W} (hT : T.IsTree)
    {x y z : W} (hxy : T.Adj x y) (hyz : T.Adj y z) (hzx : T.Adj z x) : False := by
  have hcyc : (SimpleGraph.Walk.cons hxy
      (SimpleGraph.Walk.cons hyz (SimpleGraph.Walk.cons hzx .nil))).IsCycle := by
    simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def,
      hxy.ne, hyz.ne, hzx.ne, hxy.ne', hzx.ne']
  exact hT.isAcyclic _ hcyc

/-- In a tree, no four distinct vertices form a 4-cycle. -/
private lemma tree_no_four_cycle {W : Type} {T : SimpleGraph W} (hT : T.IsTree)
    {a u v b : W} (hau : T.Adj a u) (huv : T.Adj u v) (hvb : T.Adj v b) (hba : T.Adj b a)
    (hav : a ≠ v) (hub : u ≠ b) : False := by
  have hcyc : (SimpleGraph.Walk.cons hau
      (SimpleGraph.Walk.cons huv
        (SimpleGraph.Walk.cons hvb (SimpleGraph.Walk.cons hba .nil)))).IsCycle := by
    simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def,
      hau.ne, huv.ne, hvb.ne, hba.ne, hau.ne', hba.ne',
      hav, hav.symm, hub]
  exact hT.isAcyclic _ hcyc

/-- If `G` does not contain a double-star tree `T` as an induced subgraph, then
`G` contains no induced symmetric double-star `S(|W|, |W|)`. -/
private lemma noDS_of_not_indContained {W V : Type} [Fintype W]
    (T : SimpleGraph W) (hT : T.IsTree)
    {a b : W} (hab : T.Adj a b) (hcov : ∀ w : W, w = a ∨ w = b ∨ T.Adj a w ∨ T.Adj b w)
    (G : SimpleGraph V) (hnot : ¬ T.IsIndContained G) :
    NoDS G (Fintype.card W) := by
  classical
  rintro ⟨a', b', X, Y, ha'b', hb'X, ha'Y, hXc, hYc, hXadj, hYadj, hXind, hYind, hXYno⟩
  let La : Finset W := Finset.univ.filter (fun w => w ≠ b ∧ T.Adj a w)
  let Lb : Finset W := Finset.univ.filter (fun w => w ≠ a ∧ T.Adj b w)
  have hLa_le : La.card ≤ X.card := by
    rw [hXc]; exact Finset.card_le_univ La
  have hLb_le : Lb.card ≤ Y.card := by
    rw [hYc]; exact Finset.card_le_univ Lb
  let fA : La ↪ X :=
    (La.equivFin.toEmbedding.trans (Fin.castLEEmb hLa_le)).trans X.equivFin.symm.toEmbedding
  let fB : Lb ↪ Y :=
    (Lb.equivFin.toEmbedding.trans (Fin.castLEEmb hLb_le)).trans Y.equivFin.symm.toEmbedding
  let φ : W → V := fun w =>
    if w = a then a'
    else if w = b then b'
    else if hw : w ∈ La then (fA ⟨w, hw⟩).1
    else if hw' : w ∈ Lb then (fB ⟨w, hw'⟩).1
    else a'
  have hmem_case : ∀ w : W, w = a ∨ w = b ∨ w ∈ La ∨ w ∈ Lb := by
    intro w
    rcases hcov w with rfl | rfl | haw | hbw
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · by_cases hwb : w = b
      · exact Or.inr (Or.inl hwb)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwb, haw⟩)))
    · by_cases hwa : w = a
      · exact Or.inl hwa
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwa, hbw⟩)))
  have hdisj_ab : ∀ w, w ∈ La → w ∉ Lb := by
    intro w hwa hwb
    exact tree_no_triangle hT hab (Finset.mem_filter.mp hwb).2.2 (Finset.mem_filter.mp hwa).2.2.symm
  have hφ_a : φ a = a' := by simp [φ]
  have hφ_b : φ b = b' := by simp [φ, hab.ne']
  have hφ_La : ∀ w (hw : w ∈ La), φ w = (fA ⟨w, hw⟩).1 := by
    intro w hw
    have hwa : w ≠ a := (Finset.mem_filter.mp hw).2.2.ne'
    have hwb : w ≠ b := (Finset.mem_filter.mp hw).2.1
    simp [φ, hwa, hwb, hw]
  have hφ_Lb : ∀ w (hw : w ∈ Lb), φ w = (fB ⟨w, hw⟩).1 := by
    intro w hw
    have hwa : w ≠ a := (Finset.mem_filter.mp hw).2.1
    have hwb : w ≠ b := (Finset.mem_filter.mp hw).2.2.ne'
    have hnotLa : w ∉ La := fun h => hdisj_ab w h hw
    simp [φ, hwa, hwb, hnotLa, hw]
  have hLa_in_X : ∀ w, w ∈ La → φ w ∈ X := fun w hw => by rw [hφ_La w hw]; exact (fA ⟨w, hw⟩).2
  have hLb_in_Y : ∀ w, w ∈ Lb → φ w ∈ Y := fun w hw => by rw [hφ_Lb w hw]; exact (fB ⟨w, hw⟩).2
  have ha'_notX : a' ∉ X := fun h => G.loopless.irrefl a' (hXadj a' h).1
  have hb'_notY : b' ∉ Y := fun h => G.loopless.irrefl b' (hYadj b' h).1
  have hdisjXY : ∀ z, z ∈ X → z ∉ Y := fun z hzX hzY => (hYadj z hzY).2 (hXadj z hzX).1
  apply hnot
  refine ⟨⟨⟨φ, ?_⟩, ?_⟩⟩
  · intro u v huv
    rcases hmem_case u with rfl | rfl | huA | huB <;>
      rcases hmem_case v with rfl | rfl | hvA | hvB
    · rfl
    · rw [hφ_a, hφ_b] at huv; exact False.elim (ha'b'.ne huv)
    · rw [hφ_a] at huv; exact False.elim (ha'_notX (huv ▸ hLa_in_X v hvA))
    · rw [hφ_a] at huv; exact False.elim (ha'Y (huv ▸ hLb_in_Y v hvB))
    · rw [hφ_b, hφ_a] at huv; exact False.elim (ha'b'.ne' huv)
    · rfl
    · rw [hφ_b] at huv; exact False.elim (hb'X (huv ▸ hLa_in_X v hvA))
    · rw [hφ_b] at huv; exact False.elim (hb'_notY (huv ▸ hLb_in_Y v hvB))
    · rw [hφ_a] at huv; exact False.elim (ha'_notX (huv.symm ▸ hLa_in_X u huA))
    · rw [hφ_b] at huv; exact False.elim (hb'X (huv.symm ▸ hLa_in_X u huA))
    · rw [hφ_La u huA, hφ_La v hvA] at huv
      exact congrArg Subtype.val (fA.injective (Subtype.ext huv))
    · exact False.elim (hdisjXY (φ u) (hLa_in_X u huA) (huv ▸ hLb_in_Y v hvB))
    · rw [hφ_a] at huv; exact False.elim (ha'Y (huv.symm ▸ hLb_in_Y u huB))
    · rw [hφ_b] at huv; exact False.elim (hb'_notY (huv.symm ▸ hLb_in_Y u huB))
    · exact False.elim (hdisjXY (φ v) (hLa_in_X v hvA) (huv.symm ▸ hLb_in_Y u huB))
    · rw [hφ_Lb u huB, hφ_Lb v hvB] at huv
      exact congrArg Subtype.val (fB.injective (Subtype.ext huv))
  · intro u v
    change G.Adj (φ u) (φ v) ↔ T.Adj u v
    rcases hmem_case u with rfl | rfl | huA | huB <;>
      rcases hmem_case v with rfl | rfl | hvA | hvB
    · exact iff_of_false (G.loopless.irrefl _) (T.loopless.irrefl _)
    · rw [hφ_a, hφ_b]; exact iff_of_true ha'b' hab
    · rw [hφ_a]
      exact iff_of_true (hXadj _ (hLa_in_X v hvA)).1 (Finset.mem_filter.mp hvA).2.2
    · rw [hφ_a]
      exact iff_of_false (hYadj _ (hLb_in_Y v hvB)).2 (fun hav =>
        tree_no_triangle hT hab (Finset.mem_filter.mp hvB).2.2 hav.symm)
    · rw [hφ_b, hφ_a]; exact iff_of_true ha'b'.symm hab.symm
    · exact iff_of_false (G.loopless.irrefl _) (T.loopless.irrefl _)
    · rw [hφ_b]
      exact iff_of_false (hXadj _ (hLa_in_X v hvA)).2 (fun hbv =>
        tree_no_triangle hT hab hbv (Finset.mem_filter.mp hvA).2.2.symm)
    · rw [hφ_b]
      exact iff_of_true (hYadj _ (hLb_in_Y v hvB)).1 (Finset.mem_filter.mp hvB).2.2
    · rw [hφ_a]
      exact iff_of_true (hXadj _ (hLa_in_X u huA)).1.symm (Finset.mem_filter.mp huA).2.2.symm
    · rw [hφ_b]
      exact iff_of_false (fun h => (hXadj _ (hLa_in_X u huA)).2 h.symm) (fun hub =>
        tree_no_triangle hT hab hub.symm (Finset.mem_filter.mp huA).2.2.symm)
    · exact iff_of_false (hXind _ (hLa_in_X u huA) _ (hLa_in_X v hvA)) (fun huv =>
        tree_no_triangle hT (Finset.mem_filter.mp huA).2.2 huv (Finset.mem_filter.mp hvA).2.2.symm)
    · exact iff_of_false (hXYno _ (hLa_in_X u huA) _ (hLb_in_Y v hvB)) (fun huv =>
        tree_no_four_cycle hT (Finset.mem_filter.mp huA).2.2 huv
          (Finset.mem_filter.mp hvB).2.2.symm hab.symm
          (Finset.mem_filter.mp hvB).2.1.symm (Finset.mem_filter.mp huA).2.1)
    · rw [hφ_a]
      exact iff_of_false (fun h => (hYadj _ (hLb_in_Y u huB)).2 h.symm) (fun hua =>
        tree_no_triangle hT hab (Finset.mem_filter.mp huB).2.2 hua)
    · rw [hφ_b]
      exact iff_of_true (hYadj _ (hLb_in_Y u huB)).1.symm (Finset.mem_filter.mp huB).2.2.symm
    · exact iff_of_false (fun h => hXYno _ (hLa_in_X v hvA) _ (hLb_in_Y u huB) h.symm) (fun huv =>
        tree_no_four_cycle hT (Finset.mem_filter.mp hvA).2.2 huv.symm
          (Finset.mem_filter.mp huB).2.2.symm hab.symm
          (Finset.mem_filter.mp huB).2.1.symm (Finset.mem_filter.mp hvA).2.1)
    · exact iff_of_false (hYind _ (hLb_in_Y u huB) _ (hLb_in_Y v hvB)) (fun huv =>
        tree_no_triangle hT (Finset.mem_filter.mp huB).2.2 huv (Finset.mem_filter.mp hvB).2.2.symm)

end TreeBridge

end OMA.DoubleStarChiB

theorem OMA.solution : OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1_H2_R1.H1 := by
  classical
  intro W _ T hT hcard _ hds
  rcases hds with ⟨a, b, hab, hcov⟩
  refine ⟨OMA.DoubleStarChiB.Fbound (Fintype.card W), ?_⟩
  intro V _ G hnot
  have hDS : OMA.DoubleStarChiB.NoDS G (Fintype.card W) :=
    OMA.DoubleStarChiB.noDS_of_not_indContained T hT hab hcov G hnot
  have hCB : OMA.DoubleStarChiB.CB G Finset.univ G.cliqueNum := by
    intro K _ hcl
    have hcl' : G.IsClique (K : Set V) := fun u hu v hv huv =>
      hcl u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) huv
    exact hcl'.card_le_cliqueNum
  obtain ⟨c, hlt, hprop⟩ :=
    OMA.DoubleStarChiB.col_of_noDS G (by omega) hDS G.cliqueNum Finset.univ hCB
  have hcolorable : G.Colorable (OMA.DoubleStarChiB.Fbound (Fintype.card W) G.cliqueNum) :=
    ⟨SimpleGraph.Coloring.mk (fun v => ⟨c v, hlt v (Finset.mem_univ v)⟩)
      (fun {u v} huv heq => hprop u (Finset.mem_univ u) v (Finset.mem_univ v) huv
        (congrArg Fin.val heq))⟩
  exact hcolorable.chromaticNumber_le
