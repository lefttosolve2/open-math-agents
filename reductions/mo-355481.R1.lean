import OMAStatements.S_mo_355481

/-!
# High-girth feedback arc set: ordering bound, SCC rescaling, and average-degree split

Unconditionally proves:
1. Forward/backward ordering lemma: every loopless digraph `A : ArcSet n` admits a feedback arc
   set `X ⊆ A` with `2 * X.card ≤ A.card`.
2. Short-cycle / loop discharge: every digraph satisfying `(A.card : ℝ) ≤ 2 * k * (1 + Real.log k)`
   (including all digraphs with a loop `l = 1`, a 2-cycle `l = 2`, or any cycle of length at most
   `2 * (1 + Real.log k)`) admits a feedback arc set of size at most `k * (1 + Real.log k)`.
3. Exact strongly-connected-component (SCC) decomposition with rescaled parameter
   `k_S = k * (A_S.card : ℝ) / (A.card : ℝ)`: every cycle lies within a single SCC, every cyclic
   SCC automatically satisfies `1 ≤ k_S ≤ k`, and summing `C * k_S * (1 + Real.log k_S)` across
   cyclic SCCs preserves the constant `C`.

Reduces `OMA.S_mo_355481.main` to strongly connected high-girth digraphs with
`2 * k * (1 + Real.log k) < A.card`, split by average out-degree:
- `H1`: sparse strongly connected digraphs (`A.card ≤ 2 * n`),
- `H2`: denser strongly connected digraphs (`2 * n < A.card`).
-/

namespace OMA.R_mo_355481_R1

open Classical OMA.S_mo_355481

private lemma no_cycle_of_strict_order {n : ℕ} {A : ArcSet n} (f : Fin n → ℕ)
    (hf : ∀ a ∈ A, f a.1 < f a.2) : ∀ l : ℕ, ¬ HasCycleOfLength A l := by
  rintro l ⟨t, rfl, v, hv⟩
  by_cases ht0 : t = 0
  · subst ht0
    have h0 := hf _ (hv 0)
    dsimp only at h0
    have : (0 : Fin 1) + 1 = 0 := rfl
    rw [this] at h0
    omega
  · have h1val : ((1 : Fin (t + 1)) : ℕ) = 1 := by
      change 1 % (t + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    have hmono : ∀ m (hm : m ≤ t), f (v ⟨0, Nat.zero_lt_succ t⟩) ≤ f (v ⟨m, Nat.lt_succ_of_le hm⟩) := by
      intro m
      induction m with
      | zero => intro _; exact le_refl _
      | succ m ih =>
        intro hm
        have hprev := ih (Nat.le_of_succ_le hm)
        have hstep : f (v ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) < f (v ⟨m + 1, Nat.lt_succ_of_le hm⟩) := by
          have harc := hv ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩
          have hnext : (⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ : Fin (t + 1)) + 1 = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := by
            apply Fin.ext
            simp only [Fin.val_add]
            rw [h1val, Nat.mod_eq_of_lt (by omega)]
          rw [hnext] at harc
          exact hf _ harc
        omega
    have hlast := hmono t (le_refl t)
    have hwrap : f (v ⟨t, Nat.lt_succ_self t⟩) < f (v ⟨0, Nat.zero_lt_succ t⟩) := by
      have harc := hv ⟨t, Nat.lt_succ_self t⟩
      have hnext : (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)) + 1 = ⟨0, Nat.zero_lt_succ t⟩ := by
        apply Fin.ext
        simp only [Fin.val_add]
        rw [h1val, Nat.mod_self]
      rw [hnext] at harc
      exact hf _ harc
    omega

private lemma half_fas_of_loopless {n : ℕ} (A : ArcSet n) (hloop : ∀ u : Fin n, (u, u) ∉ A) :
    ∃ X : ArcSet n, X ⊆ A ∧ (∀ l : ℕ, ¬ HasCycleOfLength (A \ X) l) ∧ 2 * X.card ≤ A.card := by
  let F : ArcSet n := A.filter (fun a => a.1.val < a.2.val)
  let B : ArcSet n := A.filter (fun a => a.2.val < a.1.val)
  have hdisj : Disjoint F B := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    omega
  have hunion : F ∪ B = A := by
    ext a
    simp only [F, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ha
      have hne : a.1.val ≠ a.2.val := fun heq => hloop a.1 (by rcases a with ⟨x, y⟩; have : x = y := Fin.ext heq; rwa [← this] at ha)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨ha, h⟩
      · exact Or.inr ⟨ha, h⟩
  have hsum : F.card + B.card = A.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  by_cases hFB : F.card ≤ B.card
  · refine ⟨F, Finset.filter_subset _ A, ?_, by omega⟩
    have hsub : A \ F ⊆ B := by
      intro a ha
      rw [Finset.mem_sdiff] at ha
      have hmem : a ∈ F ∪ B := hunion.symm ▸ ha.1
      exact (Finset.mem_union.mp hmem).resolve_left ha.2
    refine no_cycle_of_strict_order (fun u : Fin n => n - u.val) ?_
    intro a ha
    have hlt := (Finset.mem_filter.mp (hsub ha)).2
    have ha1 := a.1.isLt
    omega
  · refine ⟨B, Finset.filter_subset _ A, ?_, by omega⟩
    have hsub : A \ B ⊆ F := by
      intro a ha
      rw [Finset.mem_sdiff] at ha
      have hmem : a ∈ F ∪ B := hunion.symm ▸ ha.1
      exact (Finset.mem_union.mp hmem).resolve_right ha.2
    refine no_cycle_of_strict_order (fun u : Fin n => u.val) ?_
    intro a ha
    exact (Finset.mem_filter.mp (hsub ha)).2

private lemma cycle_length_le_card {n : ℕ} {A : ArcSet n} {l : ℕ} (hc : HasCycleOfLength A l) :
    l ≤ A.card := by
  rcases hc with ⟨t, rfl, v, hv⟩
  let f : Fin (t + 1) → Fin n × Fin n := fun i => (v i, v (i + 1))
  have hinj : Function.Injective f := by
    intro i j hij
    exact v.injective (congrArg Prod.fst hij)
  calc t + 1 = (Finset.univ : Finset (Fin (t + 1))).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ A.card := Finset.card_le_card (fun a ha => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        exact hv i)

private lemma small_arc_discharge {n : ℕ} (A : ArcSet n) (k C : ℝ) (hk : 1 ≤ k) (hC : 1 ≤ C)
    (hgirth : ∀ l : ℕ, HasCycleOfLength A l → (A.card : ℝ) ≤ k * (l : ℝ))
    (hsmall : (A.card : ℝ) ≤ 2 * k * (1 + Real.log k)) :
    ∃ X : ArcSet n, X ⊆ A ∧ (∀ l : ℕ, ¬ HasCycleOfLength (A \ X) l) ∧
      (X.card : ℝ) ≤ C * k * (1 + Real.log k) := by
  have hlog : 0 ≤ Real.log k := Real.log_nonneg hk
  by_cases hloop : ∃ u : Fin n, (u, u) ∈ A
  · rcases hloop with ⟨u, hu⟩
    have hc1 : HasCycleOfLength A 1 := by
      refine ⟨0, rfl, ⟨fun _ => u, fun a b _ => Fin.ext (by omega)⟩, fun _ => hu⟩
    have hle : (A.card : ℝ) ≤ k := by simpa using hgirth 1 hc1
    refine ⟨A, Finset.Subset.refl A, ?_, ?_⟩
    · rintro l ⟨t, rfl, v, hv⟩
      have := hv ⟨0, Nat.zero_lt_succ t⟩
      simp at this
    · have h1 : k ≤ k * (1 + Real.log k) := by nlinarith
      have h2 : k * (1 + Real.log k) ≤ C * k * (1 + Real.log k) := by nlinarith
      linarith
  · push Not at hloop
    obtain ⟨X, hXA, hacyc, h2X⟩ := half_fas_of_loopless A hloop
    refine ⟨X, hXA, hacyc, ?_⟩
    have h2Xr : 2 * (X.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast h2X
    have h1 : (X.card : ℝ) ≤ k * (1 + Real.log k) := by linarith
    have h2 : k * (1 + Real.log k) ≤ C * k * (1 + Real.log k) := by nlinarith
    linarith

private lemma dir_reach_trans {n : ℕ} {A : ArcSet n} {u v w : Fin n}
    (h1 : Relation.ReflTransGen (fun x y => (x, y) ∈ A) u v)
    (h2 : Relation.ReflTransGen (fun x y => (x, y) ∈ A) v w) :
    Relation.ReflTransGen (fun x y => (x, y) ∈ A) u w :=
  h1.trans h2

private lemma cycle_vertices_mutual_reach {n : ℕ} {A : ArcSet n} {t : ℕ}
    (v : Fin (t + 1) ↪ Fin n) (hv : ∀ i : Fin (t + 1), (v i, v (i + 1)) ∈ A)
    (i j : Fin (t + 1)) :
    Relation.ReflTransGen (fun x y => (x, y) ∈ A) (v i) (v j) := by
  have hstep : ∀ (k : ℕ) (a : Fin (t + 1)),
      Relation.ReflTransGen (fun x y => (x, y) ∈ A) (v a) (v (a + ⟨k % (t + 1), Nat.mod_lt _ (Nat.zero_lt_succ t)⟩)) := by
    intro k
    induction k with
    | zero =>
      intro a
      have : (⟨0 % (t + 1), Nat.mod_lt _ (Nat.zero_lt_succ t)⟩ : Fin (t + 1)) = 0 := Fin.ext (Nat.zero_mod _)
      rw [this, add_zero]
    | succ k ih =>
      intro a
      have h1 := ih a
      have harc := hv (a + ⟨k % (t + 1), Nat.mod_lt _ (Nat.zero_lt_succ t)⟩)
      have heq : a + ⟨k % (t + 1), Nat.mod_lt _ (Nat.zero_lt_succ t)⟩ + 1 =
          a + ⟨(k + 1) % (t + 1), Nat.mod_lt _ (Nat.zero_lt_succ t)⟩ := by
        apply Fin.ext
        have h1v : ((1 : Fin (t + 1)) : ℕ) = 1 % (t + 1) := rfl
        simp only [Fin.val_add, h1v]
        have hkm : (k % (t + 1) + 1) % (t + 1) = (k + 1) % (t + 1) := Nat.mod_add_mod k (t + 1) 1
        conv_lhs => rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc, ← Nat.add_mod_mod, hkm, Nat.add_mod_mod]
        conv_rhs => rw [Nat.add_mod_mod]
      rw [heq] at harc
      exact h1.tail harc
  let d : ℕ := (j.val + (t + 1) - i.val) % (t + 1)
  have hd : i + ⟨d % (t + 1), Nat.mod_lt _ (Nat.zero_lt_succ t)⟩ = j := by
    apply Fin.ext
    simp only [Fin.val_add, d]
    rw [Nat.mod_mod]
    have hi := i.isLt
    have hj := j.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq : i.val + (j.val + (t + 1) - i.val) = j.val + (t + 1) := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  rw [← hd]
  exact hstep d i

/-- High-girth feedback arc set bound for sparse strongly connected digraphs (`A.card ≤ 2 * n`). -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (A : ArcSet n) (k : ℝ), 1 ≤ k →
      (∀ u v : Fin n, Relation.ReflTransGen (fun x y => (x, y) ∈ A) u v) →
      2 * k * (1 + Real.log k) < (A.card : ℝ) →
      A.card ≤ 2 * n →
      (∀ l : ℕ, HasCycleOfLength A l → (A.card : ℝ) ≤ k * (l : ℝ)) →
      ∃ X : ArcSet n, X ⊆ A ∧
        (∀ l : ℕ, ¬ HasCycleOfLength (A \ X) l) ∧
        (X.card : ℝ) ≤ C * k * (1 + Real.log k)

/-- High-girth feedback arc set bound for denser strongly connected digraphs (`2 * n < A.card`). -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (A : ArcSet n) (k : ℝ), 1 ≤ k →
      (∀ u v : Fin n, Relation.ReflTransGen (fun x y => (x, y) ∈ A) u v) →
      2 * k * (1 + Real.log k) < (A.card : ℝ) →
      2 * n < A.card →
      (∀ l : ℕ, HasCycleOfLength A l → (A.card : ℝ) ≤ k * (l : ℝ)) →
      ∃ X : ArcSet n, X ⊆ A ∧
        (∀ l : ℕ, ¬ HasCycleOfLength (A \ X) l) ∧
        (X.card : ℝ) ≤ C * k * (1 + Real.log k)

theorem main : H1 → H2 → type_of% @OMA.S_mo_355481.main := by
  rintro ⟨C₁, hC₁, h1⟩ ⟨C₂, hC₂, h2⟩
  let C : ℝ := max 1 (max C₁ C₂)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCC₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCC₂ : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hCpos : 0 < C := by linarith
  refine ⟨C, hCpos, ?_⟩
  intro n A k hk hgirth
  have hlog : 0 ≤ Real.log k := Real.log_nonneg hk
  by_cases hA0 : A.card = 0
  · refine ⟨∅, Finset.empty_subset A, ?_, ?_⟩
    · rintro l ⟨t, rfl, v, hv⟩
      have hcard0 : A = ∅ := Finset.card_eq_zero.mp hA0
      have := hv ⟨0, Nat.zero_lt_succ t⟩
      simp [hcard0] at this
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  · have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA0
    let reach := Relation.ReflTransGen (fun x y : Fin n => (x, y) ∈ A)
    let scc : Fin n → Finset (Fin n) := fun u => Finset.univ.filter (fun v => reach u v ∧ reach v u)
    let sccs : Finset (Finset (Fin n)) := Finset.univ.image scc
    have hscc_eq : ∀ u v : Fin n, reach u v → reach v u → scc u = scc v := by
      intro u v huv hvu
      ext w
      simp only [scc, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨huw, hwu⟩ => ⟨hvu.trans huw, hwu.trans huv⟩,
        fun ⟨hvw, hwv⟩ => ⟨huv.trans hvw, hwv.trans hvu⟩⟩
    have hscc_self : ∀ u : Fin n, u ∈ scc u := fun u =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    have hscc_disj : (sccs : Set (Finset (Fin n))).PairwiseDisjoint id := by
      intro S₁ hS₁ S₂ hS₂ hne
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hS₁
      obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hS₂
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have h1' := (Finset.mem_filter.mp hw1).2
      have h2' := (Finset.mem_filter.mp hw2).2
      exact hne (hscc_eq u₁ u₂ (h1'.1.trans h2'.2) (h2'.1.trans h1'.2))
    let inducedArcs : Finset (Fin n) → ArcSet n :=
      fun S => A.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)
    have hcomp_sol : ∀ S ∈ sccs,
        ∃ X : ArcSet n, X ⊆ inducedArcs S ∧
          (∀ l : ℕ, ¬ HasCycleOfLength (inducedArcs S \ X) l) ∧
          (X.card : ℝ) ≤ C * (k * ((inducedArcs S).card : ℝ) / (A.card : ℝ)) * (1 + Real.log k) := by
      intro S hS
      by_cases hcyc : ∃ l : ℕ, HasCycleOfLength (inducedArcs S) l
      · rcases hcyc with ⟨l₀, hl₀⟩
        have hAS_pos_nat : 0 < (inducedArcs S).card := by
          have hl1 : 1 ≤ l₀ := by rcases hl₀ with ⟨t, rfl, _⟩; omega
          have hle := cycle_length_le_card hl₀
          omega
        have hAS_le_A : (inducedArcs S).card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ A)
        let kS : ℝ := k * ((inducedArcs S).card : ℝ) / (A.card : ℝ)
        have hkS_le : kS ≤ k := by
          dsimp [kS]
          have hle : ((inducedArcs S).card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hAS_le_A
          have hdiv : ((inducedArcs S).card : ℝ) / (A.card : ℝ) ≤ 1 := (div_le_one hApos).mpr hle
          have hk0 : 0 ≤ k := by linarith
          calc k * ((inducedArcs S).card : ℝ) / (A.card : ℝ)
              = k * (((inducedArcs S).card : ℝ) / (A.card : ℝ)) := by ring
            _ ≤ k * 1 := mul_le_mul_of_nonneg_left hdiv hk0
            _ = k := mul_one k
        have hkS_ge1 : 1 ≤ kS := by
          have hAl0 : (A.card : ℝ) ≤ k * (l₀ : ℝ) := by
            apply hgirth l₀
            rcases hl₀ with ⟨t, rfl, v, hv⟩
            exact ⟨t, rfl, v, fun i => (Finset.mem_filter.mp (hv i)).1⟩
          have hl0_le : (l₀ : ℝ) ≤ ((inducedArcs S).card : ℝ) := by
            exact_mod_cast cycle_length_le_card hl₀
          have hk0 : 0 ≤ k := by linarith
          have hmul : (A.card : ℝ) ≤ k * ((inducedArcs S).card : ℝ) :=
            hAl0.trans (mul_le_mul_of_nonneg_left hl0_le hk0)
          exact (one_le_div hApos).mpr hmul
        have hlog_le : Real.log kS ≤ Real.log k := Real.log_le_log (by linarith) hkS_le
        -- Reindex S to Fin S.card
        let eS : Fin S.card ≃ S := S.equivFin.symm
        let AS : ArcSet S.card :=
          Finset.univ.filter (fun p : Fin S.card × Fin S.card => ((eS p.1).1, (eS p.2).1) ∈ A)
        have hAS_card : AS.card = (inducedArcs S).card := by
          refine Finset.card_bij (fun p _ => ((eS p.1).1, (eS p.2).1)) ?_ ?_ ?_
          · intro p hp
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).2, (eS p.1).2, (eS p.2).2⟩
          · intro p₁ _ p₂ _ heq
            apply Prod.ext
            · exact eS.injective (Subtype.ext (congrArg Prod.fst heq))
            · exact eS.injective (Subtype.ext (congrArg Prod.snd heq))
          · intro a ha
            rcases Finset.mem_filter.mp ha with ⟨haA, ha1, ha2⟩
            refine ⟨(eS.symm ⟨a.1, ha1⟩, eS.symm ⟨a.2, ha2⟩), ?_, ?_⟩
            · simp [AS, haA]
            · simp
        have hAS_girth : ∀ l : ℕ, HasCycleOfLength AS l → (AS.card : ℝ) ≤ kS * (l : ℝ) := by
          rintro l ⟨t, rfl, v, hv⟩
          let v' : Fin (t + 1) ↪ Fin n :=
            v.trans ⟨fun i => (eS i).1, fun a b h => eS.injective (Subtype.ext h)⟩
          have hcA : HasCycleOfLength A (t + 1) := ⟨t, rfl, v', fun i => (Finset.mem_filter.mp (hv i)).2⟩
          have hAl := hgirth (t + 1) hcA
          rw [hAS_card]
          dsimp [kS]
          have hAS_nn : 0 ≤ ((inducedArcs S).card : ℝ) := Nat.cast_nonneg _
          have : ((inducedArcs S).card : ℝ) * (A.card : ℝ) ≤
              ((inducedArcs S).card : ℝ) * (k * ((t + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hAl hAS_nn
          have hdiv := (le_div_iff₀ hApos).mpr (by linarith : ((inducedArcs S).card : ℝ) * (A.card : ℝ) ≤
            (k * ((inducedArcs S).card : ℝ)) * ((t + 1 : ℕ) : ℝ))
          have hrew : k * ((inducedArcs S).card : ℝ) * ((t + 1 : ℕ) : ℝ) / (A.card : ℝ) =
              k * ((inducedArcs S).card : ℝ) / (A.card : ℝ) * ((t + 1 : ℕ) : ℝ) := by ring
          linarith
        have hAS_sc : ∀ i j : Fin S.card,
            Relation.ReflTransGen (fun x y => (x, y) ∈ AS) i j := by
          obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hS
          intro i j
          have hi := (Finset.mem_filter.mp (eS i).2).2
          have hj := (Finset.mem_filter.mp (eS j).2).2
          have hpath : reach (eS i).1 (eS j).1 := hi.2.trans hj.1
          suffices ∀ (a b : Fin n) (hab : reach a b) (ha : a ∈ scc u₀) (hb : b ∈ scc u₀),
              Relation.ReflTransGen (fun x y => (x, y) ∈ AS) (eS.symm ⟨a, ha⟩) (eS.symm ⟨b, hb⟩) by
            have hres := this (eS i).1 (eS j).1 hpath (eS i).2 (eS j).2
            simpa using hres
          intro a b hab
          induction hab with
          | refl =>
            intro ha hb
            exact Relation.ReflTransGen.refl
          | @tail c d hac hcd ih =>
            intro ha hd
            have hc_mem : c ∈ scc u₀ := by
              have ha' := (Finset.mem_filter.mp ha).2
              have hd' := (Finset.mem_filter.mp hd).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'.1.trans hac,
                (Relation.ReflTransGen.single hcd).trans hd'.2⟩
            have hstep : (eS.symm ⟨c, hc_mem⟩, eS.symm ⟨d, hd⟩) ∈ AS := by
              simp [AS, hcd]
            exact (ih ha hc_mem).tail hstep
        have hAS_sol : ∃ XS : ArcSet S.card, XS ⊆ AS ∧
            (∀ l : ℕ, ¬ HasCycleOfLength (AS \ XS) l) ∧
            (XS.card : ℝ) ≤ C * kS * (1 + Real.log kS) := by
          by_cases hsm : (AS.card : ℝ) ≤ 2 * kS * (1 + Real.log kS)
          · exact small_arc_discharge AS kS C hkS_ge1 hC1 hAS_girth hsm
          · push Not at hsm
            have hlogS : 0 ≤ Real.log kS := Real.log_nonneg hkS_ge1
            by_cases hsp : AS.card ≤ 2 * S.card
            · obtain ⟨XS, h1s, h2s, h3s⟩ := h1 S.card AS kS hkS_ge1 hAS_sc hsm hsp hAS_girth
              refine ⟨XS, h1s, h2s, h3s.trans ?_⟩
              have hfac : 0 ≤ kS * (1 + Real.log kS) := by nlinarith
              nlinarith
            · obtain ⟨XS, h1s, h2s, h3s⟩ := h2 S.card AS kS hkS_ge1 hAS_sc hsm (by omega) hAS_girth
              refine ⟨XS, h1s, h2s, h3s.trans ?_⟩
              have hfac : 0 ≤ kS * (1 + Real.log kS) := by nlinarith
              nlinarith
        rcases hAS_sol with ⟨XS, hXS_sub, hXS_acyc, hXS_card⟩
        let emb : Fin S.card × Fin S.card ↪ Fin n × Fin n :=
          ⟨fun p => ((eS p.1).1, (eS p.2).1), fun p₁ p₂ h => Prod.ext
            (eS.injective (Subtype.ext (congrArg Prod.fst h)))
            (eS.injective (Subtype.ext (congrArg Prod.snd h)))⟩
        refine ⟨XS.map emb, ?_, ?_, ?_⟩
        · intro a ha
          obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp ha
          have hpAS := hXS_sub hp
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpAS).2, (eS p.1).2, (eS p.2).2⟩
        · rintro l ⟨t, rfl, v, hv⟩
          have hvS : ∀ i : Fin (t + 1), v i ∈ S := fun i =>
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hv i)).1).2.1
          let vS : Fin (t + 1) ↪ Fin S.card :=
            ⟨fun i => eS.symm ⟨v i, hvS i⟩, fun a b h =>
              v.injective (congrArg Subtype.val (eS.symm.injective h))⟩
          apply hXS_acyc (t + 1)
          refine ⟨t, rfl, vS, fun i => ?_⟩
          have hvi := Finset.mem_sdiff.mp (hv i)
          rw [Finset.mem_sdiff]
          refine ⟨?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            change ((eS (eS.symm ⟨v i, hvS i⟩)).1, (eS (eS.symm ⟨v (i + 1), hvS (i + 1)⟩)).1) ∈ A
            simp only [Equiv.apply_symm_apply]
            exact (Finset.mem_filter.mp hvi.1).1
          · intro hmem
            apply hvi.2
            refine Finset.mem_map.mpr ⟨(vS i, vS (i + 1)), hmem, ?_⟩
            change ((eS (eS.symm ⟨v i, hvS i⟩)).1, (eS (eS.symm ⟨v (i + 1), hvS (i + 1)⟩)).1) = (v i, v (i + 1))
            simp only [Equiv.apply_symm_apply]
        · rw [Finset.card_map]
          have hkS0 : 0 ≤ kS := by linarith
          have hbound : C * kS * (1 + Real.log kS) ≤ C * kS * (1 + Real.log k) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          exact hXS_card.trans hbound
      · push Not at hcyc
        refine ⟨∅, Finset.empty_subset _, by simpa using hcyc, ?_⟩
        simp only [Finset.card_empty, Nat.cast_zero]
        have hk0 : 0 ≤ k := by linarith
        positivity
    choose compX hcompX_sub hcompX_acyc hcompX_card using hcomp_sol
    let X : ArcSet n := sccs.attach.biUnion (fun S => compX S.1 S.2)
    have hXA : X ⊆ A := by
      intro a ha
      obtain ⟨S, _, haS⟩ := Finset.mem_biUnion.mp ha
      exact (Finset.mem_filter.mp (hcompX_sub S.1 S.2 haS)).1
    have hXacyc : ∀ l : ℕ, ¬ HasCycleOfLength (A \ X) l := by
      rintro l ⟨t, rfl, v, hv⟩
      let u₀ := v ⟨0, Nat.zero_lt_succ t⟩
      let S₀ := scc u₀
      have hS₀ : S₀ ∈ sccs := Finset.mem_image.mpr ⟨u₀, Finset.mem_univ _, rfl⟩
      have hvA : ∀ i : Fin (t + 1), (v i, v (i + 1)) ∈ A := fun i => (Finset.mem_sdiff.mp (hv i)).1
      have hv_in_S₀ : ∀ i : Fin (t + 1), v i ∈ S₀ := fun i =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          cycle_vertices_mutual_reach v hvA ⟨0, Nat.zero_lt_succ t⟩ i,
          cycle_vertices_mutual_reach v hvA i ⟨0, Nat.zero_lt_succ t⟩⟩
      apply hcompX_acyc S₀ hS₀ (t + 1)
      refine ⟨t, rfl, v, fun i => ?_⟩
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_filter.mpr ⟨hvA i, hv_in_S₀ i, hv_in_S₀ (i + 1)⟩, ?_⟩
      intro hmem
      exact (Finset.mem_sdiff.mp (hv i)).2
        (Finset.mem_biUnion.mpr ⟨⟨S₀, hS₀⟩, Finset.mem_attach _ _, hmem⟩)
    have hXcard : (X.card : ℝ) ≤ C * k * (1 + Real.log k) := by
      have hcard_le : X.card ≤ ∑ S ∈ sccs.attach, (compX S.1 S.2).card := Finset.card_biUnion_le
      have hcard_r : (X.card : ℝ) ≤ ∑ S ∈ sccs.attach, ((compX S.1 S.2).card : ℝ) := by
        exact_mod_cast hcard_le
      have hsum_bound : ∑ S ∈ sccs.attach, ((compX S.1 S.2).card : ℝ) ≤
          ∑ S ∈ sccs.attach, C * (k * ((inducedArcs S.1).card : ℝ) / (A.card : ℝ)) * (1 + Real.log k) :=
        Finset.sum_le_sum (fun S _ => hcompX_card S.1 S.2)
      have hsum_factor : ∑ S ∈ sccs.attach,
          C * (k * ((inducedArcs S.1).card : ℝ) / (A.card : ℝ)) * (1 + Real.log k) =
          C * k * (1 + Real.log k) * ((∑ S ∈ sccs, ((inducedArcs S).card : ℝ)) / (A.card : ℝ)) := by
        have h1 : ∀ S : {x // x ∈ sccs},
            C * (k * ((inducedArcs S.1).card : ℝ) / (A.card : ℝ)) * (1 + Real.log k) =
            (C * k * (1 + Real.log k) / (A.card : ℝ)) * ((inducedArcs S.1).card : ℝ) := fun _ => by ring
        simp_rw [h1]
        rw [← Finset.mul_sum, Finset.sum_attach (f := fun S => ((inducedArcs S).card : ℝ))]
        ring
      have hdisj_arcs : (sccs : Set (Finset (Fin n))).PairwiseDisjoint inducedArcs := by
        intro S₁ hS₁ S₂ hS₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        exact Finset.disjoint_left.mp (hscc_disj hS₁ hS₂ hne)
          (Finset.mem_filter.mp ha1).2.1 (Finset.mem_filter.mp ha2).2.1
      have hsum_arcs_nat : ∑ S ∈ sccs, (inducedArcs S).card ≤ A.card := by
        rw [← Finset.card_biUnion hdisj_arcs]
        refine Finset.card_le_card fun a ha => ?_
        obtain ⟨S, _, haS⟩ := Finset.mem_biUnion.mp ha
        exact (Finset.mem_filter.mp haS).1
      have hsum_arcs_r : (∑ S ∈ sccs, ((inducedArcs S).card : ℝ)) / (A.card : ℝ) ≤ 1 := by
        rw [div_le_one hApos]
        exact_mod_cast hsum_arcs_nat
      have hcoeff_nn : 0 ≤ C * k * (1 + Real.log k) := by positivity
      calc (X.card : ℝ)
          ≤ ∑ S ∈ sccs.attach, ((compX S.1 S.2).card : ℝ) := hcard_r
        _ ≤ C * k * (1 + Real.log k) * ((∑ S ∈ sccs, ((inducedArcs S).card : ℝ)) / (A.card : ℝ)) :=
            hsum_bound.trans_eq hsum_factor
        _ ≤ C * k * (1 + Real.log k) * 1 := mul_le_mul_of_nonneg_left hsum_arcs_r hcoeff_nn
        _ = C * k * (1 + Real.log k) := mul_one _
    exact ⟨X, hXA, hXacyc, hXcard⟩

end OMA.R_mo_355481_R1
