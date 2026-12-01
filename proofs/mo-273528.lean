import OMAStatements.S_mo_273528

/-!
Disproof of MathOverflow 273528 (OMA.S_mo_273528.main).
Credit: @thechendev-tech

We refute the conjectured power lower bound `|S i| ≫ |G i|^δ` via an explicit sequence
of elementary abelian 2-groups `G i = (Node (i + 1) → ℤˣ)` of cardinality
`|G i| = 2 ^ (2 ^ (i + 1) - 1)`, indexed by the internal nodes of a complete binary tree
of depth `i + 1`.

On `G i`, the decision-tree addressing function
  `g ↦ ∑ v : Fin i → ℤˣ, I_v(g) * χ_{leaf v}(g)`
evaluates at every `g` to the coordinate at the unique depth-`i` node reached by following
the signs of `g` from the root, so its image lies in the fixed 2-element set `T = {1, -1}`.
Expanding each path indicator `I_v` yields a linear combination of `4 ^ i` pairwise distinct
characters with nonzero coefficients `± 2 ^ (-i)`. All characters take values in `{1, -1} ⊂ ℚ`,
so `S i` is trivially `Gal(ℚ̄/ℚ)`-stable. Moreover, `S i` generates the entire dual group
`CharGroup (G i)` of cardinality `|G i|`, while `4 ^ i = o(|G i|^δ)` for every `δ > 0`.
-/

namespace OMA.P_mo_273528

open OMA.S_mo_273528 Filter
open scoped BigOperators Classical

/-! Tree-indexed elementary abelian 2-groups -/

private abbrev Node (d : ℕ) : Type := Σ (k : Fin d), (Fin k.1 → ℤˣ)

private abbrev G (i : ℕ) : Type := Node (i + 1) → ℤˣ

private abbrev Leaf (i : ℕ) : Type := Fin i → ℤˣ

private lemma card_int_units : Fintype.card ℤˣ = 2 := by
  decide

private lemma sum_pow_two_fin (d : ℕ) : (∑ k : Fin d, 2 ^ k.1) = 2 ^ d - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) d]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [pow_succ]
    omega

private lemma card_node (d : ℕ) : Fintype.card (Node d) = 2 ^ d - 1 := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fun, card_int_units, Fintype.card_fin]
  exact sum_pow_two_fin d

private lemma card_G (i : ℕ) : Fintype.card (G i) = 2 ^ (2 ^ (i + 1) - 1) := by
  rw [Fintype.card_fun, card_int_units, card_node]

private lemma tendsto_card_G : Tendsto (fun i => Fintype.card (G i)) atTop atTop := by
  refine tendsto_atTop_mono (fun i => ?_) tendsto_id
  dsimp only [id_eq]
  rw [card_G]
  have h1 : i < 2 ^ (i + 1) - 1 := by
    have hlt : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
    omega
  have h2 : 2 ^ (i + 1) - 1 < 2 ^ (2 ^ (i + 1) - 1) := Nat.lt_two_pow_self
  omega

/-! Coordinate and parity characters on G i -/

private noncomputable def intUnitToQBar : ℤˣ →* QBarˣ :=
  Units.map (Int.castRingHom QBar).toMonoidHom

private lemma intUnitToQBar_val (u : ℤˣ) : ((intUnitToQBar u : QBarˣ) : QBar) = ((u : ℤ) : QBar) :=
  rfl

private noncomputable def coordChar {i : ℕ} (u : Node (i + 1)) : CharGroup (G i) :=
  intUnitToQBar.comp (Pi.evalMonoidHom (fun _ : Node (i + 1) => ℤˣ) u)

private lemma coordChar_apply_val {i : ℕ} (u : Node (i + 1)) (g : G i) :
    ((coordChar u g : QBarˣ) : QBar) = ((g u : ℤ) : QBar) :=
  rfl

private noncomputable def prodChar {i : ℕ} (A : Finset (Node (i + 1))) : CharGroup (G i) :=
  ∏ u ∈ A, coordChar u

private lemma prodChar_apply_val {i : ℕ} (A : Finset (Node (i + 1))) (g : G i) :
    ((prodChar A g : QBarˣ) : QBar) = ∏ u ∈ A, ((g u : ℤ) : QBar) := by
  induction A using Finset.induction_on with
  | empty => simp [prodChar]
  | insert a s ha ih =>
    rw [prodChar, Finset.prod_insert ha, MonoidHom.mul_apply, Units.val_mul,
      coordChar_apply_val, ← prodChar, ih, Finset.prod_insert ha]

private lemma galoisConj_prodChar {i : ℕ} (σ : QBar ≃ₐ[ℚ] QBar)
    (A : Finset (Node (i + 1))) : galoisConj σ (prodChar A) = prodChar A := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  change σ (((prodChar A g : QBarˣ) : QBar)) = ((prodChar A g : QBarˣ) : QBar)
  rw [prodChar_apply_val, map_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  exact map_intCast σ (g u : ℤ)

private def delta {i : ℕ} (u : Node (i + 1)) : G i :=
  fun w => if w = u then -1 else 1

private lemma delta_sq {i : ℕ} (u : Node (i + 1)) : delta u * delta u = 1 := by
  ext w
  by_cases h : w = u <;> simp [delta, h]

private lemma prodChar_delta_val {i : ℕ} (A : Finset (Node (i + 1))) (u : Node (i + 1)) :
    ((prodChar A (delta u) : QBarˣ) : QBar) = if u ∈ A then -1 else 1 := by
  rw [prodChar_apply_val]
  by_cases hu : u ∈ A
  · rw [if_pos hu, ← Finset.mul_prod_erase A _ hu]
    have hrest : (∏ x ∈ A.erase u, ((delta u x : ℤ) : QBar)) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      have hne : x ≠ u := (Finset.mem_erase.mp hx).1
      simp [delta, hne]
    rw [hrest, mul_one]
    simp [delta]
  · rw [if_neg hu]
    refine Finset.prod_eq_one fun x hx => ?_
    have hne : x ≠ u := fun h => hu (h ▸ hx)
    simp [delta, hne]

private lemma neg_one_ne_one_QBar : (-1 : QBar) ≠ 1 := by
  intro h
  have h2 : ((2 : ℕ) : QBar) = 0 := by
    push_cast
    linear_combination -h
  exact (Nat.cast_ne_zero.mpr (by decide : (2 : ℕ) ≠ 0)) h2

private lemma prodChar_injective {i : ℕ} : Function.Injective (@prodChar i) := by
  intro A B hAB
  ext u
  have heq : ((prodChar A (delta u) : QBarˣ) : QBar) =
      ((prodChar B (delta u) : QBarˣ) : QBar) := by
    rw [hAB]
  rw [prodChar_delta_val, prodChar_delta_val] at heq
  by_cases hA : u ∈ A <;> by_cases hB : u ∈ B
  · simp [hA, hB]
  · simp only [hA, hB, ↓reduceIte] at heq
    exact (neg_one_ne_one_QBar heq).elim
  · simp only [hA, hB, ↓reduceIte] at heq
    exact (neg_one_ne_one_QBar heq.symm).elim
  · simp [hA, hB]

private lemma elem_eq_prod_delta {i : ℕ} (g : G i) :
    g = ∏ u ∈ Finset.univ.filter (fun u : Node (i + 1) => g u = -1), delta u := by
  funext w
  simp only [Finset.prod_apply]
  rcases Int.units_eq_one_or (g w) with h1 | hm1
  · rw [h1]
    symm
    refine Finset.prod_eq_one fun u hu => ?_
    have hne : w ≠ u := by
      intro hwu
      subst hwu
      have hgm : g w = -1 := (Finset.mem_filter.mp hu).2
      rw [h1] at hgm
      exact (by decide : (1 : ℤˣ) ≠ -1) hgm
    simp [delta, hne]
  · have hmem : w ∈ Finset.univ.filter (fun u : Node (i + 1) => g u = -1) := by
      simp [hm1]
    rw [hm1, ← Finset.mul_prod_erase _ _ hmem]
    have hrest : (∏ u ∈ (Finset.univ.filter (fun u : Node (i + 1) => g u = -1)).erase w,
        delta u w) = 1 := by
      refine Finset.prod_eq_one fun u hu => ?_
      have hne : w ≠ u := (Finset.mem_erase.mp hu).1.symm
      simp [delta, hne]
    rw [hrest, mul_one]
    simp [delta]

private lemma prodChar_surjective {i : ℕ} : Function.Surjective (@prodChar i) := by
  intro χ
  let A : Finset (Node (i + 1)) :=
    Finset.univ.filter (fun u : Node (i + 1) => ((χ (delta u) : QBarˣ) : QBar) = -1)
  refine ⟨A, ?_⟩
  have hdelta : ∀ u : Node (i + 1), prodChar A (delta u) = χ (delta u) := by
    intro u
    apply Units.ext
    rw [prodChar_delta_val]
    have hsq : ((χ (delta u) : QBarˣ) : QBar) ^ 2 = 1 := by
      have h1 : χ (delta u) * χ (delta u) = 1 := by
        rw [← map_mul, delta_sq, map_one]
      have h2 := congrArg (fun x : QBarˣ => (x : QBar)) h1
      simpa [sq] using h2
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · have hnot : u ∉ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [h1]
        exact neg_one_ne_one_QBar.symm
      rw [if_neg hnot, h1]
    · have hmem : u ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hm1
      rw [if_pos hmem, hm1]
  apply MonoidHom.ext
  intro g
  have hg := elem_eq_prod_delta g
  conv_lhs => rw [hg]
  conv_rhs => rw [hg]
  rw [map_prod, map_prod]
  exact Finset.prod_congr rfl fun u _ => hdelta u

private lemma card_charGroup (i : ℕ) : Nat.card (CharGroup (G i)) = Fintype.card (G i) := by
  have heq : Nonempty (Finset (Node (i + 1)) ≃ CharGroup (G i)) :=
    ⟨Equiv.ofBijective (@prodChar i) ⟨prodChar_injective, prodChar_surjective⟩⟩
  rw [← Nat.card_congr heq.some, Nat.card_eq_fintype_card, Fintype.card_finset,
    Fintype.card_fun, card_int_units]

/-! Decision-tree character subset S i and its generation property -/

private def leafNode {i : ℕ} (v : Leaf i) : Node (i + 1) :=
  ⟨⟨i, Nat.lt_succ_self i⟩, v⟩

private def anc {i : ℕ} (v : Leaf i) (j : Fin i) : Node (i + 1) :=
  ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, fun t => v ⟨t.1, lt_trans t.2 j.2⟩⟩

private lemma anc_injective {i : ℕ} (v : Leaf i) : Function.Injective (anc v) := by
  intro j₁ j₂ h
  have h1 := congrArg (fun x : Node (i + 1) => x.1.1) h
  exact Fin.ext h1

private lemma leafNode_not_mem_anc {i : ℕ} (v : Leaf i) (B : Finset (Fin i)) :
    leafNode v ∉ B.image (anc v) := by
  intro h
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
  have h1 := congrArg (fun x : Node (i + 1) => x.1.1) hj
  simp only [anc, leafNode] at h1
  exact (ne_of_lt j.2) h1

private def treeSet {i : ℕ} (v : Leaf i) (B : Finset (Fin i)) : Finset (Node (i + 1)) :=
  insert (leafNode v) (B.image (anc v))

private lemma treeSet_injective {i : ℕ} :
    Function.Injective (fun p : Leaf i × Finset (Fin i) => treeSet p.1 p.2) := by
  rintro ⟨v₁, B₁⟩ ⟨v₂, B₂⟩ h
  dsimp only at h
  have hmem : leafNode v₁ ∈ treeSet v₂ B₂ := by
    rw [← h]
    exact Finset.mem_insert_self _ _
  simp only [treeSet, Finset.mem_insert] at hmem
  rcases hmem with hv | hbad
  · have hv_eq : v₁ = v₂ := by
      have := (Sigma.mk.inj_iff.mp hv).2
      exact eq_of_heq this
    subst hv_eq
    have himg : B₁.image (anc v₁) = B₂.image (anc v₁) := by
      have he := congrArg (fun s => s.erase (leafNode v₁)) h
      simp only [treeSet, Finset.erase_insert (leafNode_not_mem_anc v₁ B₁),
        Finset.erase_insert (leafNode_not_mem_anc v₁ B₂)] at he
      exact he
    have hB : B₁ = B₂ := by
      ext j
      constructor
      · intro hj
        have : anc v₁ j ∈ B₂.image (anc v₁) := by
          rw [← himg]
          exact Finset.mem_image_of_mem _ hj
        obtain ⟨j', hj', hjj'⟩ := Finset.mem_image.mp this
        rwa [← anc_injective v₁ hjj']
      · intro hj
        have : anc v₁ j ∈ B₁.image (anc v₁) := by
          rw [himg]
          exact Finset.mem_image_of_mem _ hj
        obtain ⟨j', hj', hjj'⟩ := Finset.mem_image.mp this
        rwa [← anc_injective v₁ hjj']
    exact Prod.ext rfl hB
  · exfalso
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hbad
    have h1 := congrArg (fun x : Node (i + 1) => x.1.1) hj
    simp only [anc, leafNode] at h1
    exact (ne_of_lt j.2) h1

private noncomputable def treeChar {i : ℕ} (p : Leaf i × Finset (Fin i)) : CharGroup (G i) :=
  prodChar (treeSet p.1 p.2)

private lemma treeChar_injective {i : ℕ} : Function.Injective (@treeChar i) :=
  prodChar_injective.comp treeSet_injective

private noncomputable def S (i : ℕ) : Finset (CharGroup (G i)) :=
  (Finset.univ : Finset (Leaf i × Finset (Fin i))).image treeChar

private lemma card_S (i : ℕ) : (S i).card = 4 ^ i := by
  rw [S, Finset.card_image_of_injective _ treeChar_injective, Finset.card_univ,
    Fintype.card_prod, Fintype.card_pi_const, card_int_units, Fintype.card_finset,
    Fintype.card_fin, ← mul_pow]
  norm_num

private lemma S_galois_stable (i : ℕ) :
    ∀ s ∈ S i, ∀ σ : QBar ≃ₐ[ℚ] QBar, galoisConj σ s ∈ S i := by
  intro s hs σ
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
  rw [treeChar, galoisConj_prodChar]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ p)

private lemma closure_S_eq_top (i : ℕ) :
    Subgroup.closure (S i : Set (CharGroup (G i))) = ⊤ := by
  have hcoord : ∀ u : Node (i + 1),
      coordChar u ∈ Subgroup.closure (S i : Set (CharGroup (G i))) := by
    rintro ⟨⟨k, hk⟩, w⟩
    let v : Leaf i := fun t => if ht : t.1 < k then w ⟨t.1, ht⟩ else 1
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with hki | hlt
    · subst hki
      have hleaf : leafNode v = (⟨⟨k, hk⟩, w⟩ : Node (k + 1)) := by
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext t
        have ht : t.1 < k := t.2
        simp [leafNode, v, ht]
      have hmem : treeChar (v, ∅) ∈ S k :=
        Finset.mem_image_of_mem _ (Finset.mem_univ (v, ∅))
      have heq : treeChar (v, ∅) = coordChar (⟨⟨k, hk⟩, w⟩ : Node (k + 1)) := by
        simp [treeChar, treeSet, prodChar, hleaf]
      rw [← heq]
      exact Subgroup.subset_closure hmem
    · have hanc : anc v ⟨k, hlt⟩ = (⟨⟨k, hk⟩, w⟩ : Node (i + 1)) := by
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext t
        have ht : t.1 < k := t.2
        simp [anc, v, ht]
      have hmem0 : treeChar (v, ∅) ∈ S i :=
        Finset.mem_image_of_mem _ (Finset.mem_univ (v, ∅))
      have hmem1 : treeChar (v, ({⟨k, hlt⟩} : Finset (Fin i))) ∈ S i :=
        Finset.mem_image_of_mem _ (Finset.mem_univ (v, ({⟨k, hlt⟩} : Finset (Fin i))))
      have heq0 : treeChar (v, ∅) = coordChar (leafNode v) := by
        simp [treeChar, treeSet, prodChar]
      have hne : leafNode v ≠ anc v ⟨k, hlt⟩ := by
        intro h
        have := congrArg (fun x : Node (i + 1) => x.1.1) h
        simp only [leafNode, anc] at this
        omega
      have heq1 : treeChar (v, ({⟨k, hlt⟩} : Finset (Fin i))) =
          coordChar (leafNode v) * coordChar (anc v ⟨k, hlt⟩) := by
        simp only [treeChar, treeSet, prodChar, Finset.image_singleton]
        exact Finset.prod_pair hne
      have h0 : coordChar (leafNode v) ∈ Subgroup.closure (S i : Set (CharGroup (G i))) := by
        rw [← heq0]; exact Subgroup.subset_closure hmem0
      have h1 : coordChar (leafNode v) * coordChar (anc v ⟨k, hlt⟩) ∈
          Subgroup.closure (S i : Set (CharGroup (G i))) := by
        rw [← heq1]; exact Subgroup.subset_closure hmem1
      have h2 := Subgroup.mul_mem _ (Subgroup.inv_mem _ h0) h1
      rw [inv_mul_cancel_left, hanc] at h2
      exact h2
  rw [eq_top_iff]
  intro χ _
  obtain ⟨A, rfl⟩ := prodChar_surjective χ
  exact Subgroup.prod_mem _ fun u _ => hcoord u

private lemma card_closure_S (i : ℕ) :
    Nat.card ↥(Subgroup.closure (S i : Set (CharGroup (G i)))) = Fintype.card (G i) := by
  rw [closure_S_eq_top]
  have heq : (⊤ : Subgroup (CharGroup (G i))) ≃ CharGroup (G i) :=
    Subgroup.topEquiv.toEquiv
  rw [Nat.card_congr heq, card_charGroup]

private lemma cond_i :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
      c * (Fintype.card (G i) : ℝ) ^ (1 - ε) ≤
        (Nat.card ↥(Subgroup.closure (S i : Set (CharGroup (G i)))) : ℝ) := by
  intro ε hε
  refine ⟨1, zero_lt_one, 0, fun i _ => ?_⟩
  rw [one_mul, card_closure_S]
  have h1 : (1 : ℝ) ≤ (Fintype.card (G i) : ℝ) := by
    rw [card_G]
    exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (2 ^ (i + 1) - 1))
  calc
    (Fintype.card (G i) : ℝ) ^ (1 - ε)
        ≤ (Fintype.card (G i) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    _ = (Fintype.card (G i) : ℝ) := Real.rpow_one _

/-! Decision-tree evaluation and condition (iii) with T = {1, -1} -/

private def followAux {i : ℕ} (g : G i) : ∀ (m : ℕ), m ≤ i → (Fin m → ℤˣ)
  | 0, _ => Fin.elim0
  | m + 1, hm =>
    let prev := followAux g m (Nat.le_of_succ_le hm)
    fun t =>
      if ht : t.1 < m then prev ⟨t.1, ht⟩
      else g ⟨⟨m, Nat.lt_succ_of_lt hm⟩, prev⟩

private lemma followAux_prefix {i : ℕ} (g : G i) :
    ∀ (m : ℕ) (hm : m ≤ i) (k : ℕ) (hk : k ≤ m) (t : Fin k),
      followAux g m hm ⟨t.1, lt_of_lt_of_le t.2 hk⟩ =
        followAux g k (le_trans hk hm) t := by
  intro m
  induction m with
  | zero =>
    intro hm k hk t
    have : k = 0 := Nat.le_zero.mp hk
    subst this
    exact Fin.elim0 t
  | succ m ih =>
    intro hm k hk t
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · have hkm : k ≤ m := Nat.lt_succ_iff.mp hlt
      have ht : t.1 < m := lt_of_lt_of_le t.2 hkm
      simp only [followAux, ht, ↓reduceDIte]
      exact ih (Nat.le_of_succ_le hm) k hkm t

private def follow {i : ℕ} (g : G i) : Leaf i :=
  followAux g i le_rfl

private lemma follow_spec {i : ℕ} (g : G i) (j : Fin i) :
    g (anc (follow g) j) = follow g j := by
  have h1 : follow g j =
      followAux g (j.1 + 1) (Nat.succ_le_of_lt j.2) ⟨j.1, Nat.lt_succ_self j.1⟩ := by
    exact followAux_prefix g i le_rfl (j.1 + 1) (Nat.succ_le_of_lt j.2)
      ⟨j.1, Nat.lt_succ_self j.1⟩
  have h2 : followAux g (j.1 + 1) (Nat.succ_le_of_lt j.2) ⟨j.1, Nat.lt_succ_self j.1⟩ =
      g ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, followAux g j.1 (Nat.le_of_lt j.2)⟩ := by
    simp [followAux]
  have hanc : anc (follow g) j =
      (⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, followAux g j.1 (Nat.le_of_lt j.2)⟩ : Node (i + 1)) := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext t
    exact followAux_prefix g i le_rfl j.1 (Nat.le_of_lt j.2) t
  rw [h1, h2, hanc]

private lemma follow_unique {i : ℕ} (g : G i) (v : Leaf i)
    (hv : ∀ j : Fin i, g (anc v j) = v j) : v = follow g := by
  funext ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hanc : anc v ⟨k, hk⟩ = anc (follow g) ⟨k, hk⟩ := by
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext t
      exact ih t.1 t.2 (lt_trans t.2 hk)
    rw [← hv ⟨k, hk⟩, hanc, follow_spec g]

private noncomputable def coeff {i : ℕ} (p : Leaf i × Finset (Fin i)) : QBar :=
  ((2 : QBar) ^ i)⁻¹ * ∏ j ∈ p.2, ((p.1 j : ℤ) : QBar)

private lemma int_unit_cast_ne_zero (u : ℤˣ) : ((u : ℤ) : QBar) ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp

private lemma coeff_ne_zero {i : ℕ} (p : Leaf i × Finset (Fin i)) : coeff p ≠ 0 := by
  unfold coeff
  refine mul_ne_zero ?_ ?_
  · exact inv_ne_zero (pow_ne_zero i (by norm_num : (2 : QBar) ≠ 0))
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => int_unit_cast_ne_zero (p.1 j)

private noncomputable def a (i : ℕ) (χ : CharGroup (G i)) : QBar :=
  if h : ∃ p : Leaf i × Finset (Fin i), treeChar p = χ then coeff h.choose else 0

private lemma a_treeChar {i : ℕ} (p : Leaf i × Finset (Fin i)) :
    a i (treeChar p) = coeff p := by
  have hex : ∃ q : Leaf i × Finset (Fin i), treeChar q = treeChar p := ⟨p, rfl⟩
  simp only [a, hex, ↓reduceDIte]
  have heq : hex.choose = p := treeChar_injective hex.choose_spec
  rw [heq]

private lemma sum_treeChar_eq {i : ℕ} (g : G i) :
    (∑ s ∈ S i, a i s * ((s g : QBarˣ) : QBar)) = ((g (leafNode (follow g)) : ℤ) : QBar) := by
  rw [S, Finset.sum_image (fun p₁ _ p₂ _ h => treeChar_injective h)]
  simp_rw [a_treeChar]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ v : Leaf i,
      (∑ B : Finset (Fin i), coeff (v, B) * ((treeChar (v, B) g : QBarˣ) : QBar)) =
        if v = follow g then ((g (leafNode v) : ℤ) : QBar) else 0 := by
    intro v
    have hterm : ∀ B : Finset (Fin i),
        coeff (v, B) * ((treeChar (v, B) g : QBarˣ) : QBar) =
          (((2 : QBar) ^ i)⁻¹ * ((g (leafNode v) : ℤ) : QBar)) *
            ∏ j ∈ B, (((v j : ℤ) : QBar) * ((g (anc v j) : ℤ) : QBar)) := by
      intro B
      rw [coeff, treeChar, prodChar_apply_val, treeSet,
        Finset.prod_insert (leafNode_not_mem_anc v B),
        Finset.prod_image (fun j₁ _ j₂ _ h => anc_injective v h),
        Finset.prod_mul_distrib]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hpow : (∑ B : Finset (Fin i),
        ∏ j ∈ B, (((v j : ℤ) : QBar) * ((g (anc v j) : ℤ) : QBar))) =
        ∏ j : Fin i, (1 + ((v j : ℤ) : QBar) * ((g (anc v j) : ℤ) : QBar)) := by
      have hcomm : (∏ j : Fin i, (1 + ((v j : ℤ) : QBar) * ((g (anc v j) : ℤ) : QBar))) =
          ∏ j : Fin i, (((v j : ℤ) : QBar) * ((g (anc v j) : ℤ) : QBar) + 1) :=
        Finset.prod_congr rfl fun j _ => add_comm _ _
      rw [hcomm]
      have := Finset.prod_add (s := (Finset.univ : Finset (Fin i)))
        (f := fun j => ((v j : ℤ) : QBar) * ((g (anc v j) : ℤ) : QBar))
        (g := fun _ => (1 : QBar))
      rw [this]
      simp only [Finset.prod_const_one, mul_one, Finset.powerset_univ]
    rw [hpow]
    by_cases hv : v = follow g
    · rw [if_pos hv]
      have hprod : (∏ j : Fin i, (1 + ((v j : ℤ) : QBar) * ((g (anc v j) : ℤ) : QBar))) =
          (2 : QBar) ^ i := by
        have hfac : ∀ j : Fin i,
            (1 + ((v j : ℤ) : QBar) * ((g (anc v j) : ℤ) : QBar)) = 2 := by
          intro j
          rw [hv, follow_spec g]
          rcases Int.units_eq_one_or (follow g j) with h1 | h1 <;> rw [h1] <;> norm_num
        simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod]
      have h2ne : (2 : QBar) ^ i ≠ 0 := pow_ne_zero i (by norm_num : (2 : QBar) ≠ 0)
      field_simp [h2ne]
    · rw [if_neg hv]
      have hne_all : ∃ j : Fin i, g (anc v j) ≠ v j := by
        by_contra hall
        push Not at hall
        exact hv (follow_unique g v hall)
      obtain ⟨j₀, hj₀⟩ := hne_all
      have hzero : (1 + ((v j₀ : ℤ) : QBar) * ((g (anc v j₀) : ℤ) : QBar)) = 0 := by
        rcases Int.units_eq_one_or (v j₀) with hv1 | hvm1 <;>
          rcases Int.units_eq_one_or (g (anc v j₀)) with hg1 | hgm1
        · exact (hj₀ (by rw [hv1, hg1])).elim
        · rw [hv1, hgm1]; norm_num
        · rw [hvm1, hg1]; norm_num
        · exact (hj₀ (by rw [hvm1, hgm1])).elim
      have hprod0 : (∏ j : Fin i, (1 + ((v j : ℤ) : QBar) * ((g (anc v j) : ℤ) : QBar))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) hzero
      rw [hprod0, mul_zero]
  simp_rw [hinner]
  simp

private lemma cond_iii :
    ∃ T : Finset QBar, ∀ i : ℕ, ∃ a' : CharGroup (G i) → QBar,
      (∀ s ∈ S i, a' s ≠ 0) ∧
      ∀ g : G i, (∑ s ∈ S i, a' s * ((s g : QBarˣ) : QBar)) ∈ T := by
  refine ⟨{1, -1}, fun i => ⟨a i, ?_, ?_⟩⟩
  · intro s hs
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
    rw [a_treeChar]
    exact coeff_ne_zero p
  · intro g
    rw [sum_treeChar_eq]
    rcases Int.units_eq_one_or (g (leafNode (follow g))) with h1 | hm1
    · simp [h1]
    · simp [hm1]

/-! Asymptotic refutation of any power lower bound |S i| ≫ |G i|^δ -/

private lemma sq_le_two_pow : ∀ t : ℕ, 4 ≤ t → t * t ≤ 2 ^ t := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le ht with h4 | hgt
    · have : t = 3 := by omega
      subst this; decide
    · have hih := ih (by omega)
      have hlin : 2 * t + 1 ≤ t * t := by nlinarith
      rw [pow_succ]
      nlinarith

private lemma no_power_lower_bound :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
      c * (Fintype.card (G i) : ℝ) ^ δ ≤ ((S i).card : ℝ) := by
  rintro ⟨δ, hδ, c, hc, N, hbound⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (1 / δ)
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, Nat.cast_zero] at hm
    have : 0 < 1 / δ := div_pos zero_lt_one hδ
    linarith
  have hmδ : (1 : ℝ) ≤ δ * (m : ℝ) := by
    have h1 := (div_le_iff₀ hδ).mp hm
    linarith
  have hcm_pos : 0 < c ^ m := pow_pos hc m
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / c ^ m)
  have hK2 : (1 : ℝ) < c ^ m * (2 : ℝ) ^ K := by
    have h1 : (K : ℝ) < (2 : ℝ) ^ K := by
      exact_mod_cast (Nat.lt_two_pow_self : K < 2 ^ K)
    have h2 : 1 / c ^ m < (2 : ℝ) ^ K := lt_trans hK h1
    have h3 := (div_lt_iff₀ hcm_pos).mp h2
    linarith
  let i : ℕ := max N (2 * m + K + 4)
  have hiN : N ≤ i := le_max_left _ _
  have hiB : 2 * m + K + 4 ≤ i := le_max_right _ _
  have hexp : 2 * m * i + K ≤ 2 ^ (i + 1) - 1 := by
    have hsq := sq_le_two_pow (i + 1) (by omega)
    have hmul : 2 * m * i + K + 1 ≤ (i + 1) * (i + 1) := by nlinarith
    omega
  have hb := hbound i hiN
  rw [card_G, card_S] at hb
  have hpow_le : (c * ((2 ^ (2 ^ (i + 1) - 1) : ℕ) : ℝ) ^ δ) ^ m ≤ (((4 ^ i : ℕ) : ℝ)) ^ m :=
    pow_le_pow_left₀ (by positivity) hb m
  have hbase_ge : (1 : ℝ) ≤ ((2 ^ (2 ^ (i + 1) - 1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (2 ^ (i + 1) - 1))
  have hrpow : ((2 ^ (2 ^ (i + 1) - 1) : ℕ) : ℝ) ≤
      (((2 ^ (2 ^ (i + 1) - 1) : ℕ) : ℝ) ^ δ) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    calc
      ((2 ^ (2 ^ (i + 1) - 1) : ℕ) : ℝ)
          = ((2 ^ (2 ^ (i + 1) - 1) : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((2 ^ (2 ^ (i + 1) - 1) : ℕ) : ℝ) ^ (δ * (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hbase_ge hmδ
  have hbig : (2 : ℝ) ^ (2 * m * i + K) ≤ ((2 ^ (2 ^ (i + 1) - 1) : ℕ) : ℝ) := by
    push_cast
    exact pow_le_pow_right₀ (by norm_num) hexp
  have hrhs : (((4 ^ i : ℕ) : ℝ)) ^ m = (2 : ℝ) ^ (2 * m * i) := by
    push_cast
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, ← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [mul_pow, hrhs] at hpow_le
  have hchain : c ^ m * (2 : ℝ) ^ (2 * m * i + K) ≤ (2 : ℝ) ^ (2 * m * i) := by
    calc
      c ^ m * (2 : ℝ) ^ (2 * m * i + K)
          ≤ c ^ m * ((2 ^ (2 ^ (i + 1) - 1) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hbig hcm_pos.le
      _ ≤ c ^ m * (((2 ^ (2 ^ (i + 1) - 1) : ℕ) : ℝ) ^ δ) ^ m :=
            mul_le_mul_of_nonneg_left hrpow hcm_pos.le
      _ ≤ (2 : ℝ) ^ (2 * m * i) := hpow_le
  rw [pow_add] at hchain
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * m * i) := by positivity
  nlinarith

end OMA.P_mo_273528

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273528.main) := by
  intro h
  exact OMA.P_mo_273528.no_power_lower_bound
    (h OMA.P_mo_273528.G (fun _ => inferInstance) (fun _ => inferInstance)
      OMA.P_mo_273528.S OMA.P_mo_273528.tendsto_card_G
      OMA.P_mo_273528.cond_i OMA.P_mo_273528.S_galois_stable OMA.P_mo_273528.cond_iii)
