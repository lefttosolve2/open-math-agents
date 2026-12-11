import OMAStatements.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

-- Reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R6 of Minimal graphs with a prescribed number of spanning trees
-- Credit: @zhongyuhaole
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R6

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

private noncomputable def numTwoForests {k : ℕ} (G : SimpleGraph (Fin k)) (u v : Fin k) : ℕ :=
  {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u, v) ∉ F ∧
    (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree}.ncard

private def splitGraph {k : ℕ} (H : SimpleGraph (Fin k)) (w : Fin k) (p : Fin k → Bool) :
    SimpleGraph (Fin (k + 1)) :=
  SimpleGraph.fromRel (fun a b =>
    if ha : a.val < k then
      if hb : b.val < k then
        H.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ ∧
          (⟨a.val, ha⟩ ≠ w ∨ p ⟨b.val, hb⟩ = true) ∧
          (⟨b.val, hb⟩ ≠ w ∨ p ⟨a.val, ha⟩ = true)
      else H.Adj ⟨a.val, ha⟩ w ∧ p ⟨a.val, ha⟩ = false
    else if hb : b.val < k then H.Adj ⟨b.val, hb⟩ w ∧ p ⟨b.val, hb⟩ = false
    else False)

private def setProd (q : ℕ → ℕ) (S : Finset ℕ) : ℕ := ∏ j ∈ S, q j
private def setWeight (a : ℕ → ℕ) (S : Finset ℕ) : ℕ := ∑ j ∈ S, (a j + 1)

private def chain (s : ℕ) : ℕ → List (Finset ℕ)
  | 0 => (List.range (s + 1)).map (fun i => {i})
  | k + 1 => chain s k ++ (chain s k).map (insert (s + 1 + k))

private lemma chain_ne_nil (s k : ℕ) : chain s k ≠ [] := by
  induction k with
  | zero => simp [chain]
  | succ k ih =>
    simp [chain, ih]

private lemma chain_head (s k : ℕ) : (chain s k).head (chain_ne_nil s k) = {0} := by
  induction k with
  | zero =>
    simp [chain, List.range_succ_eq_map]
  | succ k ih =>
    simp only [chain]
    rw [List.head_append_of_ne_nil (chain_ne_nil s k)]
    exact ih

private lemma chain_mem_subset (s k : ℕ) :
    ∀ S ∈ chain s k, S.Nonempty ∧ S ⊆ Finset.range (s + 1 + k) := by
  induction k with
  | zero =>
    intro S hS
    simp only [chain, List.mem_map, List.mem_range] at hS
    obtain ⟨i, hi, rfl⟩ := hS
    refine ⟨Finset.singleton_nonempty i, ?_⟩
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst hx
    simp only [Finset.mem_range]
    omega
  | succ k ih =>
    intro S hS
    simp only [chain, List.mem_append, List.mem_map] at hS
    rcases hS with hS | ⟨S', hS', rfl⟩
    · obtain ⟨hne, hsub⟩ := ih S hS
      refine ⟨hne, Finset.Subset.trans hsub ?_⟩
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    · obtain ⟨_, hsub⟩ := ih S' hS'
      refine ⟨Finset.insert_nonempty _ _, ?_⟩
      intro x hx
      simp only [Finset.mem_insert] at hx
      simp only [Finset.mem_range]
      rcases hx with rfl | hx
      · omega
      · have := Finset.mem_range.mp (hsub hx)
        omega

private lemma chain_getLast_prod_weight (s : ℕ) (q a : ℕ → ℕ) (k : ℕ) :
    setProd q ((chain s k).getLast (chain_ne_nil s k)) =
      q s * ∏ j ∈ Finset.range k, q (s + 1 + j) ∧
    setWeight a ((chain s k).getLast (chain_ne_nil s k)) =
      a s + 1 + ∑ j ∈ Finset.range k, (a (s + 1 + j) + 1) := by
  induction k with
  | zero =>
    have hlast : (chain s 0).getLast (chain_ne_nil s 0) = {s} := by
      simp [chain, List.range_succ]
    rw [hlast]
    simp [setProd, setWeight]
  | succ k ih =>
    have hmap_ne : ((chain s k).map (insert (s + 1 + k))) ≠ [] := by
      simp [chain_ne_nil s k]
    have hlast : (chain s (k + 1)).getLast (chain_ne_nil s (k + 1)) =
        insert (s + 1 + k) ((chain s k).getLast (chain_ne_nil s k)) := by
      simp only [chain]
      rw [List.getLast_append_of_ne_nil _ hmap_ne, List.getLast_map hmap_ne]
    have hmem : (chain s k).getLast (chain_ne_nil s k) ∈ chain s k :=
      List.getLast_mem (chain_ne_nil s k)
    have hnotmem : s + 1 + k ∉ (chain s k).getLast (chain_ne_nil s k) := by
      intro hc
      have hsub := (chain_mem_subset s k _ hmem).2 hc
      simp only [Finset.mem_range] at hsub
      omega
    rw [hlast]
    constructor
    · dsimp only [setProd] at ih ⊢
      rw [Finset.prod_insert hnotmem, ih.1, Finset.prod_range_succ]
      ring
    · dsimp only [setWeight] at ih ⊢
      rw [Finset.sum_insert hnotmem, ih.2, Finset.sum_range_succ]
      omega

private lemma isChain_append_of_join {α : Type*} {R : α → α → Prop}
    {l₁ l₂ : List α} (h1 : l₁ ≠ []) (h2 : l₂ ≠ [])
    (hc1 : List.IsChain R l₁) (hc2 : List.IsChain R l₂)
    (hjoin : R (l₁.getLast h1) (l₂.head h2)) :
    List.IsChain R (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact absurd rfl h1
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl h2
      | cons y ys =>
        simp only [List.getLast_singleton, List.head_cons] at hjoin
        exact List.isChain_cons_cons.mpr ⟨hjoin, hc2⟩
    | cons y ys =>
      have h1' : y :: ys ≠ [] := List.cons_ne_nil y ys
      have hc1' := List.isChain_cons_cons.mp hc1
      have hjoin' : R ((y :: ys).getLast h1') (l₂.head h2) := by
        simpa [List.getLast_cons h1'] using hjoin
      have hrec := ih h1' hc1'.2 hjoin'
      exact List.isChain_cons_cons.mpr ⟨hc1'.1, hrec⟩

private lemma isChain_map_of {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hf : ∀ a b, R a b → S (f a) (f b)) :
    ∀ {l : List α}, List.IsChain R l → List.IsChain S (l.map f) := by
  intro l hl
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have h := List.isChain_cons_cons.mp hl
      exact List.isChain_cons_cons.mpr ⟨hf x y h.1, ih h.2⟩

private lemma chain_isChain (s : ℕ) (q a : ℕ → ℕ)
    (hboot : ∀ j < s, q (j + 1) ≤ 2 * q j ∧ a (j + 1) + 1 ≤ 2 * (a j + 1))
    (hstep : ∀ k : ℕ,
      q 0 * q (s + 1 + k) ≤ 2 * (q s * ∏ j ∈ Finset.range k, q (s + 1 + j)) ∧
      a 0 + a (s + 1 + k) + 2 ≤
        2 * (a s + 1 + ∑ j ∈ Finset.range k, (a (s + 1 + j) + 1))) :
    ∀ k : ℕ, List.IsChain
      (fun S₁ S₂ => setProd q S₂ ≤ 2 * setProd q S₁ ∧ setWeight a S₂ ≤ 2 * setWeight a S₁)
      (chain s k) := by
  intro k
  induction k with
  | zero =>
    have haux : ∀ n : ℕ, n ≤ s → List.IsChain
        (fun S₁ S₂ => setProd q S₂ ≤ 2 * setProd q S₁ ∧ setWeight a S₂ ≤ 2 * setWeight a S₁)
        ((List.range (n + 1)).map (fun i => ({i} : Finset ℕ))) := by
      intro n hn
      induction n with
      | zero => simp
      | succ m ihm =>
        have h1 : ((List.range (m + 1)).map (fun i => ({i} : Finset ℕ))) ≠ [] := by simp
        have h2 : ([({m + 1} : Finset ℕ)]) ≠ [] := by simp
        rw [List.range_succ, List.map_append, List.map_singleton]
        apply isChain_append_of_join h1 h2 (ihm (by omega)) (by simp)
        have hlast : ((List.range (m + 1)).map (fun i => ({i} : Finset ℕ))).getLast h1 = {m} := by
          simp [List.range_succ]
        rw [hlast, List.head_cons]
        simp only [setProd, setWeight, Finset.prod_singleton, Finset.sum_singleton]
        exact hboot m (by omega)
    exact haux s (le_refl s)
  | succ k ih =>
    simp only [chain]
    have h1 := chain_ne_nil s k
    have h2 : ((chain s k).map (insert (s + 1 + k))) ≠ [] := by simp [h1]
    have hmap_ch : List.IsChain
        (fun S₁ S₂ => setProd q S₂ ≤ 2 * setProd q S₁ ∧ setWeight a S₂ ≤ 2 * setWeight a S₁)
        ((chain s k).map (insert (s + 1 + k))) := by
      -- We strengthen with membership in `chain s k`
      have hgen : ∀ l : List (Finset ℕ),
          (∀ S ∈ l, s + 1 + k ∉ S) →
          List.IsChain
            (fun S₁ S₂ => setProd q S₂ ≤ 2 * setProd q S₁ ∧ setWeight a S₂ ≤ 2 * setWeight a S₁) l →
          List.IsChain
            (fun S₁ S₂ => setProd q S₂ ≤ 2 * setProd q S₁ ∧ setWeight a S₂ ≤ 2 * setWeight a S₁)
            (l.map (insert (s + 1 + k))) := by
        intro l hnm hl
        induction l with
        | nil => simp
        | cons x xs ihl =>
          cases xs with
          | nil => simp
          | cons y ys =>
            have h := List.isChain_cons_cons.mp hl
            have hnx : s + 1 + k ∉ x := hnm x (by simp)
            have hny : s + 1 + k ∉ y := hnm y (by simp)
            have hrec := ihl (fun S hS => hnm S (by simp [hS])) h.2
            refine List.isChain_cons_cons.mpr ⟨?_, hrec⟩
            constructor
            · simp only [setProd, Finset.prod_insert hnx, Finset.prod_insert hny]
              calc q (s + 1 + k) * setProd q y
                  ≤ q (s + 1 + k) * (2 * setProd q x) := Nat.mul_le_mul_left _ h.1.1
                _ = 2 * (q (s + 1 + k) * setProd q x) := by ring
            · simp only [setWeight, Finset.sum_insert hnx, Finset.sum_insert hny]
              have := h.1.2
              dsimp [setWeight] at this
              omega
      apply hgen (chain s k) _ ih
      intro S hS hc
      have hsub := (chain_mem_subset s k S hS).2 hc
      simp only [Finset.mem_range] at hsub
      omega
    apply isChain_append_of_join h1 h2 ih hmap_ch
    rw [List.head_map h2, chain_head s k]
    have hne0 : s + 1 + k ∉ ({0} : Finset ℕ) := by simp
    have hlast := chain_getLast_prod_weight s q a k
    rw [hlast.1, hlast.2]
    constructor
    · simp only [setProd, Finset.prod_insert hne0, Finset.prod_singleton]
      rw [Nat.mul_comm]
      exact (hstep k).1
    · simp only [setWeight, Finset.sum_insert hne0, Finset.sum_singleton]
      have := (hstep k).2
      omega

private lemma interval_chain_cover {α : Type*} (lo hi : α → ℕ)
    (l : List α) (hne : l ≠ [])
    (hstep : List.IsChain (fun x y => lo y ≤ hi x) l)
    (n : ℕ) (hlo : lo (l.head hne) ≤ n) (hhi : n ≤ hi (l.getLast hne)) :
    ∃ x ∈ l, lo x ≤ n ∧ n ≤ hi x := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨a, by simp, ?_, ?_⟩
      · simpa using hlo
      · simpa using hhi
    | cons b bs =>
      have hne' : b :: bs ≠ [] := List.cons_ne_nil b bs
      have hch := List.isChain_cons_cons.mp hstep
      simp only [List.head_cons] at hlo
      by_cases hna : n ≤ hi a
      · exact ⟨a, by simp, hlo, hna⟩
      · have hnb : lo b ≤ n := by
          have := hch.1
          omega
        have hhi' : n ≤ hi ((b :: bs).getLast hne') := by
          simpa [List.getLast_cons hne'] using hhi
        obtain ⟨x, hx, hxlo, hxhi⟩ := ih hne' hch.2 hnb hhi'
        exact ⟨x, List.mem_cons_of_mem a hx, hxlo, hxhi⟩

private lemma exists_sum_in_bounds {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (lo hi : ι → ℕ) (hbound : ∀ i ∈ S, lo i ≤ hi i) :
    ∀ t : ℕ, (∑ i ∈ S, lo i) ≤ t → t ≤ (∑ i ∈ S, hi i) →
      ∃ m : ι → ℕ, (∀ i ∈ S, lo i ≤ m i ∧ m i ≤ hi i) ∧ ∑ i ∈ S, m i = t := by
  induction S using Finset.induction_on with
  | empty =>
    intro t h1 h2
    refine ⟨fun _ => 0, by simp, ?_⟩
    simp only [Finset.sum_empty] at h1 h2 ⊢
    omega
  | @insert x s hx ih =>
    intro t h1 h2
    have hbx : lo x ≤ hi x := hbound x (Finset.mem_insert_self x s)
    have hbs : ∀ i ∈ s, lo i ≤ hi i := fun i hi' => hbound i (Finset.mem_insert_of_mem hi')
    rw [Finset.sum_insert hx] at h1 h2
    let mx : ℕ := min (hi x) (t - ∑ i ∈ s, lo i)
    have hmx_lo : lo x ≤ mx := by
      dsimp [mx]
      exact le_min hbx (by omega)
    have hmx_hi : mx ≤ hi x := min_le_left _ _
    have hmx_le_t : mx ≤ t := le_trans (min_le_right _ _) (Nat.sub_le t _)
    have ht'_lo : ∑ i ∈ s, lo i ≤ t - mx := by
      have : mx ≤ t - ∑ i ∈ s, lo i := min_le_right _ _
      omega
    have ht'_hi : t - mx ≤ ∑ i ∈ s, hi i := by
      dsimp [mx]
      by_cases hcmp : hi x ≤ t - ∑ i ∈ s, lo i
      · rw [min_eq_left hcmp]; omega
      · rw [min_eq_right (le_of_not_ge hcmp)]
        have hsum_le : ∑ i ∈ s, lo i ≤ ∑ i ∈ s, hi i := Finset.sum_le_sum hbs
        omega
    obtain ⟨m, hm_b, hm_s⟩ := ih hbs (t - mx) ht'_lo ht'_hi
    refine ⟨Function.update m x mx, ?_, ?_⟩
    · intro i hi'
      simp only [Finset.mem_insert] at hi'
      rcases hi' with rfl | hi'
      · simp [hmx_lo, hmx_hi]
      · have hne : i ≠ x := fun h => hx (h ▸ hi')
        simp [Function.update_of_ne hne, hm_b i hi']
    · rw [Finset.sum_insert hx, Function.update_self]
      have hsum_eq : ∑ i ∈ s, Function.update m x mx i = ∑ i ∈ s, m i := by
        refine Finset.sum_congr rfl fun i hi' => ?_
        have hne : i ≠ x := fun h => hx (h ▸ hi')
        exact Function.update_of_ne hne mx m
      rw [hsum_eq, hm_s]
      omega

private lemma coprime_prod_erase {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (q : ι → ℕ) (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (q i) (q j))
    (i : ι) (hi : i ∈ S) :
    Nat.Coprime (q i) (∏ j ∈ S.erase i, q j) := by
  refine Nat.Coprime.prod_right fun j hj => ?_
  have hj' := Finset.mem_erase.mp hj
  exact hcop i hi j hj'.2 hj'.1.symm

private lemma prod_dvd_of_pairwise_coprime {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (q : ι → ℕ) (d : ℕ)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (q i) (q j))
    (hdvd : ∀ i ∈ S, q i ∣ d) :
    (∏ i ∈ S, q i) ∣ d := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have hcop_x : Nat.Coprime (q x) (∏ i ∈ s, q i) := by
      refine Nat.Coprime.prod_right fun i hi => ?_
      have hne : x ≠ i := fun h => hx (h ▸ hi)
      exact hcop x (Finset.mem_insert_self x s) i (Finset.mem_insert_of_mem hi) hne
    have hdx : q x ∣ d := hdvd x (Finset.mem_insert_self x s)
    have hds : (∏ i ∈ s, q i) ∣ d :=
      ih (fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
         (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))
    exact hcop_x.mul_dvd_of_dvd_of_dvd hdx hds

private lemma exists_crt_residue {m c n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m c) :
    ∃ x : ℕ, x < m ∧ x * c ≡ n [MOD m] := by
  have : NeZero m := ⟨hm.ne'⟩
  have hunit : IsUnit (c : ZMod m) := (ZMod.isUnit_iff_coprime c m).mpr hcop.symm
  let u := hunit.unit
  let z : ZMod m := (n : ZMod m) * (↑(u⁻¹) : ZMod m)
  refine ⟨z.val, ZMod.val_lt z, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  dsimp [z]
  have hmul1 : (↑(u⁻¹) : ZMod m) * (c : ZMod m) = 1 := by
    have hspec : (↑u : ZMod m) = (c : ZMod m) := hunit.unit_spec
    rw [← hspec]
    exact_mod_cast u.inv_mul
  rw [mul_assoc, hmul1, mul_one]

/-- Parallel gluing of `r` non-adjacent two-terminal simple graphs `(G_i, u_i, v_i)` on `k_i`
vertices yields a simple graph on at most `∑ k_i` vertices whose number of spanning trees
equals `∑_i τ(G_i) * ∏_{j ≠ i} F_{G_j}(u_j, v_j)`. -/
def H1 : Prop :=
  ∀ (r : ℕ) (k : Fin r → ℕ) (G : ∀ i : Fin r, SimpleGraph (Fin (k i)))
    (u v : ∀ i : Fin r, Fin (k i)),
    0 < r →
    (∀ i : Fin r, u i ≠ v i ∧ ¬ (G i).Adj (u i) (v i)) →
    ∃ (K : ℕ) (H : SimpleGraph (Fin K)),
      K ≤ ∑ i : Fin r, k i ∧
      numSpanningTrees H =
        ∑ i : Fin r, numSpanningTrees (G i) *
          ∏ j ∈ Finset.univ.erase i,
            {F : Set (Sym2 (Fin (k j))) | F ⊆ (G j).edgeSet ∧ s(u j, v j) ∉ F ∧
              (SimpleGraph.fromEdgeSet (insert s(u j, v j) F)).IsTree}.ncard

/-- Vertex-splitting dual identity: splitting a vertex `w` of a simple graph `H` on `k` vertices
into two non-adjacent terminals `u, v` according to a bipartition `p : Fin k → Bool` of its
incident edges yields a simple graph `G` on `k + 1` vertices with `F_G(u, v) = τ(H)`. -/
def H2 : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)) (w : Fin k) (p : Fin k → Bool),
    let G : SimpleGraph (Fin (k + 1)) :=
      SimpleGraph.fromRel (fun a b =>
        if ha : a.val < k then
          if hb : b.val < k then
            H.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ ∧
              (⟨a.val, ha⟩ ≠ w ∨ p ⟨b.val, hb⟩ = true) ∧
              (⟨b.val, hb⟩ ≠ w ∨ p ⟨a.val, ha⟩ = true)
          else H.Adj ⟨a.val, ha⟩ w ∧ p ⟨a.val, ha⟩ = false
        else if hb : b.val < k then H.Adj ⟨b.val, hb⟩ w ∧ p ⟨b.val, hb⟩ = false
        else False)
    let u : Fin (k + 1) := ⟨w.val, Nat.lt_succ_of_lt w.isLt⟩
    let v : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    u ≠ v ∧ ¬ G.Adj u v ∧
    {F : Set (Sym2 (Fin (k + 1))) | F ⊆ G.edgeSet ∧ s(u, v) ∉ F ∧
      (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree}.ncard = numSpanningTrees H

/-- Doubly-exponentially sparse coprime split-fiber coverage: for every `δ > 0`, there exist a
finite bootstrap index `s` and sequences of pairwise coprime moduli `q j ≥ 2` and quotient floors
`a j ≥ 1` (growing 2-densely up to `s`, then doubly exponentially with `q 0 * q (s+1+k) ≤ 2 * P_k`)
such that every residue `x < q j` and every quotient `m ∈ [a j, 4*(a j + 1)]` is realized as
`τ(splitGraph H w p) = m * q j + x` by splitting a graph `H` on `k` vertices with
`k + 1 ≤ δ * log (q j)` and `τ(H) = q j`. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (s : ℕ) (q a : ℕ → ℕ),
    (∀ j, 2 ≤ q j) ∧ (∀ j, 1 ≤ a j) ∧
    (∀ i j, i ≠ j → Nat.Coprime (q i) (q j)) ∧
    (∀ j < s, q (j + 1) ≤ 2 * q j ∧ a (j + 1) + 1 ≤ 2 * (a j + 1)) ∧
    (∀ k : ℕ,
      q 0 * q (s + 1 + k) ≤ 2 * (q s * ∏ j ∈ Finset.range k, q (s + 1 + j)) ∧
      a 0 + a (s + 1 + k) + 2 ≤
        2 * (a s + 1 + ∑ j ∈ Finset.range k, (a (s + 1 + j) + 1))) ∧
    ∀ j x m, x < q j → a j ≤ m → m ≤ 4 * (a j + 1) →
      ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (w : Fin k) (p : Fin k → Bool),
        ((k + 1 : ℕ) : ℝ) ≤ δ * Real.log (q j : ℝ) ∧
        numSpanningTrees H = q j ∧
        numSpanningTrees (SimpleGraph.fromRel (fun (a' b' : Fin (k + 1)) =>
          if ha : a'.val < k then
            if hb : b'.val < k then
              H.Adj ⟨a'.val, ha⟩ ⟨b'.val, hb⟩ ∧
                (⟨a'.val, ha⟩ ≠ w ∨ p ⟨b'.val, hb⟩ = true) ∧
                (⟨b'.val, hb⟩ ≠ w ∨ p ⟨a'.val, ha⟩ = true)
            else H.Adj ⟨a'.val, ha⟩ w ∧ p ⟨a'.val, ha⟩ = false
          else if hb : b'.val < k then H.Adj ⟨b'.val, hb⟩ w ∧ p ⟨b'.val, hb⟩ = false
          else False)) = m * q j + x

open Filter Asymptotics in
theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.main := by
  intro hpar hvsplit hcov
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨s, q, a, hq2, ha1, hcop, hboot, hstep, hreal⟩ := hcov ε hε
  rw [Filter.eventually_atTop]
  refine ⟨max ((a 0 + 1) * q 0) 2, fun n hn => ?_⟩
  have hn_lo : (a 0 + 1) * q 0 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  -- Pick k = n so the top of chain s k exceeds n
  let L := chain s n
  have hL_ne : L ≠ [] := chain_ne_nil s n
  let lo : Finset ℕ → ℕ := fun S => setWeight a S * setProd q S
  let hi : Finset ℕ → ℕ := fun S => 4 * setWeight a S * setProd q S
  have hL_ch : List.IsChain (fun S₁ S₂ => lo S₂ ≤ hi S₁) L := by
    have hch := chain_isChain s q a hboot hstep n
    refine List.IsChain.imp (fun S₁ S₂ h => ?_) hch
    dsimp [lo, hi]
    calc setWeight a S₂ * setProd q S₂
        ≤ (2 * setWeight a S₁) * (2 * setProd q S₁) := Nat.mul_le_mul h.2 h.1
      _ = 4 * setWeight a S₁ * setProd q S₁ := by ring
  have hlo_head : lo (L.head hL_ne) ≤ n := by
    rw [chain_head s n]
    simpa [lo, setWeight, setProd] using hn_lo
  have hhi_last : n ≤ hi (L.getLast hL_ne) := by
    have hlast := chain_getLast_prod_weight s q a n
    dsimp [hi]
    rw [hlast.1, hlast.2]
    have hpow : 2 ^ n ≤ ∏ j ∈ Finset.range n, q (s + 1 + j) := by
      calc 2 ^ n = ∏ _j ∈ Finset.range n, 2 := by simp
        _ ≤ ∏ j ∈ Finset.range n, q (s + 1 + j) :=
            Finset.prod_le_prod' fun j _ => hq2 (s + 1 + j)
    have hn_lt_pow : n < 2 ^ n := Nat.lt_two_pow_self
    have hqs : 2 ≤ q s := hq2 s
    have hW : 1 ≤ a s + 1 + ∑ j ∈ Finset.range n, (a (s + 1 + j) + 1) := by omega
    have h1 : 2 ^ n ≤ q s * ∏ j ∈ Finset.range n, q (s + 1 + j) :=
      le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.mul_le_mul_left _ hpow)
    have h2 : q s * ∏ j ∈ Finset.range n, q (s + 1 + j) ≤
        4 * (a s + 1 + ∑ j ∈ Finset.range n, (a (s + 1 + j) + 1)) *
          (q s * ∏ j ∈ Finset.range n, q (s + 1 + j)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨S, hS_mem, hS_lo, hS_hi⟩ :=
    interval_chain_cover lo hi L hL_ne hL_ch n hlo_head hhi_last
  have hS_ne : S.Nonempty := (chain_mem_subset s n S hS_mem).1
  let Q : ℕ := setProd q S
  have hQ_pos : 0 < Q := Finset.prod_pos fun j _ => by have := hq2 j; omega
  have hQ_ge2 : 2 ≤ Q := by
    obtain ⟨j₀, hj₀⟩ := hS_ne
    have hrest : 1 ≤ ∏ j ∈ S.erase j₀, q j :=
      Finset.one_le_prod' fun j _ => by have := hq2 j; omega
    have hfac : Q = q j₀ * ∏ j ∈ S.erase j₀, q j := by
      dsimp [Q, setProd]
      rw [← Finset.mul_prod_erase S q hj₀]
    have hqj0 : 2 ≤ q j₀ := hq2 j₀
    rw [hfac]
    exact le_trans hqj0 (Nat.le_mul_of_pos_right _ (by omega))
  -- For each j ∈ S, find CRT residue x j < q j with x j * (∏_{i ∈ S.erase j} q i) ≡ n [MOD q j]
  have hcrt : ∀ j ∈ S, ∃ x : ℕ, x < q j ∧ x * (∏ i ∈ S.erase j, q i) ≡ n [MOD q j] := by
    intro j hj
    have hcj : Nat.Coprime (q j) (∏ i ∈ S.erase j, q i) :=
      coprime_prod_erase S q (fun i _ j' _ hij => hcop i j' hij) j hj
    exact exists_crt_residue (by have := hq2 j; omega) hcj
  choose xf hxf using hcrt
  let x : ℕ → ℕ := fun j => if hj : j ∈ S then xf j hj else 0
  have hx_lt : ∀ j ∈ S, x j < q j := fun j hj => by simp only [x, dif_pos hj]; exact (hxf j hj).1
  have hx_mod : ∀ j ∈ S, x j * (∏ i ∈ S.erase j, q i) ≡ n [MOD q j] := fun j hj => by
    simp only [x, dif_pos hj]; exact (hxf j hj).2
  let S₀ : ℕ := ∑ j ∈ S, x j * ∏ i ∈ S.erase j, q i
  have hS0_lt : S₀ < S.card * Q := by
    have hterm : ∀ j ∈ S, x j * ∏ i ∈ S.erase j, q i < Q := by
      intro j hj
      have hQj_pos : 0 < ∏ i ∈ S.erase j, q i :=
        Finset.prod_pos fun i _ => by have := hq2 i; omega
      have hmul : q j * ∏ i ∈ S.erase j, q i = Q := Finset.mul_prod_erase S q hj
      rw [← hmul]
      exact Nat.mul_lt_mul_of_pos_right (hx_lt j hj) hQj_pos
    calc S₀ = ∑ j ∈ S, x j * ∏ i ∈ S.erase j, q i := rfl
      _ < ∑ _j ∈ S, Q := Finset.sum_lt_sum_of_nonempty hS_ne hterm
      _ = S.card * Q := by simp
  have hW_split : setWeight a S = (∑ j ∈ S, a j) + S.card := by
    dsimp [setWeight]
    rw [Finset.sum_add_distrib]
    simp
  have hS0_lt_n : S₀ < n := by
    have h1 : S.card * Q ≤ lo S := by
      dsimp [lo, Q]
      rw [hW_split, Nat.add_mul]
      omega
    omega
  -- Prove Q ∣ (n - S₀)
  have hQ_dvd : Q ∣ (n - S₀) := by
    refine prod_dvd_of_pairwise_coprime S q (n - S₀)
      (fun i _ j _ hij => hcop i j hij) fun j hj => ?_
    have hS0_mod : S₀ ≡ n [MOD q j] := by
      have hsum_mod : S₀ ≡ x j * ∏ i ∈ S.erase j, q i [MOD q j] := by
        dsimp [S₀]
        rw [← Finset.add_sum_erase S (fun k => x k * ∏ i ∈ S.erase k, q i) hj]
        have hzero : ∑ k ∈ S.erase j, x k * ∏ i ∈ S.erase k, q i ≡ 0 [MOD q j] := by
          rw [Nat.modEq_zero_iff_dvd]
          refine Finset.dvd_sum fun k hk => ?_
          have hkj : j ∈ S.erase k := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1.symm, hj⟩
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem q hkj) _
        simpa using (Nat.ModEq.refl (x j * ∏ i ∈ S.erase j, q i)).add hzero
      exact hsum_mod.trans (hx_mod j hj)
    exact (Nat.modEq_iff_dvd' hS0_lt_n.le).mp hS0_mod
  obtain ⟨t, ht_eq⟩ := hQ_dvd
  -- Check ∑ a j ≤ t ≤ ∑ 4 * (a j + 1)
  have ht_lo : ∑ j ∈ S, a j ≤ t := by
    have h1 : (∑ j ∈ S, a j) * Q + S.card * Q ≤ n := by
      rw [← Nat.add_mul, ← hW_split]
      exact hS_lo
    have h2 : (∑ j ∈ S, a j) * Q < Q * t := by omega
    rw [Nat.mul_comm Q t] at h2
    have hlt := Nat.lt_of_mul_lt_mul_right h2
    omega
  have ht_hi : t ≤ ∑ j ∈ S, 4 * (a j + 1) := by
    have hsum4 : ∑ j ∈ S, 4 * (a j + 1) = 4 * setWeight a S := by
      dsimp [setWeight]
      rw [← Finset.mul_sum]
    rw [hsum4]
    have h1 : Q * t ≤ 4 * setWeight a S * Q := by
      have : Q * t ≤ n := by omega
      exact le_trans this hS_hi
    rw [Nat.mul_comm Q t] at h1
    exact Nat.le_of_mul_le_mul_right h1 hQ_pos
  obtain ⟨m, hm_b, hm_sum⟩ := exists_sum_in_bounds S a (fun j => 4 * (a j + 1))
    (fun j _ => by omega) t ht_lo ht_hi
  -- Realize each block j ∈ S via H3 + H2
  have hblk : ∀ j ∈ S, ∃ (k : ℕ) (G : SimpleGraph (Fin (k + 1))) (u v : Fin (k + 1)),
      ((k + 1 : ℕ) : ℝ) ≤ ε * Real.log (q j : ℝ) ∧
      u ≠ v ∧ ¬ G.Adj u v ∧
      numSpanningTrees G = m j * q j + x j ∧
      numTwoForests G u v = q j := by
    intro j hj
    obtain ⟨k, H, w, p, hk_le, htauH, htauG⟩ :=
      hreal j (x j) (m j) (hx_lt j hj) (hm_b j hj).1 (hm_b j hj).2
    have hvs := hvsplit k H w p
    refine ⟨k, splitGraph H w p, ⟨w.val, Nat.lt_succ_of_lt w.isLt⟩, ⟨k, Nat.lt_succ_self k⟩,
      hk_le, hvs.1, hvs.2.1, htauG, ?_⟩
    simpa [numTwoForests, splitGraph, htauH] using hvs.2.2
  choose kf Gf uf vf hblkp using hblk
  -- Index S by Fin r
  let r : ℕ := S.card
  have hr_pos : 0 < r := Finset.card_pos.mpr hS_ne
  let e : Fin r ≃ {j : ℕ // j ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let kb : Fin r → ℕ := fun i => kf (e i).1 (e i).2 + 1
  let Gb : ∀ i : Fin r, SimpleGraph (Fin (kb i)) := fun i => Gf (e i).1 (e i).2
  let ub : ∀ i : Fin r, Fin (kb i) := fun i => uf (e i).1 (e i).2
  let vb : ∀ i : Fin r, Fin (kb i) := fun i => vf (e i).1 (e i).2
  obtain ⟨K, Gtot, hK_le, htau_tot⟩ := hpar r kb Gb ub vb hr_pos (fun i =>
    ⟨(hblkp (e i).1 (e i).2).2.1, (hblkp (e i).1 (e i).2).2.2.1⟩)
  -- Show numSpanningTrees Gtot = n
  have htau_eq_n : numSpanningTrees Gtot = n := by
    rw [htau_tot]
    have hterm_eq : ∀ i : Fin r,
        numSpanningTrees (Gb i) *
          ∏ j ∈ Finset.univ.erase i, numTwoForests (Gb j) (ub j) (vb j) =
        (m (e i).1 * q (e i).1 + x (e i).1) * ∏ j ∈ S.erase (e i).1, q j := by
      intro i
      have h1 : numSpanningTrees (Gb i) = m (e i).1 * q (e i).1 + x (e i).1 :=
        (hblkp (e i).1 (e i).2).2.2.2.1
      have h2 : ∏ j ∈ Finset.univ.erase i, numTwoForests (Gb j) (ub j) (vb j) =
          ∏ j ∈ S.erase (e i).1, q j := by
        have hF : ∀ j : Fin r, numTwoForests (Gb j) (ub j) (vb j) = q (e j).1 :=
          fun j => (hblkp (e j).1 (e j).2).2.2.2.2
        simp_rw [hF]
        refine Finset.prod_nbij (fun j => (e j).1) ?_ ?_ ?_ ?_
        · intro j hj
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          exact Finset.mem_erase.mpr ⟨fun h => hne (e.injective (Subtype.ext h)), (e j).2⟩
        · intro j₁ _ j₂ _ h
          exact e.injective (Subtype.ext h)
        · intro y hy
          obtain ⟨hyne, hyS⟩ := Finset.mem_erase.mp hy
          refine ⟨e.symm ⟨y, hyS⟩, ?_, ?_⟩
          · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro h
            have h' : (⟨y, hyS⟩ : {j // j ∈ S}) = e i := by
              simpa using congrArg e h
            exact hyne (congrArg Subtype.val h')
          · simp
        · intro _ _; rfl
      rw [h1, h2]
    have hsum_fin :
        ∑ i : Fin r, numSpanningTrees (Gb i) *
          ∏ j ∈ Finset.univ.erase i,
            {F : Set (Sym2 (Fin (kb j))) | F ⊆ (Gb j).edgeSet ∧ s(ub j, vb j) ∉ F ∧
              (SimpleGraph.fromEdgeSet (insert s(ub j, vb j) F)).IsTree}.ncard =
        ∑ j ∈ S, (m j * q j + x j) * ∏ i ∈ S.erase j, q i := by
      have hrew : ∀ i : Fin r,
          numSpanningTrees (Gb i) *
            ∏ j ∈ Finset.univ.erase i,
              {F : Set (Sym2 (Fin (kb j))) | F ⊆ (Gb j).edgeSet ∧ s(ub j, vb j) ∉ F ∧
                (SimpleGraph.fromEdgeSet (insert s(ub j, vb j) F)).IsTree}.ncard =
          (m (e i).1 * q (e i).1 + x (e i).1) * ∏ j ∈ S.erase (e i).1, q j :=
        fun i => hterm_eq i
      simp_rw [hrew]
      refine Finset.sum_nbij (fun i => (e i).1) ?_ ?_ ?_ ?_
      · intro i _; exact (e i).2
      · intro i₁ _ i₂ _ h; exact e.injective (Subtype.ext h)
      · intro y hy; exact ⟨e.symm ⟨y, hy⟩, Finset.mem_univ _, by simp⟩
      · intro _ _; rfl
    rw [hsum_fin]
    have hexpand : ∑ j ∈ S, (m j * q j + x j) * ∏ i ∈ S.erase j, q i =
        (∑ j ∈ S, m j) * Q + S₀ := by
      have hterm2 : ∀ j ∈ S, (m j * q j + x j) * ∏ i ∈ S.erase j, q i =
          m j * Q + x j * ∏ i ∈ S.erase j, q i := by
        intro j hj
        rw [Nat.add_mul, Nat.mul_assoc, Finset.mul_prod_erase S q hj]
        rfl
      rw [Finset.sum_congr rfl hterm2, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hexpand, hm_sum, Nat.mul_comm t Q, ← ht_eq]
    omega
  -- Bound K ≤ ε * Real.log n
  have hα_le : α n ≤ K := Nat.sInf_le ⟨Gtot, htau_eq_n⟩
  have hK_real : (K : ℝ) ≤ ε * Real.log (n : ℝ) := by
    have hK_sum : (K : ℝ) ≤ ∑ i : Fin r, (kb i : ℝ) := by exact_mod_cast hK_le
    have hsum_kb : ∑ i : Fin r, (kb i : ℝ) ≤ ∑ i : Fin r, ε * Real.log (q (e i).1 : ℝ) :=
      Finset.sum_le_sum fun i _ => (hblkp (e i).1 (e i).2).1
    have hsum_S : ∑ i : Fin r, Real.log (q (e i).1 : ℝ) = ∑ j ∈ S, Real.log (q j : ℝ) := by
      refine Finset.sum_nbij (fun i => (e i).1) ?_ ?_ ?_ ?_
      · intro i _; exact (e i).2
      · intro i₁ _ i₂ _ h; exact e.injective (Subtype.ext h)
      · intro y hy; exact ⟨e.symm ⟨y, hy⟩, Finset.mem_univ _, by simp⟩
      · intro _ _; rfl
    have hlog_prod : ∑ j ∈ S, Real.log (q j : ℝ) = Real.log (Q : ℝ) := by
      rw [← Real.log_prod (fun j _ => by
        have : 2 ≤ q j := hq2 j
        exact_mod_cast (show q j ≠ 0 by omega))]
      congr 1
      dsimp [Q, setProd]
      push_cast
      rfl
    have hQ_le_n : (Q : ℝ) ≤ (n : ℝ) := by
      have h1 : Q ≤ lo S := by
        dsimp [lo]
        have hW : 1 ≤ setWeight a S := by
          obtain ⟨j₀, hj₀⟩ := hS_ne
          calc 1 ≤ a j₀ + 1 := by omega
            _ ≤ ∑ j ∈ S, (a j + 1) :=
              Finset.single_le_sum (f := fun j => a j + 1) (fun _ _ => Nat.zero_le _) hj₀
        exact Nat.le_mul_of_pos_left Q (by omega)
      exact_mod_cast (le_trans h1 hS_lo)
    have hlog_le : Real.log (Q : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast hQ_pos) hQ_le_n
    calc (K : ℝ) ≤ ∑ i : Fin r, (kb i : ℝ) := hK_sum
      _ ≤ ∑ i : Fin r, ε * Real.log (q (e i).1 : ℝ) := hsum_kb
      _ = ε * ∑ i : Fin r, Real.log (q (e i).1 : ℝ) := by rw [← Finset.mul_sum]
      _ = ε * Real.log (Q : ℝ) := by rw [hsum_S, hlog_prod]
      _ ≤ ε * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hlog_le hε.le
  have hα_bound : (α n : ℝ) ≤ ε * Real.log (n : ℝ) :=
    le_trans (by exact_mod_cast hα_le) hK_real
  simp only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (α n : ℝ) by positivity),
    abs_of_nonneg hlogn_pos.le]
  exact hα_bound

end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R6
