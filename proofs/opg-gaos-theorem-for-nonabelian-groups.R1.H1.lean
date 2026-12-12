import OMAReductions.R_opg_gaos_theorem_for_nonabelian_groups_R1
import Mathlib

/-!
# opg-gaos-theorem-for-nonabelian-groups.R1.H1: Lower bound `s(G) + |G| - 1 ≤ s'(G)`

For any finite group `G`:
1. The admissible set for `s'(G)` is nonempty: by the pigeonhole principle, any sequence of
   length `|G| * (|G| - 1) + 1` contains some element `g ∈ G` at least `|G|` times, and
   `g ^ |G| = 1` by Lagrange's theorem, yielding a product-1 subsequence of length `|G|`.
2. Every admissible length `m` for `s'(G)` satisfies `|G| ≤ m` and `m - (|G| - 1)` is admissible
   for `s(G)`: given any `a : Fin (m - (|G| - 1)) → G`, appending `|G| - 1` copies of `1`
   produces a sequence of length `m`, which has a product-1 subsequence of length `|G|`.
   Dropping the appended `1`s leaves a nonempty subsequence of `a` with product `1`.
   Hence `s(G) ≤ m - (|G| - 1)`, i.e., `s(G) + |G| - 1 ≤ m`.
-/

namespace OMA.Proof_opg_gaos_R1_H1

open OMA.S_opg_gaos_theorem_for_nonabelian_groups

/-- Every sequence of length `|G| * (|G| - 1) + 1` in a finite group `G` has a subsequence of
length `|G|` with product `1` (some element repeats `|G|` times, and `g ^ |G| = 1`). -/
private lemma hasProdOneSubseq_pigeonhole {G : Type*} [Group G] [Fintype G]
    (a : Fin (Fintype.card G * (Fintype.card G - 1) + 1) → G) :
    HasProdOneSubseq a (Fintype.card G) := by
  classical
  let n := Fintype.card G
  have hn : 0 < n := Fintype.card_pos
  have hex : ∃ g : G, n ≤ (Finset.univ.filter (fun i => a i = g)).card := by
    by_contra hall
    push Not at hall
    have hsum : ∑ g : G, (Finset.univ.filter (fun i => a i = g)).card ≤ ∑ _g : G, (n - 1) := by
      refine Finset.sum_le_sum fun g _ => ?_
      have := hall g
      omega
    have hpart : ∑ g : G, (Finset.univ.filter (fun i => a i = g)).card =
        (Finset.univ : Finset (Fin (n * (n - 1) + 1))).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext i; simp
      · intro g₁ _ g₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        exact hne (((Finset.mem_filter.mp hi₁).2).symm.trans (Finset.mem_filter.mp hi₂).2)
    rw [hpart, Finset.card_univ, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at hsum
    change n * (n - 1) + 1 ≤ n * (n - 1) at hsum
    omega
  obtain ⟨g, hg⟩ := hex
  let S := Finset.univ.filter (fun i => a i = g)
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hg
  let e : Fin n ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
  refine ⟨fun i => (e i).1, fun i₁ i₂ h => e.injective (Subtype.ext h), ?_⟩
  have hfun : (fun i : Fin n => a (e i).1) = fun _ => g := by
    ext i
    exact (Finset.mem_filter.mp (hTS (e i).2)).2
  rw [hfun, List.ofFn_const, List.prod_replicate]
  exact pow_card_eq_one

end OMA.Proof_opg_gaos_R1_H1

theorem OMA.solution : OMA.R_opg_gaos_theorem_for_nonabelian_groups_R1.H1 := by
  classical
  open OMA.S_opg_gaos_theorem_for_nonabelian_groups OMA.Proof_opg_gaos_R1_H1 in
  intro G _ _
  let n := Fintype.card G
  have hn : 0 < n := Fintype.card_pos
  have hne : {m : ℕ | ∀ a : Fin m → G, HasProdOneSubseq a n}.Nonempty :=
    ⟨n * (n - 1) + 1, fun a => hasProdOneSubseq_pigeonhole a⟩
  apply le_csInf hne
  intro m hm
  -- First, n ≤ m (since Fin n injects into Fin m via the constant-1 sequence)
  have hnm : n ≤ m := by
    obtain ⟨j, hj, _⟩ := hm (fun _ => (1 : G))
    have hcard := Fintype.card_le_of_injective j hj
    simpa [Fintype.card_fin] using hcard
  let k := m - (n - 1)
  have hkm : k + (n - 1) = m := by dsimp [k]; omega
  -- Show k is admissible for s G
  have hk_mem : k ∈ {t : ℕ | ∀ a : Fin t → G, ∃ ℓ, 0 < ℓ ∧ HasProdOneSubseq a ℓ} := by
    intro a
    let b : Fin m → G := fun i => if hi : i.1 < k then a ⟨i.1, hi⟩ else 1
    obtain ⟨j, hj_inj, hj_prod⟩ := hm b
    -- Filter indices i : Fin n with (j i).1 < k
    let L : List (Fin n) := (List.finRange n).filter (fun i => decide ((j i).1 < k))
    have hL_nodup : L.Nodup := (List.nodup_finRange n).filter _
    have hL_lt : ∀ i ∈ L, (j i).1 < k := by
      intro i hi
      exact of_decide_eq_true (List.mem_filter.mp hi).2
    have hL_pos : 0 < L.length := by
      by_contra h0
      have hlen0 : L.length = 0 := by omega
      have hL_nil : L = [] := List.eq_nil_of_length_eq_zero hlen0
      -- Then every i : Fin n satisfies k ≤ (j i).1, so j maps Fin n injectively into a set of size m - k = n - 1
      have himg : ∀ i : Fin n, k ≤ (j i).1 := by
        intro i
        by_contra hlt
        push Not at hlt
        have hmem : i ∈ L := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hlt⟩
        rw [hL_nil] at hmem
        exact List.not_mem_nil hmem
      let f : Fin n → Fin (n - 1) := fun i => ⟨(j i).1 - k, by have := (j i).2; have := himg i; omega⟩
      have hf : Function.Injective f := by
        intro i₁ i₂ h
        apply hj_inj
        apply Fin.ext
        have h1 := himg i₁
        have h2 := himg i₂
        have hval := congrArg Fin.val h
        dsimp [f] at hval
        omega
      have hle := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_fin] at hle
      omega
    -- Build the injective subsequence of a from L
    let j' : Fin L.length → Fin k := fun t => ⟨(j (L.get t)).1, hL_lt _ (List.get_mem L t)⟩
    have hj'_inj : Function.Injective j' := by
      intro t₁ t₂ h
      have hval : (j (L.get t₁)).1 = (j (L.get t₂)).1 := by
        simpa [j'] using congrArg Fin.val h
      have hget : L.get t₁ = L.get t₂ := hj_inj (Fin.ext hval)
      exact (List.Nodup.get_inj_iff hL_nodup).mp hget
    -- Show product of a ∘ j' equals product of b ∘ j = 1
    have hprod_eq : (List.ofFn (fun t => a (j' t))).prod = (List.ofFn (fun i => b (j i))).prod := by
      have h1 : List.ofFn (fun t => a (j' t)) = L.map (fun i => b (j i)) := by
        apply List.ext_getElem
        · simp
        · intro t ht1 ht2
          have ht : t < L.length := by simpa using ht2
          simp only [List.getElem_ofFn, List.getElem_map]
          have hlt : (j (L[t]'ht)).1 < k := hL_lt _ (List.getElem_mem ht)
          simp [b, j', hlt]
      have h2 : (L.map (fun i => b (j i))).prod = ((List.finRange n).map (fun i => b (j i))).prod := by
        have haux : ∀ (xs : List (Fin n)),
            ((xs.filter (fun i => decide ((j i).1 < k))).map (fun i => b (j i))).prod =
            (xs.map (fun i => b (j i))).prod := by
          intro xs
          induction xs with
          | nil => simp
          | cons x xs ih =>
            by_cases hx : (j x).1 < k
            · simp [hx, ih]
            · simp [hx, b, ih]
        exact haux (List.finRange n)
      have h3 : (List.finRange n).map (fun i => b (j i)) = List.ofFn (fun i => b (j i)) := by
        rw [List.ofFn_eq_map]
      rw [h1, h2, h3]
    refine ⟨L.length, hL_pos, j', hj'_inj, hprod_eq.trans hj_prod⟩
  have hs_le : s G ≤ k := Nat.sInf_le hk_mem
  change s G + n - 1 ≤ m
  omega
