import OMAReductions.R_arxiv_2609_08012_R1

/-!
# Structural Reduction of `arxiv-2609.08012.R1.H2` (Kalai's Tight-Tree Counting Conjecture)

For `r ≥ 3` and `t ≥ 2`, this module establishes four unconditional results toward
`OMA.R_arxiv_2609_08012_R1.H2` (Conjecture 2 of Mubayi-Verstraete, arXiv:2609.08012) and
reduces the remaining open cases to two concrete hypotheses:

1. **Boundary & small-host regimes (`d = t - 1` and `n < t + r - 1`)**: proved unconditionally
   across all `r ≥ 3`, `t ≥ 2`, `n ≥ r`, `host`, and `tree` via `(r)*choose(n, r) =
   (n - r + 1)*choose(n, r - 1)`.
2. **Algebraic supporting-tangent inequality for `fallingFactorial`**: proved unconditionally
   for all `t ≥ 1`, `d ≥ t - 1`, both above `t - 1` (by algebraic induction) and below `t - 1`,
   yielding `fallingFactorial d t + fallingDeriv d t * (k - d) ≤ k.descFactorial t` for all `k : ℕ`.
3. **All tight stars (`r ≥ 3, t ≥ 2`) and all `t = 2` tight trees**: proved unconditionally via
   structural star characterization, exact `(r - 1)`-codegree fiber counting, handshaking, and
   the falling-factorial tangent inequality.
4. **All `t = 3` hypergraph tight trees reduced to 2-uniform graph `P_3` counting (`H1`)**:
   non-star 3-edge tight trees are classified as `(r - 2)`-core suspensions of a 4-vertex path,
   and exact `(r - 2)`-link-graph double counting plus tangent-line averaging reduces all `r ≥ 3`
   to the 2-uniform graph `P_3` bound `H1`, leaving `t ≥ 4` non-star tight trees as `H2`.
-/

namespace OMA.R_arxiv_2609_08012_R1_H2_R1

open OMA.S_arxiv_2609_08012
open scoped BigOperators

/-! ## Section 1: Binomial identities and boundary regimes (`d = t - 1` and `n < t + r - 1`) -/

private lemma fallingFactorial_nat_eq_zero_of_lt {k t : ℕ} (hk : k < t) :
    fallingFactorial (k : ℝ) t = 0 := by
  unfold fallingFactorial
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hk) (sub_self (k : ℝ))

private lemma boundary_d_eq {n r t : ℕ} (ht : 0 < t) {d : ℝ} (hd : d = ((t - 1 : ℕ) : ℝ))
    (host : Finset (Finset (Fin n))) (tree : Finset (Finset (Fin (t + r - 1)))) :
    ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * fallingFactorial d t ≤
      (labelledCopies tree host : ℝ) := by
  rw [hd, fallingFactorial_nat_eq_zero_of_lt (by omega : t - 1 < t), mul_zero]
  exact Nat.cast_nonneg _

private lemma uniform_card_le_choose {n r : ℕ} (host : Finset (Finset (Fin n)))
    (hhost : IsUniform r host) :
    host.card ≤ n.choose r := by
  have hsub : host ⊆ (Finset.univ : Finset (Fin n)).powersetCard r := by
    intro e he
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ e, hhost e he⟩
  calc host.card
      ≤ ((Finset.univ : Finset (Fin n)).powersetCard r).card := Finset.card_le_card hsub
    _ = n.choose r := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma mul_choose_eq_sub_mul_choose {n r : ℕ} (hr1 : 1 ≤ r) :
    r * n.choose r = (n - (r - 1)) * n.choose (r - 1) := by
  have h1 : r = (r - 1) + 1 := by omega
  have h := Nat.choose_succ_right_eq n (r - 1)
  rw [← h1] at h
  linarith

private lemma choose_self_sub_one {r : ℕ} (hr1 : 1 ≤ r) :
    r.choose (r - 1) = r := by
  have h := mul_choose_eq_sub_mul_choose (n := r) (r := r) hr1
  have hsub : r - (r - 1) = 1 := by omega
  rw [Nat.choose_self, hsub, mul_one, one_mul] at h
  exact h.symm

private lemma two_mul_choose_sub_two {r : ℕ} (hr : 3 ≤ r) :
    2 * r.choose (r - 2) = r * (r - 1) := by
  have h := mul_choose_eq_sub_mul_choose (n := r) (r := r - 1) (by omega)
  have hsub1 : r - 1 - 1 = r - 2 := by omega
  have hsub2 : r - (r - 2) = 2 := by omega
  rw [hsub1, hsub2, choose_self_sub_one (by omega)] at h
  linarith

private lemma small_n_case {n r t : ℕ} (hr : 3 ≤ r) (hrn : r ≤ n) (ht : 2 ≤ t)
    (hsmall : n < t + r - 1) {d : ℝ} (hd : ((t - 1 : ℕ) : ℝ) ≤ d)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform r host)
    (hcard : d / (r : ℝ) * (n.choose (r - 1) : ℝ) ≤ (host.card : ℝ))
    (tree : Finset (Finset (Fin (t + r - 1)))) :
    ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * fallingFactorial d t ≤
      (labelledCopies tree host : ℝ) := by
  have hle_choose : (host.card : ℝ) ≤ (n.choose r : ℝ) := by
    exact_mod_cast uniform_card_le_choose host hhost
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hmul1 : d * (n.choose (r - 1) : ℝ) ≤ (r : ℝ) * (n.choose r : ℝ) := by
    have h1 : d / (r : ℝ) * (n.choose (r - 1) : ℝ) ≤ (n.choose r : ℝ) :=
      le_trans hcard hle_choose
    have h2 := mul_le_mul_of_nonneg_left h1 hr_pos.le
    have hlhs : (r : ℝ) * (d / (r : ℝ) * (n.choose (r - 1) : ℝ)) =
        d * (n.choose (r - 1) : ℝ) := by
      field_simp [hr_pos.ne']
    linarith
  have habs : (r : ℝ) * (n.choose r : ℝ) =
      ((n - (r - 1) : ℕ) : ℝ) * (n.choose (r - 1) : ℝ) := by
    exact_mod_cast mul_choose_eq_sub_mul_choose (n := n) (r := r) (by omega)
  have hch_pos_nat : 0 < n.choose (r - 1) := Nat.choose_pos (by omega)
  have hch_pos : (0 : ℝ) < (n.choose (r - 1) : ℝ) := by exact_mod_cast hch_pos_nat
  have hd_le_sub : d ≤ ((n - (r - 1) : ℕ) : ℝ) := by nlinarith
  have hsub_le : ((n - (r - 1) : ℕ) : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show n - (r - 1) ≤ t - 1 by omega)
  have hd_eq : d = ((t - 1 : ℕ) : ℝ) := by linarith
  exact boundary_d_eq (by omega) hd_eq host tree

/-! ## Section 2: Algebraic convexity and tangent inequality for `fallingFactorial` -/

private noncomputable def fallingDeriv (d : ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range t, ∏ j ∈ (Finset.range t).erase i, (d - (j : ℝ))

private lemma fallingFactorial_succ (x : ℝ) (t : ℕ) :
    fallingFactorial x (t + 1) = fallingFactorial x t * (x - (t : ℝ)) := by
  unfold fallingFactorial
  exact Finset.prod_range_succ _ t

private lemma fallingDeriv_succ (d : ℝ) (t : ℕ) :
    fallingDeriv d (t + 1) = fallingDeriv d t * (d - (t : ℝ)) + fallingFactorial d t := by
  unfold fallingDeriv fallingFactorial
  rw [Finset.sum_range_succ]
  have herase_top : (Finset.range (t + 1)).erase t = Finset.range t := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_range]
    omega
  rw [herase_top]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi_lt : i < t := Finset.mem_range.mp hi
  have herase_i : (Finset.range (t + 1)).erase i = insert t ((Finset.range t).erase i) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]
    omega
  have hnotmem : t ∉ (Finset.range t).erase i := by
    simp [Finset.mem_erase]
  rw [herase_i, Finset.prod_insert hnotmem, mul_comm]

private lemma fallingDeriv_nonneg {d : ℝ} {t : ℕ} (hd : ((t - 1 : ℕ) : ℝ) ≤ d) :
    0 ≤ fallingDeriv d t := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.prod_nonneg
  intro j hj
  have hj_lt : j < t := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
  have hj_le : (j : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show j ≤ t - 1 by omega)
  linarith

private lemma fallingFactorial_tangent_above {t : ℕ} (ht : 1 ≤ t) {d x : ℝ}
    (hd : ((t - 1 : ℕ) : ℝ) ≤ d) (hx : ((t - 1 : ℕ) : ℝ) ≤ x) :
    fallingFactorial d t + fallingDeriv d t * (x - d) ≤ fallingFactorial x t := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  induction m with
  | zero =>
      rw [Nat.zero_add]
      simp [fallingFactorial, fallingDeriv]
  | succ k ih =>
      have hdk : (((k + 1) - 1 : ℕ) : ℝ) ≤ d := by
        have hle : ((k + 1 - 1 : ℕ) : ℝ) ≤ (((k + 1 + 1) - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show k + 1 - 1 ≤ k + 1 + 1 - 1 by omega)
        linarith
      have hxk : (((k + 1) - 1 : ℕ) : ℝ) ≤ x := by
        have hle : ((k + 1 - 1 : ℕ) : ℝ) ≤ (((k + 1 + 1) - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show k + 1 - 1 ≤ k + 1 + 1 - 1 by omega)
        linarith
      have h_ih := ih (by omega) hdk hxk
      have hG : 0 ≤ fallingDeriv d (k + 1) := fallingDeriv_nonneg hdk
      have hx_sub : 0 ≤ x - ((k + 1 : ℕ) : ℝ) := by
        have hcast : (((k + 1 + 1) - 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by norm_num
        linarith
      rw [fallingFactorial_succ x (k + 1), fallingFactorial_succ d (k + 1),
        fallingDeriv_succ d (k + 1)]
      have hident :
          fallingFactorial x (k + 1) * (x - ((k + 1 : ℕ) : ℝ)) -
            (fallingFactorial d (k + 1) * (d - ((k + 1 : ℕ) : ℝ)) +
              (fallingDeriv d (k + 1) * (d - ((k + 1 : ℕ) : ℝ)) +
                fallingFactorial d (k + 1)) * (x - d)) =
          fallingDeriv d (k + 1) * (x - d) ^ 2 +
            (fallingFactorial x (k + 1) -
              (fallingFactorial d (k + 1) + fallingDeriv d (k + 1) * (x - d))) *
              (x - ((k + 1 : ℕ) : ℝ)) := by
        ring
      have h1 : 0 ≤ fallingDeriv d (k + 1) * (x - d) ^ 2 := mul_nonneg hG (sq_nonneg _)
      have h2 : 0 ≤ (fallingFactorial x (k + 1) -
            (fallingFactorial d (k + 1) + fallingDeriv d (k + 1) * (x - d))) *
            (x - ((k + 1 : ℕ) : ℝ)) :=
        mul_nonneg (by linarith) hx_sub
      linarith

private lemma fallingFactorial_tangent_below {t : ℕ} (ht : 1 ≤ t) {d x : ℝ}
    (hd : ((t - 1 : ℕ) : ℝ) ≤ d) (hx : x ≤ ((t - 1 : ℕ) : ℝ)) :
    fallingFactorial d t + fallingDeriv d t * (x - d) ≤ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  have hcast : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by norm_num
  have hd' : (m : ℝ) ≤ d := by linarith
  have hx' : x ≤ (m : ℝ) := by linarith
  have hdm : ((m - 1 : ℕ) : ℝ) ≤ d := by
    have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    linarith
  have hGm : 0 ≤ fallingDeriv d m := fallingDeriv_nonneg hdm
  have hGm1 : 0 ≤ fallingDeriv d (m + 1) := fallingDeriv_nonneg hd
  have hrec := fallingDeriv_succ d m
  have hF_le_G : fallingFactorial d m ≤ fallingDeriv d (m + 1) := by
    have hmul : 0 ≤ fallingDeriv d m * (d - (m : ℝ)) := mul_nonneg hGm (by linarith)
    linarith
  have h1 : fallingFactorial d (m + 1) ≤ fallingDeriv d (m + 1) * (d - (m : ℝ)) := by
    rw [fallingFactorial_succ d m]
    exact mul_le_mul_of_nonneg_right hF_le_G (by linarith)
  have h2 : fallingDeriv d (m + 1) * (x - d) ≤ fallingDeriv d (m + 1) * ((m : ℝ) - d) :=
    mul_le_mul_of_nonneg_left (by linarith) hGm1
  linarith

private lemma nat_descFactorial_eq_fallingFactorial {k t : ℕ} (hkt : t ≤ k) :
    (k.descFactorial t : ℝ) = fallingFactorial (k : ℝ) t := by
  induction t with
  | zero =>
      simp [fallingFactorial]
  | succ m ih =>
      rw [Nat.descFactorial_succ, Nat.cast_mul, ih (by omega), fallingFactorial_succ]
      have hsub : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
      rw [hsub, mul_comm]

private lemma fallingFactorial_tangent_nat {t : ℕ} (ht : 1 ≤ t) {d : ℝ}
    (hd : ((t - 1 : ℕ) : ℝ) ≤ d) (k : ℕ) :
    fallingFactorial d t + fallingDeriv d t * ((k : ℝ) - d) ≤ (k.descFactorial t : ℝ) := by
  by_cases hkt : t ≤ k
  · rw [nat_descFactorial_eq_fallingFactorial hkt]
    apply fallingFactorial_tangent_above ht hd
    exact_mod_cast (show t - 1 ≤ k by omega)
  · have hkx : (k : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k ≤ t - 1 by omega)
    calc fallingFactorial d t + fallingDeriv d t * ((k : ℝ) - d)
        ≤ 0 := fallingFactorial_tangent_below ht hd hkx
      _ ≤ (k.descFactorial t : ℝ) := Nat.cast_nonneg _

/-! ## Section 3: Codegree handshaking and unconditional proof for all tight stars & `t = 2` -/

private lemma sum_codeg_powersetCard {n r k : ℕ} (host : Finset (Finset (Fin n)))
    (hhost : IsUniform r host) :
    ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (host.filter (fun e => A ⊆ e)).card = r.choose k * host.card := by
  have h1 : ∀ A : Finset (Fin n),
      (host.filter (fun e => A ⊆ e)).card = ∑ e ∈ host, if A ⊆ e then 1 else 0 := by
    intro A
    rw [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ e ∈ host,
      (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k, if A ⊆ e then 1 else 0) =
        r.choose k := by
    intro e he
    rw [← Finset.card_filter]
    have hfilt : ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => A ⊆ e) =
        e.powersetCard k := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      tauto
    rw [hfilt, Finset.card_powersetCard, hhost e he]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_sdiff_eq {α : Type*} [DecidableEq α] {s t : Finset α} (h : t ⊆ s) :
    (s \ t).card = s.card - t.card := by
  have hunion : (s \ t) ∪ t = s := Finset.sdiff_union_of_subset h
  have hdisj : Disjoint (s \ t) t :=
    Finset.disjoint_left.mpr (fun _ hx ht_mem => (Finset.mem_sdiff.mp hx).2 ht_mem)
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hc
  omega

private lemma exists_eq_insert_of_subset {α : Type*} [DecidableEq α] {S E : Finset α}
    (hsub : S ⊆ E) (hcard : E.card = S.card + 1) :
    ∃ x, x ∉ S ∧ E = insert x S := by
  have hsdiff : (E \ S).card = 1 := by
    have hc := card_sdiff_eq hsub
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsdiff
  have hx_mem : x ∈ E \ S := by
    rw [hx]
    exact Finset.mem_singleton_self x
  refine ⟨x, (Finset.mem_sdiff.mp hx_mem).2, ?_⟩
  calc E = (E \ S) ∪ S := (Finset.sdiff_union_of_subset hsub).symm
    _ = {x} ∪ S := by rw [hx]
    _ = insert x S := by ext z; simp [Finset.mem_insert]

private lemma tightStar_eq_image {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t)
    (tree : Finset (Finset (Fin (t + r - 1)))) (htree : IsTightTree r t tree)
    (center : Finset (Fin (t + r - 1))) (hcenter : center.card = r - 1)
    (hsub : ∀ e ∈ tree, center ⊆ e) :
    ((Finset.univ \ center).card = t) ∧
      tree = (Finset.univ \ center).image (fun v => insert v center) := by
  obtain ⟨hunif, hcov, order, hmap, _⟩ := htree
  have hleaves_card : ((Finset.univ : Finset (Fin (t + r - 1))) \ center).card = t := by
    have hc := card_sdiff_eq (Finset.subset_univ center)
    rw [Finset.card_univ, Fintype.card_fin, hcenter] at hc
    omega
  let leaves := (Finset.univ : Finset (Fin (t + r - 1))) \ center
  have htree_card : tree.card = t := by
    rw [← hmap, Finset.card_map, Finset.card_fin]
  have himg_sub : leaves.image (fun v => insert v center) ⊆ tree := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨v, hv, rfl⟩ := he
    have hv_not : v ∉ center := (Finset.mem_sdiff.mp hv).2
    obtain ⟨e', he'_tree, hv_e'⟩ := hcov v
    have hins_sub : insert v center ⊆ e' := Finset.insert_subset hv_e' (hsub e' he'_tree)
    have hins_card : (insert v center).card = e'.card := by
      rw [Finset.card_insert_of_notMem hv_not, hcenter, hunif e' he'_tree]
      omega
    have heq : insert v center = e' :=
      Finset.eq_of_subset_of_card_le hins_sub (le_of_eq hins_card.symm)
    rwa [heq]
  have hinj : Set.InjOn (fun v : Fin (t + r - 1) => insert v center) ↑leaves := by
    intro v₁ hv₁ v₂ _ heq
    dsimp only at heq
    have hv₁_not : v₁ ∉ center := (Finset.mem_sdiff.mp hv₁).2
    have hmem : v₁ ∈ insert v₂ center := by
      rw [← heq]
      exact Finset.mem_insert_self v₁ center
    rcases Finset.mem_insert.mp hmem with h12 | h1c
    · exact h12
    · exact False.elim (hv₁_not h1c)
  have himg_card : (leaves.image (fun v => insert v center)).card = t := by
    rw [Finset.card_image_of_injOn hinj]
    exact hleaves_card
  exact ⟨hleaves_card,
    (Finset.eq_of_subset_of_card_le himg_sub (by omega : tree.card ≤ _)).symm⟩

private lemma card_extVerts_eq_codeg {n r : ℕ} (hr : 1 ≤ r)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform r host)
    (A : Finset (Fin n)) (hA : A.card = r - 1) :
    (((Finset.univ : Finset (Fin n)) \ A).filter (fun x => insert x A ∈ host)).card =
      (host.filter (fun e => A ⊆ e)).card := by
  apply Finset.card_bij (fun x _ => insert x A)
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_sdiff] at hx
    exact Finset.mem_filter.mpr ⟨hx.2, Finset.subset_insert x A⟩
  · intro x₁ hx₁ x₂ _ heq
    have hx₁_not : x₁ ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx₁).1).2
    have hmem : x₁ ∈ insert x₂ A := by
      rw [← heq]
      exact Finset.mem_insert_self x₁ A
    rcases Finset.mem_insert.mp hmem with h12 | h1A
    · exact h12
    · exact False.elim (hx₁_not h1A)
  · intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨he_host, hAe⟩ := he
    obtain ⟨x, hx_not, rfl⟩ :=
      exists_eq_insert_of_subset hAe (by rw [hhost e he_host, hA]; omega)
    refine ⟨x, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨⟨Finset.mem_univ x, hx_not⟩, he_host⟩

private lemma star_fiber_card {n r t : ℕ} (hr : 1 ≤ r)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform r host)
    (center : Finset (Fin (t + r - 1))) (hcenter : center.card = r - 1)
    (hleaves : ((Finset.univ : Finset (Fin (t + r - 1))) \ center).card = t)
    (tree : Finset (Finset (Fin (t + r - 1))))
    (htree_eq : tree = (Finset.univ \ center).image (fun v => insert v center))
    (A : Finset (Fin n)) (hA : A.card = r - 1) :
    ((Finset.univ.filter (fun f : Fin (t + r - 1) ↪ Fin n =>
        (∀ e ∈ tree, e.map f ∈ host) ∧ center.map f = A))).card =
      (r - 1).factorial * (host.filter (fun e => A ⊆ e)).card.descFactorial t := by
  classical
  let leaves := (Finset.univ : Finset (Fin (t + r - 1))) \ center
  let extVerts := ((Finset.univ : Finset (Fin n)) \ A).filter (fun x => insert x A ∈ host)
  let Fib := {f : Fin (t + r - 1) ↪ Fin n // (∀ e ∈ tree, e.map f ∈ host) ∧ center.map f = A}
  have hequiv : Fib ≃ (center ≃ A) × (leaves ↪ extVerts) :=
    { toFun := fun ⟨f, h_edges, h_c⟩ =>
        (Equiv.ofBijective
            (fun u : center => ⟨f u.1, by rw [← h_c]; exact Finset.mem_map_of_mem f u.2⟩)
            ⟨fun u₁ u₂ h => Subtype.ext (f.injective (congrArg Subtype.val h)),
              fun ⟨y, hy⟩ => by
                rw [← h_c, Finset.mem_map] at hy
                obtain ⟨u, hu, rfl⟩ := hy
                exact ⟨⟨u, hu⟩, rfl⟩⟩,
          ⟨fun v : leaves =>
            ⟨f v.1, by
              have hv_not : v.1 ∉ center := (Finset.mem_sdiff.mp v.2).2
              have hfv_not : f v.1 ∉ A := by
                intro hmem
                rw [← h_c, Finset.mem_map] at hmem
                obtain ⟨u, hu, hfu⟩ := hmem
                exact hv_not (f.injective hfu ▸ hu)
              have hins_tree : insert v.1 center ∈ tree := by
                rw [htree_eq]
                exact Finset.mem_image_of_mem _ v.2
              have hmap_mem := h_edges (insert v.1 center) hins_tree
              rw [Finset.map_insert, h_c] at hmap_mem
              exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hfv_not⟩,
                hmap_mem⟩⟩,
            fun v₁ v₂ h => Subtype.ext (f.injective (congrArg Subtype.val h))⟩)
      invFun := fun ⟨g₁, g₂⟩ =>
        let fn : Fin (t + r - 1) → Fin n := fun x =>
          if hx : x ∈ center then (g₁ ⟨x, hx⟩).1
          else (g₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
        have hfn_inj : Function.Injective fn := by
          intro x y hxy
          dsimp only [fn] at hxy
          by_cases hx : x ∈ center <;> by_cases hy : y ∈ center <;>
            simp only [hx, hy, ↓reduceDIte] at hxy
          · exact congrArg Subtype.val (g₁.injective (Subtype.ext hxy))
          · exfalso
            let vy : leaves := ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩
            have hA_mem : (g₁ ⟨x, hx⟩).1 ∈ A := (g₁ ⟨x, hx⟩).2
            have hnotA : (g₂ vy).1 ∉ A :=
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp (g₂ vy).2).1).2
            exact hnotA (hxy ▸ hA_mem)
          · exfalso
            let vx : leaves := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
            have hA_mem : (g₁ ⟨y, hy⟩).1 ∈ A := (g₁ ⟨y, hy⟩).2
            have hnotA : (g₂ vx).1 ∉ A :=
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp (g₂ vx).2).1).2
            exact hnotA (hxy.symm ▸ hA_mem)
          · exact congrArg Subtype.val (g₂.injective (Subtype.ext hxy))
        let f : Fin (t + r - 1) ↪ Fin n := ⟨fn, hfn_inj⟩
        have hc_eq : center.map f = A := by
          ext z
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, f, fn]
          constructor
          · rintro ⟨x, hx, rfl⟩
            rw [dif_pos hx]
            exact (g₁ ⟨x, hx⟩).2
          · intro hz
            let u := g₁.symm ⟨z, hz⟩
            refine ⟨u.1, u.2, ?_⟩
            rw [dif_pos u.2]
            exact congrArg Subtype.val (g₁.apply_symm_apply ⟨z, hz⟩)
        ⟨f, ⟨by
          intro e he
          rw [htree_eq, Finset.mem_image] at he
          obtain ⟨v, hv, rfl⟩ := he
          have hv_not : v ∉ center := (Finset.mem_sdiff.mp hv).2
          rw [Finset.map_insert, hc_eq]
          have hfv : f v = (g₂ ⟨v, hv⟩).1 := dif_neg hv_not
          rw [hfv]
          exact (Finset.mem_filter.mp (g₂ ⟨v, hv⟩).2).2, hc_eq⟩⟩
      left_inv := fun ⟨f, _, _⟩ =>
        Subtype.ext (DFunLike.ext _ _ fun x =>
          if hx : x ∈ center then dif_pos hx else dif_neg hx)
      right_inv := fun ⟨g₁, g₂⟩ => by
        apply Prod.ext
        · refine Equiv.ext fun u => Subtype.ext ?_
          dsimp only [Equiv.ofBijective_apply, Function.Embedding.coeFn_mk]
          exact dif_pos u.2
        · refine Function.Embedding.ext fun v => Subtype.ext ?_
          dsimp only [Function.Embedding.coeFn_mk]
          exact dif_neg (Finset.mem_sdiff.mp v.2).2 }
  have hcard_fib :
      (Finset.univ.filter (fun f : Fin (t + r - 1) ↪ Fin n =>
        (∀ e ∈ tree, e.map f ∈ host) ∧ center.map f = A)).card = Fintype.card Fib := by
    rw [Fintype.card_subtype]
  rw [hcard_fib, Fintype.card_congr hequiv, Fintype.card_prod]
  have hcard_bij : Fintype.card (center ≃ A) = (r - 1).factorial := by
    have eC : center ≃ Fin (r - 1) := Fintype.equivFinOfCardEq (by simp [hcenter])
    have eA : A ≃ Fin (r - 1) := Fintype.equivFinOfCardEq (by simp [hA])
    rw [Fintype.card_congr (Equiv.equivCongr eC eA), Fintype.card_perm, Fintype.card_fin]
  have hcard_emb : Fintype.card (leaves ↪ extVerts) =
      (host.filter (fun e => A ⊆ e)).card.descFactorial t := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, hleaves,
      card_extVerts_eq_codeg hr host hhost A hA]
  rw [hcard_bij, hcard_emb]

private lemma star_labelledCopies_eq {n r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform r host)
    (tree : Finset (Finset (Fin (t + r - 1)))) (htree : IsTightTree r t tree)
    (center : Finset (Fin (t + r - 1))) (hcenter : center.card = r - 1)
    (hsub : ∀ e ∈ tree, center ⊆ e) :
    labelledCopies tree host =
      (r - 1).factorial *
        ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard (r - 1),
          (host.filter (fun e => A ⊆ e)).card.descFactorial t := by
  classical
  obtain ⟨hleaves, htree_eq⟩ := tightStar_eq_image hr ht tree htree center hcenter hsub
  unfold labelledCopies
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let S := Finset.univ.filter (fun f : Fin (t + r - 1) ↪ Fin n => ∀ e ∈ tree, e.map f ∈ host)
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun f : Fin (t + r - 1) ↪ Fin n => center.map f)
    (s := S) (t := (Finset.univ : Finset (Fin n)).powersetCard (r - 1))
    (fun f _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hcenter]⟩)
  change S.card = _
  rw [hpart, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A hA
  have hA_card : A.card = r - 1 := (Finset.mem_powersetCard.mp hA).2
  have hfilt : S.filter (fun f => center.map f = A) =
      Finset.univ.filter (fun f : Fin (t + r - 1) ↪ Fin n =>
        (∀ e ∈ tree, e.map f ∈ host) ∧ center.map f = A) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
  rw [hfilt]
  exact star_fiber_card hr host hhost center hcenter hleaves tree htree_eq A hA_card

private lemma tightStar_case {n r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t)
    {d : ℝ} (hd : ((t - 1 : ℕ) : ℝ) ≤ d)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform r host)
    (hcard : d / (r : ℝ) * (n.choose (r - 1) : ℝ) ≤ (host.card : ℝ))
    (tree : Finset (Finset (Fin (t + r - 1)))) (htree : IsTightTree r t tree)
    (center : Finset (Fin (t + r - 1))) (hcenter : center.card = r - 1)
    (hsub : ∀ e ∈ tree, center ⊆ e) :
    ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * fallingFactorial d t ≤
      (labelledCopies tree host : ℝ) := by
  rw [star_labelledCopies_eq (by omega) (by omega) host hhost tree htree center hcenter hsub]
  push_cast
  let P := (Finset.univ : Finset (Fin n)).powersetCard (r - 1)
  have hP_card : P.card = n.choose (r - 1) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsum_tangent :
      ∑ A ∈ P, (fallingFactorial d t +
        fallingDeriv d t * (((host.filter (fun e => A ⊆ e)).card : ℝ) - d)) ≤
      ∑ A ∈ P, ((host.filter (fun e => A ⊆ e)).card.descFactorial t : ℝ) := by
    apply Finset.sum_le_sum
    intro A _
    exact fallingFactorial_tangent_nat (by omega) hd _
  have hsum_codeg :
      (∑ A ∈ P, ((host.filter (fun e => A ⊆ e)).card : ℝ)) = (r : ℝ) * (host.card : ℝ) := by
    have hnat := sum_codeg_powersetCard (k := r - 1) host hhost
    rw [choose_self_sub_one (by omega)] at hnat
    exact_mod_cast hnat
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have havg_ge : d * (n.choose (r - 1) : ℝ) ≤ (r : ℝ) * (host.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hcard hr_pos.le
    have hlhs : (r : ℝ) * (d / (r : ℝ) * (n.choose (r - 1) : ℝ)) =
        d * (n.choose (r - 1) : ℝ) := by
      field_simp [hr_pos.ne']
    linarith
  have hG : 0 ≤ fallingDeriv d t := fallingDeriv_nonneg hd
  have hlin_split :
      (∑ A ∈ P, (fallingFactorial d t +
        fallingDeriv d t * (((host.filter (fun e => A ⊆ e)).card : ℝ) - d))) =
      (n.choose (r - 1) : ℝ) * fallingFactorial d t +
        fallingDeriv d t * ((r : ℝ) * (host.card : ℝ) - d * (n.choose (r - 1) : ℝ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, hP_card, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hsum_codeg, Finset.sum_const, hP_card, nsmul_eq_mul]
    ring
  have hbase_le :
      (n.choose (r - 1) : ℝ) * fallingFactorial d t ≤
        ∑ A ∈ P, ((host.filter (fun e => A ⊆ e)).card.descFactorial t : ℝ) := by
    have hnonneg : 0 ≤ fallingDeriv d t *
        ((r : ℝ) * (host.card : ℝ) - d * (n.choose (r - 1) : ℝ)) :=
      mul_nonneg hG (by linarith)
    linarith
  have hfac_nonneg : (0 : ℝ) ≤ ((r - 1).factorial : ℝ) := Nat.cast_nonneg _
  have hfin := mul_le_mul_of_nonneg_left hbase_le hfac_nonneg
  linarith

private lemma t2_is_tightStar {r : ℕ}
    (tree : Finset (Finset (Fin (2 + r - 1)))) (htree : IsTightTree r 2 tree) :
    ∃ center : Finset (Fin (2 + r - 1)), center.card = r - 1 ∧ ∀ e ∈ tree, center ⊆ e := by
  obtain ⟨hunif, _, order, hmap, hord⟩ := htree
  obtain ⟨z, hz_mem, p, hp_lt, _, hsub_p⟩ := hord 1 (by decide)
  refine ⟨(order 1).erase z, ?_, ?_⟩
  · have he1_mem : order 1 ∈ tree := by
      rw [← hmap]
      exact Finset.mem_map_of_mem order (Finset.mem_univ _)
    rw [Finset.card_erase_of_mem hz_mem, hunif _ he1_mem]
  · intro e he
    rw [← hmap, Finset.mem_map] at he
    obtain ⟨i, _, rfl⟩ := he
    fin_cases p
    · fin_cases i
      · exact hsub_p
      · exact Finset.erase_subset z _
    · exact absurd hp_lt (by decide)

/-! ## Section 4: `t = 3` non-star classification and `(r - 2)`-link-graph reduction -/

private lemma t3_nonstar_from_pair {r : ℕ} (hr : 3 ≤ r)
    (tree : Finset (Finset (Fin (3 + r - 1))))
    (hnotstar : ¬ ∃ center : Finset (Fin (3 + r - 1)),
        center.card = r - 1 ∧ ∀ e ∈ tree, center ⊆ e)
    (S₁ S₂ : Finset (Fin (3 + r - 1))) (a b z₂ : Fin (3 + r - 1))
    (hS₁ : S₁.card = r - 1) (hS₂ : S₂.card = r - 1)
    (ha : a ∉ S₁) (hb : b ∉ S₁) (hab : a ≠ b)
    (hz₂_a : z₂ ∉ insert a S₁) (hz₂_b : z₂ ∉ insert b S₁)
    (hS₂_sub : S₂ ⊆ insert b S₁)
    (htree_eq : tree = {insert a S₁, insert b S₁, insert z₂ S₂}) :
    ∃ (W₀ : Finset (Fin (3 + r - 1))) (v : Fin 4 ↪ Fin (3 + r - 1)),
      W₀.card = r - 2 ∧
      (∀ i : Fin 4, v i ∉ W₀) ∧
      tree = {insert (v 0) (insert (v 1) W₀),
        insert (v 1) (insert (v 2) W₀),
        insert (v 2) (insert (v 3) W₀)} := by
  have hb_S₂ : b ∈ S₂ := by
    by_contra hb_not
    have hsub1 : S₂ ⊆ S₁ := by
      intro x hx
      rcases Finset.mem_insert.mp (hS₂_sub hx) with rfl | hxS₁
      · exact False.elim (hb_not hx)
      · exact hxS₁
    have hS_eq : S₂ = S₁ := Finset.eq_of_subset_of_card_le hsub1 (by omega)
    apply hnotstar
    refine ⟨S₁, hS₁, ?_⟩
    intro e he
    rw [htree_eq] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact Finset.subset_insert a S₁
    · exact Finset.subset_insert b S₁
    · rw [← hS_eq]
      exact Finset.subset_insert z₂ S₂
  let W₀ := S₂.erase b
  have hW₀_card : W₀.card = r - 2 := by
    rw [Finset.card_erase_of_mem hb_S₂, hS₂]
    omega
  have hS₂_eq : S₂ = insert b W₀ := (Finset.insert_erase hb_S₂).symm
  have hW₀_sub : W₀ ⊆ S₁ := by
    intro x hx
    obtain ⟨hxb, hxS₂⟩ := Finset.mem_erase.mp hx
    rcases Finset.mem_insert.mp (hS₂_sub hxS₂) with rfl | hxS₁
    · exact False.elim (hxb rfl)
    · exact hxS₁
  obtain ⟨c, hc_W₀, hS₁_eq⟩ :=
    exists_eq_insert_of_subset hW₀_sub (by omega : S₁.card = W₀.card + 1)
  have ha_c : a ≠ c := by
    intro h
    exact ha (h ▸ hS₁_eq ▸ Finset.mem_insert_self c W₀)
  have ha_W₀ : a ∉ W₀ := by
    intro h
    exact ha (hS₁_eq ▸ Finset.mem_insert_of_mem h)
  have hb_c : b ≠ c := by
    intro h
    exact hb (h ▸ hS₁_eq ▸ Finset.mem_insert_self c W₀)
  have hb_W₀ : b ∉ W₀ := by
    intro h
    exact hb (hS₁_eq ▸ Finset.mem_insert_of_mem h)
  have hz₂_a' : z₂ ≠ a := fun h => hz₂_a (h ▸ Finset.mem_insert_self a S₁)
  have hz₂_b' : z₂ ≠ b := fun h => hz₂_b (h ▸ Finset.mem_insert_self b S₁)
  have hz₂_c : z₂ ≠ c := by
    intro h
    exact hz₂_a (h ▸ hS₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self c W₀))
  have hz₂_W₀ : z₂ ∉ W₀ := by
    intro h
    exact hz₂_a (hS₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  let v_fn : Fin 4 → Fin (3 + r - 1) :=
    fun i => if i = 0 then a else if i = 1 then c else if i = 2 then b else z₂
  have hv_inj : Function.Injective v_fn := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [v_fn] at hij
    all_goals try rfl
    all_goals exfalso; tauto
  let v : Fin 4 ↪ Fin (3 + r - 1) := ⟨v_fn, hv_inj⟩
  refine ⟨W₀, v, hW₀_card, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha_W₀
    · exact hc_W₀
    · exact hb_W₀
    · exact hz₂_W₀
  · have hv0 : v 0 = a := rfl
    have hv1 : v 1 = c := rfl
    have hv2 : v 2 = b := rfl
    have hv3 : v 3 = z₂ := rfl
    rw [hv0, hv1, hv2, hv3, htree_eq, hS₁_eq, hS₂_eq,
      Finset.insert_comm b c W₀, Finset.insert_comm z₂ b W₀]

private lemma t3_nonstar_decomp {r : ℕ} (hr : 3 ≤ r)
    (tree : Finset (Finset (Fin (3 + r - 1)))) (htree : IsTightTree r 3 tree)
    (hnotstar : ¬ ∃ center : Finset (Fin (3 + r - 1)),
        center.card = r - 1 ∧ ∀ e ∈ tree, center ⊆ e) :
    ∃ (W₀ : Finset (Fin (3 + r - 1))) (v : Fin 4 ↪ Fin (3 + r - 1)),
      W₀.card = r - 2 ∧
      (∀ i : Fin 4, v i ∉ W₀) ∧
      tree = {insert (v 0) (insert (v 1) W₀),
        insert (v 1) (insert (v 2) W₀),
        insert (v 2) (insert (v 3) W₀)} := by
  obtain ⟨hunif, _, order, hmap, hord⟩ := htree
  have he_mem : ∀ i : Fin 3, order i ∈ tree := by
    intro i
    rw [← hmap]
    exact Finset.mem_map_of_mem order (Finset.mem_univ i)
  have htree_ord : tree = {order 0, order 1, order 2} := by
    rw [← hmap]
    ext e
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> tauto
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  obtain ⟨z₁, hz₁_mem, p₁, hp₁_lt, hz₁_prev, hS₁_sub⟩ := hord 1 (by decide)
  have hp₁_eq : p₁ = 0 := by
    fin_cases p₁
    · rfl
    · exact absurd hp₁_lt (by decide)
    · exact absurd hp₁_lt (by decide)
  rw [hp₁_eq] at hS₁_sub
  let S₁ := (order 1).erase z₁
  have hS₁_card : S₁.card = r - 1 := by
    rw [Finset.card_erase_of_mem hz₁_mem, hunif (order 1) (he_mem 1)]
  have hord1_eq : order 1 = insert z₁ S₁ := (Finset.insert_erase hz₁_mem).symm
  have hz₁_not0 : z₁ ∉ order 0 := hz₁_prev 0 (by decide)
  have hz₁_notS₁ : z₁ ∉ S₁ := fun h => (Finset.mem_erase.mp h).1 rfl
  obtain ⟨z₀, hz₀_notS₁, hord0_eq⟩ :=
    exists_eq_insert_of_subset hS₁_sub (by rw [hunif (order 0) (he_mem 0), hS₁_card]; omega)
  have hz₀_ne_z₁ : z₀ ≠ z₁ := by
    intro h
    exact hz₁_not0 (h ▸ hord0_eq ▸ Finset.mem_insert_self z₀ S₁)
  obtain ⟨z₂, hz₂_mem, p₂, hp₂_lt, hz₂_prev, hS₂_sub⟩ := hord 2 (by decide)
  let S₂ := (order 2).erase z₂
  have hS₂_card : S₂.card = r - 1 := by
    rw [Finset.card_erase_of_mem hz₂_mem, hunif (order 2) (he_mem 2)]
  have hord2_eq : order 2 = insert z₂ S₂ := (Finset.insert_erase hz₂_mem).symm
  have hz₂_not0 : z₂ ∉ insert z₀ S₁ := hord0_eq ▸ hz₂_prev 0 (by decide)
  have hz₂_not1 : z₂ ∉ insert z₁ S₁ := hord1_eq ▸ hz₂_prev 1 (by decide)
  have htree_id : tree = {insert z₀ S₁, insert z₁ S₁, insert z₂ S₂} := by
    rw [htree_ord, hord1_eq, hord0_eq, hord2_eq]
  have hp₂_cases : p₂ = 0 ∨ p₂ = 1 := by
    fin_cases p₂
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hp₂_lt (by decide)
  rcases hp₂_cases with hp₂0 | hp₂1
  · have hS₂_sub0 : S₂ ⊆ insert z₀ S₁ := hord0_eq ▸ hp₂0 ▸ hS₂_sub
    have htree_swap : tree = {insert z₁ S₁, insert z₀ S₁, insert z₂ S₂} := by
      rw [htree_id]
      ext e
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact t3_nonstar_from_pair hr tree hnotstar S₁ S₂ z₁ z₀ z₂ hS₁_card hS₂_card
      hz₁_notS₁ hz₀_notS₁ hz₀_ne_z₁.symm hz₂_not1 hz₂_not0 hS₂_sub0 htree_swap
  · have hS₂_sub1 : S₂ ⊆ insert z₁ S₁ := hord1_eq ▸ hp₂1 ▸ hS₂_sub
    exact t3_nonstar_from_pair hr tree hnotstar S₁ S₂ z₀ z₁ z₂ hS₁_card hS₂_card
      hz₀_notS₁ hz₁_notS₁ hz₀_ne_z₁ hz₂_not0 hz₂_not1 hS₂_sub1 htree_id

private lemma card_linkGraph_eq_codeg {n r m : ℕ} (hr : 3 ≤ r)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform r host)
    (W : Finset (Fin n)) (hW : W.card = r - 2)
    (eV : Fin m ≃ ↥((Finset.univ : Finset (Fin n)) \ W)) :
    let embV : Fin m ↪ Fin n := eV.toEmbedding.trans (Function.Embedding.subtype _)
    (((Finset.univ : Finset (Fin m)).powersetCard 2).filter
      (fun pair => pair.map embV ∪ W ∈ host)).card =
      (host.filter (fun e => W ⊆ e)).card := by
  intro embV
  have hsdiff_map : ∀ pair : Finset (Fin m), (pair.map embV ∪ W) \ W = pair.map embV := by
    intro pair
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩ | hyW, hy_notW⟩
      · exact ⟨z, hz, rfl⟩
      · exact False.elim (hy_notW hyW)
    · rintro ⟨z, hz, rfl⟩
      exact ⟨Or.inl ⟨z, hz, rfl⟩, (Finset.mem_sdiff.mp (eV z).2).2⟩
  apply Finset.card_bij (fun pair _ => pair.map embV ∪ W)
  · intro pair hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).2, Finset.subset_union_right⟩
  · intro p₁ _ p₂ _ heq
    have hmap_eq : p₁.map embV = p₂.map embV := by
      rw [← hsdiff_map p₁, ← hsdiff_map p₂, heq]
    exact Finset.map_injective embV hmap_eq
  · intro e he
    obtain ⟨he_host, hWe⟩ := Finset.mem_filter.mp he
    let pair := (Finset.univ : Finset (Fin m)).filter (fun z => embV z ∈ e \ W)
    have hpair_map : pair.map embV = e \ W := by
      ext y
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, pair]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hy
        have hy_compl : y ∈ (Finset.univ : Finset (Fin n)) \ W :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, (Finset.mem_sdiff.mp hy).2⟩
        let z := eV.symm ⟨y, hy_compl⟩
        have hz_eq : embV z = y := congrArg Subtype.val (eV.apply_symm_apply ⟨y, hy_compl⟩)
        exact ⟨z, hz_eq.symm ▸ hy, hz_eq⟩
    have hpair_card : pair.card = 2 := by
      have hc : (pair.map embV).card = 2 := by
        rw [hpair_map, card_sdiff_eq hWe, hhost e he_host, hW]
        omega
      rwa [Finset.card_map] at hc
    have hunion : pair.map embV ∪ W = e := by
      rw [hpair_map]
      exact Finset.sdiff_union_of_subset hWe
    refine ⟨pair, ?_, hunion⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, hpair_card⟩, hunion.symm ▸ he_host⟩

private lemma pair_mem_linkGraph_iff {n m : ℕ}
    (host : Finset (Finset (Fin n))) (W : Finset (Fin n))
    (embV : Fin m ↪ Fin n) (f : Fin 4 ↪ Fin m) {i j : Fin 4} (hij : i ≠ j) :
    ({f i, f j} : Finset (Fin m)) ∈
      ((Finset.univ : Finset (Fin m)).powersetCard 2).filter
        (fun pair => pair.map embV ∪ W ∈ host) ↔
      insert (embV (f i)) (insert (embV (f j)) W) ∈ host := by
  have hcard2 : ({f i, f j} : Finset (Fin m)).card = 2 :=
    Finset.card_pair (f.injective.ne hij)
  have hunion : ({f i, f j} : Finset (Fin m)).map embV ∪ W =
      insert (embV (f i)) (insert (embV (f j)) W) := by
    ext y
    simp [Finset.mem_insert]
  rw [Finset.mem_filter, Finset.mem_powersetCard, hunion]
  exact ⟨fun h => h.2, fun h => ⟨⟨Finset.subset_univ _, hcard2⟩, h⟩⟩

private lemma t3_link_fiber_card {n r m : ℕ} (hr : 3 ≤ r)
    (host : Finset (Finset (Fin n)))
    (W₀ : Finset (Fin (3 + r - 1))) (hW₀ : W₀.card = r - 2)
    (v : Fin 4 ↪ Fin (3 + r - 1)) (hv_W₀ : ∀ i : Fin 4, v i ∉ W₀)
    (tree : Finset (Finset (Fin (3 + r - 1))))
    (htree_eq : tree = {insert (v 0) (insert (v 1) W₀),
      insert (v 1) (insert (v 2) W₀),
      insert (v 2) (insert (v 3) W₀)})
    (W : Finset (Fin n)) (hW : W.card = r - 2)
    (eV : Fin m ≃ ↥((Finset.univ : Finset (Fin n)) \ W)) :
    let embV : Fin m ↪ Fin n := eV.toEmbedding.trans (Function.Embedding.subtype _)
    let G_W := ((Finset.univ : Finset (Fin m)).powersetCard 2).filter
      (fun pair => pair.map embV ∪ W ∈ host)
    ((Finset.univ.filter (fun g : Fin (3 + r - 1) ↪ Fin n =>
        (∀ e ∈ tree, e.map g ∈ host) ∧ W₀.map g = W))).card =
      (r - 2).factorial *
        Nat.card {f : Fin 4 ↪ Fin m //
          ({f 0, f 1} : Finset (Fin m)) ∈ G_W ∧
          ({f 1, f 2} : Finset (Fin m)) ∈ G_W ∧
          ({f 2, f 3} : Finset (Fin m)) ∈ G_W} := by
  classical
  intro embV G_W
  let complW₀ := (Finset.univ : Finset (Fin (3 + r - 1))) \ W₀
  have hv_sub : Finset.univ.map v ⊆ complW₀ := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_W₀ i⟩
  have hcomplW₀_card : complW₀.card = 4 := by
    dsimp only [complW₀]
    have hc := card_sdiff_eq (Finset.subset_univ W₀)
    rw [Finset.card_univ, Fintype.card_fin, hW₀] at hc
    omega
  have hv_map : Finset.univ.map v = complW₀ :=
    Finset.eq_of_subset_of_card_le hv_sub (by rw [hcomplW₀_card, Finset.card_map, Finset.card_fin])
  let ePath : Fin 4 ≃ complW₀ :=
    Equiv.ofBijective
      (fun i => ⟨v i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_W₀ i⟩⟩)
      ⟨fun i j h => v.injective (congrArg Subtype.val h),
        fun ⟨x, hx⟩ => by
          rw [← hv_map, Finset.mem_map] at hx
          obtain ⟨i, _, rfl⟩ := hx
          exact ⟨i, rfl⟩⟩
  let PathEmb := {f : Fin 4 ↪ Fin m //
    ({f 0, f 1} : Finset (Fin m)) ∈ G_W ∧
    ({f 1, f 2} : Finset (Fin m)) ∈ G_W ∧
    ({f 2, f 3} : Finset (Fin m)) ∈ G_W}
  let Fib := {g : Fin (3 + r - 1) ↪ Fin n // (∀ e ∈ tree, e.map g ∈ host) ∧ W₀.map g = W}
  have hequiv : Fib ≃ (W₀ ≃ W) × PathEmb :=
    { toFun := fun ⟨g, h_edges, h_W⟩ =>
        have hgv_compl : ∀ i : Fin 4, g (v i) ∈ (Finset.univ : Finset (Fin n)) \ W := by
          intro i
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          intro hmem
          rw [← h_W, Finset.mem_map] at hmem
          obtain ⟨u, hu, hgu⟩ := hmem
          exact hv_W₀ i (g.injective hgu ▸ hu)
        let f : Fin 4 ↪ Fin m :=
          ⟨fun i => eV.symm ⟨g (v i), hgv_compl i⟩,
            fun i j hij => by
              have h1 := congrArg Subtype.val (eV.symm.injective hij)
              exact v.injective (g.injective h1)⟩
        have hemb_f : ∀ i : Fin 4, embV (f i) = g (v i) := fun i =>
          congrArg Subtype.val (eV.apply_symm_apply ⟨g (v i), hgv_compl i⟩)
        have hedge_iff : ∀ (i j : Fin 4) (hij : i ≠ j),
            insert (v i) (insert (v j) W₀) ∈ tree →
            ({f i, f j} : Finset (Fin m)) ∈ G_W := by
          intro i j hij hmem_tree
          rw [pair_mem_linkGraph_iff host W embV f hij, hemb_f i, hemb_f j]
          have hm := h_edges _ hmem_tree
          rwa [Finset.map_insert, Finset.map_insert, h_W] at hm
        (Equiv.ofBijective
            (fun u : W₀ => ⟨g u.1, by rw [← h_W]; exact Finset.mem_map_of_mem g u.2⟩)
            ⟨fun u₁ u₂ h => Subtype.ext (g.injective (congrArg Subtype.val h)),
              fun ⟨y, hy⟩ => by
                rw [← h_W, Finset.mem_map] at hy
                obtain ⟨u, hu, rfl⟩ := hy
                exact ⟨⟨u, hu⟩, rfl⟩⟩,
          ⟨f,
            hedge_iff 0 1 (by decide) (by rw [htree_eq]; simp),
            hedge_iff 1 2 (by decide) (by rw [htree_eq]; simp),
            hedge_iff 2 3 (by decide) (by rw [htree_eq]; simp)⟩)
      invFun := fun ⟨g₁, ⟨f, hf01, hf12, hf23⟩⟩ =>
        let fn : Fin (3 + r - 1) → Fin n := fun x =>
          if hx : x ∈ W₀ then (g₁ ⟨x, hx⟩).1
          else embV (f (ePath.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩))
        have hfn_inj : Function.Injective fn := by
          intro x y hxy
          dsimp only [fn] at hxy
          by_cases hx : x ∈ W₀ <;> by_cases hy : y ∈ W₀ <;>
            simp only [hx, hy, ↓reduceDIte] at hxy
          · exact congrArg Subtype.val (g₁.injective (Subtype.ext hxy))
          · exfalso
            let z := f (ePath.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩)
            have hW_mem : (g₁ ⟨x, hx⟩).1 ∈ W := (g₁ ⟨x, hx⟩).2
            have hnotW : embV z ∉ W := (Finset.mem_sdiff.mp (eV z).2).2
            exact hnotW (hxy ▸ hW_mem)
          · exfalso
            let z := f (ePath.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩)
            have hW_mem : (g₁ ⟨y, hy⟩).1 ∈ W := (g₁ ⟨y, hy⟩).2
            have hnotW : embV z ∉ W := (Finset.mem_sdiff.mp (eV z).2).2
            exact hnotW (hxy.symm ▸ hW_mem)
          · have h1 := ePath.symm.injective (f.injective (embV.injective hxy))
            exact congrArg Subtype.val h1
        let g : Fin (3 + r - 1) ↪ Fin n := ⟨fn, hfn_inj⟩
        have hW_eq : W₀.map g = W := by
          ext z
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, g, fn]
          constructor
          · rintro ⟨x, hx, rfl⟩
            rw [dif_pos hx]
            exact (g₁ ⟨x, hx⟩).2
          · intro hz
            let u := g₁.symm ⟨z, hz⟩
            refine ⟨u.1, u.2, ?_⟩
            rw [dif_pos u.2]
            exact congrArg Subtype.val (g₁.apply_symm_apply ⟨z, hz⟩)
        have hgv : ∀ i : Fin 4, g (v i) = embV (f i) := by
          intro i
          change fn (v i) = embV (f i)
          dsimp only [fn]
          rw [dif_neg (hv_W₀ i)]
          have heP : (⟨v i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_W₀ i⟩⟩ : complW₀) =
              ePath i := rfl
          rw [heP, ePath.symm_apply_apply]
        ⟨g, ⟨by
          intro e he
          rw [htree_eq] at he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · rw [Finset.map_insert, Finset.map_insert, hW_eq, hgv 0, hgv 1]
            exact (pair_mem_linkGraph_iff host W embV f (by decide)).mp hf01
          · rw [Finset.map_insert, Finset.map_insert, hW_eq, hgv 1, hgv 2]
            exact (pair_mem_linkGraph_iff host W embV f (by decide)).mp hf12
          · rw [Finset.map_insert, Finset.map_insert, hW_eq, hgv 2, hgv 3]
            exact (pair_mem_linkGraph_iff host W embV f (by decide)).mp hf23, hW_eq⟩⟩
      left_inv := fun ⟨g, _, _⟩ =>
        Subtype.ext (DFunLike.ext _ _ fun x =>
          if hx : x ∈ W₀ then dif_pos hx
          else
            let ux : complW₀ := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
            (dif_neg hx).trans
              ((congrArg Subtype.val (eV.apply_symm_apply _)).trans
                (congrArg g (congrArg Subtype.val (ePath.apply_symm_apply ux)))))
      right_inv := fun ⟨g₁, ⟨f, _, _, _⟩⟩ => by
        apply Prod.ext
        · refine Equiv.ext fun u => Subtype.ext ?_
          dsimp only [Equiv.ofBijective_apply, Function.Embedding.coeFn_mk]
          exact dif_pos u.2
        · refine Subtype.ext (DFunLike.ext _ _ fun i => ?_)
          have hfn_vi : (if hx : v i ∈ W₀ then (g₁ ⟨v i, hx⟩).1
              else embV (f (ePath.symm ⟨v i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩))) =
              embV (f i) := by
            rw [dif_neg (hv_W₀ i)]
            have heP : (⟨v i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_W₀ i⟩⟩ : complW₀) =
                ePath i := rfl
            rw [heP, ePath.symm_apply_apply]
          exact (congrArg eV.symm (Subtype.ext hfn_vi)).trans (eV.symm_apply_apply (f i)) }
  have hcard_fib :
      (Finset.univ.filter (fun g : Fin (3 + r - 1) ↪ Fin n =>
        (∀ e ∈ tree, e.map g ∈ host) ∧ W₀.map g = W)).card = Fintype.card Fib := by
    rw [Fintype.card_subtype]
  rw [hcard_fib, Fintype.card_congr hequiv, Fintype.card_prod,
    ← Nat.card_eq_fintype_card (α := PathEmb)]
  have hcard_bij : Fintype.card (W₀ ≃ W) = (r - 2).factorial := by
    have eW₀ : W₀ ≃ Fin (r - 2) := Fintype.equivFinOfCardEq (by simp [hW₀])
    have eW : W ≃ Fin (r - 2) := Fintype.equivFinOfCardEq (by simp [hW])
    rw [Fintype.card_congr (Equiv.equivCongr eW₀ eW), Fintype.card_perm, Fintype.card_fin]
  rw [hcard_bij]

private lemma t3_nonstar_case
    (h1 : ∀ (m : ℕ), 4 ≤ m →
      ∀ (δ : ℝ), (2 : ℝ) < δ →
      ∀ (G : Finset (Finset (Fin m))), IsUniform 2 G →
        δ / (2 : ℝ) * (m : ℝ) ≤ (G.card : ℝ) →
      (m : ℝ) * fallingFactorial δ 3 ≤
        (Nat.card {f : Fin 4 ↪ Fin m //
          ({f 0, f 1} : Finset (Fin m)) ∈ G ∧
          ({f 1, f 2} : Finset (Fin m)) ∈ G ∧
          ({f 2, f 3} : Finset (Fin m)) ∈ G} : ℝ))
    {n r : ℕ} (hr : 3 ≤ r) (hn : 3 + r - 1 ≤ n)
    {d : ℝ} (hd : ((3 - 1 : ℕ) : ℝ) < d)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform r host)
    (hcard : d / (r : ℝ) * (n.choose (r - 1) : ℝ) ≤ (host.card : ℝ))
    (tree : Finset (Finset (Fin (3 + r - 1)))) (htree : IsTightTree r 3 tree)
    (hnotstar : ¬ ∃ center : Finset (Fin (3 + r - 1)),
        center.card = r - 1 ∧ ∀ e ∈ tree, center ⊆ e) :
    ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * fallingFactorial d 3 ≤
      (labelledCopies tree host : ℝ) := by
  classical
  obtain ⟨W₀, v, hW₀_card, hv_W₀, htree_eq⟩ := t3_nonstar_decomp hr tree htree hnotstar
  let m := n - (r - 2)
  have hm4 : 4 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let Q := (Finset.univ : Finset (Fin n)).powersetCard (r - 2)
  have hQ_card : Q.card = n.choose (r - 2) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  unfold labelledCopies
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let S := Finset.univ.filter (fun g : Fin (3 + r - 1) ↪ Fin n => ∀ e ∈ tree, e.map g ∈ host)
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun g : Fin (3 + r - 1) ↪ Fin n => W₀.map g)
    (s := S) (t := Q)
    (fun g _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hW₀_card]⟩)
  have hfib_bound : ∀ W ∈ Q,
      ((r - 2).factorial : ℝ) * (m : ℝ) *
        (fallingFactorial d 3 +
          fallingDeriv d 3 *
            ((2 : ℝ) * ((host.filter (fun e => W ⊆ e)).card : ℝ) / (m : ℝ) - d)) ≤
      (((S.filter (fun g => W₀.map g = W)).card : ℕ) : ℝ) := by
    intro W hW
    have hW_card : W.card = r - 2 := (Finset.mem_powersetCard.mp hW).2
    have hcompl_card : ((Finset.univ : Finset (Fin n)) \ W).card = m := by
      have hc := card_sdiff_eq (Finset.subset_univ W)
      rw [Finset.card_univ, Fintype.card_fin, hW_card] at hc
      exact hc
    let eV : Fin m ≃ ↥((Finset.univ : Finset (Fin n)) \ W) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcompl_card)).symm
    let embV : Fin m ↪ Fin n := eV.toEmbedding.trans (Function.Embedding.subtype _)
    let G_W := ((Finset.univ : Finset (Fin m)).powersetCard 2).filter
      (fun pair => pair.map embV ∪ W ∈ host)
    have hfilt : S.filter (fun g => W₀.map g = W) =
        Finset.univ.filter (fun g : Fin (3 + r - 1) ↪ Fin n =>
          (∀ e ∈ tree, e.map g ∈ host) ∧ W₀.map g = W) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    have hfib := t3_link_fiber_card hr host W₀ hW₀_card v hv_W₀ tree htree_eq W hW_card eV
    have hG_card : G_W.card = (host.filter (fun e => W ⊆ e)).card :=
      card_linkGraph_eq_codeg hr host hhost W hW_card eV
    have hG_unif : IsUniform 2 G_W := by
      intro pair hp
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
    let δ_W : ℝ := (2 : ℝ) * ((host.filter (fun e => W ⊆ e)).card : ℝ) / (m : ℝ)
    let pC := Nat.card {f : Fin 4 ↪ Fin m //
      ({f 0, f 1} : Finset (Fin m)) ∈ G_W ∧
      ({f 1, f 2} : Finset (Fin m)) ∈ G_W ∧
      ({f 2, f 3} : Finset (Fin m)) ∈ G_W}
    have hstep_W :
        (m : ℝ) * (fallingFactorial d 3 + fallingDeriv d 3 * (δ_W - d)) ≤ (pC : ℝ) := by
      by_cases hδ : (2 : ℝ) < δ_W
      · have hG_dens : δ_W / (2 : ℝ) * (m : ℝ) ≤ (G_W.card : ℝ) := by
          rw [hG_card]
          dsimp only [δ_W]
          field_simp [hm_pos.ne']
          linarith
        have hh1 := h1 m hm4 δ_W hδ G_W hG_unif hG_dens
        have htan := fallingFactorial_tangent_above (t := 3) (d := d) (x := δ_W) (by omega) hd.le
          (by norm_num; linarith)
        have htan_m := mul_le_mul_of_nonneg_left htan hm_pos.le
        linarith
      · have htan0 := fallingFactorial_tangent_below (t := 3) (d := d) (x := δ_W) (by omega) hd.le
          (by norm_num; linarith)
        have htan_m : (m : ℝ) * (fallingFactorial d 3 + fallingDeriv d 3 * (δ_W - d)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hm_pos.le htan0
        exact le_trans htan_m (Nat.cast_nonneg _)
    rw [hfilt, hfib, Nat.cast_mul]
    have hmul_fac := mul_le_mul_of_nonneg_left hstep_W
      (Nat.cast_nonneg (r - 2).factorial : (0 : ℝ) ≤ ((r - 2).factorial : ℝ))
    dsimp only [δ_W, pC] at hmul_fac
    linarith
  have hsum_le :
      ∑ W ∈ Q, ((r - 2).factorial : ℝ) * (m : ℝ) *
        (fallingFactorial d 3 +
          fallingDeriv d 3 *
            ((2 : ℝ) * ((host.filter (fun e => W ⊆ e)).card : ℝ) / (m : ℝ) - d)) ≤
      (S.card : ℝ) := by
    rw [hpart, Nat.cast_sum]
    exact Finset.sum_le_sum hfib_bound
  have hsum_codeg2 :
      (2 : ℝ) * (∑ W ∈ Q, ((host.filter (fun e => W ⊆ e)).card : ℝ)) =
        (r : ℝ) * ((r - 1 : ℕ) : ℝ) * (host.card : ℝ) := by
    have hnat := sum_codeg_powersetCard (k := r - 2) host hhost
    have hnat2 : 2 * ∑ W ∈ Q, (host.filter (fun e => W ⊆ e)).card =
        (2 * r.choose (r - 2)) * host.card := by
      dsimp only [Q]
      rw [hnat]
      ring
    rw [two_mul_choose_sub_two hr] at hnat2
    exact_mod_cast hnat2
  have hm_abs : (m : ℝ) * (n.choose (r - 2) : ℝ) =
      ((r - 1 : ℕ) : ℝ) * (n.choose (r - 1) : ℝ) := by
    have habs := mul_choose_eq_sub_mul_choose (n := n) (r := r - 1) (by omega)
    have hsub : r - 1 - 1 = r - 2 := by omega
    rw [hsub] at habs
    have habs_cast : (((r - 1 : ℕ) * n.choose (r - 1) : ℕ) : ℝ) =
        (((n - (r - 2)) * n.choose (r - 2) : ℕ) : ℝ) := by exact_mod_cast habs
    push_cast at habs_cast
    dsimp only [m]
    have hm_cast : ((n - (r - 2) : ℕ) : ℝ) = (n : ℝ) - ((r - 2 : ℕ) : ℝ) :=
      Nat.cast_sub (by omega)
    linarith
  have hterm_eq : ∀ W ∈ Q,
      ((r - 2).factorial : ℝ) * (m : ℝ) *
        (fallingFactorial d 3 +
          fallingDeriv d 3 *
            ((2 : ℝ) * ((host.filter (fun e => W ⊆ e)).card : ℝ) / (m : ℝ) - d)) =
      ((r - 2).factorial : ℝ) * (m : ℝ) * fallingFactorial d 3 +
        ((r - 2).factorial : ℝ) * fallingDeriv d 3 *
          ((2 : ℝ) * ((host.filter (fun e => W ⊆ e)).card : ℝ) - (m : ℝ) * d) := by
    intro W _
    field_simp [hm_pos.ne']
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, Finset.sum_const, hQ_card,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, hQ_card, nsmul_eq_mul, hsum_codeg2] at hsum_le
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have havg_ge : d * (n.choose (r - 1) : ℝ) ≤ (r : ℝ) * (host.card : ℝ) := by
    have h1_le := mul_le_mul_of_nonneg_left hcard hr_pos.le
    have hlhs : (r : ℝ) * (d / (r : ℝ) * (n.choose (r - 1) : ℝ)) =
        d * (n.choose (r - 1) : ℝ) := by
      field_simp [hr_pos.ne']
    linarith
  have herr_eq :
      (r : ℝ) * ((r - 1 : ℕ) : ℝ) * (host.card : ℝ) -
        (n.choose (r - 2) : ℝ) * ((m : ℝ) * d) =
      ((r - 1 : ℕ) : ℝ) * ((r : ℝ) * (host.card : ℝ) - d * (n.choose (r - 1) : ℝ)) := by
    have h1 : (n.choose (r - 2) : ℝ) * ((m : ℝ) * d) =
        ((m : ℝ) * (n.choose (r - 2) : ℝ)) * d := by ring
    rw [h1, hm_abs]
    ring
  have hG3 : 0 ≤ fallingDeriv d 3 := fallingDeriv_nonneg hd.le
  have herr_nonneg : 0 ≤ ((r - 2).factorial : ℝ) * fallingDeriv d 3 *
      ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (host.card : ℝ) -
        (n.choose (r - 2) : ℝ) * ((m : ℝ) * d)) := by
    rw [herr_eq]
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hG3) (mul_nonneg (Nat.cast_nonneg _) ?_)
    linarith
  have hfac_eq : ((r - 1).factorial : ℝ) =
      ((r - 1 : ℕ) : ℝ) * ((r - 2).factorial : ℝ) := by
    have h1 : r - 1 = (r - 2) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ]
    push_cast
    have hcast : ((r - 2 : ℕ) : ℝ) + 1 = ((r - 1 : ℕ) : ℝ) := by exact_mod_cast h1.symm
    rw [hcast]
  have hmain_term :
      (n.choose (r - 2) : ℝ) * (((r - 2).factorial : ℝ) * (m : ℝ) * fallingFactorial d 3) =
      ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * fallingFactorial d 3 := by
    calc (n.choose (r - 2) : ℝ) * (((r - 2).factorial : ℝ) * (m : ℝ) * fallingFactorial d 3)
        = ((r - 2).factorial : ℝ) * ((m : ℝ) * (n.choose (r - 2) : ℝ)) *
            fallingFactorial d 3 := by ring
      _ = ((r - 2).factorial : ℝ) * (((r - 1 : ℕ) : ℝ) * (n.choose (r - 1) : ℝ)) *
            fallingFactorial d 3 := by rw [hm_abs]
      _ = (((r - 1 : ℕ) : ℝ) * ((r - 2).factorial : ℝ)) * (n.choose (r - 1) : ℝ) *
            fallingFactorial d 3 := by ring
      _ = ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * fallingFactorial d 3 := by
            rw [← hfac_eq]
  change _ ≤ (S.card : ℝ)
  linarith

/-! ## Section 5: Hypotheses and main reduction theorem -/

def H1 : Prop :=
  ∀ (m : ℕ), 4 ≤ m →
    ∀ (δ : ℝ), (2 : ℝ) < δ →
    ∀ (G : Finset (Finset (Fin m))), IsUniform 2 G →
      δ / (2 : ℝ) * (m : ℝ) ≤ (G.card : ℝ) →
    (m : ℝ) * fallingFactorial δ 3 ≤
      (Nat.card {f : Fin 4 ↪ Fin m //
        ({f 0, f 1} : Finset (Fin m)) ∈ G ∧
        ({f 1, f 2} : Finset (Fin m)) ∈ G ∧
        ({f 2, f 3} : Finset (Fin m)) ∈ G} : ℝ)

def H2 : Prop :=
  ∀ (n r t : ℕ), 3 ≤ r → 4 ≤ t → t + r - 1 ≤ n →
    ∀ (d : ℝ), ((t - 1 : ℕ) : ℝ) < d →
    ∀ (host : Finset (Finset (Fin n))), IsUniform r host →
      d / (r : ℝ) * (n.choose (r - 1) : ℝ) ≤ (host.card : ℝ) →
    ∀ (tree : Finset (Finset (Fin (t + r - 1)))), IsTightTree r t tree →
      (¬ ∃ center : Finset (Fin (t + r - 1)),
          center.card = r - 1 ∧ ∀ e ∈ tree, center ⊆ e) →
      ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * fallingFactorial d t ≤
        (labelledCopies tree host : ℝ)

theorem main : H1 → H2 → OMA.R_arxiv_2609_08012_R1.H2 := by
  intro h1 h2 n r t hr hrn ht d hd host hhost hcard tree htree
  by_cases hstar : ∃ center : Finset (Fin (t + r - 1)),
      center.card = r - 1 ∧ ∀ e ∈ tree, center ⊆ e
  · obtain ⟨center, hcenter, hsub⟩ := hstar
    exact tightStar_case hr ht hd host hhost hcard tree htree center hcenter hsub
  · by_cases ht2 : t = 2
    · subst ht2
      obtain ⟨center, hcenter, hsub⟩ := t2_is_tightStar tree htree
      exact tightStar_case hr (by omega) hd host hhost hcard tree htree center hcenter hsub
    · by_cases hsmall : n < t + r - 1
      · exact small_n_case hr hrn ht hsmall hd host hhost hcard tree
      · have hn_ge : t + r - 1 ≤ n := by omega
        by_cases hd_eq : d = ((t - 1 : ℕ) : ℝ)
        · exact boundary_d_eq (by omega) hd_eq host tree
        · have hd_lt : ((t - 1 : ℕ) : ℝ) < d := lt_of_le_of_ne hd (Ne.symm hd_eq)
          by_cases ht3 : t = 3
          · subst ht3
            exact t3_nonstar_case h1 hr hn_ge hd_lt host hhost hcard tree htree hstar
          · exact h2 n r t hr (by omega) hn_ge d hd_lt host hhost hcard tree htree hstar

end OMA.R_arxiv_2609_08012_R1_H2_R1
