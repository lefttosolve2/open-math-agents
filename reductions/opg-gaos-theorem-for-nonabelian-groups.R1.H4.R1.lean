import OMAReductions.R_opg_gaos_theorem_for_nonabelian_groups_R1

-- Reduction opg-gaos-theorem-for-nonabelian-groups.R1.H4.R1 of step opg-gaos-theorem-for-nonabelian-groups.R1.H4
-- Credit: @para1lel

namespace OMA.R_opg_gaos_theorem_for_nonabelian_groups_R1_H4_R1

open OMA.S_opg_gaos_theorem_for_nonabelian_groups

private theorem contiguous_product_one {G : Type*} [Group G] {m : ℕ} (a : Fin m → G)
    (i j : Fin (m + 1)) (hij : i < j) (hprod : Fin.partialProd a i = Fin.partialProd a j) :
    HasProdOneSubseq a (j.val - i.val) := by
  have hj : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
  have hi : i.val < j.val := hij
  let b := ((List.ofFn a).drop i.val).take (j.val - i.val)
  have hb : b.length = j.val - i.val := by
    simp only [b, List.length_take, List.length_drop, List.length_ofFn]
    exact min_eq_left (by omega)
  have htake : (List.ofFn a).take j.val = (List.ofFn a).take i.val ++ b := by
    have he : j.val = i.val + (j.val - i.val) := by omega
    conv_lhs => rw [he]
    exact List.take_add
  have hbp : b.prod = 1 := by
    unfold Fin.partialProd at hprod
    rw [htake, List.prod_append] at hprod
    apply mul_left_cancel (a := ((List.ofFn a).take i.val).prod)
    simpa only [mul_one] using hprod.symm
  let e (k : Fin (j.val - i.val)) : Fin m := ⟨i.val + k.val, by omega⟩
  refine ⟨e, fun x y h => Fin.ext (by have := congrArg Fin.val h; simp only [e] at this; omega), ?_⟩
  have he : (List.ofFn fun k => a (e k)) = b := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hb.symm
    · intro k _ _
      simp [b, e, List.getElem_ofFn]
  simpa only [he] using hbp

private theorem exists_short {G : Type*} [Group G] [Fintype G] {m : ℕ}
    (a : Fin m → G) (hm : s G ≤ m) : ∃ l, 0 < l ∧ l ≤ s G ∧ HasProdOneSubseq a l := by
  let S : Set ℕ := {m | ∀ a : Fin m → G, ∃ l, 0 < l ∧ HasProdOneSubseq a l}
  have hS : S.Nonempty := by
    refine ⟨Fintype.card G, ?_⟩
    intro a
    obtain ⟨i, j, hne, hp⟩ := Fintype.exists_ne_map_eq_of_card_lt (Fin.partialProd a) (by simp)
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ⟨j.val - i.val, Nat.sub_pos_of_lt hij, contiguous_product_one a i j hij hp⟩
    · exact ⟨i.val - j.val, Nat.sub_pos_of_lt hji, contiguous_product_one a j i hji hp.symm⟩
  have hs : sInf S ∈ S := csInf_mem hS
  change ∀ a : Fin (s G) → G, ∃ l, 0 < l ∧ HasProdOneSubseq a l at hs
  obtain ⟨l, hl, f, hfinj, hf⟩ := hs (fun i => a (Fin.castLE hm i))
  exact ⟨l, hl, by simpa using Fintype.card_le_of_injective f hfinj,
    Fin.castLE hm ∘ f, (Fin.castLE_injective hm).comp hfinj, hf⟩

private theorem card_partition {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Fintype.card {x // P x} + Fintype.card {x // ¬ P x} = Fintype.card α := by
  simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl P)

private theorem append_product_one {G : Type*} [Group G] {m k l : ℕ} (a : Fin m → G)
    (f : Fin k → Fin m) (g : Fin l → Fin m) (hf : Function.Injective f)
    (hg : Function.Injective g) (hdisj : ∀ i j, f i ≠ g j)
    (hfp : (List.ofFn fun i => a (f i)).prod = 1)
    (hgp : (List.ofFn fun j => a (g j)).prod = 1) : HasProdOneSubseq a (k + l) := by
  refine ⟨Fin.append f g, Fin.append_injective_iff.mpr ⟨hf, hg, hdisj⟩, ?_⟩
  have he : (fun i => a (Fin.append f g i)) = Fin.append (fun i => a (f i)) (fun j => a (g j)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [he, List.ofFn_fin_append, List.prod_append, hfp, hgp, mul_one]

/-- Short product-one blocks can be joined until their total length reaches a prescribed lower bound. -/
private theorem exists_bounded_product_one {G : Type*} [Group G] [Fintype G] {m : ℕ}
    (a : Fin m → G) (r : ℕ) (hr : r + s G - 1 ≤ m) :
    ∃ l, r ≤ l ∧ l ≤ r + s G - 1 ∧ HasProdOneSubseq a l := by
  classical
  let u := r + s G - 1
  let l := Nat.findGreatest (HasProdOneSubseq a) u
  have hzero : HasProdOneSubseq a 0 := ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  have hlu : l ≤ u := Nat.findGreatest_le u
  have hl := Nat.findGreatest_spec (P := HasProdOneSubseq a) (Nat.zero_le u) hzero
  refine ⟨l, ?_, hlu, hl⟩
  by_contra! hlt
  obtain ⟨j, hj, hjp⟩ := hl
  let e : Fin l ↪ Fin m := ⟨j, hj⟩
  let rangeEquiv : Fin l ≃ {x : Fin m // x ∈ Set.range e} := Equiv.ofInjective e e.injective
  let t := Fintype.card {x : Fin m // x ∉ Set.range e}
  let f : Fin t ≃ {x : Fin m // x ∉ Set.range e} := (Fintype.equivFin _).symm
  let partition : Fin l ⊕ Fin t ≃ Fin m :=
    (Equiv.sumCongr rangeEquiv f).trans (Equiv.sumCompl (fun x : Fin m => x ∈ Set.range e))
  have hc : l + t = m := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr partition
  have hst : s G ≤ t := by omega
  obtain ⟨k, hk, hks, g, hg, hgp⟩ := exists_short (fun i => a (f i).val) hst
  have hfg : Function.Injective (fun i => (f (g i)).val) :=
    Subtype.val_injective.comp (f.injective.comp hg)
  have hd (i : Fin l) (q : Fin k) : j i ≠ (f (g q)).val :=
    fun he => (f (g q)).property ⟨i, he⟩
  have hnew := append_product_one a j (fun i => (f (g i)).val) hj hfg hd hjp hgp
  have hb : l + k ≤ u := by dsimp only [u]; omega
  have hmax : l + k ≤ l := Nat.le_findGreatest (P := HasProdOneSubseq a) hb hnew
  omega

/-- The prescribed length in sequences with no identity terms. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], (∃ x y : G, x * y ≠ y * x) →
    ∀ a : Fin (s G + Fintype.card G - 1) → G, (∀ i, a i ≠ 1) →
      HasProdOneSubseq a (Fintype.card G)

/-- In a sequence stripped of a positive number of identity terms below the short-block
threshold, the allowable product-one lengths form the interval that those terms can fill. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], (∃ x y : G, x * y ≠ y * x) →
    ∀ k : ℕ, 0 < k → k < s G - 1 → k < Fintype.card G →
      ∀ a : Fin (s G + Fintype.card G - 1 - k) → G, (∀ i, a i ≠ 1) →
        ∃ l, Fintype.card G - k ≤ l ∧ l ≤ Fintype.card G ∧ HasProdOneSubseq a l

theorem main : H1 → H2 → OMA.R_opg_gaos_theorem_for_nonabelian_groups_R1.H4 := by
  classical
  intro hfree hsmall G _ _ hnoncomm
  apply csInf_le'
  intro a
  let n := Fintype.card G
  let m := s G + n - 1
  let k := Fintype.card {i : Fin m // a i = 1}
  let t := Fintype.card {i : Fin m // a i ≠ 1}
  have hpart : k + t = m := by
    simpa only [k, t, Fintype.card_fin] using card_partition (fun i : Fin m => a i = 1)
  let e : Fin k ≃ {i : Fin m // a i = 1} := (Fintype.equivFin _).symm
  let f : Fin (m - k) ≃ {i : Fin m // a i ≠ 1} :=
    (Fintype.equivFinOfCardEq (show t = m - k by omega)).symm
  let b (i : Fin (m - k)) := a (f i).val
  have hb (i : Fin (m - k)) : b i ≠ 1 := (f i).property
  have fill {l : ℕ} (hlo : n - k ≤ l) (hhi : l ≤ n) (hl : HasProdOneSubseq b l) :
      HasProdOneSubseq a n := by
    obtain ⟨j, hj, hjp⟩ := hl
    let u (i : Fin l) : Fin m := (f (j i)).val
    let v (i : Fin (n - l)) : Fin m := (e (Fin.castLE (by omega) i)).val
    have hu : Function.Injective u := Subtype.val_injective.comp (f.injective.comp hj)
    have hv : Function.Injective v :=
      Subtype.val_injective.comp (e.injective.comp (Fin.castLE_injective _))
    have hd (i : Fin l) (q : Fin (n - l)) : u i ≠ v q :=
      fun h => (f (j i)).property ((congrArg a h).trans (e _).property)
    have hvp : (List.ofFn fun i => a (v i)).prod = 1 := by
      have hv1 (i : Fin (n - l)) : a (v i) = 1 := (e _).property
      simp [hv1]
    have hn : l + (n - l) = n := by omega
    rw [← hn]
    exact append_product_one a u v hu hv hd hjp hvp
  by_cases hfull : n ≤ k
  · exact fill (l := 0) (by omega) (Nat.zero_le n) ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  by_cases hmany : s G - 1 ≤ k
  · have hr : (n - k) + s G - 1 ≤ m - k := by dsimp only [m]; omega
    obtain ⟨l, hlo, hhi, hl⟩ := exists_bounded_product_one b (n - k) hr
    exact fill hlo (by omega) hl
  by_cases hk : k = 0
  · have heq : m - k = m := by omega
    obtain ⟨j, hj, hjp⟩ := hfree G hnoncomm (b ∘ Fin.cast heq.symm) (fun i => hb _)
    exact fill (l := n) (Nat.sub_le _ _) le_rfl ⟨Fin.cast heq.symm ∘ j,
      (Fin.cast_injective heq.symm).comp hj, hjp⟩
  obtain ⟨l, hlo, hhi, hl⟩ := hsmall G hnoncomm k (by omega) (by omega) (by omega) b hb
  exact fill hlo hhi hl

end OMA.R_opg_gaos_theorem_for_nonabelian_groups_R1_H4_R1
