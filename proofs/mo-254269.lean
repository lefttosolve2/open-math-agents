import OMAStatements.S_mo_254269
import Mathlib

namespace OMA.S_mo_254269

section Helpers

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N)

private lemma aut_coroot_inv (g : P.Aut) (j : ι) :
    g⁻¹.coweightMap (P.coroot j) = P.coroot (g.indexEquiv j) := by
  have h := congrFun g.coroot_coweightMap (g.indexEquiv j)
  dsimp only [Function.comp_apply] at h
  have h1 : g.coweightMap (P.coroot (g.indexEquiv j)) = P.coroot j := by
    simpa using h
  calc g⁻¹.coweightMap (P.coroot j)
      = g⁻¹.coweightMap (g.coweightMap (P.coroot (g.indexEquiv j))) := by rw [h1]
    _ = (g * g⁻¹).coweightMap (P.coroot (g.indexEquiv j)) := rfl
    _ = P.coroot (g.indexEquiv j) := by simp

private lemma aut_pairing (g : P.Aut) (x : M) (y : N) :
    P.toLinearMap (g.weightMap x) y = P.toLinearMap x (g.coweightMap y) := by
  have h := LinearMap.congr_fun (LinearMap.congr_fun g.weight_coweight_transpose y) x
  simpa using h

private lemma aut_pairing_inv (g : P.Aut) (x : M) (y : N) :
    P.toLinearMap (g⁻¹.weightMap x) y = P.toLinearMap x (g⁻¹.coweightMap y) :=
  aut_pairing P g⁻¹ x y

private lemma aut_conj_reflection (g : P.Aut) (j : ι) :
    g * RootPairing.Equiv.reflection P j * g⁻¹ =
      RootPairing.Equiv.reflection P (g.indexEquiv j) := by
  have hwt : (g * RootPairing.Equiv.reflection P j * g⁻¹).weightMap =
      (RootPairing.Equiv.reflection P (g.indexEquiv j)).weightMap := by
    ext x
    change g.weightMap (P.reflection j (g⁻¹.weightMap x)) = P.reflection (g.indexEquiv j) x
    rw [RootPairing.reflection_apply, map_sub, map_smul, RootPairing.reflection_apply]
    have hgx : g.weightMap (g⁻¹.weightMap x) = x := by
      change (g * g⁻¹).weightMap x = x; simp
    have hgr : g.weightMap (P.root j) = P.root (g.indexEquiv j) := by
      have h := congrFun g.root_weightMap j
      simpa using h
    have hpair : P.coroot' j (g⁻¹.weightMap x) = P.coroot' (g.indexEquiv j) x := by
      change P.toLinearMap (g⁻¹.weightMap x) (P.coroot j) =
        P.toLinearMap x (P.coroot (g.indexEquiv j))
      rw [aut_pairing_inv, aut_coroot_inv]
    rw [hgx, hgr, hpair]
  have hcwt : (g * RootPairing.Equiv.reflection P j * g⁻¹).coweightMap =
      (RootPairing.Equiv.reflection P (g.indexEquiv j)).coweightMap := by
    ext y
    change g⁻¹.coweightMap (P.coreflection j (g.coweightMap y)) =
      P.coreflection (g.indexEquiv j) y
    rw [RootPairing.coreflection_apply, map_sub, map_smul, RootPairing.coreflection_apply]
    have hgy : g⁻¹.coweightMap (g.coweightMap y) = y := by
      change (g * g⁻¹).coweightMap y = y; simp
    have hgc : g⁻¹.coweightMap (P.coroot j) = P.coroot (g.indexEquiv j) := aut_coroot_inv P g j
    have hgr : g.weightMap (P.root j) = P.root (g.indexEquiv j) := by
      have h := congrFun g.root_weightMap j
      simpa using h
    have hpair : P.root' j (g.coweightMap y) = P.root' (g.indexEquiv j) y := by
      change P.toLinearMap (P.root j) (g.coweightMap y) =
        P.toLinearMap (P.root (g.indexEquiv j)) y
      rw [← aut_pairing, hgr]
    rw [hgy, hgc, hpair]
  refine RootPairing.Equiv.ext hwt hcwt ?_
  ext k
  apply P.root.injective
  have h1 := RootPairing.Equiv.root_indexEquiv_eq_smul P k
    (g * RootPairing.Equiv.reflection P j * g⁻¹)
  have h2 := RootPairing.Equiv.root_indexEquiv_eq_smul P k
    (RootPairing.Equiv.reflection P (g.indexEquiv j))
  rw [h1, h2]
  exact LinearMap.congr_fun hwt (P.root k)

private lemma reflection_self_perm (k : ι) :
    RootPairing.Equiv.reflection P (P.reflectionPerm k k) =
      RootPairing.Equiv.reflection P k := by
  have h := aut_conj_reflection P (RootPairing.Equiv.reflection P k) k
  rw [RootPairing.Equiv.reflection_inv, RootPairing.Equiv.reflection_indexEquiv] at h
  have hsq : RootPairing.Equiv.reflection P k * RootPairing.Equiv.reflection P k = 1 := by
    rw [mul_eq_one_iff_inv_eq, RootPairing.Equiv.reflection_inv]
  rw [hsq, one_mul] at h
  exact h.symm

private lemma weyl_conj_ofIdx (w : P.weylGroup) (j : ι) :
    w * RootPairing.weylGroup.ofIdx P j * w⁻¹ =
      RootPairing.weylGroup.ofIdx P (P.weylGroupToPerm w j) := by
  apply Subtype.ext
  exact aut_conj_reflection P w.1 j

private noncomputable def prodSimple (L : List ι) : P.weylGroup :=
  L.foldr (fun j acc => RootPairing.weylGroup.ofIdx P j * acc) 1

private lemma prodSimple_nil : prodSimple P [] = 1 := rfl

private lemma prodSimple_cons (a : ι) (L : List ι) :
    prodSimple P (a :: L) = RootPairing.weylGroup.ofIdx P a * prodSimple P L := rfl

private lemma prodSimple_append (L₁ L₂ : List ι) :
    prodSimple P (L₁ ++ L₂) = prodSimple P L₁ * prodSimple P L₂ := by
  induction L₁ with
  | nil => simp [prodSimple_nil]
  | cons a t ih => simp [prodSimple_cons, ih, mul_assoc]

private lemma ofIdx_mul_self (j : ι) :
    RootPairing.weylGroup.ofIdx P j * RootPairing.weylGroup.ofIdx P j = 1 := by
  apply Subtype.ext
  change RootPairing.Equiv.reflection P j * RootPairing.Equiv.reflection P j = 1
  rw [mul_eq_one_iff_inv_eq, RootPairing.Equiv.reflection_inv]

private lemma exists_list_of_weylGroup [Finite ι] [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] (b : P.Base) (w : P.weylGroup) :
    ∃ L : List ι, (∀ j ∈ L, j ∈ b.support) ∧ w = prodSimple P L := by
  have hidx : ∀ k : ι, ∃ L : List ι, (∀ j ∈ L, j ∈ b.support) ∧
      RootPairing.weylGroup.ofIdx P k = prodSimple P L := by
    intro k
    refine b.induction_reflect k (p := fun k => ∃ L : List ι, (∀ j ∈ L, j ∈ b.support) ∧
        RootPairing.weylGroup.ofIdx P k = prodSimple P L) ?_ ?_ ?_
    · rintro k ⟨L, hL, hk⟩
      refine ⟨L, hL, ?_⟩
      rw [← hk]
      apply Subtype.ext
      exact reflection_self_perm P k
    · intro j hj
      exact ⟨[j], by simpa using hj, by simp [prodSimple_cons, prodSimple_nil]⟩
    · rintro k j ⟨L, hL, hk⟩ hj
      refine ⟨j :: (L ++ [j]), ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hxL | rfl
        · exact hj
        · exact hL x hxL
        · exact hj
      · rw [prodSimple_cons, prodSimple_append, prodSimple_cons, prodSimple_nil, mul_one, ← hk]
        have hconj := weyl_conj_ofIdx P (RootPairing.weylGroup.ofIdx P j) k
        have hinv : (RootPairing.weylGroup.ofIdx P j)⁻¹ = RootPairing.weylGroup.ofIdx P j := by
          apply Subtype.ext
          exact RootPairing.Equiv.reflection_inv P j
        rw [hinv] at hconj
        have hperm : P.weylGroupToPerm (RootPairing.weylGroup.ofIdx P j) k =
            P.reflectionPerm j k := rfl
        rw [hperm] at hconj
        rw [← hconj, mul_assoc]
  rcases w with ⟨g, hg⟩
  refine RootPairing.weylGroup.induction P
    (pred := fun g hg => ∃ L : List ι, (∀ j ∈ L, j ∈ b.support) ∧
      (⟨g, hg⟩ : P.weylGroup) = prodSimple P L)
    ?_ ?_ ?_ hg
  · intro k
    exact hidx k
  · exact ⟨[], by simp, rfl⟩
  · rintro g₁ g₂ hg₁ hg₂ ⟨L₁, hL₁, h1⟩ ⟨L₂, hL₂, h2⟩
    refine ⟨L₁ ++ L₂, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hL₁ x h
      · exact hL₂ x h
    · rw [prodSimple_append, ← h1, ← h2]
      rfl

private lemma deletion_lemma [Finite ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (L : List ι) (hL : ∀ x ∈ L, x ∈ b.support)
    (j : ι) (hj : j ∈ b.support)
    (hneg : ¬ b.IsPos (P.weylGroupToPerm (prodSimple P L) j)) :
    ∃ L' : List ι, (∀ x ∈ L', x ∈ b.support) ∧ L'.length < (L ++ [j]).length ∧
      prodSimple P L' = prodSimple P (L ++ [j]) := by
  induction L with
  | nil =>
    exfalso
    apply hneg
    simpa [prodSimple_nil] using b.isPos_of_mem_support hj
  | cons a t ih =>
    have ha : a ∈ b.support := hL a (by simp)
    have ht : ∀ x ∈ t, x ∈ b.support := fun x hx => hL x (by simp [hx])
    let k := P.weylGroupToPerm (prodSimple P t) j
    have hperm : P.weylGroupToPerm (prodSimple P (a :: t)) j = P.reflectionPerm a k := by
      rw [prodSimple_cons, map_mul]
      rfl
    rw [hperm] at hneg
    by_cases hk : b.IsPos k
    · have hka : k = a := by
        by_contra hne
        exact hneg (hk.reflectionPerm ha hne)
      refine ⟨t, ht, by simp, ?_⟩
      have hconj := weyl_conj_ofIdx P (prodSimple P t) j
      change prodSimple P t * RootPairing.weylGroup.ofIdx P j * (prodSimple P t)⁻¹ =
        RootPairing.weylGroup.ofIdx P k at hconj
      rw [hka] at hconj
      have hmul : RootPairing.weylGroup.ofIdx P a * prodSimple P t =
          prodSimple P t * RootPairing.weylGroup.ofIdx P j := by
        rw [← hconj]
        group
      rw [List.cons_append, prodSimple_cons, prodSimple_append, prodSimple_cons, prodSimple_nil,
        mul_one, ← mul_assoc, hmul, mul_assoc, ofIdx_mul_self, mul_one]
    · obtain ⟨t', ht', hlen, heq⟩ := ih ht hk
      refine ⟨a :: t', ?_, by simp at hlen ⊢; omega, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · exact ht' x hx'
      · rw [List.cons_append, prodSimple_cons, prodSimple_cons, heq]

private lemma isPos_nonneg_comb [Finite ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) {k : ι} (hk : b.IsPos k) :
    ∃ c : ι → ℝ, (∀ j, 0 ≤ c j) ∧ P.root k = ∑ j ∈ b.support, c j • P.root j := by
  classical
  refine hk.induction_on_add (p := fun k => ∃ c : ι → ℝ, (∀ j, 0 ≤ c j) ∧
      P.root k = ∑ j ∈ b.support, c j • P.root j) ?_ ?_
  · intro j hj
    refine ⟨fun m => if m = j then 1 else 0, fun m => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp [hj]
  · rintro i j l hl ⟨c, hc0, hci⟩ hj
    refine ⟨fun m => c m + if m = j then 1 else 0,
      fun m => add_nonneg (hc0 m) (by split_ifs <;> norm_num), ?_⟩
    simp only [add_smul, Finset.sum_add_distrib, ← hci, hl]
    congr 1
    simp [hj]

end Helpers

theorem w_main :
    ∀ {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
      (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
      (b : P.Base) (i : ι) (ϖ : M),
      i ∈ b.support →
      P.toLinearMap ϖ (P.coroot i) = 1 →
      (∀ j ∈ b.support, j ≠ i → P.toLinearMap ϖ (P.coroot j) = 0) →
      ∀ w : P.weylGroup,
        ∃ c : ι → ℝ, (∀ j, 0 ≤ c j) ∧ ϖ - w • ϖ = ∑ j ∈ b.support, c j • P.root j := by
  intro ι M N _ _ _ _ _ P _ _ _ b i ϖ hi hϖi hϖj w
  obtain ⟨L, hL, rfl⟩ := exists_list_of_weylGroup P b w
  suffices ∀ n : ℕ, ∀ L : List ι, L.length = n → (∀ j ∈ L, j ∈ b.support) →
      ∃ c : ι → ℝ, (∀ j, 0 ≤ c j) ∧
        ϖ - prodSimple P L • ϖ = ∑ j ∈ b.support, c j • P.root j by
    exact this L.length L rfl hL
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L hlen hL
    rcases List.eq_nil_or_concat L with rfl | ⟨L', j, rfl⟩
    · refine ⟨0, fun _ => le_rfl, ?_⟩
      simp [prodSimple_nil]
    · rw [List.concat_eq_append] at hlen hL ⊢
      have hL' : ∀ x ∈ L', x ∈ b.support := fun x hx => hL x (by simp [hx])
      have hj : j ∈ b.support := hL j (by simp)
      by_cases hpos : b.IsPos (P.weylGroupToPerm (prodSimple P L') j)
      · have hlt : L'.length < n := by simp at hlen; omega
        obtain ⟨c₁, hc₁0, hc₁eq⟩ := ih L'.length hlt L' rfl hL'
        obtain ⟨c₂, hc₂0, hc₂eq⟩ := isPos_nonneg_comb P b hpos
        let a : ℝ := P.toLinearMap ϖ (P.coroot j)
        have ha0 : 0 ≤ a := by
          by_cases hji : j = i
          · subst hji; dsimp only [a]; rw [hϖi]; norm_num
          · dsimp only [a]; rw [hϖj j hj hji]
        have hstep : ϖ - prodSimple P (L' ++ [j]) • ϖ =
            (ϖ - prodSimple P L' • ϖ) +
              a • P.root (P.weylGroupToPerm (prodSimple P L') j) := by
          rw [prodSimple_append, prodSimple_cons, prodSimple_nil, mul_one, mul_smul]
          have href : RootPairing.weylGroup.ofIdx P j • ϖ = ϖ - a • P.root j := by
            rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
              RootPairing.reflection_apply]
            rfl
          rw [href, smul_sub, smul_comm, RootPairing.weylGroup_apply_root]
          abel
        refine ⟨fun m => c₁ m + a * c₂ m,
          fun m => add_nonneg (hc₁0 m) (mul_nonneg ha0 (hc₂0 m)), ?_⟩
        rw [hstep, hc₁eq, hc₂eq, Finset.smul_sum]
        simp only [add_smul, mul_smul, Finset.sum_add_distrib]
      · obtain ⟨L'', hL'', hlen'', heq''⟩ := deletion_lemma P b L' hL' j hj hpos
        rw [← heq'']
        exact ih L''.length (by omega) L'' rfl hL''

end OMA.S_mo_254269

theorem OMA.solution : type_of% @OMA.S_mo_254269.main := OMA.S_mo_254269.w_main
