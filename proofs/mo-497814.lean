import OMAStatements.S_mo_497814

-- Problem: Last index of length-preserving terms in the mod-two Adem expansion
-- Upstream: formal-conjectures statements/mo-497814.lean:0 (declaration OMA.S_mo_497814.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

open scoped BigOperators Classical

namespace Mo497814Proof

open OMA.S_mo_497814

/-! ### Part 1: Combinatorial Adem rewriting and the Phi invariant -/

private lemma charTwo_add_self (x : WordAlgebra) : x + x = 0 := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul _ _ _).symm
    _ = 0 := by rw [h2, zero_smul]

private lemma charTwo_sub_eq_add (x y : WordAlgebra) : x - y = x + y := by
  have hneg : -y = y := neg_eq_iff_add_eq_zero.mpr (charTwo_add_self y)
  rw [sub_eq_add_neg, hneg]

private lemma sum_symmDiff {α : Type*} [DecidableEq α] (S₁ S₂ : Finset α) (f : α → WordAlgebra) :
    (∑ x ∈ symmDiff S₁ S₂, f x) = (∑ x ∈ S₁, f x) + (∑ x ∈ S₂, f x) := by
  rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff]
  have h1 : (∑ x ∈ S₁ \ S₂, f x) + (∑ x ∈ S₁ ∩ S₂, f x) = ∑ x ∈ S₁, f x := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2), Finset.sdiff_union_inter]
  have h2 : (∑ x ∈ S₂ \ S₁, f x) + (∑ x ∈ S₁ ∩ S₂, f x) = ∑ x ∈ S₂, f x := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2), Finset.sdiff_union_inter]
  rw [← h1, ← h2]
  have hcancel : (∑ x ∈ S₁ ∩ S₂, f x) + (∑ x ∈ S₁ ∩ S₂, f x) = 0 :=
    charTwo_add_self _
  calc (∑ x ∈ S₁ \ S₂, f x) + (∑ x ∈ S₂ \ S₁, f x)
      = (∑ x ∈ S₁ \ S₂, f x) + (∑ x ∈ S₂ \ S₁, f x) +
          ((∑ x ∈ S₁ ∩ S₂, f x) + (∑ x ∈ S₁ ∩ S₂, f x)) := by rw [hcancel, add_zero]
    _ = ((∑ x ∈ S₁ \ S₂, f x) + (∑ x ∈ S₁ ∩ S₂, f x)) +
          ((∑ x ∈ S₂ \ S₁, f x) + (∑ x ∈ S₁ ∩ S₂, f x)) := by abel

private lemma exists_finset_sum_mod2 {ι α : Type*} (T : Finset ι)
    (F : ι → Finset α) (f : α → WordAlgebra) :
    ∃ S : Finset α, (∀ x ∈ S, ∃ i ∈ T, x ∈ F i) ∧
      (∑ x ∈ S, f x) = ∑ i ∈ T, ∑ x ∈ F i, f x := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨∅, by simp, by simp⟩
  | insert a s ha ih =>
    rcases ih with ⟨S₀, hS₀_mem, hS₀_sum⟩
    refine ⟨symmDiff (F a) S₀, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_symmDiff] at hx
      rcases hx with ⟨hxa, _⟩ | ⟨hx0, _⟩
      · exact ⟨a, Finset.mem_insert_self a s, hxa⟩
      · rcases hS₀_mem x hx0 with ⟨i, hi, hxi⟩
        exact ⟨i, Finset.mem_insert_of_mem hi, hxi⟩
    · rw [sum_symmDiff, Finset.sum_insert ha, hS₀_sum]

private lemma ideal_sum_mem {ι : Type*} (T : Finset ι) (f : ι → WordAlgebra)
    (hf : ∀ i ∈ T, f i ∈ ademIdeal) : (∑ i ∈ T, f i) ∈ ademIdeal := by
  induction T using Finset.induction_on with
  | empty => simp [ademIdeal.zero_mem]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ademIdeal.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma sqWord_append (L₁ L₂ : List ℕ) :
    sqWord (L₁ ++ L₂) = sqWord L₁ * sqWord L₂ := by
  simp [sqWord]

private def Phi (w : List ℕ) (r : ℕ) : ℤ :=
  (w.getD r 0 : ℤ) - ((w.drop (r + 1)).sum : ℤ)

private def Good (m : ℤ) (w : List ℕ) : Prop :=
  ∀ r₁ < w.length, ∀ r₂ < w.length, r₁ ≠ r₂ → m ≤ Phi w r₁ ∨ m ≤ Phi w r₂

private def mu : List ℕ → ℕ
  | [] => 0
  | _ :: xs => xs.sum + mu xs

private lemma mu_append (pre suf : List ℕ) :
    mu (pre ++ suf) = mu pre + pre.length * suf.sum + mu suf := by
  induction pre with
  | nil => simp [mu]
  | cons x xs ih =>
    simp only [List.cons_append, mu, List.sum_append, List.length_cons, ih]
    ring

private lemma mu_step_lt (pre suf : List ℕ) (a b j : ℕ) (hjb : j < b) :
    mu (pre ++ (a + b - j) :: j :: suf) < mu (pre ++ a :: b :: suf) := by
  rw [mu_append, mu_append]
  have hsum : ((a + b - j) :: j :: suf).sum = (a :: b :: suf).sum := by
    simp only [List.sum_cons]
    omega
  rw [hsum]
  simp only [mu, List.sum_cons]
  omega

private lemma list_getD_append (l₁ l₂ : List ℕ) (r : ℕ) :
    (l₁ ++ l₂).getD r 0 = if r < l₁.length then l₁.getD r 0 else l₂.getD (r - l₁.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD]

private lemma phi_step_ge (pre suf : List ℕ) (a b j : ℕ)
    (hj_lo : a + 1 ≤ b + j) (hj_hi : 2 * j ≤ a) (hab : a < 2 * b) :
    ∀ r < (pre ++ (a + b - j) :: j :: suf).length,
      Phi (pre ++ a :: b :: suf) (Equiv.swap pre.length (pre.length + 1) r) ≤
        Phi (pre ++ (a + b - j) :: j :: suf) r := by
  intro r _hr
  set t := pre.length
  by_cases hlt : r < t
  · have hne1 : r ≠ t := by omega
    have hne2 : r ≠ t + 1 := by omega
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    dsimp only [Phi]
    rw [list_getD_append, list_getD_append, if_pos hlt, if_pos hlt]
    rw [List.drop_append, List.drop_append]
    have hsub : r + 1 - t = 0 := by omega
    rw [hsub, List.drop_zero, List.drop_zero, List.sum_append, List.sum_append]
    simp only [List.sum_cons]
    omega
  · by_cases heq1 : r = t
    · subst heq1
      rw [Equiv.swap_apply_left]
      dsimp only [Phi]
      rw [list_getD_append, list_getD_append]
      have h1 : ¬ (t < t) := by omega
      have h2 : ¬ (t + 1 < t) := by omega
      rw [if_neg h1, if_neg h2]
      have hs1 : t - t = 0 := by omega
      have hs2 : t + 1 - t = 1 := by omega
      rw [hs1, hs2]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [List.drop_append, List.drop_append]
      have hd1 : pre.drop (t + 1) = [] := List.drop_eq_nil_of_le (by omega)
      have hd2 : pre.drop (t + 2) = [] := List.drop_eq_nil_of_le (by omega)
      have hdt1 : t + 1 - t = 1 := by omega
      have hdt2 : t + 2 - t = 2 := by omega
      rw [hd1, hd2, hdt1, hdt2]
      simp only [List.nil_append, List.drop_succ_cons, List.drop_zero, List.sum_cons]
      omega
    · by_cases heq2 : r = t + 1
      · subst heq2
        rw [Equiv.swap_apply_right]
        dsimp only [Phi]
        rw [list_getD_append, list_getD_append]
        have h1 : ¬ (t < t) := by omega
        have h2 : ¬ (t + 1 < t) := by omega
        rw [if_neg h1, if_neg h2]
        have hs1 : t - t = 0 := by omega
        have hs2 : t + 1 - t = 1 := by omega
        rw [hs1, hs2]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [List.drop_append, List.drop_append]
        have hd1 : pre.drop (t + 1) = [] := List.drop_eq_nil_of_le (by omega)
        have hd2 : pre.drop (t + 2) = [] := List.drop_eq_nil_of_le (by omega)
        have hdt1 : t + 1 - t = 1 := by omega
        have hdt2 : t + 2 - t = 2 := by omega
        rw [hd1, hd2, hdt1, hdt2]
        simp only [List.nil_append, List.drop_succ_cons, List.drop_zero, List.sum_cons]
        omega
      · have hgt : t + 2 ≤ r := by omega
        rw [Equiv.swap_apply_of_ne_of_ne heq1 heq2]
        dsimp only [Phi]
        rw [list_getD_append, list_getD_append, if_neg hlt, if_neg hlt]
        have hrsub : r - t = (r - t - 2) + 2 := by omega
        rw [hrsub]
        simp only [List.getD_cons_succ]
        rw [List.drop_append, List.drop_append]
        have hd : pre.drop (r + 1) = [] := List.drop_eq_nil_of_le (by omega)
        have hdt : r + 1 - t = (r + 1 - t - 2) + 2 := by omega
        rw [hd, hdt]
        simp only [List.nil_append, List.drop_succ_cons]
        exact le_rfl

private lemma good_step {m : ℤ} (pre suf : List ℕ) (a b j : ℕ)
    (hj_lo : a + 1 ≤ b + j) (hj_hi : 2 * j ≤ a) (hab : a < 2 * b)
    (hgood : Good m (pre ++ a :: b :: suf)) :
    Good m (pre ++ (a + b - j) :: j :: suf) := by
  intro r₁ hr₁ r₂ hr₂ hne
  set σ := Equiv.swap pre.length (pre.length + 1)
  have hlen : (pre ++ (a + b - j) :: j :: suf).length = (pre ++ a :: b :: suf).length := by
    simp
  have hσ_lt : ∀ r < (pre ++ (a + b - j) :: j :: suf).length,
      σ r < (pre ++ a :: b :: suf).length := by
    intro r hr
    rw [List.length_append, List.length_cons, List.length_cons] at hr ⊢
    by_cases h1 : r = pre.length
    · rw [h1, Equiv.swap_apply_left]; omega
    · by_cases h2 : r = pre.length + 1
      · rw [h2, Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; omega
  have hσ_ne : σ r₁ ≠ σ r₂ := fun h => hne (σ.injective h)
  have h1 := phi_step_ge pre suf a b j hj_lo hj_hi hab r₁ hr₁
  have h2 := phi_step_ge pre suf a b j hj_lo hj_hi hab r₂ hr₂
  rcases hgood (σ r₁) (hσ_lt r₁ hr₁) (σ r₂) (hσ_lt r₂ hr₂) hσ_ne with hm1 | hm2
  · exact Or.inl (hm1.trans h1)
  · exact Or.inr (hm2.trans h2)

private lemma chain_phi_ge (L : List ℕ) (hL : L ≠ [])
    (hchain : L.IsChain (fun a b => 2 * b ≤ a)) :
    ∀ k < L.length, (L.getLast?.getD 0 : ℤ) ≤ Phi L k := by
  induction L with
  | nil => exact absurd rfl hL
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp [Phi]
    | cons y rest =>
      have hxy : 2 * y ≤ x := (List.isChain_cons_cons.mp hchain).1
      have hrest : (y :: rest).IsChain (fun a b => 2 * b ≤ a) :=
        (List.isChain_cons_cons.mp hchain).2
      have hlast : (x :: y :: rest).getLast? = (y :: rest).getLast? := by
        simp [List.getLast?_cons]
      intro k hk
      rw [hlast]
      cases k with
      | zero =>
        have h0 := ih (by simp) hrest 0 (by simp)
        dsimp only [Phi] at h0 ⊢
        simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, List.sum_cons] at h0 ⊢
        omega
      | succ k' =>
        have hk' : k' < (y :: rest).length := by simp at hk ⊢; omega
        have hstep := ih (by simp) hrest k' hk'
        simpa [Phi] using hstep

private lemma good_start (n : ℕ) (I : List ℕ) (hI : I ≠ []) (hAdm : Admissible I) :
    Good (I.getLast?.getD 0 : ℤ) (n :: I) := by
  intro r₁ hr₁ r₂ hr₂ hne
  by_cases h1 : r₁ = 0
  · have h2 : 0 < r₂ := by omega
    have hlt : r₂ - 1 < I.length := by simp at hr₂; omega
    have hphi := chain_phi_ge I hI hAdm.2 (r₂ - 1) hlt
    have heq : Phi (n :: I) r₂ = Phi I (r₂ - 1) := by
      cases r₂ with
      | zero => omega
      | succ k => simp [Phi]
    exact Or.inr (heq ▸ hphi)
  · have h1pos : 0 < r₁ := by omega
    have hlt : r₁ - 1 < I.length := by simp at hr₁; omega
    have hphi := chain_phi_ge I hI hAdm.2 (r₁ - 1) hlt
    have heq : Phi (n :: I) r₁ = Phi I (r₁ - 1) := by
      cases r₁ with
      | zero => omega
      | succ k => simp [Phi]
    exact Or.inl (heq ▸ hphi)

private def stripZeros (w : List ℕ) : List ℕ :=
  w.filter (fun x => decide (x ≠ 0))

private lemma chain_zero_tail {rest : List ℕ}
    (hchain : (0 :: rest).IsChain (fun a b => 2 * b ≤ a)) :
    ∀ x ∈ rest, x = 0 := by
  induction rest with
  | nil => simp
  | cons y ys ih =>
    have hy : 2 * y ≤ 0 := (List.isChain_cons_cons.mp hchain).1
    have hy0 : y = 0 := by omega
    subst hy0
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxs
    · rfl
    · exact ih (List.isChain_cons_cons.mp hchain).2 x hxs

private lemma stripZeros_admissible (w : List ℕ)
    (hchain : w.IsChain (fun a b => 2 * b ≤ a)) :
    Admissible (stripZeros w) := by
  induction w with
  | nil =>
    exact ⟨by simp [stripZeros], by simp [stripZeros]⟩
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx
      have hall := chain_zero_tail hchain
      have hempty : stripZeros (0 :: xs) = [] := by
        simp only [stripZeros, List.filter_eq_nil_iff]
        intro a ha
        rcases List.mem_cons.mp ha with rfl | has
        · simp
        · simp [hall a has]
      rw [hempty]
      exact ⟨by simp, by simp⟩
    · have hxs_chain : xs.IsChain (fun a b => 2 * b ≤ a) := List.IsChain.tail hchain
      have ih' := ih hxs_chain
      have hcons : stripZeros (x :: xs) = x :: stripZeros xs := by
        simp [stripZeros, hx]
      rw [hcons]
      refine ⟨?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | has
        · omega
        · exact ih'.1 a has
      · cases hxs : xs with
        | nil => simp [stripZeros]
        | cons y ys =>
          have hchain' : (x :: y :: ys).IsChain (fun a b => 2 * b ≤ a) := hxs ▸ hchain
          have hxy : 2 * y ≤ x := (List.isChain_cons_cons.mp hchain').1
          by_cases hy : y = 0
          · subst hy
            have hall := chain_zero_tail (hxs ▸ hxs_chain)
            have hempty : stripZeros (0 :: ys) = [] := by
              simp only [stripZeros, List.filter_eq_nil_iff]
              intro a ha
              rcases List.mem_cons.mp ha with rfl | has
              · simp
              · simp [hall a has]
            rw [hempty]
            simp
          · have hstrip_y : stripZeros (y :: ys) = y :: stripZeros ys := by
              simp [stripZeros, hy]
            rw [hstrip_y]
            exact List.isChain_cons_cons.mpr ⟨hxy, by simpa [hxs, hstrip_y] using ih'.2⟩

private lemma sqWord_sub_stripZeros_mem (w : List ℕ) :
    sqWord w - sqWord (stripZeros w) ∈ ademIdeal := by
  induction w with
  | nil => simp [stripZeros, ademIdeal.zero_mem]
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx
      have hstrip : stripZeros (0 :: xs) = stripZeros xs := by simp [stripZeros]
      rw [hstrip]
      have hsq0 : Sq 0 - 1 ∈ ademIdeal := TwoSidedIdeal.subset_span (Or.inl rfl)
      have h1 : (Sq 0 - 1) * sqWord xs ∈ ademIdeal :=
        ademIdeal.mul_mem_right _ _ hsq0
      have hsplit : sqWord (0 :: xs) - sqWord (stripZeros xs) =
          (Sq 0 - 1) * sqWord xs + (sqWord xs - sqWord (stripZeros xs)) := by
        simp only [sqWord, List.map_cons, List.prod_cons]
        rw [sub_mul, one_mul]
        abel
      rw [hsplit]
      exact ademIdeal.add_mem h1 ih
    · have hstrip : stripZeros (x :: xs) = x :: stripZeros xs := by simp [stripZeros, hx]
      rw [hstrip]
      have hsplit : sqWord (x :: xs) - sqWord (x :: stripZeros xs) =
          Sq x * (sqWord xs - sqWord (stripZeros xs)) := by
        simp only [sqWord, List.map_cons, List.prod_cons, mul_sub]
      rw [hsplit]
      exact ademIdeal.mul_mem_left _ _ ih

private lemma chain_eq_stripZeros_append_zero (w : List ℕ)
    (hchain : w.IsChain (fun a b => 2 * b ≤ a))
    (hlen : (stripZeros w).length + 1 = w.length) :
    w = stripZeros w ++ [0] := by
  induction w with
  | nil => simp [stripZeros] at hlen
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx
      have hall := chain_zero_tail hchain
      have hempty : stripZeros (0 :: xs) = [] := by
        simp only [stripZeros, List.filter_eq_nil_iff]
        intro a ha
        rcases List.mem_cons.mp ha with rfl | has
        · simp
        · simp [hall a has]
      rw [hempty] at hlen ⊢
      cases xs with
      | nil => rfl
      | cons y ys => simp at hlen
    · have hstrip : stripZeros (x :: xs) = x :: stripZeros xs := by simp [stripZeros, hx]
      rw [hstrip] at hlen ⊢
      have hlen' : (stripZeros xs).length + 1 = xs.length := by
        simp at hlen
        omega
      have ih' := ih (List.IsChain.tail hchain) hlen'
      rw [List.cons_append]
      exact congrArg (x :: ·) ih'

private lemma last_ge_of_good_chain {w : List ℕ} {m : ℕ}
    (hm : 0 < m)
    (hchain : w.IsChain (fun a b => 2 * b ≤ a))
    (hgood : Good (m : ℤ) w)
    (hlen : (stripZeros w).length + 1 = w.length)
    (hne : 0 < (stripZeros w).length) :
    m ≤ (stripZeros w).getLast?.getD 0 := by
  have hw := chain_eq_stripZeros_append_zero w hchain hlen
  set J := stripZeros w
  have hr1 : J.length - 1 < w.length := by omega
  have hr2 : J.length < w.length := by omega
  have hne_idx : J.length - 1 ≠ J.length := by omega
  have hphi2 : Phi w J.length = 0 := by
    rw [hw]
    dsimp only [Phi]
    rw [list_getD_append, if_neg (by omega), Nat.sub_self, List.getD_cons_zero]
    have hdrop : (J ++ [0]).drop (J.length + 1) = [] :=
      List.drop_eq_nil_of_le (by simp)
    rw [hdrop]
    simp
  have hphi1 : Phi w (J.length - 1) = (J.getLast?.getD 0 : ℤ) := by
    rw [hw]
    dsimp only [Phi]
    rw [list_getD_append, if_pos (by omega)]
    have hdrop : (J ++ [0]).drop (J.length - 1 + 1) = [0] := by
      have h1 : J.length - 1 + 1 = J.length := by omega
      rw [h1, List.drop_append, List.drop_length, Nat.sub_self, List.drop_zero, List.nil_append]
    rw [hdrop, List.sum_singleton]
    have hget : J.getD (J.length - 1) 0 = J.getLast?.getD 0 := by
      rw [List.getD_eq_getElem?_getD, List.getLast?_eq_getElem?]
    rw [hget]
    omega
  rcases hgood (J.length - 1) hr1 J.length hr2 hne_idx with h1 | h2
  · rw [hphi1] at h1
    omega
  · rw [hphi2] at h2
    omega

private lemma exists_inadmissible_pair (w : List ℕ)
    (hnot : ¬ w.IsChain (fun a b => 2 * b ≤ a)) :
    ∃ pre a b suf, w = pre ++ a :: b :: suf ∧ a < 2 * b := by
  induction w with
  | nil => exact absurd (by simp) hnot
  | cons x xs ih =>
    cases xs with
    | nil => exact absurd (by simp) hnot
    | cons y rest =>
      by_cases hxy : 2 * y ≤ x
      · have hrest : ¬ (y :: rest).IsChain (fun a b => 2 * b ≤ a) := fun h =>
          hnot (List.isChain_cons_cons.mpr ⟨hxy, h⟩)
        rcases ih hrest with ⟨pre, a, b, suf, heq, hab⟩
        exact ⟨x :: pre, a, b, suf, by rw [List.cons_append, ← heq], hab⟩
      · exact ⟨[], x, y, rest, rfl, by omega⟩

private lemma exists_good_expansion_aux (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    ∀ M : ℕ, ∀ w : List ℕ, mu w = M → w.length = k + 1 → Good (m : ℤ) w →
      ∃ S : Finset (List ℕ),
        (∀ J ∈ S, Admissible J) ∧
        (∀ J ∈ S, J.length = k → m ≤ J.getLast?.getD 0) ∧
        sqWord w - (∑ J ∈ S, sqWord J) ∈ ademIdeal := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro w hmu hlen hgood
    by_cases hchain : w.IsChain (fun a b => 2 * b ≤ a)
    · refine ⟨{stripZeros w}, ?_, ?_, ?_⟩
      · intro J hJ
        rw [Finset.mem_singleton.mp hJ]
        exact stripZeros_admissible w hchain
      · intro J hJ hJlen
        rw [Finset.mem_singleton.mp hJ] at hJlen ⊢
        exact last_ge_of_good_chain hm hchain hgood (by omega) (by omega)
      · rw [Finset.sum_singleton]
        exact sqWord_sub_stripZeros_mem w
    · rcases exists_inadmissible_pair w hchain with ⟨pre, a, b, suf, rfl, hab⟩
      let T : Finset ℕ := (Finset.range (a / 2 + 1)).filter
        (fun j => (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) ≠ 0)
      have hstep_ex : ∀ j ∈ T,
          ∃ S : Finset (List ℕ),
            (∀ J ∈ S, Admissible J) ∧
            (∀ J ∈ S, J.length = k → m ≤ J.getLast?.getD 0) ∧
            sqWord (pre ++ (a + b - j) :: j :: suf) - (∑ J ∈ S, sqWord J) ∈ ademIdeal := by
        intro j hj
        have hj_mem := Finset.mem_filter.mp hj
        have hj_range : j < a / 2 + 1 := Finset.mem_range.mp hj_mem.1
        have hj_hi : 2 * j ≤ a := by omega
        have hjb : j < b := by omega
        have hchoose_ne : Nat.choose (b - j - 1) (a - 2 * j) ≠ 0 := by
          intro h0
          apply hj_mem.2
          simp [h0]
        have hj_le_top : a - 2 * j ≤ b - j - 1 := by
          by_contra hgt
          exact hchoose_ne (Nat.choose_eq_zero_of_lt (by omega))
        have hj_lo : a + 1 ≤ b + j := by omega
        have hmu_lt : mu (pre ++ (a + b - j) :: j :: suf) < M := by
          rw [← hmu]
          exact mu_step_lt pre suf a b j hjb
        have hlen' : (pre ++ (a + b - j) :: j :: suf).length = k + 1 := by
          simpa using hlen
        have hgood' : Good (m : ℤ) (pre ++ (a + b - j) :: j :: suf) :=
          good_step pre suf a b j hj_lo hj_hi hab hgood
        exact ih _ hmu_lt _ rfl hlen' hgood'
      choose F hF_adm hF_last hF_mem using hstep_ex
      let F' : ℕ → Finset (List ℕ) := fun j => if h : j ∈ T then F j h else ∅
      rcases exists_finset_sum_mod2 T F' sqWord with ⟨S, hS_mem, hS_sum⟩
      refine ⟨S, ?_, ?_, ?_⟩
      · intro J hJ
        rcases hS_mem J hJ with ⟨j, hj, hJF⟩
        simp only [F', dif_pos hj] at hJF
        exact hF_adm j hj J hJF
      · intro J hJ hJlen
        rcases hS_mem J hJ with ⟨j, hj, hJF⟩
        simp only [F', dif_pos hj] at hJF
        exact hF_last j hj J hJF hJlen
      · have hadem : ademRelation a b ∈ ademIdeal :=
          TwoSidedIdeal.subset_span (Or.inr ⟨a, b, hab, rfl⟩)
        have hrel_wrap :
            sqWord pre * ademRelation a b * sqWord suf ∈ ademIdeal :=
          ademIdeal.mul_mem_right _ _ (ademIdeal.mul_mem_left _ _ hadem)
        have hexpand :
            sqWord (pre ++ a :: b :: suf) -
              ∑ j ∈ T, sqWord (pre ++ (a + b - j) :: j :: suf) =
                sqWord pre * ademRelation a b * sqWord suf := by
          have h1 : sqWord (pre ++ a :: b :: suf) =
              sqWord pre * (Sq a * Sq b) * sqWord suf := by
            simp [sqWord, mul_assoc]
          have h2 : ∑ j ∈ Finset.range (a / 2 + 1),
                ((Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) •
                  (sqWord pre * (Sq (a + b - j) * Sq j) * sqWord suf)) =
              ∑ j ∈ T, sqWord (pre ++ (a + b - j) :: j :: suf) := by
            rw [← Finset.sum_filter_of_ne
              (p := fun j => (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) ≠ 0)]
            · refine Finset.sum_congr rfl fun j hj => ?_
              have hne : (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) ≠ 0 :=
                (Finset.mem_filter.mp hj).2
              have hone : (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) = 1 := by
                have hmod : Nat.choose (b - j - 1) (a - 2 * j) % 2 = 0 ∨
                    Nat.choose (b - j - 1) (a - 2 * j) % 2 = 1 := by omega
                rcases hmod with h0 | h1
                · exfalso; apply hne
                  rw [← ZMod.natCast_mod, h0]; rfl
                · rw [← ZMod.natCast_mod, h1]; rfl
              rw [hone, one_smul]
              simp [sqWord, mul_assoc]
            · intro j _ hne h0
              apply hne
              rw [h0, zero_smul]
          rw [h1, ← h2]
          dsimp only [ademRelation]
          rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        have hdiff_sum :
            (∑ j ∈ T, sqWord (pre ++ (a + b - j) :: j :: suf)) -
              (∑ J ∈ S, sqWord J) ∈ ademIdeal := by
          rw [hS_sum, ← Finset.sum_sub_distrib]
          refine ideal_sum_mem T _ fun j hj => ?_
          simpa only [F', dif_pos hj] using hF_mem j hj
        have hsplit :
            sqWord (pre ++ a :: b :: suf) - (∑ J ∈ S, sqWord J) =
              (sqWord (pre ++ a :: b :: suf) -
                ∑ j ∈ T, sqWord (pre ++ (a + b - j) :: j :: suf)) +
              ((∑ j ∈ T, sqWord (pre ++ (a + b - j) :: j :: suf)) -
                ∑ J ∈ S, sqWord J) := by abel
        rw [hsplit, hexpand]
        exact ademIdeal.add_mem hrel_wrap hdiff_sum

/-! ### Part 2: Bullett-Macdonald polynomial action vanishing on ademIdeal -/

private abbrev PolyR (N : ℕ) := MvPolynomial (Fin N) (ZMod 2)

private lemma zmod2_two_eq_zero : (2 : ZMod 2) = 0 := by decide

private lemma polyR_add_self {N : ℕ} (x : PolyR N) : x + x = 0 := by
  have h : (2 : PolyR N) = 0 := by
    rw [← map_ofNat (MvPolynomial.C), zmod2_two_eq_zero, map_zero]
  calc x + x = 2 * x := (two_mul x).symm
    _ = 0 := by rw [h, zero_mul]

private lemma ring_add_self_of_two_zero {A : Type*} [Ring A] (h2 : (2 : A) = 0) (x : A) :
    x + x = 0 := by
  calc x + x = 2 * x := (two_mul x).symm
    _ = 0 := by rw [h2, zero_mul]

private lemma ring_add_sq_of_two_zero {A : Type*} [CommRing A] (h2 : (2 : A) = 0) (x y : A) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
    _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, add_zero]

private noncomputable def phiAlg (N : ℕ) : PolyR N →ₐ[ZMod 2] Polynomial (PolyR N) :=
  MvPolynomial.aeval fun i : Fin N =>
    Polynomial.C (MvPolynomial.X i) + Polynomial.X * Polynomial.C (MvPolynomial.X i ^ 2)

private noncomputable def sqOp (N : ℕ) (k : ℕ) : Module.End (ZMod 2) (PolyR N) where
  toFun f := (phiAlg N f).coeff k
  map_add' f g := by simp [map_add, Polynomial.coeff_add]
  map_smul' c f := by simp [map_smul, Polynomial.coeff_smul]

private lemma sqOp_zero (N : ℕ) : sqOp N 0 = 1 := by
  apply LinearMap.ext
  intro f
  change (phiAlg N f).coeff 0 = f
  rw [Polynomial.coeff_zero_eq_eval_zero]
  have hcomp : (Polynomial.evalRingHom (0 : PolyR N)).comp (phiAlg N).toRingHom =
      RingHom.id (PolyR N) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [phiAlg]
    · intro i
      simp [phiAlg]
  exact RingHom.congr_fun hcomp f

private abbrev PolyB (N : ℕ) := Polynomial (Polynomial (PolyR N))

private lemma bullett_macdonald_poly (N : ℕ) (D : ℕ) (f : PolyR N) :
    (∑ j ∈ Finset.range (D + 1),
        Polynomial.C (sqOp N (D - j) (sqOp N j f)) *
          (1 + Polynomial.X) ^ (D - j) * Polynomial.X ^ (2 * j)) =
      ∑ d ∈ Finset.range (D + 1),
        Polynomial.C (sqOp N (D - d) (sqOp N d f)) *
          Polynomial.X ^ (D - d) * (1 + Polynomial.X) ^ (2 * d) := by
  let C₂ : PolyR N →+* PolyB N := Polynomial.C.comp Polynomial.C
  have h2R : (2 : PolyR N) = 0 := by
    rw [← map_ofNat (MvPolynomial.C), zmod2_two_eq_zero, map_zero]
  have h2B : (2 : PolyB N) = 0 := by
    rw [← map_ofNat C₂, h2R, map_zero]
  let evalPhi (p : PolyB N) : PolyR N →+* PolyB N :=
    (Polynomial.eval₂RingHom C₂ p).comp (phiAlg N).toRingHom
  have hevalPhi_X : ∀ p : PolyB N, ∀ i : Fin N,
      evalPhi p (MvPolynomial.X i) = C₂ (MvPolynomial.X i) + p * C₂ (MvPolynomial.X i ^ 2) := by
    intro p i
    dsimp only [evalPhi]
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, phiAlg,
      MvPolynomial.aeval_X, map_add, map_mul, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_C]
  let compPhi (p q : PolyB N) : PolyR N →+* PolyB N :=
    (Polynomial.eval₂RingHom (evalPhi p) q).comp (phiAlg N).toRingHom
  have hcomp_X : ∀ p q : PolyB N, ∀ i : Fin N,
      compPhi p q (MvPolynomial.X i) =
        C₂ (MvPolynomial.X i) + (p + q) * C₂ (MvPolynomial.X i ^ 2) +
          (p ^ 2 * q) * C₂ (MvPolynomial.X i ^ 4) := by
    intro p q i
    have h1 : compPhi p q (MvPolynomial.X i) =
        evalPhi p (MvPolynomial.X i) + q * evalPhi p (MvPolynomial.X i ^ 2) := by
      dsimp only [compPhi]
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, phiAlg,
        MvPolynomial.aeval_X, map_add, map_mul, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_C]
    have hsq : ∀ x y : PolyB N, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
      calc (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
        _ = x ^ 2 + y ^ 2 := by rw [h2B, zero_mul, add_zero]
    rw [h1, map_pow, hevalPhi_X, hsq]
    have hpow2 : C₂ (MvPolynomial.X i) ^ 2 = C₂ (MvPolynomial.X i ^ 2) :=
      (map_pow C₂ (MvPolynomial.X i) 2).symm
    have hpow4 : C₂ (MvPolynomial.X i ^ 2) ^ 2 = C₂ (MvPolynomial.X i ^ 4) := by
      rw [← map_pow]
      ring_nf
    have hmp : (p * C₂ (MvPolynomial.X i ^ 2)) ^ 2 = p ^ 2 * C₂ (MvPolynomial.X i ^ 2) ^ 2 := by
      ring
    rw [hmp, hpow2, hpow4]
    ring
  let w : Polynomial (PolyR N) := Polynomial.X
  let z : PolyB N := Polynomial.X
  let p₁ : PolyB N := z * Polynomial.C (1 + w)
  let q₁ : PolyB N := z * Polynomial.C (w ^ 2)
  let p₂ : PolyB N := z * Polynomial.C w
  let q₂ : PolyB N := z * Polynomial.C ((1 + w) ^ 2)
  have h2P : (2 : Polynomial (PolyR N)) = 0 := by
    rw [← map_ofNat Polynomial.C, h2R, map_zero]
  have hsqP : ∀ x y : Polynomial (PolyR N), (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    calc (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
      _ = x ^ 2 + y ^ 2 := by rw [h2P, zero_mul, add_zero]
  have hsum_eq : p₁ + q₁ = p₂ + q₂ := by
    dsimp only [p₁, q₁, p₂, q₂, z]
    rw [hsqP]
    simp only [one_pow, map_add, map_one]
    ring
  have hprod_eq : p₁ ^ 2 * q₁ = p₂ ^ 2 * q₂ := by
    dsimp only [p₁, q₁, p₂, q₂, z]
    simp only [map_pow]
    ring
  have hcomp_eq : compPhi p₁ q₁ = compPhi p₂ q₂ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have h1 : compPhi p₁ q₁ (MvPolynomial.C c) = C₂ (MvPolynomial.C c) := by
        simp [compPhi, evalPhi, phiAlg]
      have h2 : compPhi p₂ q₂ (MvPolynomial.C c) = C₂ (MvPolynomial.C c) := by
        simp [compPhi, evalPhi, phiAlg]
      rw [h1, h2]
    · intro i
      rw [hcomp_X, hcomp_X, hsum_eq, hprod_eq]
  have hcoeff_gen : ∀ (u v : Polynomial (PolyR N)) (g : PolyR N),
      (compPhi (z * Polynomial.C u) (z * Polynomial.C v) g).coeff D =
        ∑ b ∈ Finset.range (D + 1),
          Polynomial.C (sqOp N (D - b) (sqOp N b g)) * u ^ (D - b) * v ^ b := by
    intro u v g
    have hformula : compPhi (z * Polynomial.C u) (z * Polynomial.C v) g =
        ∑ b ∈ (phiAlg N g).support,
          ∑ a ∈ (phiAlg N (sqOp N b g)).support,
            Polynomial.C (Polynomial.C (sqOp N a (sqOp N b g)) * u ^ a * v ^ b) * z ^ (a + b) := by
      change (phiAlg N g).eval₂ (evalPhi (z * Polynomial.C u)) (z * Polynomial.C v) = _
      rw [Polynomial.eval₂_eq_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      change ((phiAlg N (sqOp N b g)).eval₂ C₂ (z * Polynomial.C u)) * (z * Polynomial.C v) ^ b = _
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      change C₂ (sqOp N a (sqOp N b g)) * (z * Polynomial.C u) ^ a * (z * Polynomial.C v) ^ b = _
      dsimp only [C₂, z]
      have hmp : ∀ (x y : PolyB N) (k : ℕ), (x * y) ^ k = x ^ k * y ^ k := by
        intro x y k
        induction k with
        | zero => simp
        | succ m ih => rw [pow_succ, pow_succ, pow_succ, ih]; ring
      rw [RingHom.comp_apply, hmp, hmp, pow_add, map_mul, map_mul, map_pow, map_pow]
      ring
    rw [hformula, Polynomial.finsetSum_coeff]
    have hinner : ∀ b : ℕ,
        (∑ a ∈ (phiAlg N (sqOp N b g)).support,
          Polynomial.C (Polynomial.C (sqOp N a (sqOp N b g)) * u ^ a * v ^ b) * z ^ (a + b)).coeff D =
        if b ≤ D then Polynomial.C (sqOp N (D - b) (sqOp N b g)) * u ^ (D - b) * v ^ b else 0 := by
      intro b
      rw [Polynomial.finsetSum_coeff]
      have hterm_c : ∀ a : ℕ,
          (Polynomial.C (Polynomial.C (sqOp N a (sqOp N b g)) * u ^ a * v ^ b) * z ^ (a + b)).coeff D =
            if D = a + b then Polynomial.C (sqOp N a (sqOp N b g)) * u ^ a * v ^ b else 0 := fun a =>
        Polynomial.coeff_C_mul_X_pow (Polynomial.C (sqOp N a (sqOp N b g)) * u ^ a * v ^ b) (a + b) D
      simp_rw [hterm_c]
      by_cases hbD : b ≤ D
      · rw [if_pos hbD]
        by_cases hmem : D - b ∈ (phiAlg N (sqOp N b g)).support
        · rw [Finset.sum_eq_single (D - b)]
          · rw [if_pos (by omega)]
          · intro a _ hne
            rw [if_neg (by omega)]
          · intro habs; exact absurd hmem habs
        · have hzero : sqOp N (D - b) (sqOp N b g) = 0 := by
            simpa [sqOp, Polynomial.mem_support_iff] using hmem
          rw [hzero, map_zero, zero_mul, zero_mul]
          refine Finset.sum_eq_zero fun a ha => ?_
          have hne : a ≠ D - b := fun h => hmem (h ▸ ha)
          rw [if_neg (by omega)]
      · rw [if_neg hbD]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [if_neg (by omega)]
    simp_rw [hinner]
    have hsplit_sum :
        (∑ b ∈ (phiAlg N g).support,
            if b ≤ D then Polynomial.C (sqOp N (D - b) (sqOp N b g)) * u ^ (D - b) * v ^ b else 0) =
          ∑ b ∈ Finset.range (D + 1),
            Polynomial.C (sqOp N (D - b) (sqOp N b g)) * u ^ (D - b) * v ^ b := by
      have hsub : ∀ b, b ∉ (phiAlg N g).support →
          Polynomial.C (sqOp N (D - b) (sqOp N b g)) * u ^ (D - b) * v ^ b = 0 := by
        intro b hb
        have h0 : sqOp N b g = 0 := by
          simpa [sqOp, Polynomial.mem_support_iff] using hb
        rw [h0, map_zero, map_zero, zero_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_subset ?_ ?_
      · intro b hb
        rw [Finset.mem_filter] at hb
        exact Finset.mem_range.mpr (by omega)
      · intro b hb hnot
        have hbn : b ∉ (phiAlg N g).support := by
          intro hmem
          apply hnot
          exact Finset.mem_filter.mpr ⟨hmem, by have := Finset.mem_range.mp hb; omega⟩
        exact hsub b hbn
    exact hsplit_sum
  have h1 := hcoeff_gen (1 + w) (w ^ 2) f
  have h2 := hcoeff_gen w ((1 + w) ^ 2) f
  have heq : (compPhi p₁ q₁ f).coeff D = (compPhi p₂ q₂ f).coeff D := by
    rw [hcomp_eq]
  rw [h1, h2] at heq
  simp_rw [← pow_mul] at heq
  exact heq

private noncomputable def inv1X (N : ℕ) : PowerSeries (PolyR N) :=
  PowerSeries.mk fun _ => 1

private lemma one_add_X_mul_inv1X (N : ℕ) :
    (1 + PowerSeries.X) * inv1X N = 1 := by
  apply PowerSeries.ext
  intro k
  cases k with
  | zero =>
    simp [inv1X, PowerSeries.coeff_mul]
  | succ n =>
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul]
    simp only [inv1X, PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
    exact polyR_add_self 1

private lemma hockey_stick (M k : ℕ) (hM : 0 < M) :
    (∑ i ∈ Finset.range (k + 1), Nat.choose (M + i - 1) i) = Nat.choose (M + k) k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : M + (n + 1) - 1 = M + n := by omega
    rw [h1, ← Nat.add_assoc, Nat.choose_succ_succ]

private lemma coeff_inv1X_pow (N : ℕ) : ∀ (M : ℕ), 0 < M → ∀ k : ℕ,
    PowerSeries.coeff k (inv1X N ^ M) = (Nat.choose (M + k - 1) k : PolyR N) := by
  intro M
  induction M with
  | zero => intro h; omega
  | succ m ih =>
    intro _ k
    cases m with
    | zero =>
      simp [inv1X]
    | succ m' =>
      rw [pow_succ, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          PowerSeries.coeff i (inv1X N ^ (m' + 1)) * PowerSeries.coeff j (inv1X N))]
      have hterm : ∀ i ∈ Finset.range (k + 1),
          PowerSeries.coeff i (inv1X N ^ (m' + 1)) * PowerSeries.coeff (k - i) (inv1X N) =
            (Nat.choose ((m' + 1) + i - 1) i : PolyR N) := by
        intro i _
        rw [ih (by omega) i]
        simp [inv1X]
      rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, hockey_stick (m' + 1) k (by omega)]
      have h2 : m' + 1 + 1 + k - 1 = m' + 1 + k := by omega
      rw [h2]

private lemma toPS_C (N : ℕ) (c : PolyR N) :
    Polynomial.coeToPowerSeries.ringHom (Polynomial.C c) = PowerSeries.C c :=
  Polynomial.coe_C c

private lemma toPS_X (N : ℕ) :
    Polynomial.coeToPowerSeries.ringHom (Polynomial.X : Polynomial (PolyR N)) = PowerSeries.X :=
  Polynomial.coe_X

private lemma coeff_one_add_X_pow (N : ℕ) (m k : ℕ) :
    PowerSeries.coeff k ((1 + PowerSeries.X : PowerSeries (PolyR N)) ^ m) =
      (Nat.choose m k : PolyR N) := by
  have hcast : Polynomial.coeToPowerSeries.ringHom ((1 + Polynomial.X : Polynomial (PolyR N)) ^ m) =
      (1 + PowerSeries.X : PowerSeries (PolyR N)) ^ m := by
    rw [map_pow, map_add, map_one, toPS_X]
  rw [← hcast]
  change PowerSeries.coeff k (((1 + Polynomial.X : Polynomial (PolyR N)) ^ m : Polynomial (PolyR N)) :
      PowerSeries (PolyR N)) = _
  rw [Polynomial.coeff_coe, add_comm, add_pow]
  simp only [one_pow, mul_one, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      ((Polynomial.X : Polynomial (PolyR N)) ^ i * (Nat.choose m i : Polynomial (PolyR N))).coeff k =
        if k = i then (Nat.choose m i : PolyR N) else 0 := by
    intro i _
    rw [mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm]
  by_cases hkm : k ≤ m
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hne; exact if_neg (Ne.symm hne)
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le := Finset.mem_range.mp hi
    exact if_neg (by omega)

private lemma even_central_binom (N : ℕ) (m : ℕ) (hm : 0 < m) :
    (Nat.choose (2 * m) m : PolyR N) = 0 := by
  have hrec : Nat.choose (2 * m) m =
      Nat.choose (2 * m - 1) (m - 1) + Nat.choose (2 * m - 1) m := by
    have h := Nat.choose_succ_succ (2 * m - 1) (m - 1)
    have h1 : (2 * m - 1).succ = 2 * m := by omega
    have h2 : (m - 1).succ = m := by omega
    simpa only [h1, h2] using h
  have hsymm : Nat.choose (2 * m - 1) m = Nat.choose (2 * m - 1) (m - 1) := by
    calc Nat.choose (2 * m - 1) m
        = Nat.choose (2 * m - 1) ((2 * m - 1) - (m - 1)) := by congr 1; omega
      _ = Nat.choose (2 * m - 1) (m - 1) := Nat.choose_symm (by omega)
  rw [hrec, hsymm, Nat.cast_add]
  exact polyR_add_self _

private lemma pow_one_add_X_mul_inv1X (N : ℕ) (r s : ℕ) :
    (1 + PowerSeries.X : PowerSeries (PolyR N)) ^ r * inv1X N ^ s =
      if s ≤ r then (1 + PowerSeries.X) ^ (r - s) else inv1X N ^ (s - r) := by
  have hunit : ∀ t, (1 + PowerSeries.X : PowerSeries (PolyR N)) ^ t * inv1X N ^ t = 1 := by
    intro t
    rw [← mul_pow, one_add_X_mul_inv1X, one_pow]
  split_ifs with hsr
  · have hr : r = (r - s) + s := by omega
    conv_lhs => rw [hr, pow_add, mul_assoc, hunit, mul_one]
  · have hs : s = r + (s - r) := by omega
    conv_lhs => rw [hs, pow_add, ← mul_assoc, hunit, one_mul]

private lemma coeff_C_mul_X_pow_mul (N : ℕ) (c : PolyR N) (r a : ℕ) (ψ : PowerSeries (PolyR N)) :
    PowerSeries.coeff a (PowerSeries.C c * PowerSeries.X ^ r * ψ) =
      if r ≤ a then c * PowerSeries.coeff (a - r) ψ else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul]
  by_cases hra : r ≤ a
  · rw [if_pos hra]
    congr 1
    have ha : a = (a - r) + r := by omega
    conv_lhs => rw [ha]
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (PowerSeries.X ^ r) * PowerSeries.coeff j ψ)]
    rw [Finset.sum_eq_single r]
    · simp [PowerSeries.coeff_X_pow]
    · intro i _ hne
      simp [PowerSeries.coeff_X_pow, hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hra]
    have h0 : PowerSeries.coeff a (PowerSeries.X ^ r * ψ) = 0 := by
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          PowerSeries.coeff i (PowerSeries.X ^ r) * PowerSeries.coeff j ψ)]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_le := Finset.mem_range.mp hi
      have hne : i ≠ r := by omega
      simp [PowerSeries.coeff_X_pow, hne]
    rw [h0, mul_zero]

private lemma sqOp_adem (N : ℕ) (a b : ℕ) (hab : a < 2 * b) :
    sqOp N a * sqOp N b =
      ∑ j ∈ Finset.range (a / 2 + 1),
        (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) • (sqOp N (a + b - j) * sqOp N j) := by
  apply LinearMap.ext
  intro f
  have hpoly := bullett_macdonald_poly N (a + b) f
  let toPS : Polynomial (PolyR N) →+* PowerSeries (PolyR N) :=
    Polynomial.coeToPowerSeries.ringHom
  have hps :
      toPS (∑ j ∈ Finset.range (a + b + 1),
          Polynomial.C (sqOp N (a + b - j) (sqOp N j f)) *
            (1 + Polynomial.X) ^ (a + b - j) * Polynomial.X ^ (2 * j)) * inv1X N ^ (2 * b) =
        toPS (∑ d ∈ Finset.range (a + b + 1),
          Polynomial.C (sqOp N (a + b - d) (sqOp N d f)) *
            Polynomial.X ^ (a + b - d) * (1 + Polynomial.X) ^ (2 * d)) * inv1X N ^ (2 * b) := by
    rw [hpoly]
  have hcoeff := congrArg (PowerSeries.coeff a) hps
  simp only [toPS, map_sum, map_mul, map_pow, map_add, map_one,
    toPS_C, toPS_X, Finset.sum_mul] at hcoeff
  have hrhs :
      (∑ d ∈ Finset.range (a + b + 1),
        PowerSeries.coeff a
          (PowerSeries.C (sqOp N (a + b - d) (sqOp N d f)) *
            PowerSeries.X ^ (a + b - d) * (1 + PowerSeries.X) ^ (2 * d) * inv1X N ^ (2 * b))) =
      sqOp N a (sqOp N b f) := by
    rw [Finset.sum_eq_single b]
    · have hsub : a + b - b = a := by omega
      rw [hsub, mul_assoc (PowerSeries.C _ * PowerSeries.X ^ a), pow_one_add_X_mul_inv1X,
        if_pos le_rfl, Nat.sub_self, pow_zero, coeff_C_mul_X_pow_mul, if_pos le_rfl,
        Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, map_one, mul_one]
    · intro d hd hne
      have hd_le : d ≤ a + b := by have := Finset.mem_range.mp hd; omega
      rw [mul_assoc (PowerSeries.C _ * PowerSeries.X ^ (a + b - d)), pow_one_add_X_mul_inv1X,
        coeff_C_mul_X_pow_mul]
      by_cases hdb : d < b
      · have hgt : ¬ (a + b - d ≤ a) := by omega
        rw [if_neg hgt]
      · have hgt : b < d := by omega
        have hle : a + b - d ≤ a := by omega
        have h2le : 2 * b ≤ 2 * d := by omega
        rw [if_pos hle, if_pos h2le, coeff_one_add_X_pow]
        have h1 : 2 * d - 2 * b = 2 * (d - b) := by omega
        have h2 : a - (a + b - d) = d - b := by omega
        rw [h1, h2, even_central_binom N (d - b) (by omega), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hlhs :
      (∑ j ∈ Finset.range (a + b + 1),
        PowerSeries.coeff a
          (PowerSeries.C (sqOp N (a + b - j) (sqOp N j f)) *
            (1 + PowerSeries.X) ^ (a + b - j) * PowerSeries.X ^ (2 * j) * inv1X N ^ (2 * b))) =
      ∑ j ∈ Finset.range (a / 2 + 1),
        (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) • sqOp N (a + b - j) (sqOp N j f) := by
    have hterm : ∀ j ∈ Finset.range (a + b + 1),
        PowerSeries.coeff a
          (PowerSeries.C (sqOp N (a + b - j) (sqOp N j f)) *
            (1 + PowerSeries.X) ^ (a + b - j) * PowerSeries.X ^ (2 * j) * inv1X N ^ (2 * b)) =
        if j < a / 2 + 1 then
          (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) • sqOp N (a + b - j) (sqOp N j f)
        else 0 := by
      intro j _
      have hrearr :
          PowerSeries.C (sqOp N (a + b - j) (sqOp N j f)) *
              (1 + PowerSeries.X) ^ (a + b - j) * PowerSeries.X ^ (2 * j) * inv1X N ^ (2 * b) =
            PowerSeries.C (sqOp N (a + b - j) (sqOp N j f)) * PowerSeries.X ^ (2 * j) *
              ((1 + PowerSeries.X) ^ (a + b - j) * inv1X N ^ (2 * b)) := by ring
      rw [hrearr, coeff_C_mul_X_pow_mul]
      by_cases hj : j < a / 2 + 1
      · have h2j : 2 * j ≤ a := by omega
        rw [if_pos h2j, if_pos hj, pow_one_add_X_mul_inv1X]
        split_ifs with h2b
        · rw [coeff_one_add_X_pow]
          have hlt1 : a + b - j - 2 * b < a - 2 * j := by omega
          have hlt2 : b - j - 1 < a - 2 * j := by omega
          rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
          simp
        · rw [coeff_inv1X_pow N (2 * b - (a + b - j)) (by omega)]
          have hind : 2 * b - (a + b - j) + (a - 2 * j) - 1 = b - j - 1 := by omega
          rw [hind, Algebra.smul_def, mul_comm]
          simp [MvPolynomial.algebraMap_eq]
      · have h2j : ¬ (2 * j ≤ a) := by omega
        rw [if_neg h2j, if_neg hj]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hlhs, hrhs] at hcoeff
  simpa [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply] using hcoeff.symm

private noncomputable def repAlg (N : ℕ) : WordAlgebra →ₐ[ZMod 2] Module.End (ZMod 2) (PolyR N) :=
  FreeAlgebra.lift (ZMod 2) (sqOp N)

private lemma ademIdeal_le_ker_rep (N : ℕ) :
    ademIdeal ≤ TwoSidedIdeal.ker (repAlg N) := by
  rw [ademIdeal, TwoSidedIdeal.span_le]
  intro r hr
  rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
  rcases hr with rfl | ⟨a, b, hab, rfl⟩
  · simp [repAlg, Sq, sqOp_zero]
  · simp only [ademRelation, map_sub, map_mul, map_sum, map_smul, repAlg, Sq,
      FreeAlgebra.lift_ι_apply]
    rw [sqOp_adem N a b hab, sub_self]

private lemma repAlg_eq_zero_of_mem (N : ℕ) {x : WordAlgebra} (hx : x ∈ ademIdeal) :
    repAlg N x = 0 :=
  (TwoSidedIdeal.mem_ker (repAlg N)).mp (ademIdeal_le_ker_rep N hx)

private lemma repAlg_sqWord_nil (N : ℕ) (f : PolyR N) :
    repAlg N (sqWord []) f = f := by
  simp [sqWord]

private lemma repAlg_sqWord_cons (N : ℕ) (a : ℕ) (J : List ℕ) (f : PolyR N) :
    repAlg N (sqWord (a :: J)) f = sqOp N a (repAlg N (sqWord J) f) := by
  simp [sqWord, repAlg, Sq, Module.End.mul_apply]

/-! ### Part 3: Serre lex-leading-monomial linear independence -/

private lemma coeff_sqOp_monomial (N : ℕ) (a : ℕ) (d e : Fin N →₀ ℕ) :
    MvPolynomial.coeff e (sqOp N a (MvPolynomial.monomial d 1)) =
      if (∀ i, d i ≤ e i ∧ e i ≤ 2 * d i) ∧ (∑ i : Fin N, (e i - d i) = a) then
        ∏ i : Fin N, (Nat.choose (d i) (e i - d i) : ZMod 2)
      else 0 := by
  have hmon : MvPolynomial.monomial d (1 : ZMod 2) = ∏ i : Fin N, MvPolynomial.X i ^ (d i) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
    intro i; exact pow_zero _
  have hphi : phiAlg N (MvPolynomial.monomial d 1) =
      ∑ c ∈ Fintype.piFinset (fun i : Fin N => Finset.range (d i + 1)),
        Polynomial.C (MvPolynomial.monomial (d + Finsupp.equivFunOnFinite.symm c)
          (∏ i : Fin N, (Nat.choose (d i) (c i) : ZMod 2))) *
          Polynomial.X ^ (∑ i : Fin N, c i) := by
    rw [hmon, map_prod]
    have hfac : ∀ i : Fin N,
        phiAlg N (MvPolynomial.X i ^ (d i)) =
          ∑ k ∈ Finset.range (d i + 1),
            Polynomial.C (MvPolynomial.C (Nat.choose (d i) k : ZMod 2) *
              MvPolynomial.X i ^ (d i + k)) * Polynomial.X ^ k := by
      intro i
      rw [map_pow, phiAlg, MvPolynomial.aeval_X, add_comm, add_pow]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ d i := by have := Finset.mem_range.mp hk; omega
      rw [mul_pow, ← map_pow, ← map_pow, ← Polynomial.C_eq_natCast,
        show (Nat.choose (d i) k : PolyR N) = MvPolynomial.C (Nat.choose (d i) k : ZMod 2) by simp]
      have hexp : (MvPolynomial.X i : PolyR N) ^ (2 * k) * (MvPolynomial.X i : PolyR N) ^ (d i - k) =
          (MvPolynomial.X i : PolyR N) ^ (d i + k) := by
        rw [← pow_add]
        congr 1
        omega
      calc Polynomial.X ^ k * Polynomial.C ((MvPolynomial.X i ^ 2) ^ k) *
              Polynomial.C (MvPolynomial.X i ^ (d i - k)) *
              Polynomial.C (MvPolynomial.C (Nat.choose (d i) k : ZMod 2))
          = Polynomial.C (MvPolynomial.C (Nat.choose (d i) k : ZMod 2) *
              (MvPolynomial.X i ^ (2 * k) * MvPolynomial.X i ^ (d i - k))) * Polynomial.X ^ k := by
            rw [← pow_mul, map_mul, map_mul]
            ring
        _ = Polynomial.C (MvPolynomial.C (Nat.choose (d i) k : ZMod 2) *
              MvPolynomial.X i ^ (d i + k)) * Polynomial.X ^ k := by rw [hexp]
    rw [Finset.prod_congr rfl fun i _ => hfac i]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod, ← Finset.prod_pow_eq_pow_sum]
    congr 2
    rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.monomial_eq]
    congr 1
    have hprod_eq : (∏ i : Fin N, (MvPolynomial.X i : PolyR N) ^ (d i + c i)) =
        (d + Finsupp.equivFunOnFinite.symm c).prod fun i e => (MvPolynomial.X i : PolyR N) ^ e := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rfl
    exact hprod_eq
  change MvPolynomial.coeff e ((phiAlg N (MvPolynomial.monomial d 1)).coeff a) = _
  rw [hphi, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [MvPolynomial.coeff_sum]
  by_cases hcond : (∀ i, d i ≤ e i ∧ e i ≤ 2 * d i) ∧ (∑ i : Fin N, (e i - d i) = a)
  · rw [if_pos hcond]
    let c₀ : Fin N → ℕ := fun i => e i - d i
    have hc₀_mem : c₀ ∈ Fintype.piFinset (fun i : Fin N => Finset.range (d i + 1)) := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      dsimp only [c₀]
      have := hcond.1 i
      omega
    rw [Finset.sum_eq_single c₀]
    · rw [if_pos hcond.2.symm, MvPolynomial.coeff_monomial, if_pos]
      ext i
      change d i + c₀ i = e i
      dsimp only [c₀]
      have := hcond.1 i
      omega
    · intro c _ hne
      split_ifs with hsum
      · rw [MvPolynomial.coeff_monomial]
        split_ifs with hde
        · exfalso
          apply hne
          funext i
          have hi : d i + c i = e i := congrFun (congrArg DFunLike.coe hde) i
          dsimp only [c₀]
          omega
        · rfl
      · exact MvPolynomial.coeff_zero _
    · intro hnot
      exact absurd hc₀_mem hnot
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun c hc => ?_
    split_ifs with hsum
    · rw [MvPolynomial.coeff_monomial]
      split_ifs with hde
      · exfalso
        apply hcond
        have hc_le : ∀ i, c i ≤ d i := by
          intro i
          have := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hc) i)
          omega
        have hci : ∀ i, d i + c i = e i := fun i =>
          congrFun (congrArg DFunLike.coe hde) i
        refine ⟨fun i => ?_, ?_⟩
        · have := hc_le i; have := hci i; omega
        · rw [hsum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have := hci i; omega
      · rfl
    · exact MvPolynomial.coeff_zero _

private lemma coeff_sqOp_eq_sum (N : ℕ) (a : ℕ) (f : PolyR N) (e : Fin N →₀ ℕ) :
    MvPolynomial.coeff e (sqOp N a f) =
      ∑ d ∈ f.support, f.coeff d * MvPolynomial.coeff e (sqOp N a (MvPolynomial.monomial d 1)) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hsmul : MvPolynomial.monomial d (f.coeff d) = (f.coeff d) • MvPolynomial.monomial d 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul, map_smul, MvPolynomial.coeff_smul, smul_eq_mul]

private def activeCount : List ℕ → ℕ
  | [] => 0
  | a :: J' => activeCount J' + (a - 2 * J'.headD 0)

private lemma activeCount_le_head (J : List ℕ) (hAdm : Admissible J) :
    activeCount J ≤ J.headD 0 := by
  induction J with
  | nil => simp [activeCount]
  | cons a J' ih =>
    have hAdm' : Admissible J' := ⟨fun x hx => hAdm.1 x (List.mem_cons_of_mem a hx),
      List.IsChain.tail hAdm.2⟩
    have ih' := ih hAdm'
    simp only [activeCount, List.headD_cons]
    cases J' with
    | nil => simp [activeCount]
    | cons b rest =>
      have hab : 2 * b ≤ a := (List.isChain_cons_cons.mp hAdm.2).1
      simp only [List.headD_cons] at ih' ⊢
      omega

private lemma activeCount_le_sum (J : List ℕ) (hAdm : Admissible J) :
    activeCount J ≤ J.sum := by
  have h1 := activeCount_le_head J hAdm
  cases J with
  | nil => simp [activeCount]
  | cons a rest =>
    simp only [List.headD_cons, List.sum_cons] at h1 ⊢
    omega

private def leadFun (N : ℕ) : List ℕ → Fin N → ℕ
  | [], _ => 1
  | a :: J', i => if i.val < activeCount (a :: J') then 2 * leadFun N J' i else 1

private noncomputable def leadExp (N : ℕ) (J : List ℕ) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (leadFun N J)

private lemma leadExp_apply (N : ℕ) (J : List ℕ) (i : Fin N) :
    leadExp N J i = leadFun N J i := rfl

private lemma leadFun_ge_one (N : ℕ) (J : List ℕ) (i : Fin N) :
    1 ≤ leadFun N J i := by
  induction J with
  | nil => simp [leadFun]
  | cons a J' ih =>
    simp only [leadFun]
    split_ifs <;> omega

private lemma leadFun_ge_two_iff (N : ℕ) (J : List ℕ) (i : Fin N) :
    2 ≤ leadFun N J i ↔ i.val < activeCount J := by
  induction J with
  | nil => simp [leadFun, activeCount]
  | cons a J' _ =>
    simp only [leadFun]
    split_ifs with h
    · have h1 := leadFun_ge_one N J' i
      omega
    · omega

private lemma leadFun_eq_one_of_ge (N : ℕ) (J : List ℕ) (i : Fin N)
    (hi : activeCount J ≤ i.val) : leadFun N J i = 1 := by
  have h1 := leadFun_ge_one N J i
  have h2 := (leadFun_ge_two_iff N J i).not.mpr (by omega)
  omega

private lemma sum_active_leadFun (N : ℕ) (J : List ℕ)
    (hAdm : Admissible J) (hN : activeCount J ≤ N) :
    (∑ i : Fin N, if i.val < activeCount J then leadFun N J i else 0) = 2 * J.headD 0 := by
  induction J with
  | nil => simp [activeCount]
  | cons a J' ih =>
    have hAdm' : Admissible J' := ⟨fun x hx => hAdm.1 x (List.mem_cons_of_mem a hx),
      List.IsChain.tail hAdm.2⟩
    have hle_cnt : activeCount J' ≤ activeCount (a :: J') := by
      simp [activeCount]
    have hN' : activeCount J' ≤ N := hle_cnt.trans hN
    have ih' := ih hAdm' hN'
    have h2head : 2 * J'.headD 0 ≤ a := by
      cases J' with
      | nil => simp
      | cons b rest =>
        simp only [List.headD_cons]
        exact (List.isChain_cons_cons.mp hAdm.2).1
    have hsplit : ∀ i : Fin N,
        (if i.val < activeCount (a :: J') then leadFun N (a :: J') i else 0) =
          (if i.val < activeCount J' then 2 * leadFun N J' i else 0) +
          (if activeCount J' ≤ i.val ∧ i.val < activeCount (a :: J') then 2 else 0) := by
      intro i
      by_cases h1 : i.val < activeCount J'
      · have h2 : i.val < activeCount (a :: J') := by omega
        simp [leadFun, h1, h2]
      · by_cases h2 : i.val < activeCount (a :: J')
        · have heq1 : leadFun N J' i = 1 := leadFun_eq_one_of_ge N J' i (by omega)
          simp [leadFun, h1, h2, heq1]
        · simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hpart1 : (∑ i : Fin N, if i.val < activeCount J' then 2 * leadFun N J' i else 0) =
        2 * (2 * J'.headD 0) := by
      rw [← ih', Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    have hpart2 :
        (∑ i : Fin N, if activeCount J' ≤ i.val ∧ i.val < activeCount (a :: J') then 2 else 0) =
          2 * (a - 2 * J'.headD 0) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
      congr 1
      have hcard : (Finset.univ.filter
          (fun i : Fin N => activeCount J' ≤ i.val ∧ i.val < activeCount (a :: J'))).card =
            activeCount (a :: J') - activeCount J' := by
        have himg : (Finset.univ.filter
            (fun i : Fin N => activeCount J' ≤ i.val ∧ i.val < activeCount (a :: J'))).image Fin.val =
            Finset.Ico (activeCount J') (activeCount (a :: J')) := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hx
            exact ⟨⟨x, by omega⟩, hx, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
      rw [hcard]
      simp [activeCount]
    rw [hpart1, hpart2, List.headD_cons]
    omega

private lemma sum_leadFun_diff (N : ℕ) (a : ℕ) (J' : List ℕ)
    (hAdm : Admissible (a :: J')) (hN : activeCount (a :: J') ≤ N) :
    (∑ i : Fin N, (leadFun N (a :: J') i - leadFun N J' i)) = a := by
  have hAdm' : Admissible J' := ⟨fun x hx => hAdm.1 x (List.mem_cons_of_mem a hx),
    List.IsChain.tail hAdm.2⟩
  have hle_cnt : activeCount J' ≤ activeCount (a :: J') := by simp [activeCount]
  have h2head : 2 * J'.headD 0 ≤ a := by
    cases J' with
    | nil => simp
    | cons b rest =>
      simp only [List.headD_cons]
      exact (List.isChain_cons_cons.mp hAdm.2).1
  have hterm : ∀ i : Fin N,
      leadFun N (a :: J') i - leadFun N J' i =
        (if i.val < activeCount J' then leadFun N J' i else 0) +
        (if activeCount J' ≤ i.val ∧ i.val < activeCount (a :: J') then 1 else 0) := by
    intro i
    by_cases h1 : i.val < activeCount J'
    · have h2 : i.val < activeCount (a :: J') := by omega
      simp only [leadFun, if_pos h2, if_pos h1, not_le.mpr h1, false_and, ↓reduceIte, add_zero]
      omega
    · by_cases h2 : i.val < activeCount (a :: J')
      · have heq1 : leadFun N J' i = 1 := leadFun_eq_one_of_ge N J' i (by omega)
        have h12 : activeCount J' ≤ i.val ∧ i.val < activeCount (a :: J') := by omega
        simp [leadFun, h1, h2, heq1, h12]
      · have heq1 : leadFun N J' i = 1 := leadFun_eq_one_of_ge N J' i (by omega)
        simp [leadFun, h1, h2, heq1]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [sum_active_leadFun N J' hAdm' (hle_cnt.trans hN)]
  have hpart2 :
      (∑ i : Fin N, if activeCount J' ≤ i.val ∧ i.val < activeCount (a :: J') then 1 else 0) =
        a - 2 * J'.headD 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    have himg : (Finset.univ.filter
        (fun i : Fin N => activeCount J' ≤ i.val ∧ i.val < activeCount (a :: J'))).image Fin.val =
        Finset.Ico (activeCount J') (activeCount (a :: J')) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
    simp [activeCount]
  rw [hpart2]
  omega

private lemma leadFun_inj (N : ℕ) :
    ∀ J₁ J₂ : List ℕ, Admissible J₁ → Admissible J₂ →
      activeCount J₁ ≤ N → activeCount J₂ ≤ N →
      leadFun N J₁ = leadFun N J₂ → J₁ = J₂ := by
  intro J₁
  induction J₁ with
  | nil =>
    intro J₂ _ hAdm2 _ hN2 heq
    cases J₂ with
    | nil => rfl
    | cons a₂ rest₂ =>
      have hsum := sum_active_leadFun N (a₂ :: rest₂) hAdm2 hN2
      have h0 : (∑ i : Fin N, if 2 ≤ leadFun N (a₂ :: rest₂) i then leadFun N (a₂ :: rest₂) i else 0) = 0 := by
        rw [← heq]
        simp [leadFun]
      have hsum' : (∑ i : Fin N, if 2 ≤ leadFun N (a₂ :: rest₂) i then leadFun N (a₂ :: rest₂) i else 0) =
          2 * a₂ := by
        have hcongr : ∀ i : Fin N,
            (if 2 ≤ leadFun N (a₂ :: rest₂) i then leadFun N (a₂ :: rest₂) i else 0) =
            (if i.val < activeCount (a₂ :: rest₂) then leadFun N (a₂ :: rest₂) i else 0) := fun i => by
          simp only [leadFun_ge_two_iff]
        simp_rw [hcongr]
        simpa [List.headD_cons] using hsum
      have ha2 : 0 < a₂ := hAdm2.1 a₂ (List.mem_cons_self ..)
      omega
  | cons a₁ rest₁ ih =>
    intro J₂ hAdm1 hAdm2 hN1 hN2 heq
    cases J₂ with
    | nil =>
      have hsum := sum_active_leadFun N (a₁ :: rest₁) hAdm1 hN1
      have h0 : (∑ i : Fin N, if 2 ≤ leadFun N (a₁ :: rest₁) i then leadFun N (a₁ :: rest₁) i else 0) = 0 := by
        rw [heq]
        simp [leadFun]
      have hsum' : (∑ i : Fin N, if 2 ≤ leadFun N (a₁ :: rest₁) i then leadFun N (a₁ :: rest₁) i else 0) =
          2 * a₁ := by
        have hcongr : ∀ i : Fin N,
            (if 2 ≤ leadFun N (a₁ :: rest₁) i then leadFun N (a₁ :: rest₁) i else 0) =
            (if i.val < activeCount (a₁ :: rest₁) then leadFun N (a₁ :: rest₁) i else 0) := fun i => by
          simp only [leadFun_ge_two_iff]
        simp_rw [hcongr]
        simpa [List.headD_cons] using hsum
      have ha1 : 0 < a₁ := hAdm1.1 a₁ (List.mem_cons_self ..)
      omega
    | cons a₂ rest₂ =>
      have hsum1 := sum_active_leadFun N (a₁ :: rest₁) hAdm1 hN1
      have hsum2 := sum_active_leadFun N (a₂ :: rest₂) hAdm2 hN2
      have h2a : 2 * a₁ = 2 * a₂ := by
        have h1 : (∑ i : Fin N, if 2 ≤ leadFun N (a₁ :: rest₁) i then leadFun N (a₁ :: rest₁) i else 0) =
            2 * a₁ := by
          have hc : ∀ i : Fin N,
              (if 2 ≤ leadFun N (a₁ :: rest₁) i then leadFun N (a₁ :: rest₁) i else 0) =
              (if i.val < activeCount (a₁ :: rest₁) then leadFun N (a₁ :: rest₁) i else 0) := fun i => by
            simp only [leadFun_ge_two_iff]
          simp_rw [hc]
          simpa [List.headD_cons] using hsum1
        have h2 : (∑ i : Fin N, if 2 ≤ leadFun N (a₂ :: rest₂) i then leadFun N (a₂ :: rest₂) i else 0) =
            2 * a₂ := by
          have hc : ∀ i : Fin N,
              (if 2 ≤ leadFun N (a₂ :: rest₂) i then leadFun N (a₂ :: rest₂) i else 0) =
              (if i.val < activeCount (a₂ :: rest₂) then leadFun N (a₂ :: rest₂) i else 0) := fun i => by
            simp only [leadFun_ge_two_iff]
          simp_rw [hc]
          simpa [List.headD_cons] using hsum2
        rw [← h1, heq, h2]
      have ha : a₁ = a₂ := by omega
      have hhalve : ∀ J' : List ℕ, ∀ a : ℕ, ∀ i : Fin N,
          (if 2 ≤ leadFun N (a :: J') i then leadFun N (a :: J') i / 2 else 1) =
            leadFun N J' i := by
        intro J' a i
        simp only [leadFun_ge_two_iff]
        by_cases h : i.val < activeCount (a :: J')
        · simp [leadFun, h]
        · have hle : activeCount J' ≤ i.val := by
            have : activeCount J' ≤ activeCount (a :: J') := by simp [activeCount]
            omega
          simp [h, leadFun_eq_one_of_ge N J' i hle]
      have hrest_eq : leadFun N rest₁ = leadFun N rest₂ := by
        funext i
        rw [← hhalve rest₁ a₁ i, ← hhalve rest₂ a₂ i, heq]
      have hAdm1' : Admissible rest₁ := ⟨fun x hx => hAdm1.1 x (List.mem_cons_of_mem a₁ hx),
        List.IsChain.tail hAdm1.2⟩
      have hAdm2' : Admissible rest₂ := ⟨fun x hx => hAdm2.1 x (List.mem_cons_of_mem a₂ hx),
        List.IsChain.tail hAdm2.2⟩
      have hN1' : activeCount rest₁ ≤ N := le_trans (by simp [activeCount]) hN1
      have hN2' : activeCount rest₂ ≤ N := le_trans (by simp [activeCount]) hN2
      rw [ha, ih rest₂ hAdm1' hAdm2' hN1' hN2' hrest_eq]

private lemma leadExp_inj (N : ℕ) {J₁ J₂ : List ℕ} (h1 : Admissible J₁) (h2 : Admissible J₂)
    (hN1 : activeCount J₁ ≤ N) (hN2 : activeCount J₂ ≤ N)
    (heq : leadExp N J₁ = leadExp N J₂) : J₁ = J₂ := by
  apply leadFun_inj N J₁ J₂ h1 h2 hN1 hN2
  exact Finsupp.equivFunOnFinite.symm.injective heq

private def HasLead {N : ℕ} (f : PolyR N) (b : Fin N →₀ ℕ) : Prop :=
  f.coeff b = 1 ∧
  (∀ d, f.coeff d ≠ 0 → toLex (d : Fin N → ℕ) ≤ toLex (b : Fin N → ℕ)) ∧
  (∀ d, f.coeff d ≠ 0 → ∀ i : Fin N, 1 ≤ d i)

private lemma lex_lt_of_first {N : ℕ} {u v : Fin N → ℕ}
    (r : Fin N) (heq : ∀ i < r, u i = v i) (hlt : u r < v r) :
    toLex u < toLex v :=
  ⟨r, heq, hlt⟩

private lemma exists_first_ne {N : ℕ} {u v : Fin N → ℕ} (hne : u ≠ v) :
    ∃ r : Fin N, (∀ i < r, u i = v i) ∧ u r ≠ v r := by
  let S : Finset (Fin N) := Finset.univ.filter (fun i => u i ≠ v i)
  have hS : S.Nonempty := by
    by_contra hempty
    apply hne
    funext i
    by_contra hi
    exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  refine ⟨S.min' hS, ?_, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2⟩
  intro i hi
  by_contra hne_i
  have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩
  exact not_le_of_gt hi (Finset.min'_le S i hmem)

private lemma lex_step_le_and_unique {N : ℕ} (a : ℕ) (J' : List ℕ)
    (hAdm : Admissible (a :: J')) (hN : activeCount (a :: J') ≤ N)
    {d e : Fin N →₀ ℕ}
    (hd_le : toLex (d : Fin N → ℕ) ≤ toLex (leadExp N J' : Fin N → ℕ))
    (hd_pos : ∀ i : Fin N, 1 ≤ d i)
    (hde : ∀ i : Fin N, d i ≤ e i ∧ e i ≤ 2 * d i)
    (hsum : ∑ i : Fin N, (e i - d i) = a) :
    toLex (e : Fin N → ℕ) ≤ toLex (leadExp N (a :: J') : Fin N → ℕ) ∧
    (e = leadExp N (a :: J') → d = leadExp N J') := by
  let b : Fin N → ℕ := leadFun N J'
  let b' : Fin N → ℕ := leadFun N (a :: J')
  have hb_coe : (leadExp N J' : Fin N → ℕ) = b := by
    funext i; simp [leadExp, b]
  have hb'_coe : (leadExp N (a :: J') : Fin N → ℕ) = b' := by
    funext i; simp [leadExp, b']
  rw [hb_coe] at hd_le
  rw [hb'_coe]
  by_cases hdb : (d : Fin N → ℕ) = b
  · have hd_eq : d = leadExp N J' := by
      ext i
      have hi := congrFun hdb i
      simpa [leadExp, b] using hi
    refine ⟨?_, fun _ => hd_eq⟩
    by_cases heb : (e : Fin N → ℕ) = b'
    · rw [heb]
    · rcases exists_first_ne heb with ⟨r, hr_eq, hr_ne⟩
      have he_le_2b : ∀ i : Fin N, e i ≤ 2 * b i := fun i => by
        have := (hde i).2; rw [congrFun hdb i] at this; exact this
      by_cases hr_act : r.val < activeCount (a :: J')
      · have hbr : b' r = 2 * b r := by simp [b', leadFun, hr_act, b]
        have hlt : e r < b' r := by have := he_le_2b r; omega
        exact le_of_lt (lex_lt_of_first r hr_eq hlt)
      · -- All i < activeCount (a :: J') satisfy e i = b' i = 2 * b i, so e i - b i = b i.
        -- Thus the budget a is already completely spent on i < activeCount (a :: J')!
        have hall_act : ∀ i : Fin N, i.val < activeCount (a :: J') → e i - d i = b' i - b i := by
          intro i hi
          have hir : i < r := Fin.mk_lt_mk.mpr (by omega)
          rw [hr_eq i hir, congrFun hdb i]
        have hge_act : ∀ i : Fin N, activeCount (a :: J') ≤ i.val → b' i - b i = 0 := by
          intro i hi
          have hb'1 : b' i = 1 := leadFun_eq_one_of_ge N (a :: J') i hi
          have hle_cnt : activeCount J' ≤ activeCount (a :: J') := by simp [activeCount]
          have hb1 : b i = 1 := leadFun_eq_one_of_ge N J' i (hle_cnt.trans hi)
          omega
        have hsum_b' : ∑ i : Fin N, (b' i - b i) = a := sum_leadFun_diff N a J' hAdm hN
        have hsum_act : ∑ i : Fin N, (if i.val < activeCount (a :: J') then e i - d i else 0) = a := by
          calc ∑ i : Fin N, (if i.val < activeCount (a :: J') then e i - d i else 0)
              = ∑ i : Fin N, (b' i - b i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hi : i.val < activeCount (a :: J')
                · rw [if_pos hi, hall_act i hi]
                · rw [if_neg hi, hge_act i (by omega)]
            _ = a := hsum_b'
        have hsum_rest :
            (∑ i : Fin N, if activeCount (a :: J') ≤ i.val then e i - d i else 0) = 0 := by
          have htot :
              (∑ i : Fin N, if i.val < activeCount (a :: J') then e i - d i else 0) +
              (∑ i : Fin N, if activeCount (a :: J') ≤ i.val then e i - d i else 0) =
              ∑ i : Fin N, (e i - d i) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i.val < activeCount (a :: J')
            · simp [hi, not_le.mpr hi]
            · simp [hi, show activeCount (a :: J') ≤ i.val by omega]
          omega
        have her : e r - d r = 0 := by
          have hle := Finset.single_le_sum (f := fun i : Fin N =>
            if activeCount (a :: J') ≤ i.val then e i - d i else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
          rw [if_pos (by omega)] at hle
          omega
        have hbr1 : b' r = 1 := leadFun_eq_one_of_ge N (a :: J') r (by omega)
        have hle_cnt : activeCount J' ≤ activeCount (a :: J') := by simp [activeCount]
        have hbr0 : b r = 1 := leadFun_eq_one_of_ge N J' r (hle_cnt.trans (by omega))
        have hdr : d r = 1 := by rw [congrFun hdb r, hbr0]
        have hder := (hde r).1
        have heq_r : e r = b' r := by omega
        exact absurd heq_r hr_ne
  · -- d <lex b strictly: at the first differing index r, 1 <= d r < b r, so b r >= 2, hence r < activeCount J' <= activeCount (a :: J')
    have hlt_lex : toLex (d : Fin N → ℕ) < toLex b := lt_of_le_of_ne hd_le (fun h => hdb h)
    rcases hlt_lex with ⟨r, hr_eq, hr_lt⟩
    change d r < b r at hr_lt
    have hbr2 : 2 ≤ b r := by have := hd_pos r; omega
    have hr_act' : r.val < activeCount J' := (leadFun_ge_two_iff N J' r).mp hbr2
    have hle_cnt : activeCount J' ≤ activeCount (a :: J') := by simp [activeCount]
    have hr_act : r.val < activeCount (a :: J') := lt_of_lt_of_le hr_act' hle_cnt
    have hle_prefix : ∀ i ≤ r, e i ≤ b' i := by
      intro i hi
      have hi_act : i.val < activeCount (a :: J') := lt_of_le_of_lt hi hr_act
      have hb'i : b' i = 2 * b i := by simp [b', leadFun, hi_act, b]
      have hdi : d i ≤ b i := by
        rcases eq_or_lt_of_le hi with rfl | hlt
        · exact le_of_lt hr_lt
        · exact le_of_eq (hr_eq i hlt)
      have := (hde i).2
      omega
    have hlt_r : e r < b' r := by
      have hb'r : b' r = 2 * b r := by simp [b', leadFun, hr_act, b]
      have := (hde r).2
      omega
    have he_ne : (e : Fin N → ℕ) ≠ b' := fun h => by
      have := congrFun h r; omega
    rcases exists_first_ne he_ne with ⟨q, hq_eq, hq_ne⟩
    have hq_le_r : q ≤ r := by
      by_contra hgt
      have hrq : r < q := lt_of_not_ge hgt
      exact (ne_of_lt hlt_r) (hq_eq r hrq)
    have hlt_q : e q < b' q := lt_of_le_of_ne (hle_prefix q hq_le_r) hq_ne
    have hlt_eb' : toLex (e : Fin N → ℕ) < toLex b' := lex_lt_of_first q hq_eq hlt_q
    refine ⟨le_of_lt hlt_eb', fun heq => ?_⟩
    exfalso
    have heq' : (e : Fin N → ℕ) = b' := by
      rw [heq]; exact hb'_coe
    exact he_ne heq'

private lemma hasLead_sqOp_step {N : ℕ} {f : PolyR N} (a : ℕ) (J' : List ℕ)
    (hAdm : Admissible (a :: J')) (hN : activeCount (a :: J') ≤ N)
    (hf : HasLead f (leadExp N J')) :
    HasLead (sqOp N a f) (leadExp N (a :: J')) := by
  refine ⟨?_, ?_, ?_⟩
  · -- coeff at leadExp N (a :: J') is 1
    rw [coeff_sqOp_eq_sum]
    have hb_mem : leadExp N J' ∈ f.support := by
      rw [MvPolynomial.mem_support_iff, hf.1]
      decide
    rw [Finset.sum_eq_single (leadExp N J')]
    · rw [hf.1, one_mul, coeff_sqOp_monomial]
      have hcond : (∀ i : Fin N, leadExp N J' i ≤ leadExp N (a :: J') i ∧
            leadExp N (a :: J') i ≤ 2 * leadExp N J' i) ∧
          (∑ i : Fin N, (leadExp N (a :: J') i - leadExp N J' i) = a) := by
        refine ⟨fun i => ?_, ?_⟩
        · simp only [leadExp_apply, leadFun]
          have h1 := leadFun_ge_one N J' i
          split_ifs with h
          · omega
          · have hle : activeCount J' ≤ i.val := by
              have : activeCount J' ≤ activeCount (a :: J') := by simp [activeCount]
              omega
            have heq1 := leadFun_eq_one_of_ge N J' i hle
            omega
        · simpa only [leadExp_apply] using sum_leadFun_diff N a J' hAdm hN
      rw [if_pos hcond]
      refine Finset.prod_eq_one fun i _ => ?_
      simp only [leadExp_apply, leadFun]
      by_cases h : i.val < activeCount (a :: J')
      · simp only [if_pos h]
        have hsub : 2 * leadFun N J' i - leadFun N J' i = leadFun N J' i := by omega
        rw [hsub, Nat.choose_self, Nat.cast_one]
      · simp only [if_neg h]
        have hle : activeCount J' ≤ i.val := by
          have : activeCount J' ≤ activeCount (a :: J') := by simp [activeCount]
          omega
        rw [leadFun_eq_one_of_ge N J' i hle, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one]
    · intro d hd hne
      have hd_nz : f.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      rw [coeff_sqOp_monomial]
      split_ifs with hcond
      · exfalso
        have huniq := (lex_step_le_and_unique a J' hAdm hN (hf.2.1 d hd_nz)
          (hf.2.2 d hd_nz) hcond.1 hcond.2).2 rfl
        exact hne huniq
      · simp
    · intro hnot; exact absurd hb_mem hnot
  · -- every nonzero coeff has d <=lex leadExp N (a :: J')
    intro e he
    rw [coeff_sqOp_eq_sum] at he
    obtain ⟨d, hd_mem, hd_term⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have hd_nz : f.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd_mem
    have hm_nz : MvPolynomial.coeff e (sqOp N a (MvPolynomial.monomial d 1)) ≠ 0 :=
      right_ne_zero_of_mul hd_term
    rw [coeff_sqOp_monomial] at hm_nz
    split_ifs at hm_nz with hcond
    · exact (lex_step_le_and_unique a J' hAdm hN (hf.2.1 d hd_nz)
        (hf.2.2 d hd_nz) hcond.1 hcond.2).1
    · exact absurd rfl hm_nz
  · -- every nonzero coeff has all coordinates >= 1
    intro e he i
    rw [coeff_sqOp_eq_sum] at he
    obtain ⟨d, hd_mem, hd_term⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have hd_nz : f.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd_mem
    have hm_nz : MvPolynomial.coeff e (sqOp N a (MvPolynomial.monomial d 1)) ≠ 0 :=
      right_ne_zero_of_mul hd_term
    rw [coeff_sqOp_monomial] at hm_nz
    split_ifs at hm_nz with hcond
    · exact (hf.2.2 d hd_nz i).trans (hcond.1 i).1
    · exact absurd rfl hm_nz

private noncomputable def baseMono (N : ℕ) : PolyR N :=
  MvPolynomial.monomial (leadExp N []) 1

private lemma hasLead_repAlg_sqWord (N : ℕ) :
    ∀ J : List ℕ, Admissible J → activeCount J ≤ N →
      HasLead (repAlg N (sqWord J) (baseMono N)) (leadExp N J) := by
  intro J
  induction J with
  | nil =>
    intro _ _
    rw [repAlg_sqWord_nil]
    refine ⟨?_, ?_, ?_⟩
    · simp [baseMono]
    · intro d hd
      rw [baseMono, MvPolynomial.coeff_monomial] at hd
      split_ifs at hd with h
      · rw [h]
      · exact absurd rfl hd
    · intro d hd i
      rw [baseMono, MvPolynomial.coeff_monomial] at hd
      split_ifs at hd with h
      · rw [← h]; simp [leadExp, leadFun]
      · exact absurd rfl hd
  | cons a J' ih =>
    intro hAdm hN
    rw [repAlg_sqWord_cons]
    have hAdm' : Admissible J' := ⟨fun x hx => hAdm.1 x (List.mem_cons_of_mem a hx),
      List.IsChain.tail hAdm.2⟩
    have hN' : activeCount J' ≤ N := le_trans (by simp [activeCount]) hN
    exact hasLead_sqOp_step a J' hAdm hN (ih hAdm' hN')

private lemma admissible_support_unique (S₁ S₂ : Finset (List ℕ))
    (h1 : ∀ J ∈ S₁, Admissible J) (h2 : ∀ J ∈ S₂, Admissible J)
    (hmem : (∑ J ∈ S₁, sqWord J) - (∑ J ∈ S₂, sqWord J) ∈ ademIdeal) :
    S₁ = S₂ := by
  set S := symmDiff S₁ S₂
  have hS_adm : ∀ J ∈ S, Admissible J := by
    intro J hJ
    rw [Finset.mem_symmDiff] at hJ
    rcases hJ with ⟨hJ1, _⟩ | ⟨hJ2, _⟩
    · exact h1 J hJ1
    · exact h2 J hJ2
  have hS_ideal : (∑ J ∈ S, sqWord J) ∈ ademIdeal := by
    dsimp only [S]
    rw [sum_symmDiff, ← charTwo_sub_eq_add]
    exact hmem
  by_contra hne
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hne (symmDiff_eq_bot.mp hempty)
  let N : ℕ := S.sup activeCount
  have hN : ∀ J ∈ S, activeCount J ≤ N := fun J hJ => Finset.le_sup hJ
  have hzero : repAlg N (∑ J ∈ S, sqWord J) (baseMono N) = 0 := by
    rw [repAlg_eq_zero_of_mem N hS_ideal]
    rfl
  rw [map_sum, LinearMap.sum_apply] at hzero
  obtain ⟨J₀, hJ₀_mem, hJ₀_max⟩ :=
    Finset.exists_max_image S (fun J => toLex (leadExp N J : Fin N → ℕ)) hS_ne
  have hcoeff0 : MvPolynomial.coeff (leadExp N J₀)
      (∑ J ∈ S, repAlg N (sqWord J) (baseMono N)) = 0 := by
    rw [hzero, MvPolynomial.coeff_zero]
  rw [MvPolynomial.coeff_sum] at hcoeff0
  have hcoeff1 : (∑ J ∈ S, MvPolynomial.coeff (leadExp N J₀)
      (repAlg N (sqWord J) (baseMono N))) = 1 := by
    rw [Finset.sum_eq_single J₀]
    · exact (hasLead_repAlg_sqWord N J₀ (hS_adm J₀ hJ₀_mem) (hN J₀ hJ₀_mem)).1
    · intro J hJ hJne
      by_contra hnz
      have hlead := hasLead_repAlg_sqWord N J (hS_adm J hJ) (hN J hJ)
      have hle1 : toLex (leadExp N J₀ : Fin N → ℕ) ≤ toLex (leadExp N J : Fin N → ℕ) :=
        hlead.2.1 (leadExp N J₀) hnz
      have hle2 : toLex (leadExp N J : Fin N → ℕ) ≤ toLex (leadExp N J₀ : Fin N → ℕ) :=
        hJ₀_max J hJ
      have heq_lex : toLex (leadExp N J : Fin N → ℕ) = toLex (leadExp N J₀ : Fin N → ℕ) :=
        le_antisymm hle2 hle1
      have heq_exp : leadExp N J = leadExp N J₀ := by
        ext i
        exact congrFun heq_lex i
      exact hJne (leadExp_inj N (hS_adm J hJ) (hS_adm J₀ hJ₀_mem) (hN J hJ) (hN J₀ hJ₀_mem) heq_exp)
    · intro hnot; exact absurd hJ₀_mem hnot
  rw [hcoeff1] at hcoeff0
  exact one_ne_zero hcoeff0

end Mo497814Proof

theorem OMA.solution : type_of% @OMA.S_mo_497814.main := by
  intro n I support hIne hAdmI hAdmS hIdeal J hJ hJlen
  have hm_pos : 0 < I.getLast?.getD 0 := by
    cases hlast : I.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hIne
    | some x =>
      simp only [Option.getD_some]
      exact hAdmI.1 x (List.mem_of_getLast? hlast)
  have hk_pos : 0 < I.length := List.length_pos_of_ne_nil hIne
  have hgood := Mo497814Proof.good_start n I hIne hAdmI
  obtain ⟨S_good, hS_adm, hS_last, hS_mem⟩ :=
    Mo497814Proof.exists_good_expansion_aux (I.getLast?.getD 0) I.length hm_pos hk_pos
      (Mo497814Proof.mu (n :: I)) (n :: I) rfl (by simp) hgood
  have hsq : OMA.S_mo_497814.sqWord (n :: I) =
      OMA.S_mo_497814.Sq n * OMA.S_mo_497814.sqWord I := by
    simp [OMA.S_mo_497814.sqWord]
  rw [hsq] at hS_mem
  have hdiff :
      (∑ K ∈ support, OMA.S_mo_497814.sqWord K) - (∑ K ∈ S_good, OMA.S_mo_497814.sqWord K) ∈
        OMA.S_mo_497814.ademIdeal := by
    have heq :
        (∑ K ∈ support, OMA.S_mo_497814.sqWord K) - (∑ K ∈ S_good, OMA.S_mo_497814.sqWord K) =
          (OMA.S_mo_497814.Sq n * OMA.S_mo_497814.sqWord I - ∑ K ∈ S_good, OMA.S_mo_497814.sqWord K) -
          (OMA.S_mo_497814.Sq n * OMA.S_mo_497814.sqWord I - ∑ K ∈ support, OMA.S_mo_497814.sqWord K) := by
      abel
    rw [heq]
    exact OMA.S_mo_497814.ademIdeal.sub_mem hS_mem hIdeal
  have hEq := Mo497814Proof.admissible_support_unique support S_good hAdmS hS_adm hdiff
  rw [hEq] at hJ
  exact hS_last J hJ hJlen
