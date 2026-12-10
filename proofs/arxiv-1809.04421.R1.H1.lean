import OMAReductions.R_arxiv_1809_04421_R1

-- Step arxiv-1809.04421.R1.H1: hypothesis H1 of reduction arxiv-1809.04421.R1
-- Credit: @LocalSymmetry
-- Standalone Lean 4 proof of the decreasing-binary-tree stack-sorting recurrence
-- (Knuth 1968 / Defant 2018, arXiv:1809.04421): splitting any preimage at its maximum element m
-- decomposes stackSort (L ++ m :: R) [] = stackSort L [] ++ stackSort R [] ++ [m], giving
-- fertility π = c n (word π) by strong induction on list length.

namespace NeonArxiv1809H1

open OMA.S_arxiv_1809_04421

private lemma popUntil_append_eq (x : ℕ) (st : List ℕ) :
    (popUntil x st).1 ++ (popUntil x st).2 = st := by
  induction st with
  | nil => rfl
  | cons t st ih =>
    simp only [popUntil]
    split_ifs
    · rfl
    · simpa only [List.cons_append] using congrArg (t :: ·) ih

private lemma mem_popUntil_snd {x y : ℕ} {st : List ℕ} (hy : y ∈ (popUntil x st).2) :
    y ∈ st := by
  rw [← popUntil_append_eq x st]
  exact List.mem_append_right _ hy

private lemma popUntil_of_le (x : ℕ) (st : List ℕ) (h : ∀ t ∈ st, t ≤ x) :
    popUntil x st = (st, []) := by
  induction st with
  | nil => rfl
  | cons t st ih =>
    have hle : ¬ x < t := by
      have := h t (by simp)
      omega
    simp only [popUntil, hle, ↓reduceIte]
    rw [ih (fun u hu => h u (by simp [hu]))]

private lemma popUntil_append_of_lt (x m : ℕ) (st₁ st₂ : List ℕ)
    (hx : x < m) (h₁ : ∀ t ∈ st₁, t < m) :
    popUntil x (st₁ ++ m :: st₂) = ((popUntil x st₁).1, (popUntil x st₁).2 ++ m :: st₂) := by
  induction st₁ with
  | nil => simp [popUntil, hx]
  | cons t st₁ ih =>
    simp only [List.cons_append, popUntil]
    split_ifs
    · rfl
    · rw [ih (fun u hu => h₁ u (by simp [hu]))]

private lemma stackSort_perm (xs st : List ℕ) : (stackSort xs st).Perm (xs ++ st) := by
  induction xs generalizing st with
  | nil => simp [stackSort]
  | cons x xs ih =>
    simp only [stackSort]
    have h1 : ((popUntil x st).1 ++ stackSort xs (x :: (popUntil x st).2)).Perm
        ((popUntil x st).1 ++ (xs ++ x :: (popUntil x st).2)) :=
      List.Perm.append_left _ (ih (x :: (popUntil x st).2))
    have h2 : ((popUntil x st).1 ++ (xs ++ x :: (popUntil x st).2)).Perm
        (x :: xs ++ ((popUntil x st).1 ++ (popUntil x st).2)) := by
      have ha : (xs ++ x :: (popUntil x st).2).Perm (x :: (xs ++ (popUntil x st).2)) :=
        List.perm_middle
      have hb : ((popUntil x st).1 ++ (xs ++ x :: (popUntil x st).2)).Perm
          ((popUntil x st).1 ++ x :: (xs ++ (popUntil x st).2)) :=
        List.Perm.append_left _ ha
      have hc : ((popUntil x st).1 ++ x :: (xs ++ (popUntil x st).2)).Perm
          (x :: ((popUntil x st).1 ++ (xs ++ (popUntil x st).2))) :=
        List.perm_middle
      have hd : ((popUntil x st).1 ++ (xs ++ (popUntil x st).2)).Perm
          (xs ++ ((popUntil x st).1 ++ (popUntil x st).2)) := by
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
      exact hb.trans (hc.trans (List.Perm.cons x hd))
    rw [popUntil_append_eq] at h2
    exact h1.trans h2

private lemma stackSort_append_st_of_lt (m : ℕ) (xs st₁ st₂ : List ℕ)
    (hxs : ∀ x ∈ xs, x < m) (hst : ∀ t ∈ st₁, t < m) :
    stackSort xs (st₁ ++ m :: st₂) = stackSort xs st₁ ++ m :: st₂ := by
  induction xs generalizing st₁ with
  | nil => rfl
  | cons x xs ih =>
    simp only [stackSort]
    have hxm : x < m := hxs x (by simp)
    rw [popUntil_append_of_lt x m st₁ st₂ hxm hst]
    have hcons : x :: ((popUntil x st₁).2 ++ m :: st₂) = (x :: (popUntil x st₁).2) ++ m :: st₂ := rfl
    rw [hcons, ih (x :: (popUntil x st₁).2) (fun y hy => hxs y (by simp [hy]))]
    · rw [List.append_assoc]
    · intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hxm
      · exact hst t (mem_popUntil_snd ht)

private lemma stackSort_append_cons_of_lt (m : ℕ) (L R st : List ℕ)
    (hL : ∀ x ∈ L, x < m) (hst : ∀ t ∈ st, t < m) :
    stackSort (L ++ m :: R) st = stackSort L st ++ stackSort R [m] := by
  induction L generalizing st with
  | nil =>
    simp only [List.nil_append, stackSort]
    rw [popUntil_of_le m st (fun t ht => (hst t ht).le)]
  | cons x L ih =>
    simp only [List.cons_append, stackSort]
    have hxm : x < m := hL x (by simp)
    rw [ih (x :: (popUntil x st).2) (fun y hy => hL y (by simp [hy]))]
    · rw [List.append_assoc]
    · intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hxm
      · exact hst t (mem_popUntil_snd ht)

private lemma stackSort_split_max (m : ℕ) (L R : List ℕ)
    (hL : ∀ x ∈ L, x < m) (hR : ∀ x ∈ R, x < m) :
    stackSort (L ++ m :: R) [] = stackSort L [] ++ stackSort R [] ++ [m] := by
  rw [stackSort_append_cons_of_lt m L R [] hL (by simp)]
  have hR' := stackSort_append_st_of_lt m R [] [] hR (by simp)
  simp only [List.nil_append] at hR'
  rw [hR', ← List.append_assoc]

private lemma append_cons_inj_of_not_mem {m : ℕ} {L₁ R₁ L₂ R₂ : List ℕ}
    (h₁ : m ∉ L₁) (h₂ : m ∉ L₂) (heq : L₁ ++ m :: R₁ = L₂ ++ m :: R₂) :
    L₁ = L₂ ∧ R₁ = R₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      exact ⟨rfl, heq.2⟩
    | cons y L₂ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ List.mem_cons_self) h₂
  | cons x L₁ ih =>
    cases L₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1.symm ▸ List.mem_cons_self) h₁
    | cons y L₂ =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have h1' : m ∉ L₁ := fun hm => h₁ (List.mem_cons_of_mem x hm)
      have h2' : m ∉ L₂ := fun hm => h₂ (List.mem_cons_of_mem y hm)
      obtain ⟨hL, hR⟩ := ih h1' h2' heq.2
      exact ⟨by rw [heq.1, hL], hR⟩

private def preSet (w : List ℕ) : Finset (List ℕ) :=
  w.permutations.toFinset.filter (fun l => stackSort l [] = w)

private lemma mem_preSet {w l : List ℕ} : l ∈ preSet w ↔ l.Perm w ∧ stackSort l [] = w := by
  simp [preSet, List.mem_permutations]

private lemma preSet_card_eq (c : ℕ → List ℕ → ℕ)
    (hc0 : ∀ fuel, c fuel [] = 1)
    (hcS : ∀ fuel v m, c (fuel + 1) (v ++ [m]) = if v.all (fun x => decide (x < m)) then
      ∑ i ∈ Finset.range (v.length + 1), c fuel (v.take i) * c fuel (v.drop i) else 0) :
    ∀ (fuel : ℕ) (w : List ℕ), w.length ≤ fuel → w.Nodup → (preSet w).card = c fuel w := by
  intro fuel
  induction fuel with
  | zero =>
    intro w hlen _
    have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst hw
    rw [hc0]
    have hpre : preSet [] = {[]} := by
      ext l
      simp only [mem_preSet, Finset.mem_singleton, List.perm_nil]
      exact ⟨And.left, fun h => ⟨h, by subst h; rfl⟩⟩
    rw [hpre, Finset.card_singleton]
  | succ fuel ih =>
    intro w hlen hnd
    cases w using List.reverseRecOn with
    | nil =>
      rw [hc0]
      have hpre : preSet [] = {[]} := by
        ext l
        simp only [mem_preSet, Finset.mem_singleton, List.perm_nil]
        exact ⟨And.left, fun h => ⟨h, by subst h; rfl⟩⟩
      rw [hpre, Finset.card_singleton]
    | append_singleton v m =>
      have hvlen : v.length ≤ fuel := by simpa using hlen
      have hnd_v : v.Nodup := (List.nodup_append.mp hnd).1
      have hm_not_v : m ∉ v := by
        intro hm
        have hdisj := (List.nodup_append.mp hnd).2.2
        exact hdisj m hm m (by simp) rfl
      rw [hcS fuel v m]
      by_cases hall : v.all (fun x => decide (x < m)) = true
      · rw [if_pos hall]
        have hlt_v : ∀ x ∈ v, x < m := by
          intro x hx
          simpa using List.all_eq_true.mp hall x hx
        let piece : ℕ → Finset (List ℕ) := fun i =>
          (preSet (v.take i) ×ˢ preSet (v.drop i)).image (fun p => p.1 ++ m :: p.2)
        have hcard_piece : ∀ i ∈ Finset.range (v.length + 1),
            (piece i).card = (preSet (v.take i)).card * (preSet (v.drop i)).card := by
          intro i _
          rw [Finset.card_image_of_injOn, Finset.card_product]
          intro p hp q hq heq
          simp only [Finset.mem_coe, Finset.mem_product, mem_preSet] at hp hq
          have hp1 : m ∉ p.1 := fun hm =>
            hm_not_v (List.mem_of_mem_take (hp.1.1.mem_iff.mp hm))
          have hq1 : m ∉ q.1 := fun hm =>
            hm_not_v (List.mem_of_mem_take (hq.1.1.mem_iff.mp hm))
          obtain ⟨hL, hR⟩ := append_cons_inj_of_not_mem hp1 hq1 heq
          exact Prod.ext hL hR
        have hdisj : Set.PairwiseDisjoint (↑(Finset.range (v.length + 1))) piece := by
          intro i hi j hj hij
          change Disjoint (piece i) (piece j)
          rw [Finset.disjoint_left]
          intro l hli hlj
          simp only [Finset.mem_coe, Finset.mem_range] at hi hj
          simp only [piece, Finset.mem_image, Finset.mem_product, mem_preSet] at hli hlj
          obtain ⟨⟨L₁, R₁⟩, ⟨⟨hL1p, _⟩, _⟩, rfl⟩ := hli
          obtain ⟨⟨L₂, R₂⟩, ⟨⟨hL2p, _⟩, _⟩, heq⟩ := hlj
          have h1 : m ∉ L₁ := fun hm => hm_not_v (List.mem_of_mem_take (hL1p.mem_iff.mp hm))
          have h2 : m ∉ L₂ := fun hm => hm_not_v (List.mem_of_mem_take (hL2p.mem_iff.mp hm))
          obtain ⟨hL, _⟩ := append_cons_inj_of_not_mem h2 h1 heq
          have hlen_eq : L₂.length = L₁.length := congrArg List.length hL
          have hlen1 : L₁.length = i := by
            rw [hL1p.length_eq, List.length_take]; omega
          have hlen2 : L₂.length = j := by
            rw [hL2p.length_eq, List.length_take]; omega
          exact hij (by omega : i = j)
        have hunion : preSet (v ++ [m]) = (Finset.range (v.length + 1)).biUnion piece := by
          ext l
          rw [mem_preSet, Finset.mem_biUnion]
          constructor
          · rintro ⟨hperm, hsort⟩
            have hl_nd : l.Nodup := hperm.nodup_iff.mpr hnd
            have hm_l : m ∈ l := hperm.mem_iff.mpr (by simp)
            obtain ⟨L, R, rfl⟩ := List.append_of_mem hm_l
            have hm_L : m ∉ L := by
              intro hm
              have := (List.nodup_append.mp hl_nd).2.2
              exact this m hm m List.mem_cons_self rfl
            have hLR_perm : (L ++ R).Perm v := by
              have hvm : (v ++ [m]).Perm (m :: v) := List.perm_append_comm
              have h1 : (m :: (L ++ R)).Perm (m :: v) :=
                List.perm_middle.symm.trans (hperm.trans hvm)
              exact h1.cons_inv
            have hL_lt : ∀ x ∈ L, x < m := fun x hx =>
              hlt_v x (hLR_perm.mem_iff.mp (List.mem_append_left R hx))
            have hR_lt : ∀ x ∈ R, x < m := fun x hx =>
              hlt_v x (hLR_perm.mem_iff.mp (List.mem_append_right L hx))
            rw [stackSort_split_max m L R hL_lt hR_lt] at hsort
            have hLR_sort : stackSort L [] ++ stackSort R [] = v :=
              List.append_inj_left' hsort rfl
            have hLlen_sort : (stackSort L []).length = L.length := by
              simpa using (stackSort_perm L []).length_eq
            have hi_le : L.length ≤ v.length := by
              have := congrArg List.length hLR_sort
              simp only [List.length_append, hLlen_sort] at this
              omega
            refine ⟨L.length, Finset.mem_range.mpr (by omega), ?_⟩
            simp only [piece, Finset.mem_image, Finset.mem_product, mem_preSet]
            have htake : stackSort L [] = v.take L.length := by
              rw [← hLR_sort, List.take_left' hLlen_sort]
            have hdrop : stackSort R [] = v.drop L.length := by
              rw [← hLR_sort, List.drop_left' hLlen_sort]
            refine ⟨(L, R), ⟨⟨?_, htake⟩, ⟨?_, hdrop⟩⟩, rfl⟩
            · rw [← htake]
              simpa using (stackSort_perm L []).symm
            · rw [← hdrop]
              simpa using (stackSort_perm R []).symm
          · rintro ⟨i, hi, hl⟩
            simp only [piece, Finset.mem_image, Finset.mem_product, mem_preSet] at hl
            obtain ⟨⟨L, R⟩, ⟨⟨hLp, hLs⟩, ⟨hRp, hRs⟩⟩, rfl⟩ := hl
            have hL_lt : ∀ x ∈ L, x < m := fun x hx =>
              hlt_v x (List.mem_of_mem_take (hLp.mem_iff.mp hx))
            have hR_lt : ∀ x ∈ R, x < m := fun x hx =>
              hlt_v x (List.mem_of_mem_drop (hRp.mem_iff.mp hx))
            constructor
            · have hLR : (L ++ R).Perm v := by
                have := hLp.append hRp
                rwa [List.take_append_drop] at this
              have hvm : (m :: v).Perm (v ++ [m]) := List.perm_append_comm (l₁ := [m]) (l₂ := v)
              exact List.perm_middle.trans ((List.Perm.cons m hLR).trans hvm)
            · rw [stackSort_split_max m L R hL_lt hR_lt, hLs, hRs, List.take_append_drop]
        rw [hunion, Finset.card_biUnion hdisj]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hcard_piece i hi,
            ih (v.take i) (by simp only [List.length_take]; omega) (hnd_v.sublist (List.take_sublist i v)),
            ih (v.drop i) ((by simp only [List.length_drop]; omega : (v.drop i).length ≤ fuel))
              (hnd_v.sublist (List.drop_sublist i v))]
      · rw [if_neg hall]
        have hex : ∃ x ∈ v, m < x := by
          have hall' : ¬ ∀ x ∈ v, x < m := by
            intro h
            exact hall (List.all_eq_true.mpr fun x hx => decide_eq_true (h x hx))
          push Not at hall'
          obtain ⟨x, hx, hmx⟩ := hall'
          have hne : x ≠ m := fun h => hm_not_v (h ▸ hx)
          exact ⟨x, hx, by omega⟩
        obtain ⟨x₀, hx₀, hmx₀⟩ := hex
        have hempty : preSet (v ++ [m]) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro l hl
          rw [mem_preSet] at hl
          obtain ⟨hperm, hsort⟩ := hl
          have hl_nd : l.Nodup := hperm.nodup_iff.mpr hnd
          have hne : l.toFinset.Nonempty := ⟨m, List.mem_toFinset.mpr (hperm.mem_iff.mpr (by simp))⟩
          let M := l.toFinset.max' hne
          have hM_mem : M ∈ l := List.mem_toFinset.mp (Finset.max'_mem _ hne)
          have hle_M : ∀ y ∈ l, y ≤ M := fun y hy => Finset.le_max' _ y (List.mem_toFinset.mpr hy)
          obtain ⟨L, R, hl_eq⟩ := List.append_of_mem hM_mem
          have hl_nd' : (L ++ M :: R).Nodup := hl_eq ▸ hl_nd
          have hM_not_L : M ∉ L := fun hm =>
            (List.nodup_append.mp hl_nd').2.2 M hm M List.mem_cons_self rfl
          have hM_not_R : M ∉ R := (List.nodup_cons.mp (List.nodup_append.mp hl_nd').2.1).1
          have hL_lt : ∀ y ∈ L, y < M := fun y hy =>
            lt_of_le_of_ne (hle_M y (hl_eq ▸ List.mem_append_left _ hy)) (fun h => hM_not_L (h ▸ hy))
          have hR_lt : ∀ y ∈ R, y < M := fun y hy =>
            lt_of_le_of_ne (hle_M y (hl_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hy)))
              (fun h => hM_not_R (h ▸ hy))
          rw [hl_eq, stackSort_split_max M L R hL_lt hR_lt] at hsort
          have hMm : M = m := by
            have := List.append_inj_right' hsort rfl
            simpa using this
          have hx₀_l : x₀ ∈ l := hperm.mem_iff.mpr (List.mem_append_left _ hx₀)
          have := hle_M x₀ hx₀_l
          omega
        rw [hempty, Finset.card_empty]

private lemma word_perm_range {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (word σ).Perm (List.range n) := by
  have hnd1 : (word σ).Nodup := by
    rw [word, List.nodup_ofFn]
    exact Fin.val_injective.comp σ.injective
  have hnd2 : (List.range n).Nodup := List.nodup_range
  rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
  intro x
  rw [word, List.mem_ofFn, List.mem_range]
  constructor
  · rintro ⟨i, rfl⟩; exact (σ i).isLt
  · intro hx
    exact ⟨σ.symm ⟨x, hx⟩, by simp⟩

private lemma fertility_eq_preSet_card {n : ℕ} (π : Equiv.Perm (Fin n)) :
    fertility π = (preSet (word π)).card := by
  unfold fertility
  refine Finset.card_bij (fun σ _ => word σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [mem_preSet]
    exact ⟨(word_perm_range σ).trans (word_perm_range π).symm, hσ⟩
  · intro σ₁ _ σ₂ _ heq
    ext i
    have := congrArg (fun l => l[i.val]?) heq
    simp [word, i.isLt] at this
    exact this
  · intro l hl
    rw [mem_preSet] at hl
    obtain ⟨hperm, hsort⟩ := hl
    have hl_perm : l.Perm (List.range n) := hperm.trans (word_perm_range π)
    have hl_len : l.length = n := by simpa using hl_perm.length_eq
    have hl_nd : l.Nodup := hl_perm.nodup_iff.mpr List.nodup_range
    have hl_lt : ∀ i : Fin n, l[i.val]'(by omega) < n := fun i =>
      List.mem_range.mp (hl_perm.mem_iff.mp (List.getElem_mem (by omega)))
    let f : Fin n → Fin n := fun i => ⟨l[i.val]'(by omega), hl_lt i⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hval : l[i.val]'(by omega) = l[j.val]'(by omega) := congrArg Fin.val hij
      have := (List.Nodup.getElem_inj_iff hl_nd).mp hval
      exact Fin.ext this
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hword : word σ = l := by
      apply List.ext_getElem
      · simp [word, hl_len]
      · intro i hi1 hi2
        simp [word, σ, f]
    exact ⟨σ, by simp [hword, hsort], hword⟩

end NeonArxiv1809H1

theorem OMA.solution : OMA.R_arxiv_1809_04421_R1.H1 := by
  intro c hc0 hcS n π
  rw [NeonArxiv1809H1.fertility_eq_preSet_card]
  have hnd : (OMA.S_arxiv_1809_04421.word π).Nodup := by
    rw [OMA.S_arxiv_1809_04421.word, List.nodup_ofFn]
    exact Fin.val_injective.comp π.injective
  exact NeonArxiv1809H1.preSet_card_eq c hc0 hcS n (OMA.S_arxiv_1809_04421.word π)
    (by simp [OMA.S_arxiv_1809_04421.word]) hnd
