import OMAStatements.S_mo_373896

/-!
# Proof of Cancellation of Jacobian Summands via Principal Polarization (mo-373896)

Zero extra imports beyond `OMAStatements.S_mo_373896`.
-/

namespace OMA.S_mo_373896

/-! ## List Permutation Theory -/

private theorem listPerm_refl {α : Type} : ∀ (l : List α), ListPerm l l
  | [] => ListPerm.nil
  | x :: xs => ListPerm.cons x (listPerm_refl xs)

private theorem listPerm_symm {α : Type} {l₁ l₂ : List α} (h : ListPerm l₁ l₂) :
    ListPerm l₂ l₁ := by
  induction h with
  | nil => exact ListPerm.nil
  | cons x _ ih => exact ListPerm.cons x ih
  | swap x y l => exact ListPerm.swap y x l
  | trans _ _ ih1 ih2 => exact ListPerm.trans ih2 ih1

private theorem listPerm_append_left {α : Type} (l : List α) {l₁ l₂ : List α}
    (h : ListPerm l₁ l₂) : ListPerm (l ++ l₁) (l ++ l₂) := by
  induction l with
  | nil => exact h
  | cons x xs ih => exact ListPerm.cons x ih

private theorem listPerm_append_right {α : Type} {l₁ l₂ : List α} (l : List α)
    (h : ListPerm l₁ l₂) : ListPerm (l₁ ++ l) (l₂ ++ l) := by
  induction h with
  | nil => exact listPerm_refl l
  | cons x _ ih => exact ListPerm.cons x ih
  | swap x y xs => exact ListPerm.swap x y (xs ++ l)
  | trans _ _ ih1 ih2 => exact ListPerm.trans ih1 ih2

private theorem listPerm_append {α : Type} {l₁ l₂ r₁ r₂ : List α}
    (hl : ListPerm l₁ l₂) (hr : ListPerm r₁ r₂) : ListPerm (l₁ ++ r₁) (l₂ ++ r₂) :=
  ListPerm.trans (listPerm_append_right r₁ hl) (listPerm_append_left l₂ hr)

private theorem listPerm_middle {α : Type} (x : α) : ∀ (u v : List α),
    ListPerm (x :: (u ++ v)) (u ++ x :: v)
  | [], v => listPerm_refl (x :: v)
  | y :: u, v =>
      ListPerm.trans (ListPerm.swap y x (u ++ v))
        (ListPerm.cons y (listPerm_middle x u v))

private theorem listPerm_length {α : Type} {l₁ l₂ : List α} (h : ListPerm l₁ l₂) :
    l₁.length = l₂.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem listPerm_mem {α : Type} {l₁ l₂ : List α} (h : ListPerm l₁ l₂) {x : α} :
    x ∈ l₁ ↔ x ∈ l₂ := by
  induction h with
  | nil => exact Iff.rfl
  | cons y _ ih =>
      simp only [List.mem_cons]
      exact ⟨fun h => h.imp id ih.mp, fun h => h.imp id ih.mpr⟩
  | swap a b l =>
      simp only [List.mem_cons]
      constructor
      · rintro (rfl | rfl | hm)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hm)
      · rintro (rfl | rfl | hm)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hm)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem listPerm_map {α β : Type} (f : α → β) {l₁ l₂ : List α}
    (h : ListPerm l₁ l₂) : ListPerm (l₁.map f) (l₂.map f) := by
  induction h with
  | nil => exact ListPerm.nil
  | cons x _ ih => exact ListPerm.cons (f x) ih
  | swap x y l => exact ListPerm.swap (f x) (f y) (l.map f)
  | trans _ _ ih1 ih2 => exact ListPerm.trans ih1 ih2

private theorem listCount_append {α : Type} [DecidableEq α] (x : α) :
    ∀ (xs ys : List α), listCount x (xs ++ ys) = listCount x xs + listCount x ys
  | [], ys => by simp [listCount]
  | a :: xs, ys => by
      simp only [List.cons_append, listCount]
      rw [listCount_append x xs ys]
      omega

private theorem listPerm_count {α : Type} [DecidableEq α] {xs ys : List α}
    (h : ListPerm xs ys) (x : α) : listCount x xs = listCount x ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [listCount]; omega
  | swap a b l => simp only [listCount]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem exists_split_of_count_pos {α : Type} [DecidableEq α] (x : α) :
    ∀ (ys : List α), 1 ≤ listCount x ys → ∃ u v : List α, ys = u ++ x :: v
  | [], h => by simp [listCount] at h
  | y :: ys, h => by
      if hy : y = x then
        subst hy
        exact ⟨[], ys, rfl⟩
      else
        simp only [listCount, if_neg hy] at h
        rcases exists_split_of_count_pos x ys (by omega) with ⟨u, v, huv⟩
        exact ⟨y :: u, v, by rw [huv]; rfl⟩

private theorem listPerm_of_count {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), (∀ x : α, listCount x xs = listCount x ys) → ListPerm xs ys
  | [], [], _ => ListPerm.nil
  | [], y :: ys, h => by
      have hy := h y
      simp only [listCount, ite_true] at hy
      omega
  | x :: xs, ys, h => by
      have hx : 1 ≤ listCount x ys := by
        have h0 := h x
        simp only [listCount, ite_true] at h0
        omega
      rcases exists_split_of_count_pos x ys hx with ⟨u, v, rfl⟩
      have hrest : ∀ z : α, listCount z xs = listCount z (u ++ v) := by
        intro z
        have hz := h z
        rw [listCount_append] at hz ⊢
        simp only [listCount] at hz
        omega
      exact ListPerm.trans (ListPerm.cons x (listPerm_of_count xs (u ++ v) hrest))
        (listPerm_middle x u v)

private theorem listPerm_iff_count {α : Type} [DecidableEq α] (xs ys : List α) :
    ListPerm xs ys ↔ ∀ x : α, listCount x xs = listCount x ys :=
  ⟨listPerm_count, listPerm_of_count xs ys⟩

private theorem listPerm_cancel_right {α : Type} [DecidableEq α] (xs ys zs : List α)
    (h : ListPerm (xs ++ zs) (ys ++ zs)) : ListPerm xs ys := by
  rw [listPerm_iff_count] at h ⊢
  intro x
  have hx := h x
  rw [listCount_append, listCount_append] at hx
  omega

private theorem natListSum_append : ∀ (xs ys : List Nat),
    natListSum (xs ++ ys) = natListSum xs + natListSum ys
  | [], ys => by simp [natListSum]
  | x :: xs, ys => by
      simp only [List.cons_append, natListSum]
      rw [natListSum_append xs ys]
      omega

private theorem listPerm_natListSum {xs ys : List Nat} (h : ListPerm xs ys) :
    natListSum xs = natListSum ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [natListSum]; omega
  | swap x y l => simp only [natListSum]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## PPAV Product and Irreducible Decomposition Helpers -/

private def compsConcat {I : Type} [DecidableEq I] (S : PPAVSystem I) : List S.Obj → List I
  | [] => []
  | A :: As => S.comps A ++ compsConcat S As

private theorem compsConcat_append {I : Type} [DecidableEq I] (S : PPAVSystem I) :
    ∀ (As Bs : List S.Obj), compsConcat S (As ++ Bs) = compsConcat S As ++ compsConcat S Bs
  | [], Bs => rfl
  | A :: As, Bs => by
      simp only [List.cons_append, compsConcat, List.append_assoc]
      rw [compsConcat_append S As Bs]

private theorem comps_ppavProdList {I : Type} [DecidableEq I] (S : PPAVSystem I) :
    ∀ (As : List S.Obj), ListPerm (S.comps (ppavProdList S As)) (compsConcat S As)
  | [] => by
      simp only [ppavProdList, compsConcat, S.comps_triv]
      exact ListPerm.nil
  | A :: As =>
      ListPerm.trans (S.comps_prod A (ppavProdList S As))
        (listPerm_append_left (S.comps A) (comps_ppavProdList S As))

private theorem listPerm_compsConcat {I : Type} [DecidableEq I] (S : PPAVSystem I)
    {As Bs : List S.Obj} (h : ListPerm As Bs) :
    ListPerm (compsConcat S As) (compsConcat S Bs) := by
  induction h with
  | nil => exact ListPerm.nil
  | cons A _ ih => exact listPerm_append_left (S.comps A) ih
  | swap A B Ls =>
      simp only [compsConcat]
      rw [listPerm_iff_count]
      intro x
      simp only [listCount_append]
      omega
  | trans _ _ ih1 ih2 => exact ListPerm.trans ih1 ih2

private theorem irred_comps_singleton {I : Type} [DecidableEq I] (S : PPAVSystem I)
    {A : S.Obj} (h : IsIrredPPAV S A) : ∃ i : I, S.comps A = [i] := by
  unfold IsIrredPPAV at h
  cases hcomp : S.comps A with
  | nil => simp [hcomp] at h
  | cons i rest =>
      cases rest with
      | nil => exact ⟨i, rfl⟩
      | cons j rest2 => simp [hcomp] at h

private theorem compsConcat_length_of_irred {I : Type} [DecidableEq I] (S : PPAVSystem I) :
    ∀ (As : List S.Obj), (∀ A ∈ As, IsIrredPPAV S A) →
      (compsConcat S As).length = As.length
  | [], _ => rfl
  | A :: As, h => by
      simp only [compsConcat, List.length_append, List.length_cons]
      have hA : (S.comps A).length = 1 := h A (List.mem_cons_self ..)
      have hAs := compsConcat_length_of_irred S As (fun B hB => h B (List.mem_cons_of_mem A hB))
      omega

private theorem extract_matching_irred {I : Type} [DecidableEq I] (S : PPAVSystem I) (i : I) :
    ∀ (Cs : List S.Obj), (∀ C ∈ Cs, IsIrredPPAV S C) →
      i ∈ compsConcat S Cs →
      ∃ (C : S.Obj) (Cs' : List S.Obj), ListPerm Cs (C :: Cs') ∧ S.comps C = [i]
  | [], _, hmem => by simp [compsConcat] at hmem
  | C0 :: Cs0, hIrr, hmem => by
      simp only [compsConcat, List.mem_append] at hmem
      rcases hmem with h0 | hrest
      · rcases irred_comps_singleton S (hIrr C0 (List.mem_cons_self ..)) with ⟨j, hj⟩
        rw [hj] at h0
        simp only [List.mem_singleton] at h0
        subst h0
        exact ⟨C0, Cs0, listPerm_refl _, hj⟩
      · rcases extract_matching_irred S i Cs0
            (fun C hC => hIrr C (List.mem_cons_of_mem C0 hC)) hrest with ⟨C, Cs', hperm, hC⟩
        exact ⟨C, C0 :: Cs',
          ListPerm.trans (ListPerm.cons C0 hperm) (ListPerm.swap C C0 Cs'), hC⟩

private theorem ppav_cancel_right {I : Type} [DecidableEq I] (S : PPAVSystem I) (A B C : S.Obj)
    (h : ppavIso S (S.prod A C) (S.prod B C)) : ppavIso S A B := by
  unfold ppavIso at h ⊢
  have h1 := ListPerm.trans (listPerm_symm (S.comps_prod A C))
    (ListPerm.trans h (S.comps_prod B C))
  exact listPerm_cancel_right (S.comps A) (S.comps B) (S.comps C) h1

private theorem cancel_jacobians {I : Type} [DecidableEq I] (S : PPAVSystem I) (Y : S.Obj) :
    ∀ (Ds Cs : List S.Obj),
      (∀ D ∈ Ds, IsIrredPPAV S D) →
      (∀ C ∈ Cs, IsIrredPPAV S C) →
      ppavIso S (S.prod Y (ppavProdList S Ds)) (ppavProdList S Cs) →
      ∃ (Cs_rem Cs_cancel : List S.Obj),
        ListPerm Cs (Cs_rem ++ Cs_cancel) ∧
        List.Forall₂ (ppavIso S) Ds Cs_cancel ∧
        ppavIso S Y (ppavProdList S Cs_rem)
  | [], Cs, _, _, hiso => by
      refine ⟨Cs, [], by simp [listPerm_refl], List.Forall₂.nil, ?_⟩
      unfold ppavIso at hiso ⊢
      have h1 := ListPerm.trans (listPerm_symm (S.comps_prod Y S.triv)) hiso
      rw [S.comps_triv, List.append_nil] at h1
      exact h1
  | D :: Ds', Cs, hDs, hCs, hiso => by
      rcases irred_comps_singleton S (hDs D (List.mem_cons_self ..)) with ⟨i, hi⟩
      have hcomp_eq : ListPerm (S.comps Y ++ i :: compsConcat S Ds') (compsConcat S Cs) := by
        have hL1 := S.comps_prod Y (ppavProdList S (D :: Ds'))
        have hL2 := listPerm_append_left (S.comps Y) (comps_ppavProdList S (D :: Ds'))
        have hL : ListPerm (S.comps (S.prod Y (ppavProdList S (D :: Ds'))))
            (S.comps Y ++ i :: compsConcat S Ds') := by
          have htmp := ListPerm.trans hL1 hL2
          simpa only [compsConcat, hi, List.singleton_append] using htmp
        exact ListPerm.trans (listPerm_symm hL)
          (ListPerm.trans hiso (comps_ppavProdList S Cs))
      have himem : i ∈ compsConcat S Cs := by
        rw [← listPerm_mem hcomp_eq]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      rcases extract_matching_irred S i Cs hCs himem with ⟨C, Cs', hCperm, hCi⟩
      have hCs'_irr : ∀ C' ∈ Cs', IsIrredPPAV S C' := by
        intro C' hC'
        apply hCs C'
        rw [listPerm_mem hCperm]
        exact List.mem_cons_of_mem C hC'
      have hcomp_rem : ListPerm (S.comps Y ++ compsConcat S Ds') (compsConcat S Cs') := by
        have hstep := ListPerm.trans hcomp_eq (listPerm_compsConcat S hCperm)
        simp only [compsConcat, hCi, List.singleton_append] at hstep
        rw [listPerm_iff_count] at hstep ⊢
        intro x
        have hx := hstep x
        rw [listCount_append] at hx ⊢
        simp only [listCount] at hx
        omega
      have hiso' : ppavIso S (S.prod Y (ppavProdList S Ds')) (ppavProdList S Cs') := by
        unfold ppavIso
        exact ListPerm.trans (S.comps_prod Y (ppavProdList S Ds'))
          (ListPerm.trans (listPerm_append_left (S.comps Y) (comps_ppavProdList S Ds'))
            (ListPerm.trans hcomp_rem (listPerm_symm (comps_ppavProdList S Cs'))))
      rcases cancel_jacobians S Y Ds' Cs'
          (fun D' hD' => hDs D' (List.mem_cons_of_mem D hD')) hCs'_irr hiso' with
        ⟨Cs_rem, Cs_cancel', hperm', hrel', hYiso⟩
      refine ⟨Cs_rem, C :: Cs_cancel', ?_, ?_, hYiso⟩
      · exact ListPerm.trans hCperm
          (ListPerm.trans (ListPerm.cons C hperm') (listPerm_middle C Cs_rem Cs_cancel'))
      · refine List.Forall₂.cons ?_ hrel'
        unfold ppavIso
        rw [hi, hCi]
        exact listPerm_refl [i]

private theorem forall2_length_eq {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : l₁.length = l₂.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem ppavDim_pos_of_irred {I : Type} [DecidableEq I] (S : PPAVSystem I)
    {A : S.Obj} (h : IsIrredPPAV S A) : 1 ≤ ppavDim S A := by
  rcases irred_comps_singleton S h with ⟨i, hi⟩
  unfold ppavDim
  rw [hi]
  simp only [List.map, natListSum]
  have := S.compDim_pos i
  omega

private theorem ppavDim_of_iso {I : Type} [DecidableEq I] (S : PPAVSystem I) {A B : S.Obj}
    (h : ppavIso S A B) : ppavDim S A = ppavDim S B :=
  listPerm_natListSum (listPerm_map S.compDim h)

private theorem ppavDim_ppavProdList {I : Type} [DecidableEq I] (S : PPAVSystem I) :
    ∀ (Ls : List S.Obj), ppavDim S (ppavProdList S Ls) = natListSum (Ls.map (ppavDim S))
  | [] => by simp [ppavDim, ppavProdList, S.comps_triv, natListSum]
  | A :: As => by
      have h1 : ppavDim S (S.prod A (ppavProdList S As)) =
          natListSum ((S.comps A ++ S.comps (ppavProdList S As)).map S.compDim) :=
        listPerm_natListSum (listPerm_map S.compDim (S.comps_prod A (ppavProdList S As)))
      simp only [ppavProdList, List.map_cons, natListSum]
      rw [h1, List.map_append, natListSum_append, ← ppavDim_ppavProdList S As]
      rfl

/-! ## Part 1 Proof -/

private theorem part1_proof : Part1 := by
  refine ⟨fun xs ys => listPerm_iff_count xs ys, fun xs ys zs => listPerm_cancel_right xs ys zs,
    ppav_cancel_right, ?_⟩
  intro I _ S As Bs hAs hBs hiso
  have hiso' : ppavIso S (S.prod S.triv (ppavProdList S As)) (ppavProdList S Bs) := by
    unfold ppavIso at hiso ⊢
    have h1 := S.comps_prod S.triv (ppavProdList S As)
    rw [S.comps_triv, List.nil_append] at h1
    exact ListPerm.trans h1 hiso
  rcases cancel_jacobians S S.triv As Bs hAs hBs hiso' with
    ⟨Bs_rem, Bs_cancel, hperm, hrel, htriv⟩
  have hBs_rem_irr : ∀ B ∈ Bs_rem, IsIrredPPAV S B := by
    intro B hB
    apply hBs B
    rw [listPerm_mem hperm]
    exact List.mem_append_left _ hB
  have hlen0 : Bs_rem.length = 0 := by
    have h1 : ListPerm [] (compsConcat S Bs_rem) := by
      have h2 := ListPerm.trans htriv (comps_ppavProdList S Bs_rem)
      rwa [S.comps_triv] at h2
    have hlen := listPerm_length h1
    rw [compsConcat_length_of_irred S Bs_rem hBs_rem_irr] at hlen
    simpa using hlen.symm
  cases Bs_rem with
  | nil =>
      simp only [List.nil_append] at hperm
      have hlen_eq : As.length = Bs.length := by
        rw [forall2_length_eq hrel, ← listPerm_length hperm]
      exact ⟨hlen_eq, Bs_cancel, hperm, hrel⟩
  | cons _ _ => simp at hlen0

/-! ## Part 2 Proof -/

private theorem part2_proof : Part2 := by
  constructor
  · intro I _ S Y Ds Cs hDs hCs hiso
    rcases cancel_jacobians S Y Ds Cs hDs hCs hiso with
      ⟨Cs_rem, Cs_cancel, hperm, hrel, hYiso⟩
    have hlen_tot : Cs.length = Cs_rem.length + Cs_cancel.length := by
      have := listPerm_length hperm
      rw [List.length_append] at this
      exact this
    have hlen_eq : Ds.length = Cs_cancel.length := forall2_length_eq hrel
    refine ⟨by omega, ?_, Cs_rem, Cs_cancel, hperm, by omega, hrel, hYiso⟩
    intro hdim
    have hlen_rem_pos : 1 ≤ Cs_rem.length := by
      cases Cs_rem with
      | nil =>
          exfalso
          have h0 : ppavDim S Y = 0 := by
            rw [ppavDim_of_iso S hYiso]
            simp [ppavDim, ppavProdList, S.comps_triv, natListSum]
          omega
      | cons _ _ => simp
    omega
  · intro I _ S Y Ds Cs hYirr hDs hCs hiso
    rcases cancel_jacobians S Y Ds Cs hDs hCs hiso with
      ⟨Cs_rem, Cs_cancel, hperm, hrel, hYiso⟩
    have hCs_rem_irr : ∀ C ∈ Cs_rem, IsIrredPPAV S C := by
      intro C hC
      apply hCs C
      rw [listPerm_mem hperm]
      exact List.mem_append_left _ hC
    have hrem_len : Cs_rem.length = 1 := by
      have h1 : ListPerm (S.comps Y) (compsConcat S Cs_rem) :=
        ListPerm.trans hYiso (comps_ppavProdList S Cs_rem)
      have hlen := listPerm_length h1
      rw [compsConcat_length_of_irred S Cs_rem hCs_rem_irr] at hlen
      unfold IsIrredPPAV at hYirr
      omega
    have hlen_tot : Cs.length = Cs_rem.length + Cs_cancel.length := by
      have := listPerm_length hperm
      rw [List.length_append] at this
      exact this
    have hlen_eq : Ds.length = Cs_cancel.length := forall2_length_eq hrel
    refine ⟨by omega, ?_⟩
    cases Cs_rem with
    | nil => simp at hrem_len
    | cons C rest =>
        cases rest with
        | nil =>
            refine ⟨C, ?_, ?_⟩
            · rw [listPerm_mem hperm]
              exact List.mem_append_left _ (List.mem_cons_self ..)
            · unfold ppavIso at hYiso ⊢
              have h1 := ListPerm.trans hYiso (S.comps_prod C S.triv)
              rw [S.comps_triv, List.append_nil] at h1
              exact h1
        | cons _ _ => simp at hrem_len

/-! ## Part 3 Proof: Clemens–Griffiths Singularity-Locus Obstruction -/

private theorem part3_bound1 (dims : List Nat) (_ : ∀ g ∈ dims, 1 ≤ g)
    (hsum : natListSum dims = 5) : 1 ≤ jacSingLowerBound dims := by
  cases dims with
  | nil => simp [natListSum] at hsum
  | cons g rest =>
      cases rest with
      | nil =>
          simp only [natListSum, jacSingLowerBound] at hsum ⊢
          omega
      | cons g2 rest2 =>
          simp only [jacSingLowerBound]
          omega

private theorem part3_bound2 (dims : List Nat) (_ : ∀ g ∈ dims, 1 ≤ g)
    (hlen : 2 ≤ dims.length) (hsum : natListSum dims = 5) : 3 ≤ jacSingLowerBound dims := by
  cases dims with
  | nil => simp at hlen
  | cons g rest =>
      cases rest with
      | nil => simp at hlen
      | cons g2 rest2 =>
          simp only [jacSingLowerBound]
          omega

private theorem part3_proof : Part3 := by
  refine ⟨part3_bound1, part3_bound2, ?_⟩
  intro I _ S Y Ds Cs singDim hDs hCs hdim5 hsing0 hinv hbound hiso
  rcases cancel_jacobians S Y Ds Cs hDs hCs hiso with
    ⟨Cs_rem, Cs_cancel, hperm, _, hYiso⟩
  have hCs_rem_irr : ∀ C ∈ Cs_rem, IsIrredPPAV S C := by
    intro C hC
    apply hCs C
    rw [listPerm_mem hperm]
    exact List.mem_append_left _ hC
  have hsum5 : natListSum (Cs_rem.map (ppavDim S)) = 5 := by
    rw [← ppavDim_ppavProdList S Cs_rem, ← ppavDim_of_iso S hYiso, hdim5]
  have hpos : ∀ g ∈ Cs_rem.map (ppavDim S), 1 ≤ g := by
    intro g hg
    rw [List.mem_map] at hg
    rcases hg with ⟨C, hC, rfl⟩
    exact ppavDim_pos_of_irred S (hCs_rem_irr C hC)
  have hlb : 1 ≤ jacSingLowerBound (Cs_rem.map (ppavDim S)) := part3_bound1 _ hpos hsum5
  have hsb : jacSingLowerBound (Cs_rem.map (ppavDim S)) ≤ singDim (ppavProdList S Cs_rem) :=
    hbound Cs_rem hCs_rem_irr
  have hseq : singDim Y = singDim (ppavProdList S Cs_rem) := hinv Y (ppavProdList S Cs_rem) hYiso
  omega

/-! ## Part 4 Proof: Failure of Unique Irreducible Factorization in `Z[√-5]` -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    have heq : (-x) * (-x) = x * x := by ring
    omega

private theorem zsnNorm_nonneg (x : ZSqrtNeg5) : 0 ≤ zsnNorm x := by
  unfold zsnNorm
  have h1 := int_sq_nonneg x.re
  have h2 := int_sq_nonneg x.im
  have h5 : 5 * x.im * x.im = 5 * (x.im * x.im) := by ring
  omega

private theorem zsnNorm_mul (x y : ZSqrtNeg5) :
    zsnNorm (zsnMul x y) = zsnNorm x * zsnNorm y := by
  unfold zsnNorm zsnMul
  dsimp only
  ring

private theorem int_sq_ge_one_of_ne_zero {x : Int} (hx : x ≠ 0) : 1 ≤ x * x := by
  if hp : 0 < x then
    have : 0 ≤ (x - 1) * (x + 1) := Int.mul_nonneg (by omega) (by omega)
    have : x * x = (x - 1) * (x + 1) + 1 := by ring
    omega
  else
    have : 0 ≤ (-x - 1) * (-x + 1) := Int.mul_nonneg (by omega) (by omega)
    have : x * x = (-x - 1) * (-x + 1) + 1 := by ring
    omega

private theorem int_sq_ge_four_of_ge_two {x : Int} (hx : 2 ≤ x ∨ x ≤ -2) : 4 ≤ x * x := by
  rcases hx with h1 | h2
  · have : 0 ≤ (x - 2) * (x + 2) := Int.mul_nonneg (by omega) (by omega)
    have : x * x = (x - 2) * (x + 2) + 4 := by ring
    omega
  · have : 0 ≤ (-x - 2) * (-x + 2) := Int.mul_nonneg (by omega) (by omega)
    have : x * x = (-x - 2) * (-x + 2) + 4 := by ring
    omega

private theorem zsnIsUnit_iff (x : ZSqrtNeg5) : zsnIsUnit x ↔ zsnNorm x = 1 := by
  constructor
  · rintro ⟨y, hxy⟩
    have hmul := zsnNorm_mul x y
    rw [hxy] at hmul
    have h1 : zsnNorm zsnOne = 1 := rfl
    rw [h1] at hmul
    have hnx := zsnNorm_nonneg x
    have hny := zsnNorm_nonneg y
    if hx0 : zsnNorm x = 0 then
      rw [hx0] at hmul; omega
    else if hx1 : zsnNorm x = 1 then
      exact hx1
    else
      exfalso
      if hy0 : zsnNorm y = 0 then
        rw [hy0] at hmul; omega
      else
        have hge2 : 2 ≤ zsnNorm x := by omega
        have hge1 : 1 ≤ zsnNorm y := by omega
        have : 0 ≤ (zsnNorm x - 2) * zsnNorm y := Int.mul_nonneg (by omega) (by omega)
        have : zsnNorm x * zsnNorm y = 2 * zsnNorm y + (zsnNorm x - 2) * zsnNorm y := by ring
        omega
  · intro hn1
    unfold zsnNorm at hn1
    have hre := int_sq_nonneg x.re
    have him0 : x.im = 0 := by
      if h : x.im = 0 then exact h
      else
        have h1 := int_sq_ge_one_of_ne_zero h
        have h5 : 5 * x.im * x.im = 5 * (x.im * x.im) := by ring
        omega
    rw [him0] at hn1
    have hre1 : x.re = 1 ∨ x.re = -1 := by
      if hge2 : 2 ≤ x.re ∨ x.re ≤ -2 then
        have := int_sq_ge_four_of_ge_two hge2
        omega
      else
        have hcases : x.re = -1 ∨ x.re = 0 ∨ x.re = 1 := by omega
        rcases hcases with h | h | h
        · exact Or.inr h
        · rw [h] at hn1; omega
        · exact Or.inl h
    refine ⟨x, ?_⟩
    cases x
    dsimp only at him0 hre1
    subst him0
    rcases hre1 with rfl | rfl <;> rfl

private theorem zsnNorm_ne_2_3 (x : ZSqrtNeg5) : zsnNorm x ≠ 2 ∧ zsnNorm x ≠ 3 := by
  unfold zsnNorm
  have hre := int_sq_nonneg x.re
  if him : x.im = 0 then
    rw [him]
    if hge2 : 2 ≤ x.re ∨ x.re ≤ -2 then
      have := int_sq_ge_four_of_ge_two hge2
      omega
    else
      have hcases : x.re = -1 ∨ x.re = 0 ∨ x.re = 1 := by omega
      rcases hcases with h | h | h <;> (rw [h]; omega)
  else
    have h1 := int_sq_ge_one_of_ne_zero him
    have h5 : 5 * x.im * x.im = 5 * (x.im * x.im) := by ring
    omega

private theorem zsn_irred_of_norm_4_6_9 (x : ZSqrtNeg5)
    (hn : zsnNorm x = 4 ∨ zsnNorm x = 6 ∨ zsnNorm x = 9) : zsnIsIrred x := by
  refine ⟨?_, ?_⟩
  · rw [zsnIsUnit_iff]; omega
  · intro a b hab
    have hmul := zsnNorm_mul a b
    rw [hab] at hmul
    have ha_nn := zsnNorm_nonneg a
    have hb_nn := zsnNorm_nonneg b
    have ⟨ha2, ha3⟩ := zsnNorm_ne_2_3 a
    have ⟨hb2, hb3⟩ := zsnNorm_ne_2_3 b
    rw [zsnIsUnit_iff, zsnIsUnit_iff]
    if ha1 : zsnNorm a = 1 then
      exact Or.inl ha1
    else if hb1 : zsnNorm b = 1 then
      exact Or.inr hb1
    else
      exfalso
      if ha0 : zsnNorm a = 0 then
        rw [ha0] at hmul; omega
      else if hb0 : zsnNorm b = 0 then
        rw [hb0] at hmul; omega
      else
        have ha4 : 4 ≤ zsnNorm a := by omega
        have hb4 : 4 ≤ zsnNorm b := by omega
        have : 0 ≤ (zsnNorm a - 4) * (zsnNorm b - 4) := Int.mul_nonneg (by omega) (by omega)
        have : zsnNorm a * zsnNorm b =
            (zsnNorm a - 4) * (zsnNorm b - 4) + 4 * zsnNorm a + 4 * zsnNorm b - 16 := by ring
        omega

private theorem part4_proof : Part4 := by
  refine ⟨zsnNorm_mul, zsnIsUnit_iff, zsnNorm_ne_2_3, ?_⟩
  refine ⟨rfl,
    zsn_irred_of_norm_4_6_9 ⟨2, 0⟩ (Or.inl rfl),
    zsn_irred_of_norm_4_6_9 ⟨3, 0⟩ (Or.inr (Or.inr rfl)),
    zsn_irred_of_norm_4_6_9 ⟨1, 1⟩ (Or.inr (Or.inl rfl)),
    zsn_irred_of_norm_4_6_9 ⟨1, -1⟩ (Or.inr (Or.inl rfl)),
    ?_, ?_⟩
  · rintro ⟨u, hu, heq⟩
    have hnu := (zsnIsUnit_iff u).mp hu
    have hmul := zsnNorm_mul u ⟨2, 0⟩
    rw [heq, hnu] at hmul
    have h4 : zsnNorm ⟨2, 0⟩ = 4 := rfl
    have h6 : zsnNorm ⟨1, 1⟩ = 6 := rfl
    omega
  · rintro ⟨u, hu, heq⟩
    have hnu := (zsnIsUnit_iff u).mp hu
    have hmul := zsnNorm_mul u ⟨2, 0⟩
    rw [heq, hnu] at hmul
    have h4 : zsnNorm ⟨2, 0⟩ = 4 := rfl
    have h6 : zsnNorm ⟨1, -1⟩ = 6 := rfl
    omega

end OMA.S_mo_373896

theorem OMA.solution : type_of% @OMA.S_mo_373896.main :=
  ⟨OMA.S_mo_373896.part1_proof, OMA.S_mo_373896.part2_proof,
   OMA.S_mo_373896.part3_proof, OMA.S_mo_373896.part4_proof⟩
