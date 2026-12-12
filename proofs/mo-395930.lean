import OMAStatements.S_mo_395930

namespace OMA.P_mo_395930

open OMA.S_mo_395930

/-! ### Section 1: Basic Type Rank, Spine, and `appList` Utilities -/

private theorem mkArr_spine_and_rank :
    ∀ σ : Ty, Ty.mkArr σ.spine .base = σ ∧ ∀ τ ∈ σ.spine, τ.rank < σ.rank
  | .base => ⟨rfl, fun _ h => nomatch h⟩
  | .arr A B => by
      obtain ⟨hmk, hrk⟩ := mkArr_spine_and_rank B
      refine ⟨congrArg (Ty.arr A) hmk, ?_⟩
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
      · exact Nat.lt_trans (hrk τ hmem) (Nat.lt_succ_of_le (Nat.le_max_right _ _))

private theorem rank_lt_mkArr :
    ∀ (As : List Ty) (τ : Ty) (A : Ty), A ∈ As → A.rank < (Ty.mkArr As τ).rank
  | [], _, _, h => nomatch h
  | B :: Bs, τ, A, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
      · exact Nat.lt_trans (rank_lt_mkArr Bs τ A hmem) (Nat.lt_succ_of_le (Nat.le_max_right _ _))

private theorem appList_append (t : Term) :
    ∀ (us vs : List Term), appList t (us ++ vs) = appList (appList t us) vs
  | [], _ => rfl
  | u :: us, vs => appList_append (.app t u) us vs

private theorem appList_snoc (t : Term) (us : List Term) (u : Term) :
    appList t (us ++ [u]) = .app (appList t us) u := by
  rw [appList_append]; rfl

private theorem list_reverse_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ (xs : List α) (x : α), P xs → P (xs ++ [x])) :
    ∀ l : List α, P l := by
  have hrev : ∀ r : List α, P r.reverse := by
    intro r
    induction r with
    | nil => exact hnil
    | cons x xs ih =>
        rw [List.reverse_cons]
        exact hsnoc xs.reverse x ih
  intro l
  have h := hrev l.reverse
  rwa [List.reverse_reverse] at h

private def termSize : Term → Nat
  | .var _ => 1
  | .lam t => termSize t + 1
  | .app t u => termSize t + termSize u + 1

private theorem termSize_pos (t : Term) : 0 < termSize t := by
  cases t <;> simp [termSize]

private theorem termSize_lam (t : Term) : termSize t < termSize (.lam t) := by
  simp [termSize]

private theorem termSize_app_left (t u : Term) : termSize t < termSize (.app t u) := by
  have hu : 0 < termSize u := termSize_pos u
  simp only [termSize]
  omega

private theorem termSize_app_right (t u : Term) : termSize u < termSize (.app t u) := by
  have ht : 0 < termSize t := termSize_pos t
  simp only [termSize]
  omega

private theorem termSize_appList_head (t : Term) :
    ∀ (us : List Term), termSize t ≤ termSize (appList t us)
  | [] => Nat.le_refl _
  | u :: us =>
      Nat.le_trans (Nat.le_of_lt (termSize_app_left t u)) (termSize_appList_head (.app t u) us)

private theorem termSize_appList_arg (t : Term) :
    ∀ (us : List Term) (u : Term), u ∈ us → termSize u < termSize (appList t us)
  | [], _, h => nomatch h
  | v :: vs, u, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Nat.lt_of_lt_of_le (termSize_app_right t u) (termSize_appList_head (.app t u) vs)
      · exact termSize_appList_arg (.app t v) vs u hmem

private theorem term_decomp (t : Term) :
    (∃ n us, t = appList (.var n) us) ∨
    (∃ b, t = .lam b) ∨
    (∃ b r us, t = appList (.app (.lam b) r) us) := by
  induction t with
  | var n => exact Or.inl ⟨n, [], rfl⟩
  | lam b _ => exact Or.inr (Or.inl ⟨b, rfl⟩)
  | app t₁ t₂ ih₁ _ =>
      rcases ih₁ with ⟨n, us, rfl⟩ | ⟨b, rfl⟩ | ⟨b, r, us, rfl⟩
      · exact Or.inl ⟨n, us ++ [t₂], (appList_snoc (.var n) us t₂).symm⟩
      · exact Or.inr (Or.inr ⟨b, t₂, [], rfl⟩)
      · exact Or.inr (Or.inr ⟨b, r, us ++ [t₂], (appList_snoc (.app (.lam b) r) us t₂).symm⟩)

/-! ### Section 2: De Bruijn `lift` and `subst` Algebraic Lemmas -/

private theorem lift_lift_comm (c₁ d₁ c₂ d₂ : Nat) (h : c₁ ≤ c₂) :
    ∀ t : Term, lift c₁ d₁ (lift c₂ d₂ t) = lift (c₂ + d₁) d₂ (lift c₁ d₁ t)
  | .var n => by
      simp only [lift]
      if h1 : n < c₂ then
        if h2 : n < c₁ then
          have h3 : n < c₂ + d₁ := Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
          simp [h1, h2, h3, lift]
        else
          have h3 : n + d₁ < c₂ + d₁ := Nat.add_lt_add_right h1 d₁
          simp [h1, h2, h3, lift]
      else
        have h2 : ¬ (n < c₁) := fun hc => h1 (Nat.lt_of_lt_of_le hc h)
        have h3 : ¬ (n + d₂ < c₁) := fun hc => h2 (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
        have h4 : ¬ (n + d₁ < c₂ + d₁) := fun hc => h1 (Nat.lt_of_add_lt_add_right hc)
        simp only [h1, h2, h3, h4, ↓reduceIte, lift]
        congr 1; omega
  | .lam t => by
      simp only [lift]
      congr 1
      have ih := lift_lift_comm (c₁ + 1) d₁ (c₂ + 1) d₂ (Nat.add_le_add_right h 1) t
      have heq : c₂ + 1 + d₁ = c₂ + d₁ + 1 := by omega
      rw [heq] at ih
      exact ih
  | .app t u => by
      simp only [lift]
      rw [lift_lift_comm c₁ d₁ c₂ d₂ h t, lift_lift_comm c₁ d₁ c₂ d₂ h u]

private theorem lift_subst_ge (c d k : Nat) (h : k ≤ c) (r : Term) :
    ∀ t : Term, lift c d (subst k r t) = subst k (lift c d r) (lift (c + 1) d t)
  | .var n => by
      simp only [subst, lift]
      if h1 : n < k then
        have h2 : n < c + 1 := by omega
        have h3 : n < c := by omega
        simp [h1, h2, h3, lift, subst]
      else if h2 : n = k then
        subst h2
        have h3 : n < c + 1 := by omega
        simp [h3, subst]
      else if h3 : n < c + 1 then
        have h4 : n - 1 < c := by omega
        simp [h1, h2, h3, h4, lift, subst]
      else
        have h4 : ¬ (n - 1 < c) := by omega
        have h5 : ¬ (n + d < k) := by omega
        have h6 : n + d ≠ k := by omega
        simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, lift, subst]
        congr 1; omega
  | .lam t => by
      simp only [subst, lift]
      congr 1
      have ih := lift_subst_ge (c + 1) d (k + 1) (Nat.add_le_add_right h 1) (lift 0 1 r) t
      have hcomm := lift_lift_comm 0 1 c d (Nat.zero_le c) r
      rw [← hcomm] at ih
      exact ih
  | .app t u => by
      simp only [subst, lift]
      rw [lift_subst_ge c d k h r t, lift_subst_ge c d k h r u]

private theorem lift_subst_lt (c d k : Nat) (h : c ≤ k) (r : Term) :
    ∀ t : Term, lift c d (subst k r t) = subst (k + d) (lift c d r) (lift c d t)
  | .var n => by
      simp only [subst, lift]
      if h1 : n < c then
        have h2 : n < k := by omega
        have h3 : n < k + d := by omega
        simp [h1, h2, h3, lift, subst]
      else if h2 : n < k then
        have h3 : n + d < k + d := by omega
        simp [h1, h2, h3, lift, subst]
      else if h3 : n = k then
        subst h3
        have h4 : ¬ (n + d < n + d) := Nat.lt_irrefl _
        simp [h1, h4, subst]
      else
        have h4 : ¬ (n - 1 < c) := by omega
        have h5 : ¬ (n + d < k + d) := by omega
        have h6 : n + d ≠ k + d := by omega
        simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, lift, subst]
        congr 1; omega
  | .lam t => by
      simp only [subst, lift]
      congr 1
      have ih := lift_subst_lt (c + 1) d (k + 1) (Nat.add_le_add_right h 1) (lift 0 1 r) t
      have hcomm := lift_lift_comm 0 1 c d (Nat.zero_le c) r
      have heq : k + 1 + d = k + d + 1 := by omega
      rw [← hcomm, heq] at ih
      exact ih
  | .app t u => by
      simp only [subst, lift]
      rw [lift_subst_lt c d k h r t, lift_subst_lt c d k h r u]

private theorem subst_lift_cancel (k : Nat) (r : Term) :
    ∀ t : Term, subst k r (lift k 1 t) = t
  | .var n => by
      simp only [lift]
      if h : n < k then
        simp [h, subst]
      else
        have h1 : ¬ (n + 1 < k) := by omega
        have h2 : n + 1 ≠ k := by omega
        simp [h, h1, h2, subst]
  | .lam t => by
      simp only [lift, subst]
      congr 1
      exact subst_lift_cancel (k + 1) (lift 0 1 r) t
  | .app t u => by
      simp only [lift, subst]
      rw [subst_lift_cancel k r t, subst_lift_cancel k r u]

private theorem subst_subst_comm (j k : Nat) (h : j ≤ k) (u r : Term) :
    ∀ t : Term, subst k r (subst j u t) = subst j (subst k r u) (subst (k + 1) (lift j 1 r) t)
  | .var n => by
      simp only [subst]
      if h1 : n < j then
        have h2 : n < k := by omega
        have h3 : n < k + 1 := by omega
        simp [h1, h2, h3, subst]
      else if h2 : n = j then
        subst h2
        have h3 : n < k + 1 := by omega
        simp [h1, h3, subst]
      else if h3 : n < k + 1 then
        have h4 : n - 1 < k := by omega
        simp [h1, h2, h3, h4, subst]
      else if h4 : n = k + 1 then
        subst h4
        have h5 : ¬ (k < k) := Nat.lt_irrefl _
        have h6 : ¬ (k + 1 < k + 1) := Nat.lt_irrefl _
        simp only [h1, h2, h5, h6, Nat.add_sub_cancel, ↓reduceIte, subst]
        exact (subst_lift_cancel j (subst k r u) r).symm
      else
        have h5 : ¬ (n - 1 < k) := by omega
        have h6 : n - 1 ≠ k := by omega
        have h7 : ¬ (n - 1 < j) := by omega
        have h8 : n - 1 ≠ j := by omega
        simp [h1, h2, h3, h4, h5, h6, h7, h8, subst]
  | .lam t => by
      simp only [subst]
      congr 1
      have ih := subst_subst_comm (j + 1) (k + 1) (Nat.add_le_add_right h 1)
        (lift 0 1 u) (lift 0 1 r) t
      have h1 := lift_subst_lt 0 1 k (Nat.zero_le k) r u
      have h2 := lift_lift_comm 0 1 j 1 (Nat.zero_le j) r
      rw [← h1, ← h2] at ih
      exact ih
  | .app t₁ t₂ => by
      simp only [subst]
      rw [subst_subst_comm j k h u r t₁, subst_subst_comm j k h u r t₂]

private theorem lift_appList (c d : Nat) (t : Term) :
    ∀ us : List Term, lift c d (appList t us) = appList (lift c d t) (us.map (lift c d))
  | [] => rfl
  | u :: us => lift_appList c d (.app t u) us

private theorem subst_appList (k : Nat) (r t : Term) :
    ∀ us : List Term, subst k r (appList t us) = appList (subst k r t) (us.map (subst k r))
  | [] => rfl
  | u :: us => subst_appList k r (.app t u) us

/-! ### Section 3: Part 1 — Equivalence of `IN` and `SN` -/

private inductive SubtermEq : Term → Term → Prop where
  | refl (t : Term) : SubtermEq t t
  | lam {s t : Term} : SubtermEq s t → SubtermEq s (.lam t)
  | appL {s t u : Term} : SubtermEq s t → SubtermEq s (.app t u)
  | appR {s t u : Term} : SubtermEq s u → SubtermEq s (.app t u)

private theorem subtermEq_trans {a b c : Term} (hab : SubtermEq a b) (hbc : SubtermEq b c) :
    SubtermEq a c := by
  induction hbc with
  | refl => exact hab
  | lam _ ih => exact .lam ih
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

private theorem subtermEq_appList_head (t : Term) :
    ∀ us : List Term, SubtermEq t (appList t us)
  | [] => .refl t
  | u :: us => subtermEq_trans (.appL (.refl t)) (subtermEq_appList_head (.app t u) us)

private theorem subtermEq_appList_arg (t : Term) :
    ∀ (us : List Term) (u : Term), u ∈ us → SubtermEq u (appList t us)
  | [], _, h => nomatch h
  | v :: vs, u, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact subtermEq_trans (.appR (.refl u)) (subtermEq_appList_head (.app t u) vs)
      · exact subtermEq_appList_arg (.app t v) vs u hmem

private theorem subtermEq_step {s s' t : Term} (hsub : SubtermEq s t) (hstep : BetaStep s s') :
    ∃ t', BetaStep t t' ∧ SubtermEq s' t' := by
  induction hsub with
  | refl => exact ⟨s', hstep, .refl s'⟩
  | lam _ ih =>
      obtain ⟨t', hst, hsu⟩ := ih
      exact ⟨.lam t', .lam hst, .lam hsu⟩
  | appL _ ih =>
      obtain ⟨t', hst, hsu⟩ := ih
      exact ⟨.app t' _, .appL hst, .appL hsu⟩
  | appR _ ih =>
      obtain ⟨t', hst, hsu⟩ := ih
      exact ⟨.app _ t', .appR hst, .appR hsu⟩

private theorem betaStep_appList_left {t t' : Term} (h : BetaStep t t') :
    ∀ us : List Term, BetaStep (appList t us) (appList t' us)
  | [] => h
  | _ :: us => betaStep_appList_left (.appL h) us

private theorem sn_to_in_sub (t : Term) (hsn : SN t) :
    ∀ s : Term, SubtermEq s t → IN s := by
  induction hsn with
  | intro t _ ih =>
      intro s hsub
      suffices hmain : ∀ n : Nat, ∀ s : Term, termSize s ≤ n → SubtermEq s t → IN s from
        hmain (termSize s) s (Nat.le_refl _) hsub
      intro n
      induction n with
      | zero =>
          intro s hle _
          exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le (termSize_pos s) hle))
      | succ m ihm =>
          intro s hle hs
          rcases term_decomp s with ⟨k, us, rfl⟩ | ⟨b, rfl⟩ | ⟨b, r, us, rfl⟩
          · refine IN.var k us ?_
            intro u hu
            have hlt := termSize_appList_arg (.var k) us u hu
            have hsu := subtermEq_trans (subtermEq_appList_arg (.var k) us u hu) hs
            exact ihm u (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hle)) hsu
          · refine IN.lam ?_
            have hlt := termSize_lam b
            have hsb := subtermEq_trans (.lam (.refl b)) hs
            exact ihm b (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hle)) hsb
          · have hstep : BetaStep (appList (.app (.lam b) r) us) (appList (subst 0 r b) us) :=
              betaStep_appList_left (.beta b r) us
            obtain ⟨t', ht', hs'⟩ := subtermEq_step hs hstep
            have hin_red : IN (appList (subst 0 r b) us) := ih t' ht' _ hs'
            have hlt_r : termSize r < termSize (appList (.app (.lam b) r) us) :=
              Nat.lt_of_lt_of_le (termSize_app_right (.lam b) r)
                (termSize_appList_head (.app (.lam b) r) us)
            have hsr : SubtermEq r t :=
              subtermEq_trans
                (subtermEq_trans (.appR (.refl r)) (subtermEq_appList_head (.app (.lam b) r) us))
                hs
            have hin_r : IN r := ihm r (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt_r hle)) hsr
            exact IN.beta hin_red hin_r

private theorem sn_to_in (t : Term) (h : SN t) : IN t :=
  sn_to_in_sub t h t (.refl t)

private inductive ListStep (R : Term → Term → Prop) : List Term → List Term → Prop where
  | head {u u' : Term} {us : List Term} : R u u' → ListStep R (u :: us) (u' :: us)
  | tail {u : Term} {us us' : List Term} : ListStep R us us' → ListStep R (u :: us) (u :: us')

private def SNList (us : List Term) : Prop :=
  Acc (fun us' us => ListStep BetaStep us us') us

private theorem snList_nil : SNList [] :=
  Acc.intro [] (fun _ h => nomatch h)

private theorem snList_cons {u : Term} {us : List Term} (hu : SN u) (hus : SNList us) :
    SNList (u :: us) := by
  induction hu generalizing us with
  | intro u _ ihu =>
      induction hus with
      | intro us hus_acc ihus =>
          refine Acc.intro (u :: us) ?_
          intro vs hvs
          cases hvs with
          | head hstep => exact ihu _ hstep (Acc.intro us hus_acc)
          | tail hstep => exact ihus _ hstep

private theorem snList_of_forall_sn : ∀ us : List Term, (∀ u ∈ us, SN u) → SNList us
  | [], _ => snList_nil
  | u :: us, h =>
      snList_cons (h u (List.mem_cons_self ..))
        (snList_of_forall_sn us (fun v hv => h v (List.mem_cons_of_mem _ hv)))

private theorem betaStep_appList_arg (t : Term) :
    ∀ {us us' : List Term}, ListStep BetaStep us us' →
      BetaStep (appList t us) (appList t us')
  | _, _, .head hstep => betaStep_appList_left (.appR hstep) _
  | _, _, .tail hstep => betaStep_appList_arg (.app t _) hstep

private theorem appList_var_ne_lam (m : Nat) :
    ∀ (xs : List Term) (b : Term), appList (.var m) xs ≠ .lam b :=
  list_reverse_ind (P := fun xs => ∀ b, appList (.var m) xs ≠ .lam b)
    (fun _ h => by cases h)
    (fun ys y _ b h => by rw [appList_snoc] at h; cases h)

private theorem betaStep_appList_var_inv (n : Nat) :
    ∀ (us : List Term) (w : Term), BetaStep (appList (.var n) us) w →
      ∃ us', w = appList (.var n) us' ∧ ListStep BetaStep us us' := by
  refine list_reverse_ind ?_ ?_
  · intro w hw
    cases hw
  · intro vs u ih w hw
    rw [appList_snoc] at hw
    generalize hlhs : appList (.var n) vs = lhs at hw
    cases hw with
    | beta b _ =>
        exact False.elim (appList_var_ne_lam n vs b hlhs)
    | appL hleft =>
        subst hlhs
        obtain ⟨vs', rfl, hstep⟩ := ih _ hleft
        refine ⟨vs' ++ [u], (appList_snoc (.var n) vs' u).symm, ?_⟩
        have hsnoc : ∀ {a b : List Term}, ListStep BetaStep a b →
            ListStep BetaStep (a ++ [u]) (b ++ [u]) := by
          intro a b hab
          induction hab with
          | head h1 => exact .head h1
          | tail _ ih2 => exact .tail ih2
        exact hsnoc hstep
    | appR hright =>
        subst hlhs
        rename_i u'
        refine ⟨vs ++ [u'], (appList_snoc (.var n) vs u').symm, ?_⟩
        have hlast : ∀ xs : List Term, ListStep BetaStep (xs ++ [u]) (xs ++ [u']) := by
          intro xs
          induction xs with
          | nil => exact .head hright
          | cons _ _ ihx => exact .tail ihx
        exact hlast vs

private theorem sn_appList_var (n : Nat) (us : List Term) (hus : SNList us) :
    SN (appList (.var n) us) := by
  induction hus with
  | intro us _ ih =>
      refine Acc.intro _ ?_
      intro w hw
      obtain ⟨us', rfl, hstep⟩ := betaStep_appList_var_inv n us w hw
      exact ih us' hstep

private theorem sn_lam {t : Term} (ht : SN t) : SN (.lam t) := by
  induction ht with
  | intro t _ ih =>
      refine Acc.intro _ ?_
      intro w hw
      cases hw with
      | lam hstep => exact ih _ hstep

private theorem sn_appL_inv {t u : Term} (h : SN (.app t u)) : SN t := by
  have hgen : ∀ a : Term, SN a → ∀ t u, a = .app t u → SN t := by
    intro a ha
    induction ha with
    | intro a _ ih =>
        intro t u heq
        subst heq
        refine Acc.intro t ?_
        intro t' ht'
        exact ih (.app t' u) (.appL ht') t' u rfl
  exact hgen (.app t u) h t u rfl

private theorem sn_appR_inv {t u : Term} (h : SN (.app t u)) : SN u := by
  have hgen : ∀ a : Term, SN a → ∀ t u, a = .app t u → SN u := by
    intro a ha
    induction ha with
    | intro a _ ih =>
        intro t u heq
        subst heq
        refine Acc.intro u ?_
        intro u' hu'
        exact ih (.app t u') (.appR hu') t u' rfl
  exact hgen (.app t u) h t u rfl

private theorem sn_appList_head {t : Term} :
    ∀ (us : List Term), SN (appList t us) → SN t
  | [], h => h
  | _ :: us, h => sn_appL_inv (sn_appList_head us h)

private theorem sn_appList_args :
    ∀ (t : Term) (us : List Term), SN (appList t us) → ∀ u ∈ us, SN u
  | _, [], _, _, h => nomatch h
  | t, v :: vs, h, u, hu => by
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact sn_appR_inv (sn_appList_head vs h)
      · exact sn_appList_args (.app t v) vs h u hmem

private theorem betaStep_lift (c d : Nat) {t t' : Term} (h : BetaStep t t') :
    BetaStep (lift c d t) (lift c d t') := by
  induction h generalizing c with
  | beta t r =>
      simp only [lift]
      rw [lift_subst_ge c d 0 (Nat.zero_le c) r t]
      exact .beta _ _
  | lam _ ih => exact .lam (ih (c + 1))
  | appL _ ih => exact .appL (ih c)
  | appR _ ih => exact .appR (ih c)

private theorem betaStep_subst (k : Nat) (r : Term) {t t' : Term} (h : BetaStep t t') :
    BetaStep (subst k r t) (subst k r t') := by
  induction h generalizing k r with
  | beta t u =>
      simp only [subst]
      rw [subst_subst_comm 0 k (Nat.zero_le k) u r t]
      exact .beta _ _
  | lam _ ih => exact .lam (ih (k + 1) (lift 0 1 r))
  | appL _ ih => exact .appL (ih k r)
  | appR _ ih => exact .appR (ih k r)

private theorem sn_of_sn_subst (k : Nat) (r : Term) {t : Term} (h : SN (subst k r t)) : SN t := by
  have hgen : ∀ a : Term, SN a → ∀ t, a = subst k r t → SN t := by
    intro a ha
    induction ha with
    | intro a _ ih =>
        intro t heq
        subst heq
        refine Acc.intro t ?_
        intro t' ht'
        exact ih (subst k r t') (betaStep_subst k r ht') t' rfl
  exact hgen (subst k r t) h t rfl

private theorem betaStar_trans {a b c : Term} (h1 : BetaStar a b) (h2 : BetaStar b c) :
    BetaStar a c := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

private theorem betaStar_lam {t t' : Term} (h : BetaStar t t') :
    BetaStar (.lam t) (.lam t') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.lam hs) ih

private theorem betaStar_appL {t t' : Term} (u : Term) (h : BetaStar t t') :
    BetaStar (.app t u) (.app t' u) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.appL hs) ih

private theorem betaStar_appR (t : Term) {u u' : Term} (h : BetaStar u u') :
    BetaStar (.app t u) (.app t u') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.appR hs) ih

private theorem betaStar_appList_left {t t' : Term} (h : BetaStar t t') :
    ∀ us : List Term, BetaStar (appList t us) (appList t' us)
  | [] => h
  | u :: us => betaStar_appList_left (betaStar_appL u h) us

private theorem betaStar_subst_arg (k : Nat) {r r' : Term} (hr : BetaStep r r') :
    ∀ t : Term, BetaStar (subst k r t) (subst k r' t)
  | .var n => by
      simp only [subst]
      split
      · exact .refl _
      · split
        · exact .step hr (.refl _)
        · exact .refl _
  | .lam t => by
      simp only [subst]
      exact betaStar_lam (betaStar_subst_arg (k + 1) (betaStep_lift 0 1 hr) t)
  | .app t u => by
      simp only [subst]
      exact betaStar_trans (betaStar_appL _ (betaStar_subst_arg k hr t))
        (betaStar_appR _ (betaStar_subst_arg k hr u))

private theorem sn_of_betaStar {t t' : Term} (hsn : SN t) (hstar : BetaStar t t') : SN t' := by
  induction hstar with
  | refl _ => exact hsn
  | step hs _ ih => exact ih (Acc.inv hsn hs)

private theorem appList_app_ne_lam (a r : Term) :
    ∀ (xs : List Term) (b : Term), appList (.app a r) xs ≠ .lam b :=
  list_reverse_ind (P := fun xs => ∀ b, appList (.app a r) xs ≠ .lam b)
    (fun _ h => by cases h)
    (fun ys y _ b h => by rw [appList_snoc] at h; cases h)

private theorem betaStep_appList_beta_inv (t r : Term) :
    ∀ (us : List Term) (w : Term), BetaStep (appList (.app (.lam t) r) us) w →
      w = appList (subst 0 r t) us ∨
      (∃ t', BetaStep t t' ∧ w = appList (.app (.lam t') r) us) ∨
      (∃ r', BetaStep r r' ∧ w = appList (.app (.lam t) r') us) ∨
      (∃ us', ListStep BetaStep us us' ∧ w = appList (.app (.lam t) r) us') := by
  refine list_reverse_ind ?_ ?_
  · intro w hw
    cases hw with
    | beta => exact Or.inl rfl
    | appL h1 =>
        cases h1 with
        | lam ht' => exact Or.inr (Or.inl ⟨_, ht', rfl⟩)
    | appR hr' => exact Or.inr (Or.inr (Or.inl ⟨_, hr', rfl⟩))
  · intro vs u ih w hw
    rw [appList_snoc] at hw
    generalize hlhs : appList (.app (.lam t) r) vs = lhs at hw
    cases hw with
    | beta b _ =>
        exact False.elim (appList_app_ne_lam (.lam t) r vs b hlhs)
    | appL hleft =>
        subst hlhs
        rcases ih _ hleft with rfl | ⟨t', ht', rfl⟩ | ⟨r', hr', rfl⟩ | ⟨vs', hvs', rfl⟩
        · exact Or.inl (appList_snoc _ vs u).symm
        · exact Or.inr (Or.inl ⟨t', ht', (appList_snoc _ vs u).symm⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨r', hr', (appList_snoc _ vs u).symm⟩))
        · refine Or.inr (Or.inr (Or.inr ⟨vs' ++ [u], ?_, (appList_snoc _ vs' u).symm⟩))
          have hsnoc : ∀ {a b : List Term}, ListStep BetaStep a b →
              ListStep BetaStep (a ++ [u]) (b ++ [u]) := by
            intro a b hab
            induction hab with
            | head h1 => exact .head h1
            | tail _ ih2 => exact .tail ih2
          exact hsnoc hvs'
    | appR hright =>
        subst hlhs
        rename_i u'
        refine Or.inr (Or.inr (Or.inr ⟨vs ++ [u'], ?_, (appList_snoc _ vs u').symm⟩))
        have hlast : ∀ xs : List Term, ListStep BetaStep (xs ++ [u]) (xs ++ [u']) := by
          intro xs
          induction xs with
          | nil => exact .head hright
          | cons _ _ ihx => exact .tail ihx
        exact hlast vs

private theorem sn_head_beta {t r : Term} {us : List Term}
    (ht : SN t) (hr : SN r) (hus : SNList us) :
    SN (appList (subst 0 r t) us) → SN (appList (.app (.lam t) r) us) := by
  induction ht generalizing r us with
  | intro t _ iht =>
      induction hr generalizing us with
      | intro r hr_acc ihr =>
          induction hus with
          | intro us hus_acc ihus =>
              intro hred
              refine Acc.intro _ ?_
              intro w hw
              rcases betaStep_appList_beta_inv t r us w hw with
                rfl | ⟨t', ht', rfl⟩ | ⟨r', hr', rfl⟩ | ⟨us', hus', rfl⟩
              · exact hred
              · have hred' : SN (appList (subst 0 r t') us) :=
                  Acc.inv hred (betaStep_appList_left (betaStep_subst 0 r ht') us)
                exact iht t' ht' (Acc.intro r hr_acc) (Acc.intro us hus_acc) hred'
              · have hred' : SN (appList (subst 0 r' t) us) :=
                  sn_of_betaStar hred (betaStar_appList_left (betaStar_subst_arg 0 hr' t) us)
                exact ihr r' hr' (Acc.intro us hus_acc) hred'
              · have hred' : SN (appList (subst 0 r t) us') :=
                  Acc.inv hred (betaStep_appList_arg (subst 0 r t) hus')
                exact ihus us' hus' hred'

private theorem in_to_sn {t : Term} (h : IN t) : SN t := by
  induction h with
  | var n us _ ih => exact sn_appList_var n us (snList_of_forall_sn us ih)
  | lam _ ih => exact sn_lam ih
  | beta _ _ ih_red ih_r =>
      have ht : SN _ := sn_of_sn_subst 0 _ (sn_appList_head _ ih_red)
      have hus : SNList _ := snList_of_forall_sn _ (sn_appList_args _ _ ih_red)
      exact sn_head_beta ht ih_r hus ih_red

private theorem in_iff_sn (t : Term) : IN t ↔ SN t :=
  ⟨in_to_sn, sn_to_in t⟩

/-! ### Section 4: Part 2 — Typing Lemmas and Loader's Combinatorial SN Proof -/

private theorem getElem?_append_left {α : Type} (l₁ l₂ : List α) (n : Nat) (h : n < l₁.length) :
    (l₁ ++ l₂)[n]? = l₁[n]? := by
  rw [List.getElem?_append_left h]

private theorem getElem?_append_right {α : Type} (l₁ l₂ : List α) (n : Nat) (h : l₁.length ≤ n) :
    (l₁ ++ l₂)[n]? = l₂[n - l₁.length]? := by
  rw [List.getElem?_append_right h]

private theorem hasType_lift {Γ₁ Γ₂ Δ : List Ty} {t : Term} {σ : Ty}
    (ht : HasType (Γ₁ ++ Γ₂) t σ) :
    HasType (Γ₁ ++ Δ ++ Γ₂) (lift Γ₁.length Δ.length t) σ := by
  generalize hΓ : Γ₁ ++ Γ₂ = Γ at ht
  induction ht generalizing Γ₁ with
  | @var _ n τ hget =>
      subst hΓ
      simp only [lift]
      if hlt : n < Γ₁.length then
        simp only [hlt, ↓reduceIte]
        apply HasType.var
        rw [List.append_assoc, getElem?_append_left _ _ _ hlt]
        rw [getElem?_append_left _ _ _ hlt] at hget
        exact hget
      else
        simp only [hlt, ↓reduceIte]
        have hle : Γ₁.length ≤ n := Nat.le_of_not_lt hlt
        apply HasType.var
        rw [getElem?_append_right _ _ _ hle] at hget
        have hle2 : (Γ₁ ++ Δ).length ≤ n + Δ.length := by simp; omega
        rw [getElem?_append_right (Γ₁ ++ Δ) Γ₂ (n + Δ.length) hle2]
        have hsub : n + Δ.length - (Γ₁ ++ Δ).length = n - Γ₁.length := by simp; omega
        rw [hsub]
        exact hget
  | @lam _ _ A _ _ ih =>
      subst hΓ
      simp only [lift]
      apply HasType.lam
      exact ih (Γ₁ := A :: Γ₁) rfl
  | app _ _ ih1 ih2 =>
      subst hΓ
      exact .app (ih1 rfl) (ih2 rfl)

private theorem hasType_subst {Γ₁ Γ₂ : List Ty} {t r : Term} {σ τ : Ty}
    (ht : HasType (Γ₁ ++ σ :: Γ₂) t τ) (hr : HasType (Γ₁ ++ Γ₂) r σ) :
    HasType (Γ₁ ++ Γ₂) (subst Γ₁.length r t) τ := by
  generalize hΓ : Γ₁ ++ σ :: Γ₂ = Γ at ht
  induction ht generalizing Γ₁ r with
  | @var _ n τ' hget =>
      subst hΓ
      simp only [subst]
      if hlt : n < Γ₁.length then
        simp only [hlt, ↓reduceIte]
        apply HasType.var
        rw [getElem?_append_left _ _ _ hlt] at hget ⊢
        exact hget
      else if heq : n = Γ₁.length then
        subst heq
        simp only [hlt, ↓reduceIte]
        rw [getElem?_append_right _ _ _ (Nat.le_refl _), Nat.sub_self] at hget
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        exact hr
      else
        simp only [hlt, heq, ↓reduceIte]
        have hgt : Γ₁.length < n := by omega
        apply HasType.var
        rw [getElem?_append_right _ _ _ (Nat.le_of_lt hgt)] at hget
        have hsub : n - Γ₁.length = (n - 1 - Γ₁.length) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ] at hget
        rw [getElem?_append_right _ _ _ (by omega)]
        exact hget
  | @lam _ _ A _ _ ih =>
      subst hΓ
      simp only [subst]
      apply HasType.lam
      have hr' : HasType (A :: (Γ₁ ++ Γ₂)) (lift 0 1 r) σ :=
        hasType_lift (Γ₁ := []) (Δ := [A]) hr
      exact ih (Γ₁ := A :: Γ₁) hr' rfl
  | app _ _ ih1 ih2 =>
      subst hΓ
      exact .app (ih1 hr rfl) (ih2 hr rfl)

private theorem subject_reduction {Γ : List Ty} {t t' : Term} {σ : Ty}
    (ht : HasType Γ t σ) (hstep : BetaStep t t') : HasType Γ t' σ := by
  induction hstep generalizing Γ σ with
  | beta b r =>
      cases ht with
      | app hlam hr =>
          cases hlam with
          | lam hb => exact hasType_subst (Γ₁ := []) hb hr
  | lam _ ih =>
      cases ht with
      | lam hb => exact .lam (ih hb)
  | appL _ ih =>
      cases ht with
      | app h1 h2 => exact .app (ih h1) h2
  | appR _ ih =>
      cases ht with
      | app h1 h2 => exact .app h1 (ih h2)

private theorem in_lift (c d : Nat) {t : Term} (h : IN t) : IN (lift c d t) := by
  induction h generalizing c with
  | var n us _ ih =>
      rw [lift_appList]
      simp only [lift]
      split
      · refine IN.var n _ ?_
        intro u hu
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
        exact ih v hv c
      · refine IN.var (n + d) _ ?_
        intro u hu
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
        exact ih v hv c
  | lam _ ih =>
      simp only [lift]
      exact IN.lam (ih (c + 1))
  | beta _ _ ih1 ih2 =>
      rw [lift_appList]
      simp only [lift]
      refine IN.beta ?_ (ih2 c)
      have h1 := ih1 c
      rw [lift_appList, lift_subst_ge c d 0 (Nat.zero_le c)] at h1
      exact h1

private inductive HasTypes (Γ : List Ty) : List Term → List Ty → Prop where
  | nil : HasTypes Γ [] []
  | cons {u : Term} {A : Ty} {us : List Term} {As : List Ty} :
      HasType Γ u A → HasTypes Γ us As → HasTypes Γ (u :: us) (A :: As)

private theorem hasType_appList_inv {Γ : List Ty} {t : Term} {τ : Ty} :
    ∀ (us : List Term), HasType Γ (appList t us) τ →
      ∃ As : List Ty, HasType Γ t (Ty.mkArr As τ) ∧ HasTypes Γ us As
  | [], h => ⟨[], h, .nil⟩
  | u :: us, h => by
      obtain ⟨Bs, happ, hfor⟩ := hasType_appList_inv us h
      cases happ with
      | app ht hu => exact ⟨_ :: Bs, ht, .cons hu hfor⟩

private theorem isSubstitutive_imp_isApplicative (σ : Ty) (hSub : IsSubstitutive σ) :
    IsApplicative σ := by
  intro Γ τ t r ht hr hin_t hin_r
  induction hin_t generalizing τ with
  | var n us hus _ =>
      rw [← appList_snoc]
      refine IN.var n (us ++ [r]) ?_
      intro u hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact hus u h1
      · rcases List.mem_singleton.mp h2 with rfl
        exact hin_r
  | lam hin_b _ =>
      cases ht with
      | lam hb =>
          have hsub : IN (subst 0 r _) := hSub [] Γ τ _ r hb hr hin_b hin_r
          exact IN.beta (us := []) hsub hin_r
  | @beta b u us _ hin_u ih_red _ =>
      rw [← appList_snoc]
      refine IN.beta ?_ hin_u
      rw [appList_snoc]
      have hstep : BetaStep (appList (.app (.lam b) u) us) (appList (subst 0 u b) us) :=
        betaStep_appList_left (.beta b u) us
      have ht_red : HasType Γ (appList (subst 0 u b) us) (.arr σ τ) :=
        subject_reduction ht hstep
      exact ih_red τ ht_red

private theorem hasTypes_subst {Γ₁ Γ₂ : List Ty} {r : Term} {σ : Ty}
    (hr : HasType (Γ₁ ++ Γ₂) r σ) {us : List Term} {As : List Ty}
    (hfor : HasTypes (Γ₁ ++ σ :: Γ₂) us As) :
    HasTypes (Γ₁ ++ Γ₂) (us.map (subst Γ₁.length r)) As := by
  induction hfor with
  | nil => exact .nil
  | cons hu _ ih => exact .cons (hasType_subst hu hr) ih

private theorem hasTypes_mem {Γ : List Ty} {us : List Term} {As : List Ty}
    (hfor : HasTypes Γ us As) {u : Term} (hu : u ∈ us) :
    ∃ A : Ty, HasType Γ u A := by
  induction hfor with
  | nil => cases hu
  | cons hu' _ ih =>
      rcases List.mem_cons.mp hu with rfl | htail
      · exact ⟨_, hu'⟩
      · exact ih htail

private theorem in_appList_of_applicative {Γ : List Ty} {σ : Ty}
    (hApp : ∀ τ : Ty, τ.rank < σ.rank → IsApplicative τ) :
    ∀ (As : List Ty) (τ : Ty) (r : Term) (us : List Term),
      (∀ A ∈ As, A.rank < σ.rank) →
      HasType Γ r (Ty.mkArr As τ) →
      HasTypes Γ us As →
      IN r →
      (∀ u ∈ us, IN u) →
      IN (appList r us)
  | [], _, _, [], _, _, .nil, hr, _ => hr
  | A :: As, τ, r, u :: us, hrk, hr_ty, .cons hu_ty hfor, hr_in, hus_in => by
      have hA_lt : A.rank < σ.rank := hrk A (List.mem_cons_self ..)
      have hu_in : IN u := hus_in u (List.mem_cons_self ..)
      have happ_in : IN (.app r u) := hApp A hA_lt Γ (Ty.mkArr As τ) r u hr_ty hu_ty hr_in hu_in
      have happ_ty : HasType Γ (.app r u) (Ty.mkArr As τ) := .app hr_ty hu_ty
      exact in_appList_of_applicative hApp As τ (.app r u) us
        (fun B hB => hrk B (List.mem_cons_of_mem _ hB))
        happ_ty hfor happ_in (fun v hv => hus_in v (List.mem_cons_of_mem _ hv))

private theorem isApplicative_lt_imp_isSubstitutive (σ : Ty)
    (hApp : ∀ τ : Ty, τ.rank < σ.rank → IsApplicative τ) :
    IsSubstitutive σ := by
  intro Γ₁ Γ₂ τ t r ht hr hin_t hin_r
  induction hin_t generalizing Γ₁ τ r with
  | var n us _ ih =>
      rw [subst_appList]
      obtain ⟨As, hvar_ty, hfor⟩ := hasType_appList_inv us ht
      have hfor_sub : HasTypes (Γ₁ ++ Γ₂) (us.map (subst Γ₁.length r)) As :=
        hasTypes_subst hr hfor
      have hin_sub : ∀ v ∈ us.map (subst Γ₁.length r), IN v := by
        intro v hv
        obtain ⟨u, hu_mem, rfl⟩ := List.mem_map.mp hv
        obtain ⟨A, hu_ty⟩ := hasTypes_mem hfor hu_mem
        exact ih u hu_mem Γ₁ A r hu_ty hr hin_r
      simp only [subst]
      split
      · exact IN.var n _ hin_sub
      · split
        · rename_i heq
          subst heq
          cases hvar_ty with
          | var hget =>
              rw [getElem?_append_right _ _ _ (Nat.le_refl _), Nat.sub_self] at hget
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
              subst hget
              exact in_appList_of_applicative hApp As τ r (us.map (subst Γ₁.length r)) (rank_lt_mkArr As τ) hr hfor_sub hin_r hin_sub
        · exact IN.var (n - 1) _ hin_sub
  | lam _ ih =>
      cases ht with
      | @lam _ _ A B hb =>
          simp only [subst]
          have hr' : HasType (A :: (Γ₁ ++ Γ₂)) (lift 0 1 r) σ :=
            hasType_lift (Γ₁ := []) (Δ := [A]) hr
          have hin_r' : IN (lift 0 1 r) := in_lift 0 1 hin_r
          exact IN.lam (ih (A :: Γ₁) B (lift 0 1 r) hb hr' hin_r')
  | @beta b u us _ _ ih1 ih2 =>
      rw [subst_appList]
      simp only [subst]
      have hstep : BetaStep (appList (.app (.lam b) u) us) (appList (subst 0 u b) us) :=
        betaStep_appList_left (.beta b u) us
      have ht_red : HasType (Γ₁ ++ σ :: Γ₂) (appList (subst 0 u b) us) τ :=
        subject_reduction ht hstep
      have h1 : IN (subst Γ₁.length r (appList (subst 0 u b) us)) := ih1 Γ₁ τ r ht_red hr hin_r
      rw [subst_appList, subst_subst_comm 0 Γ₁.length (Nat.zero_le _) u r b] at h1
      obtain ⟨As, happ_ty, _⟩ := hasType_appList_inv us ht
      cases happ_ty with
      | app _ hu_ty =>
          have h2 : IN (subst Γ₁.length r u) := ih2 Γ₁ _ r hu_ty hr hin_r
          exact IN.beta h1 h2

private theorem all_substitutive_and_applicative :
    ∀ σ : Ty, IsSubstitutive σ ∧ IsApplicative σ := by
  suffices h : ∀ n : Nat, ∀ σ : Ty, σ.rank ≤ n → IsSubstitutive σ ∧ IsApplicative σ from
    fun σ => h σ.rank σ (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
      intro σ hle
      have hSub : IsSubstitutive σ :=
        isApplicative_lt_imp_isSubstitutive σ (fun τ hlt => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hlt hle)))
      exact ⟨hSub, isSubstitutive_imp_isApplicative σ hSub⟩
  | succ m ih =>
      intro σ hle
      have hSub : IsSubstitutive σ :=
        isApplicative_lt_imp_isSubstitutive σ (fun τ hlt => (ih τ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hle))).2)
      exact ⟨hSub, isSubstitutive_imp_isApplicative σ hSub⟩

private theorem hasType_to_in_and_sn {Γ : List Ty} {t : Term} {σ : Ty} (ht : HasType Γ t σ) :
    IN t ∧ SN t := by
  have hin : IN t := by
    induction ht with
    | var _ => exact IN.var _ [] (fun _ h => nomatch h)
    | lam _ ih => exact IN.lam ih
    | app ht1 ht2 ih1 ih2 =>
        exact (all_substitutive_and_applicative _).2 _ _ _ _ ht1 ht2 ih1 ih2
  exact ⟨hin, in_to_sn hin⟩

/-! ### Section 5: Part 3 — Gentzen's Cut-Elimination via Mix-Rule Induction -/

private theorem cutFree_weak {Γ Γ' : List Ty} {C : Ty}
    (h : CutFree Γ C) (hsub : ∀ X, X ∈ Γ → X ∈ Γ') : CutFree Γ' C := by
  induction h generalizing Γ' with
  | ax hmem => exact .ax (hsub _ hmem)
  | impR _ ih =>
      refine .impR (ih ?_)
      intro X hX
      rcases List.mem_cons.mp hX with rfl | htail
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hsub _ htail)
  | impL hmem _ _ ih1 ih2 =>
      refine .impL (hsub _ hmem) (ih1 hsub) (ih2 ?_)
      intro X hX
      rcases List.mem_cons.mp hX with rfl | htail
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hsub _ htail)

private theorem cutFree_impR_inv {Γ : List Ty} {A B : Ty} (h : CutFree Γ (.arr A B)) :
    CutFree (A :: Γ) B := by
  generalize hC : Ty.arr A B = C at h
  induction h with
  | ax hmem =>
      subst hC
      exact .impL (List.mem_cons_of_mem A hmem)
        (.ax (List.mem_cons_self ..))
        (.ax (List.mem_cons_self ..))
  | impR hbody =>
      cases hC
      exact hbody
  | impL hmem h1 _ _ ih2 =>
      subst hC
      refine .impL (List.mem_cons_of_mem A hmem)
        (cutFree_weak h1 (fun X hX => List.mem_cons_of_mem A hX)) ?_
      refine cutFree_weak (ih2 rfl) ?_
      intro X hX
      rcases List.mem_cons.mp hX with rfl | htail
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · rcases List.mem_cons.mp htail with rfl | htail2
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail2)

private theorem mixAdmissible_step (A : Ty) (ihRank : ∀ B : Ty, B.rank < A.rank → MixAdmissible B) :
    MixAdmissible A := by
  intro Γ Δ C hΓ hΔ
  induction hΔ with
  | @ax Δ' C' hmem =>
      if heq : C' = A then
        subst heq
        exact cutFree_weak hΓ (fun X hX => List.mem_append_left _ hX)
      else
        apply CutFree.ax
        apply List.mem_append_right
        exact List.mem_filter.mpr ⟨hmem, decide_eq_true heq⟩
  | @impR Δ' C₁ C₂ _ ih =>
      refine .impR (cutFree_weak ih ?_)
      intro X hX
      rcases List.mem_append.mp hX with h1 | h2
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1)
      · obtain ⟨hmem, hne⟩ := List.mem_filter.mp h2
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_filter.mpr ⟨htail, hne⟩))
  | @impL Δ' X Y C' hmem _ _ ih1 ih2 =>
      if heq : Ty.arr X Y = A then
        have hX_lt : X.rank < A.rank := by
          rw [← heq]; exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
        have hY_lt : Y.rank < A.rank := by
          rw [← heq]; exact Nat.lt_succ_of_le (Nat.le_max_right _ _)
        have hΓ_arr : CutFree Γ (.arr X Y) := heq ▸ hΓ
        have hΓ' : CutFree (X :: Γ) Y := cutFree_impR_inv hΓ_arr
        have hmixX : CutFree ((Γ ++ Δ'.filter (fun B => decide (B ≠ A))) ++
            (X :: Γ).filter (fun B => decide (B ≠ X))) Y :=
          ihRank X hX_lt _ _ _ ih1 hΓ'
        have hY : CutFree (Γ ++ Δ'.filter (fun B => decide (B ≠ A))) Y := by
          refine cutFree_weak hmixX ?_
          intro Z hZ
          rcases List.mem_append.mp hZ with h1 | h2
          · exact h1
          · obtain ⟨hZm, hZne⟩ := List.mem_filter.mp h2
            rcases List.mem_cons.mp hZm with rfl | hZΓ
            · exact False.elim (of_decide_eq_true hZne rfl)
            · exact List.mem_append_left _ hZΓ
        have hmixY : CutFree ((Γ ++ Δ'.filter (fun B => decide (B ≠ A))) ++
            (Γ ++ (Y :: Δ').filter (fun B => decide (B ≠ A))).filter (fun B => decide (B ≠ Y))) C' :=
          ihRank Y hY_lt _ _ _ hY ih2
        refine cutFree_weak hmixY ?_
        intro Z hZ
        rcases List.mem_append.mp hZ with h1 | h2
        · exact h1
        · obtain ⟨hZm, hZneY⟩ := List.mem_filter.mp h2
          rcases List.mem_append.mp hZm with hZΓ | hZΔ
          · exact List.mem_append_left _ hZΓ
          · obtain ⟨hZin, hZneA⟩ := List.mem_filter.mp hZΔ
            rcases List.mem_cons.mp hZin with rfl | hZΔ'
            · exact False.elim (of_decide_eq_true hZneY rfl)
            · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hZΔ', hZneA⟩)
      else
        have hmem' : Ty.arr X Y ∈ Γ ++ Δ'.filter (fun B => decide (B ≠ A)) :=
          List.mem_append_right _ (List.mem_filter.mpr ⟨hmem, decide_eq_true heq⟩)
        refine .impL hmem' ih1 (cutFree_weak ih2 ?_)
        intro Z hZ
        rcases List.mem_append.mp hZ with h1 | h2
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1)
        · obtain ⟨hZm, hZne⟩ := List.mem_filter.mp h2
          rcases List.mem_cons.mp hZm with rfl | hZΔ'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hZΔ', hZne⟩))

private theorem all_mixAdmissible : ∀ A : Ty, MixAdmissible A := by
  suffices h : ∀ n : Nat, ∀ A : Ty, A.rank ≤ n → MixAdmissible A from
    fun A => h A.rank A (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
      intro A hle
      exact mixAdmissible_step A (fun B hlt => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hlt hle)))
  | succ m ih =>
      intro A hle
      exact mixAdmissible_step A (fun B hlt => ih B (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hle)))

private theorem seqProof_to_cutFree {Γ : List Ty} {C : Ty} (h : SeqProof Γ C) : CutFree Γ C := by
  induction h with
  | ax hmem => exact .ax hmem
  | impR _ ih => exact .impR ih
  | impL hmem _ _ ih1 ih2 => exact .impL hmem ih1 ih2
  | @cut Γ' A C' _ _ ih1 ih2 =>
      have hmix := all_mixAdmissible A Γ' (A :: Γ') C' ih1 ih2
      refine cutFree_weak hmix ?_
      intro X hX
      rcases List.mem_append.mp hX with h1 | h2
      · exact h1
      · obtain ⟨hXm, hXne⟩ := List.mem_filter.mp h2
        rcases List.mem_cons.mp hXm with rfl | htail
        · exact False.elim (of_decide_eq_true hXne rfl)
        · exact htail

/-! ### Section 6: Part 4 — Curry–Howard Correspondence -/

private def IsNormal (t : Term) : Prop :=
  ∀ t', ¬ BetaStep t t'

private def IsNeutral : Term → Prop
  | .lam _ => False
  | _ => True

private theorem isNeutral_lift (c d : Nat) :
    ∀ t : Term, IsNeutral t → IsNeutral (lift c d t)
  | .var _, _ => by simp only [lift]; split <;> trivial
  | .lam _, h => False.elim h
  | .app _ _, _ => trivial

private theorem isNeutral_subst (k : Nat) {r : Term} (hr : IsNeutral r) :
    ∀ t : Term, IsNeutral t → IsNeutral (subst k r t)
  | .var _, _ => by
      simp only [subst]
      split
      · trivial
      · split
        · exact hr
        · trivial
  | .lam _, h => False.elim h
  | .app _ _, _ => trivial

private theorem isNormal_var (n : Nat) : IsNormal (.var n) := by
  intro t' h; cases h

private theorem isNormal_lam {t : Term} (h : IsNormal t) : IsNormal (.lam t) := by
  intro t' hstep
  cases hstep with
  | lam hs => exact h _ hs

private theorem isNormal_app {t u : Term} (ht : IsNormal t) (hnt : IsNeutral t) (hu : IsNormal u) :
    IsNormal (.app t u) := by
  intro w hstep
  cases hstep with
  | beta => exact hnt
  | appL hs => exact ht _ hs
  | appR hs => exact hu _ hs

private theorem isNormal_lift (c d : Nat) :
    ∀ {t : Term}, IsNormal t → IsNormal (lift c d t)
  | .var n, _ => by
      simp only [lift]
      split <;> exact isNormal_var _
  | .lam b, h => by
      simp only [lift]
      exact isNormal_lam (isNormal_lift (c + 1) d (fun b' hb' => h (.lam b') (.lam hb')))
  | .app t u, h => by
      simp only [lift]
      have ht : IsNormal t := fun t' ht' => h (.app t' u) (.appL ht')
      have hu : IsNormal u := fun u' hu' => h (.app t u') (.appR hu')
      have hnt : IsNeutral t := by
        cases t with
        | var _ => trivial
        | lam b => exact False.elim (h (subst 0 u b) (.beta b u))
        | app _ _ => trivial
      exact isNormal_app (isNormal_lift c d ht) (isNeutral_lift c d t hnt) (isNormal_lift c d hu)

private theorem isNormal_subst_neutral (k : Nat) {r : Term}
    (hr_norm : IsNormal r) (hr_neut : IsNeutral r) :
    ∀ {t : Term}, IsNormal t → IsNormal (subst k r t)
  | .var n, _ => by
      simp only [subst]
      split
      · exact isNormal_var _
      · split
        · exact hr_norm
        · exact isNormal_var _
  | .lam b, h => by
      simp only [subst]
      have hb : IsNormal b := fun b' hb' => h (.lam b') (.lam hb')
      exact isNormal_lam
        (isNormal_subst_neutral (k + 1) (isNormal_lift 0 1 hr_norm) (isNeutral_lift 0 1 r hr_neut) hb)
  | .app t u, h => by
      simp only [subst]
      have ht : IsNormal t := fun t' ht' => h (.app t' u) (.appL ht')
      have hu : IsNormal u := fun u' hu' => h (.app t u') (.appR hu')
      have hnt : IsNeutral t := by
        cases t with
        | var _ => trivial
        | lam b => exact False.elim (h (subst 0 u b) (.beta b u))
        | app _ _ => trivial
      exact isNormal_app
        (isNormal_subst_neutral k hr_norm hr_neut ht)
        (isNeutral_subst k hr_neut t hnt)
        (isNormal_subst_neutral k hr_norm hr_neut hu)

private theorem exists_getElem?_of_mem {α : Type} {x : α} :
    ∀ {l : List α}, x ∈ l → ∃ n : Nat, l[n]? = some x
  | [], h => nomatch h
  | y :: ys, h => by
      rcases List.mem_cons.mp h with rfl | htail
      · exact ⟨0, rfl⟩
      · obtain ⟨n, hn⟩ := exists_getElem?_of_mem htail
        exact ⟨n + 1, hn⟩

private theorem cutFree_to_normal_term {Γ : List Ty} {C : Ty} (h : CutFree Γ C) :
    ∃ t : Term, HasType Γ t C ∧ ∀ t', ¬ BetaStep t t' := by
  induction h with
  | ax hmem =>
      obtain ⟨n, hn⟩ := exists_getElem?_of_mem hmem
      exact ⟨.var n, .var hn, isNormal_var n⟩
  | impR _ ih =>
      obtain ⟨t, ht, hnorm⟩ := ih
      exact ⟨.lam t, .lam ht, isNormal_lam hnorm⟩
  | impL hmem _ _ ih1 ih2 =>
      obtain ⟨n, hn⟩ := exists_getElem?_of_mem hmem
      obtain ⟨tA, htA, hnormA⟩ := ih1
      obtain ⟨tC, htC, hnormC⟩ := ih2
      let r : Term := .app (.var n) tA
      have hr_ty : HasType _ r _ := .app (.var hn) htA
      have hr_norm : IsNormal r := isNormal_app (isNormal_var n) trivial hnormA
      have hr_neut : IsNeutral r := trivial
      exact ⟨subst 0 r tC, hasType_subst (Γ₁ := []) htC hr_ty,
        isNormal_subst_neutral 0 hr_norm hr_neut hnormC⟩

private theorem seqProof_weak {Γ Γ' : List Ty} {C : Ty}
    (h : SeqProof Γ C) (hsub : ∀ X, X ∈ Γ → X ∈ Γ') : SeqProof Γ' C := by
  induction h generalizing Γ' with
  | ax hmem => exact .ax (hsub _ hmem)
  | impR _ ih =>
      refine .impR (ih ?_)
      intro X hX
      rcases List.mem_cons.mp hX with rfl | htail
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hsub _ htail)
  | impL hmem _ _ ih1 ih2 =>
      refine .impL (hsub _ hmem) (ih1 hsub) (ih2 ?_)
      intro X hX
      rcases List.mem_cons.mp hX with rfl | htail
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hsub _ htail)
  | cut _ _ ih1 ih2 =>
      refine .cut (ih1 hsub) (ih2 ?_)
      intro X hX
      rcases List.mem_cons.mp hX with rfl | htail
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hsub _ htail)

private theorem mem_of_getElem? {α : Type} {x : α} :
    ∀ {l : List α} {n : Nat}, l[n]? = some x → x ∈ l
  | [], _, h => by simp at h
  | y :: ys, 0, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
  | _ :: ys, n + 1, h => List.mem_cons_of_mem _ (mem_of_getElem? h)

private theorem hasType_to_seqProof {Γ : List Ty} {t : Term} {C : Ty} (ht : HasType Γ t C) :
    SeqProof Γ C := by
  induction ht with
  | var hget => exact .ax (mem_of_getElem? hget)
  | lam _ ih => exact .impR ih
  | app _ _ ih1 ih2 =>
      refine .cut ih1 ?_
      refine .impL (List.mem_cons_self ..)
        (seqProof_weak ih2 (fun X hX => List.mem_cons_of_mem _ hX))
        (.ax (List.mem_cons_self ..))

private theorem betaStep_dec : ∀ t : Term, (∃ t', BetaStep t t') ∨ (∀ t', ¬ BetaStep t t')
  | .var n => Or.inr (isNormal_var n)
  | .lam t =>
      match betaStep_dec t with
      | Or.inl ⟨t', ht'⟩ => Or.inl ⟨.lam t', .lam ht'⟩
      | Or.inr hnorm => Or.inr (isNormal_lam hnorm)
  | .app (.lam b) r => Or.inl ⟨subst 0 r b, .beta b r⟩
  | .app (.var n) r =>
      match betaStep_dec r with
      | Or.inl ⟨r', hr'⟩ => Or.inl ⟨.app (.var n) r', .appR hr'⟩
      | Or.inr hnorm => Or.inr (isNormal_app (isNormal_var n) trivial hnorm)
  | .app (.app t₁ t₂) r =>
      match betaStep_dec (.app t₁ t₂) with
      | Or.inl ⟨t', ht'⟩ => Or.inl ⟨.app t' r, .appL ht'⟩
      | Or.inr hnorm_t =>
          match betaStep_dec r with
          | Or.inl ⟨r', hr'⟩ => Or.inl ⟨.app (.app t₁ t₂) r', .appR hr'⟩
          | Or.inr hnorm_r => Or.inr (isNormal_app hnorm_t trivial hnorm_r)

private theorem sn_to_normal_form {Γ : List Ty} {t : Term} {C : Ty}
    (hsn : SN t) (ht : HasType Γ t C) :
    ∃ t₀ : Term, BetaStar t t₀ ∧ HasType Γ t₀ C ∧ ∀ t', ¬ BetaStep t₀ t' := by
  induction hsn with
  | intro t _ ih =>
      match betaStep_dec t with
      | Or.inl ⟨t', hstep⟩ =>
          obtain ⟨t₀, hstar, ht₀, hnorm⟩ := ih t' hstep (subject_reduction ht hstep)
          exact ⟨t₀, .step hstep hstar, ht₀, hnorm⟩
      | Or.inr hnorm =>
          exact ⟨t, .refl t, ht, hnorm⟩

private theorem hasType_to_full_correspondence (Γ : List Ty) (t : Term) (C : Ty)
    (ht : HasType Γ t C) :
    SeqProof Γ C ∧ CutFree Γ C ∧
    ∃ t₀ : Term, BetaStar t t₀ ∧ HasType Γ t₀ C ∧ ∀ t', ¬ BetaStep t₀ t' := by
  have hseq : SeqProof Γ C := hasType_to_seqProof ht
  have hcf : CutFree Γ C := seqProof_to_cutFree hseq
  have hsn : SN t := (hasType_to_in_and_sn ht).2
  exact ⟨hseq, hcf, sn_to_normal_form hsn ht⟩

/-! ### Section 7: Assembly of Main Theorem -/

theorem main_proof : type_of% @OMA.S_mo_395930.main :=
  ⟨in_iff_sn,
   ⟨mkArr_spine_and_rank,
    isSubstitutive_imp_isApplicative,
    isApplicative_lt_imp_isSubstitutive,
    all_substitutive_and_applicative,
    fun _ _ _ ht => hasType_to_in_and_sn ht⟩,
   ⟨mixAdmissible_step,
    all_mixAdmissible,
    fun _ _ h => seqProof_to_cutFree h⟩,
   ⟨fun _ _ h => cutFree_to_normal_term h,
    hasType_to_full_correspondence⟩⟩

end OMA.P_mo_395930

theorem OMA.solution : type_of% @OMA.S_mo_395930.main :=
  OMA.P_mo_395930.main_proof
