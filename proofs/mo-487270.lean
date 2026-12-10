import OMAStatements.S_mo_487270

namespace OMA.P_mo_487270

open OMA.S_mo_487270

/-! ### Part 1: Proof 1 (Lévy-style via Cumulative Hierarchy / Rank) -/

private lemma part1 (M : SetModel)
    (hSep : HasSeparation M) (hRep : HasReplacement M)
    (hOrdU : HasOrdinalUnion M) (H : CumulativeHierarchy M) :
    HasUnion M := by
  intro X
  rcases hRep X H.rank with ⟨A, hA⟩
  have hAord : ∀ α : M.U, M.mem α A → IsOrdinal M α := by
    intro α hα
    rcases (hA α).mp hα with ⟨y, _, hy⟩
    cases hy
    exact H.rank_isOrd y
  rcases hOrdU A hAord with ⟨β, hβord, hβ⟩
  rcases hSep (H.stage β) (fun z => ∃ y : M.U, M.mem y X ∧ M.mem z y) with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  intro z
  constructor
  · intro hzu
    exact ((hu z).mp hzu).2
  · rintro ⟨y, hyX, hzy⟩
    apply (hu z).mpr
    refine ⟨?_, ⟨y, hyX, hzy⟩⟩
    have hsub : Subset M (H.rank y) β := by
      intro γ hγ
      exact (hβ γ).mpr ⟨H.rank y, (hA (H.rank y)).mpr ⟨y, hyX, rfl⟩, hγ⟩
    have hst : Subset M (H.stage (H.rank y)) (H.stage β) :=
      H.stage_mono (H.rank y) β (H.rank_isOrd y) hβord hsub
    exact hst z (H.sub_stage y z hzy)

/-! ### Part 2: Proof 2 (Alternative proof via Ordinal Indexing & Cartesian Products, without Foundation) -/

private lemma part2 (M : SetModel)
    (hSep : HasSeparation M) (hRep : HasReplacement M)
    (hOrdU : HasOrdinalUnion M)
    (P : CartesianProducts M) (I : OrdinalIndexing M) :
    HasUnion M := by
  intro X
  rcases hRep X I.domOrd with ⟨A, hA⟩
  have hAord : ∀ α : M.U, M.mem α A → IsOrdinal M α := by
    intro α hα
    rcases (hA α).mp hα with ⟨y, _, hy⟩
    cases hy
    exact I.domOrd_isOrd y
  rcases hOrdU A hAord with ⟨β, _, hβ⟩
  rcases hSep (P.prod X β) (fun p => M.mem (P.snd p) (I.domOrd (P.fst p))) with ⟨Q, hQ⟩
  rcases hRep Q (fun p => I.enum (P.fst p) (P.snd p)) with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  intro z
  constructor
  · intro hzu
    rcases (hu z).mp hzu with ⟨p, hpQ, hpz⟩
    rcases (hQ p).mp hpQ with ⟨hpProd, hsnd⟩
    have hfst : M.mem (P.fst p) X := (P.prod_mem X β p hpProd).1
    refine ⟨P.fst p, hfst, ?_⟩
    exact (I.enum_iff (P.fst p) z).mpr ⟨P.snd p, hsnd, hpz⟩
  · rintro ⟨y, hyX, hzy⟩
    rcases (I.enum_iff y z).mp hzy with ⟨γ, hγy, hγz⟩
    have hγβ : M.mem γ β :=
      (hβ γ).mpr ⟨I.domOrd y, (hA (I.domOrd y)).mpr ⟨y, hyX, rfl⟩, hγy⟩
    rcases P.prod_mk X β y γ hyX hγβ with ⟨p, hpProd, hfst, hsnd⟩
    apply (hu z).mpr
    refine ⟨p, ?_, ?_⟩
    · apply (hQ p).mpr
      refine ⟨hpProd, ?_⟩
      rw [hfst, hsnd]
      exact hγy
    · rw [hfst, hsnd]
      exact hγz

/-! ### Part 3: Converse (Ordinal Comparability + Axiom of Union ⇒ Ordinal Union) -/

private lemma acc_transfer {α : Type} {R₁ R₂ : α → α → Prop} {P : α → Prop}
    (hstep : ∀ a b, P b → R₁ a b → P a ∧ R₂ a b) :
    ∀ x, P x → Acc R₂ x → Acc R₁ x := by
  intro x hPx hAcc
  induction hAcc with
  | intro b _ ih =>
    exact Acc.intro b (fun a hab =>
      let ⟨hPa, hR₂⟩ := hstep a b hPx hab
      ih a hR₂ hPa)

private lemma part3 (M : SetModel) (hComp : OrdComparable M) (hU : HasUnion M) :
    HasOrdinalUnion M := by
  intro A hAord
  rcases hU A with ⟨u, hu⟩
  refine ⟨u, ?_, hu⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- IsTransitive M u
    intro y z hzy hyu
    rcases (hu y).mp hyu with ⟨α, hαA, hyα⟩
    exact (hu z).mpr ⟨α, hαA, (hAord α hαA).1 y z hzy hyα⟩
  · -- Transitivity of ∈ on u
    intro x y z hxu hyu hzu hxy hyz
    rcases (hu z).mp hzu with ⟨α, hαA, hzα⟩
    have hα := hAord α hαA
    have hyα : M.mem y α := hα.1 z y hyz hzα
    have hxα : M.mem x α := hα.1 y x hxy hyα
    exact hα.2.1 x y z hxα hyα hzα hxy hyz
  · -- Trichotomy of ∈ on u
    intro x y hxu hyu
    rcases (hu x).mp hxu with ⟨α₁, hα₁A, hxα₁⟩
    rcases (hu y).mp hyu with ⟨α₂, hα₂A, hyα₂⟩
    have h₁ := hAord α₁ hα₁A
    have h₂ := hAord α₂ hα₂A
    rcases hComp α₁ α₂ h₁ h₂ with heq | hlt | hgt
    · cases heq
      exact h₁.2.2.1 x y hxα₁ hyα₂
    · have hxα₂ : M.mem x α₂ := h₂.1 α₁ x hxα₁ hlt
      exact h₂.2.2.1 x y hxα₂ hyα₂
    · have hyα₁ : M.mem y α₁ := h₁.1 α₂ y hyα₂ hgt
      exact h₁.2.2.1 x y hxα₁ hyα₁
  · -- Well-foundedness of ∈ on u
    intro x hxu
    rcases (hu x).mp hxu with ⟨α, hαA, hxα⟩
    have hα := hAord α hαA
    refine acc_transfer (P := fun y => M.mem y α) ?_ x hxα (hα.2.2.2 x hxα)
    intro a b hbα ⟨hab, _, _⟩
    have haα : M.mem a α := hα.1 b a hab hbα
    exact ⟨haα, ⟨hab, haα, hbα⟩⟩

/-! ### Part 4: Positive witness model `(Nat, <)` -/

private lemma nat_lt_acc : ∀ n : Nat, Acc (· < ·) n
  | 0 => Acc.intro 0 (fun _ h => False.elim (Nat.not_lt_zero _ h))
  | n + 1 => Acc.intro (n + 1) (fun _ hm =>
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with
    | Or.inl hlt => (nat_lt_acc n).inv hlt
    | Or.inr heq => heq ▸ nat_lt_acc n)

private def finOrdModel : SetModel where
  U := Nat
  mem m n := m < n

private lemma finOrdModel_isOrd (n : Nat) : IsOrdinal finOrdModel n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y z hzy hyn
    exact Nat.lt_trans hzy hyn
  · intro x y z _ _ _ hxy hyz
    exact Nat.lt_trans hxy hyz
  · intro x y _ _
    rcases Nat.lt_trichotomy x y with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · exact Or.inl heq
    · exact Or.inr (Or.inr hgt)
  · intro x _
    refine acc_transfer (P := fun _ => True) ?_ x trivial (nat_lt_acc x)
    intro a b _ ⟨hab, _, _⟩
    exact ⟨trivial, hab⟩

private lemma finOrdModel_ext : HasExtensionality finOrdModel := by
  intro m n h
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · exact False.elim (Nat.lt_irrefl m ((h m).mpr hlt))
  · exact heq
  · exact False.elim (Nat.lt_irrefl n ((h n).mp hgt))

private lemma finOrdModel_comp : OrdComparable finOrdModel := by
  intro m n _ _
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · exact Or.inl heq
  · exact Or.inr (Or.inr hgt)

private lemma finOrdModel_union : HasUnion finOrdModel := by
  intro n
  cases n with
  | zero =>
    refine ⟨(0 : Nat), ?_⟩
    intro z
    constructor
    · intro h; exact False.elim (Nat.not_lt_zero z h)
    · rintro ⟨y, hy, _⟩; exact False.elim (Nat.not_lt_zero y hy)
  | succ k =>
    refine ⟨k, ?_⟩
    intro z
    constructor
    · intro hzk
      exact ⟨k, Nat.lt_succ_self k, hzk⟩
    · rintro ⟨y, hyk, hzy⟩
      exact Nat.lt_of_lt_of_le hzy (Nat.le_of_lt_succ hyk)

private lemma part4 :
    ∃ (M : SetModel) (α β : M.U),
      HasExtensionality M ∧ OrdComparable M ∧ HasUnion M ∧ HasOrdinalUnion M ∧
      IsOrdinal M α ∧ IsOrdinal M β ∧ M.mem α β :=
  ⟨finOrdModel, (0 : Nat), (1 : Nat),
    finOrdModel_ext,
    finOrdModel_comp,
    finOrdModel_union,
    part3 finOrdModel finOrdModel_comp finOrdModel_union,
    finOrdModel_isOrd 0,
    finOrdModel_isOrd 1,
    Nat.zero_lt_one⟩

/-! ### Part 5: Negative counter-witness model `Nat ⊕ Unit` (finite ordinals + even ordinals) -/

private def evenTopMem : Nat ⊕ Unit → Nat ⊕ Unit → Prop
  | Sum.inl m, Sum.inl n => m < n
  | Sum.inl m, Sum.inr () => m % 2 = 0
  | Sum.inr (), _ => False

private def evenTopModel : SetModel where
  U := Nat ⊕ Unit
  mem := evenTopMem

private lemma two_mul_succ_mod_two (n : Nat) : (2 * (n + 1)) % 2 = 0 :=
  Nat.mul_mod_right 2 (n + 1)

private lemma lt_two_mul_succ (n : Nat) : n < 2 * (n + 1) := by
  have h1 : n < n + 1 := Nat.lt_succ_self n
  have h2 : n + 1 ≤ (n + 1) + (n + 1) := Nat.le_add_right (n + 1) (n + 1)
  have h3 : 2 * (n + 1) = (n + 1) + (n + 1) := by
    rw [Nat.two_mul]
  rw [h3]
  exact Nat.lt_of_lt_of_le h1 h2

private lemma evenTopModel_ext : HasExtensionality evenTopModel := by
  intro x y h
  cases x with
  | inl m =>
    cases y with
    | inl n =>
      rcases Nat.lt_trichotomy m n with hlt | heq | hgt
      · exact False.elim (Nat.lt_irrefl m ((h (Sum.inl m)).mpr hlt))
      · exact congrArg Sum.inl heq
      · exact False.elim (Nat.lt_irrefl n ((h (Sum.inl n)).mp hgt))
    | inr u =>
      cases u
      have hmem : evenTopModel.mem (Sum.inl (2 * (m + 1))) (Sum.inr ()) := two_mul_succ_mod_two m
      have hlt : 2 * (m + 1) < m := (h (Sum.inl (2 * (m + 1)))).mpr hmem
      exact False.elim (Nat.lt_asymm (lt_two_mul_succ m) hlt)
  | inr u =>
    cases u
    cases y with
    | inl n =>
      have hmem : evenTopModel.mem (Sum.inl (2 * (n + 1))) (Sum.inr ()) := two_mul_succ_mod_two n
      have hlt : 2 * (n + 1) < n := (h (Sum.inl (2 * (n + 1)))).mp hmem
      exact False.elim (Nat.lt_asymm (lt_two_mul_succ n) hlt)
    | inr v =>
      cases v
      rfl

private lemma evenTopModel_inl_isOrd (n : Nat) : IsOrdinal evenTopModel (Sum.inl n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y z hzy hyn
    cases y with
    | inr u => cases u; exact False.elim hyn
    | inl k =>
      cases z with
      | inr u => cases u; exact False.elim hzy
      | inl j => exact Nat.lt_trans hzy hyn
  · intro x y z hx hy hz hxy hyz
    cases x with
    | inr u => cases u; exact False.elim hx
    | inl a =>
      cases y with
      | inr u => cases u; exact False.elim hy
      | inl b =>
        cases z with
        | inr u => cases u; exact False.elim hz
        | inl c => exact Nat.lt_trans hxy hyz
  · intro x y hx hy
    cases x with
    | inr u => cases u; exact False.elim hx
    | inl a =>
      cases y with
      | inr u => cases u; exact False.elim hy
      | inl b =>
        rcases Nat.lt_trichotomy a b with hlt | heq | hgt
        · exact Or.inr (Or.inl hlt)
        · exact Or.inl (congrArg Sum.inl heq)
        · exact Or.inr (Or.inr hgt)
  · intro x hx
    cases x with
    | inr u => cases u; exact False.elim hx
    | inl a =>
      have hacc : ∀ k : Nat, Acc (fun p q => evenTopModel.mem p q ∧
          evenTopModel.mem p (Sum.inl n) ∧ evenTopModel.mem q (Sum.inl n)) (Sum.inl k) := by
        intro k
        induction nat_lt_acc k with
        | intro k _ ih =>
          refine Acc.intro (Sum.inl k) ?_
          intro p ⟨hpk, _, _⟩
          cases p with
          | inr u => cases u; exact False.elim hpk
          | inl j => exact ih j hpk
      exact hacc a

private lemma evenTopModel_inr_not_isOrd : ¬ IsOrdinal evenTopModel (Sum.inr ()) := by
  intro h
  have h12 : evenTopModel.mem (Sum.inl 1) (Sum.inl 2) := Nat.lt_succ_self 1
  have h2t : evenTopModel.mem (Sum.inl 2) (Sum.inr ()) := rfl
  have h1t : 1 % 2 = 0 := h.1 (Sum.inl 2) (Sum.inl 1) h12 h2t
  exact Nat.noConfusion h1t

private lemma evenTopModel_comp : OrdComparable evenTopModel := by
  intro α β hα hβ
  cases α with
  | inr u => cases u; exact False.elim (evenTopModel_inr_not_isOrd hα)
  | inl m =>
    cases β with
    | inr u => cases u; exact False.elim (evenTopModel_inr_not_isOrd hβ)
    | inl n =>
      rcases Nat.lt_trichotomy m n with hlt | heq | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl (congrArg Sum.inl heq)
      · exact Or.inr (Or.inr hgt)

private lemma evenTopModel_no_union_of_inr :
    ¬ ∃ u : evenTopModel.U, ∀ z : evenTopModel.U,
      evenTopModel.mem z u ↔ ∃ y : evenTopModel.U, evenTopModel.mem y (Sum.inr ()) ∧ evenTopModel.mem z y := by
  rintro ⟨u, hu⟩
  cases u with
  | inl n =>
    have hmem : evenTopModel.mem (Sum.inl n) (Sum.inl n) :=
      (hu (Sum.inl n)).mpr ⟨Sum.inl (2 * (n + 1)), two_mul_succ_mod_two n, lt_two_mul_succ n⟩
    exact Nat.lt_irrefl n hmem
  | inr v =>
    cases v
    have hmem : evenTopModel.mem (Sum.inl 1) (Sum.inr ()) :=
      (hu (Sum.inl 1)).mpr ⟨Sum.inl 2, rfl, Nat.lt_succ_self 1⟩
    exact Nat.noConfusion hmem

private lemma part5 :
    ∃ (M : SetModel) (A : M.U),
      HasExtensionality M ∧ OrdComparable M ∧
      (∀ α : M.U, M.mem α A → IsOrdinal M α) ∧
      ¬ HasOrdinalUnion M ∧ ¬ HasUnion M := by
  refine ⟨evenTopModel, Sum.inr (), evenTopModel_ext, evenTopModel_comp, ?_, ?_, ?_⟩
  · intro α hα
    cases α with
    | inl n => exact evenTopModel_inl_isOrd n
    | inr u => cases u; exact False.elim hα
  · intro hOU
    rcases hOU (Sum.inr ()) (fun α hα => by
      cases α with
      | inl n => exact evenTopModel_inl_isOrd n
      | inr u => cases u; exact False.elim hα) with ⟨β, _, hβ⟩
    exact evenTopModel_no_union_of_inr ⟨β, hβ⟩
  · intro hU
    exact evenTopModel_no_union_of_inr (hU (Sum.inr ()))

end OMA.P_mo_487270

open OMA.S_mo_487270 OMA.P_mo_487270 in
theorem OMA.solution : type_of% @OMA.S_mo_487270.main := by
  refine ⟨part1, part2, part3, part4, part5⟩
