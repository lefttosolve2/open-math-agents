import OMAStatements.S_mo_321231
import Mathlib

namespace OMA.S_mo_321231

def T : Type := List Bool

instance instT : PartialOrder T where
  le p q := List.IsPrefix (q : List Bool) (p : List Bool)
  le_refl p := List.prefix_refl _
  le_trans p q r hpq hqr := List.IsPrefix.trans hqr hpq
  le_antisymm p q hpq hqp := List.IsPrefix.eq_of_length_le hqp hpq.length_le

theorem dn_idem {P : Type} [PartialOrder P] (X : Set P) : dn (dn X) = dn X := by
  ext p
  constructor
  · intro h
    change ∀ q ≤ p, ∃ r ≤ q, r ∈ X
    intro q hq
    obtain ⟨r, hr, hr2⟩ := h q hq
    obtain ⟨r', hr', hr3⟩ := hr2 r le_rfl
    exact ⟨r', hr'.trans hr, hr3⟩
  · intro h
    change ∀ q ≤ p, ∃ r ≤ q, r ∈ dn X
    intro q hq
    exact ⟨q, le_rfl, fun q' hq' => h q' (hq'.trans hq)⟩

theorem dn_empty {P : Type} [PartialOrder P] : dn (∅ : Set P) = ∅ := by
  ext p
  constructor
  · intro h
    obtain ⟨r, _, hr⟩ := h p le_rfl
    exact hr
  · intro h
    exact h.elim

theorem dn_univ {P : Type} [PartialOrder P] : dn (Set.univ : Set P) = Set.univ := by
  ext p
  constructor
  · intro _
    trivial
  · intro _
    change ∀ q ≤ p, ∃ r ≤ q, r ∈ Set.univ
    intro q _
    exact ⟨q, le_rfl, trivial⟩

def cone (s : List Bool) : Set T := {t : T | List.IsPrefix s (t : List Bool)}

def R (X : Set T) : Reg T := ⟨dn X, dn_idem X⟩

theorem disj (a b : List Bool) (hlen : a.length = b.length) (hne : a ≠ b) :
    dn (cone a) ∩ dn (cone b) = ∅ := by
  ext p
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨r, hr, hra⟩ := ha p le_rfl
    obtain ⟨r', hr', hrb⟩ := hb r hr
    have hra' : List.IsPrefix a (r : List Bool) := hra
    have hr'' : List.IsPrefix (r : List Bool) (r' : List Bool) := hr'
    have hrb' : List.IsPrefix b (r' : List Bool) := hrb
    have h1 : List.IsPrefix a (r' : List Bool) := List.IsPrefix.trans hra' hr''
    have h2 : List.IsPrefix a b := List.prefix_of_prefix_length_le h1 hrb' hlen.le
    exact hne (h2.eq_of_length hlen)
  · intro h
    exact h.elim

theorem mem_R_cone (r : T) (s : List Bool) (h : List.IsPrefix s (r : List Bool)) :
    r ∈ (R (cone s)).val := by
  change ∀ q ≤ r, ∃ r' ≤ q, r' ∈ cone s
  intro q hq
  have hq' : List.IsPrefix (r : List Bool) (q : List Bool) := hq
  exact ⟨q, le_rfl, List.IsPrefix.trans h hq'⟩

def toL (t : T) : List Bool := t

def ofL (l : List Bool) : T := l

theorem ext_le (q : T) (l : List Bool) : ofL (toL q ++ l) ≤ q := by
  change List.IsPrefix (toL q) (toL q ++ l)
  exact List.prefix_append _ _

theorem no_inv (I : Inv Unit T) : False := by
  let E : Reg T := ⟨∅, dn_empty⟩
  let Tp : Reg T := ⟨Set.univ, dn_univ⟩
  have hE : (I.obj E).val = ∅ := by
    have h := I.join ∅ E (by simp [E, dn_empty])
    simpa [dn_empty] using h
  have hD : ∀ U V : Reg T, U.val ∩ V.val = ∅ → () ∈ (I.obj U).val →
      () ∈ (I.obj V).val → False := by
    intro U V hUV hU hV
    have h := I.meet U V E hUV.symm
    rw [hE] at h
    have h2 : () ∈ (I.obj U).val ∩ (I.obj V).val := ⟨hU, hV⟩
    rw [← h] at h2
    exact h2
  have hJ : ∀ (S : Set (Reg T)), (Set.univ : Set T) = dn (⋃ U ∈ S, U.val) →
      ∃ U ∈ S, () ∈ (I.obj U).val := by
    intro S hS
    have h := I.join S Tp hS
    have h1 : () ∈ (I.obj Tp).val := by
      rw [I.top Tp rfl]
      trivial
    rw [h] at h1
    obtain ⟨r, _, hr⟩ := h1 () le_rfl
    simp only [Set.mem_iUnion] at hr
    obtain ⟨U, hU, hrU⟩ := hr
    exact ⟨U, hU, hrU⟩
  have hlevel : ∀ n : ℕ, ∃ s : List Bool, s.length = n ∧ () ∈ (I.obj (R (cone s))).val := by
    intro n
    have hcov : (Set.univ : Set T) =
        dn (⋃ U ∈ {U : Reg T | ∃ s : List Bool, s.length = n ∧ U = R (cone s)}, U.val) := by
      symm
      ext p
      constructor
      · intro _
        trivial
      · intro _
        change ∀ q ≤ p, ∃ r ≤ q, r ∈ _
        intro q _
        refine ⟨ofL (toL q ++ List.replicate n false), ext_le q _, ?_⟩
        simp only [Set.mem_iUnion]
        refine ⟨R (cone ((toL q ++ List.replicate n false).take n)), ⟨_, ?_, rfl⟩, ?_⟩
        · rw [List.length_take, List.length_append, List.length_replicate]
          omega
        · exact mem_R_cone _ _ (List.take_prefix _ _)
    obtain ⟨U, ⟨s, hs, rfl⟩, hU⟩ := hJ _ hcov
    exact ⟨s, hs, hU⟩
  choose s hslen hsmem using hlevel
  have hcov : (Set.univ : Set T) =
      dn (⋃ U ∈ {U : Reg T | ∃ t : List Bool, t ≠ s t.length ∧ U = R (cone t)}, U.val) := by
    symm
    ext p
    constructor
    · intro _
      trivial
    · intro _
      change ∀ q ≤ p, ∃ r ≤ q, r ∈ _
      intro q _
      by_cases hq : toL q ++ [true] = s ((toL q).length + 1)
      · refine ⟨ofL (toL q ++ [false]), ext_le q _, ?_⟩
        simp only [Set.mem_iUnion]
        refine ⟨R (cone (toL q ++ [false])), ⟨_, ?_, rfl⟩, ?_⟩
        · intro hEq
          rw [List.length_append, List.length_singleton, ← hq] at hEq
          simp at hEq
        · exact mem_R_cone _ _ (List.prefix_refl _)
      · refine ⟨ofL (toL q ++ [true]), ext_le q _, ?_⟩
        simp only [Set.mem_iUnion]
        refine ⟨R (cone (toL q ++ [true])), ⟨_, ?_, rfl⟩, ?_⟩
        · intro hEq
          rw [List.length_append, List.length_singleton] at hEq
          exact hq hEq
        · exact mem_R_cone _ _ (List.prefix_refl _)
  obtain ⟨U, ⟨t, ht, rfl⟩, hU⟩ := hJ _ hcov
  exact hD (R (cone t)) (R (cone (s t.length))) (disj t (s t.length) (hslen _).symm ht) hU
    (hsmem _)

end OMA.S_mo_321231

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321231.main) := by
  rintro ⟨F, -, -⟩
  exact OMA.S_mo_321231.no_inv
    (F (⟨fun _ => ([] : List Bool), fun _ _ _ => le_rfl⟩ : Unit →o OMA.S_mo_321231.T))
