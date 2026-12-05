import OMAStatements.S_mo_237188
import Mathlib

namespace OMA.P237

open OMA.S_mo_237188

def stp : Fin 5 → Bool → Fin 5
  | 0, true => 1
  | 0, false => 3
  | 1, true => 2
  | 2, true => 2
  | _, _ => 4

theorem dead (w : List Bool) : List.foldl stp 4 w = 4 := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    cases x
    · exact ih
    · exact ih

theorem two (w : List Bool) :
    List.foldl stp 2 w = if (∀ x ∈ w, x = true) then 2 else 4 := by
  induction w with
  | nil => simp
  | cons x t ih =>
    cases x
    · have h : List.foldl stp 2 (false :: t) = List.foldl stp 4 t := rfl
      rw [h, dead]
      simp
    · have h : List.foldl stp 2 (true :: t) = List.foldl stp 2 t := rfl
      rw [h, ih]
      simp

def L : Language Bool := {w | ∀ x ∈ w, x = true}

def M : Language Bool := {w | w = [false] ∨ ((∀ x ∈ w, x = true) ∧ w.length ≠ 1)}

def N1 : Language Bool := {w | w = []}

def N2 : Language Bool := {w | w = [false]}

theorem mem_L (w : List Bool) : w ∈ L ↔ ∀ x ∈ w, x = true := Iff.rfl

theorem mem_M (w : List Bool) :
    w ∈ M ↔ w = [false] ∨ ((∀ x ∈ w, x = true) ∧ w.length ≠ 1) := Iff.rfl

theorem mem_N1 (w : List Bool) : w ∈ N1 ↔ w = [] := Iff.rfl

theorem mem_N2 (w : List Bool) : w ∈ N2 ↔ w = [false] := Iff.rfl

theorem regL : L.IsRegular := by
  refine ⟨Fin 5, inferInstance, ⟨stp, 2, {2}⟩, ?_⟩
  ext w
  rw [DFA.mem_accepts, mem_L]
  show List.foldl stp 2 w ∈ ({2} : Set (Fin 5)) ↔ _
  rw [two]
  by_cases h : ∀ x ∈ w, x = true
  · simp [h]
  · rw [if_neg h]
    simp only [h, iff_false]
    decide

theorem regM : M.IsRegular := by
  refine ⟨Fin 5, inferInstance, ⟨stp, 0, {0, 2, 3}⟩, ?_⟩
  ext w
  rw [DFA.mem_accepts, mem_M]
  show List.foldl stp 0 w ∈ ({0, 2, 3} : Set (Fin 5)) ↔ _
  match w with
  | [] => simp
  | [true] =>
    have h : List.foldl stp 0 [true] = 1 := rfl
    rw [h]
    simp
  | [false] =>
    have h : List.foldl stp 0 [false] = 3 := rfl
    rw [h]
    simp
  | true :: true :: u =>
    have h : List.foldl stp 0 (true :: true :: u) = List.foldl stp 2 u := rfl
    rw [h, two]
    have e : (∀ x ∈ true :: true :: u, x = true) ↔ ∀ x ∈ u, x = true := by simp
    have e2 : (true :: true :: u) ≠ [false] := by simp
    have e3 : (true :: true :: u).length ≠ 1 := by simp
    by_cases hu : ∀ x ∈ u, x = true
    · rw [if_pos hu]
      exact ⟨fun _ => Or.inr ⟨e.2 hu, e3⟩, fun _ => by first | decide | simp⟩
    · rw [if_neg hu]
      constructor
      · intro h4
        exact absurd h4 (by first | decide | simp)
      · rintro (h5 | h5)
        · exact absurd h5 e2
        · exact absurd (e.1 h5.1) hu
  | true :: false :: u =>
    have h : List.foldl stp 0 (true :: false :: u) = List.foldl stp 4 u := rfl
    rw [h, dead]
    simp
  | false :: true :: u =>
    have h : List.foldl stp 0 (false :: true :: u) = List.foldl stp 4 u := rfl
    rw [h, dead]
    simp
  | false :: false :: u =>
    have h : List.foldl stp 0 (false :: false :: u) = List.foldl stp 4 u := rfl
    rw [h, dead]
    simp

theorem regN1 : N1.IsRegular := by
  refine ⟨Fin 5, inferInstance, ⟨stp, 3, {3}⟩, ?_⟩
  ext w
  rw [DFA.mem_accepts, mem_N1]
  show List.foldl stp 3 w ∈ ({3} : Set (Fin 5)) ↔ _
  match w with
  | [] => simp
  | x :: u =>
    have h : List.foldl stp 3 (x :: u) = List.foldl stp 4 u := by
      cases x <;> rfl
    rw [h, dead]
    simp

theorem regN2 : N2.IsRegular := by
  have h : N2 = M ⊓ Lᶜ := by
    ext w
    show w ∈ N2 ↔ w ∈ M ∧ ¬ w ∈ L
    rw [mem_N2, mem_M, mem_L]
    constructor
    · rintro rfl
      exact ⟨Or.inl rfl, by simp⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1.1 h2
  rw [h]
  exact regM.inf regL.compl

theorem profL (n : ℕ) : lengthProfile L n = 1 := by
  unfold lengthProfile
  have : Unique {w : List Bool // w ∈ L ∧ w.length = n} :=
    ⟨⟨⟨List.replicate n true, (mem_L _).2 (by simp), by simp⟩⟩,
      fun w => Subtype.ext (List.eq_replicate_iff.2 ⟨w.2.2, (mem_L _).1 w.2.1⟩)⟩
  exact Nat.card_unique

theorem profM (n : ℕ) : lengthProfile M n = 1 := by
  unfold lengthProfile
  by_cases hn : n = 1
  · subst hn
    have : Unique {w : List Bool // w ∈ M ∧ w.length = 1} :=
      ⟨⟨⟨[false], (mem_M _).2 (Or.inl rfl), rfl⟩⟩, fun w => Subtype.ext (by
        rcases (mem_M _).1 w.2.1 with h | h
        · exact h
        · exact absurd w.2.2 h.2)⟩
    exact Nat.card_unique
  · have : Unique {w : List Bool // w ∈ M ∧ w.length = n} :=
      ⟨⟨⟨List.replicate n true, (mem_M _).2 (Or.inr ⟨by simp, by simpa using hn⟩), by simp⟩⟩,
        fun w => Subtype.ext (by
          rcases (mem_M _).1 w.2.1 with h | h
          · exact absurd (by rw [← w.2.2, h]; rfl) hn
          · exact List.eq_replicate_iff.2 ⟨w.2.2, h.1⟩)⟩
    exact Nat.card_unique

theorem maxL : maximalType L ≤ Ordinal.omega0 := by
  apply csSup_le'
  rintro o ⟨r, hr, hext, rfl⟩
  have := hr
  rw [← Ordinal.type_nat_lt]
  refine (RelEmbedding.ofMonotone (fun w : Words L => w.val.length) ?_).ordinal_type_le
  intro a b hab
  show a.val.length < b.val.length
  by_contra hlt
  have hle : b.val.length ≤ a.val.length := not_lt.1 hlt
  have ha : a.val = List.replicate a.val.length true :=
    List.eq_replicate_iff.2 ⟨rfl, (mem_L _).1 a.2⟩
  have hb : b.val = List.replicate b.val.length true :=
    List.eq_replicate_iff.2 ⟨rfl, (mem_L _).1 b.2⟩
  have hsub : b.val.Sublist a.val := by
    rw [ha, hb]
    exact (List.replicate_sublist_replicate true).2 hle
  by_cases hne : b = a
  · subst hne
    exact (irrefl_of r b) hab
  · exact asymm_of r hab (hext b a hsub hne)

def g (w : Words M) : WithTop ℕ :=
  if w.val = [false] then ⊤ else (w.val.length : WithTop ℕ)

theorem g_inj : Function.Injective g := by
  intro a b h
  unfold g at h
  apply Subtype.ext
  by_cases ha : a.val = [false]
  · by_cases hb : b.val = [false]
    · rw [ha, hb]
    · rw [if_pos ha, if_neg hb] at h
      exact absurd h.symm (WithTop.coe_ne_top)
  · by_cases hb : b.val = [false]
    · rw [if_neg ha, if_pos hb] at h
      exact absurd h (WithTop.coe_ne_top)
    · rw [if_neg ha, if_neg hb] at h
      have hl : a.val.length = b.val.length := WithTop.coe_injective h
      have ha' := (Or.resolve_left ((mem_M _).1 a.2) ha).1
      have hb' := (Or.resolve_left ((mem_M _).1 b.2) hb).1
      calc a.val = List.replicate a.val.length true := List.eq_replicate_iff.2 ⟨rfl, ha'⟩
        _ = List.replicate b.val.length true := by rw [hl]
        _ = b.val := (List.eq_replicate_iff.2 ⟨rfl, hb'⟩).symm

def rM (a b : Words M) : Prop := g a < g b

theorem rM_wo : IsWellOrder (Words M) rM :=
  (RelEmbedding.preimage ⟨g, g_inj⟩ (· < ·)).isWellOrder

theorem rM_ext (a b : Words M) (hs : a.val.Sublist b.val) (hne : a ≠ b) : rM a b := by
  have hlen : a.val.length < b.val.length := by
    rcases lt_or_eq_of_le hs.length_le with h | h
    · exact h
    · exact absurd (Subtype.ext (hs.eq_of_length h)) hne
  unfold rM g
  by_cases hb : b.val = [false]
  · have ha : a.val ≠ [false] := by
      intro ha
      rw [ha, hb] at hlen
      exact lt_irrefl _ hlen
    rw [if_neg ha, if_pos hb]
    exact WithTop.coe_lt_top _
  · have hb' := (Or.resolve_left ((mem_M _).1 b.2) hb).1
    have ha : a.val ≠ [false] := by
      intro ha
      have h1 : false ∈ a.val := by rw [ha]; simp
      have h2 := hb' false (hs.subset h1)
      exact absurd h2 (by decide)
    rw [if_neg ha, if_neg hb]
    exact WithTop.coe_lt_coe.2 hlen

theorem rM_top (n : ℕ) (h : List.replicate (n + 2) true ∈ M) :
    rM ⟨List.replicate (n + 2) true, h⟩ ⟨[false], (mem_M _).2 (Or.inl rfl)⟩ := by
  unfold rM g
  have h1 : List.replicate (n + 2) true ≠ [false] := by
    intro h
    have h2 := congrArg List.length h
    simp at h2
  rw [if_neg h1, if_pos rfl]
  exact WithTop.coe_lt_top _

theorem maxM : Ordinal.omega0 < maximalType M := by
  have := rM_wo
  have hmem : Ordinal.type rM ∈ extensionTypes M := ⟨rM, rM_wo, rM_ext, rfl⟩
  have hbdd : BddAbove (extensionTypes M) := by
    refine ⟨(Order.succ (Cardinal.mk (Words M))).ord, ?_⟩
    rintro o ⟨r, hr, -, rfl⟩
    exact (Cardinal.lt_ord.2 (by rw [Ordinal.card_type]; exact Order.lt_succ _)).le
  have h1 : Ordinal.type rM ≤ maximalType M := le_csSup hbdd hmem
  have h2 : Ordinal.typein rM ⟨[false], (mem_M _).2 (Or.inl rfl)⟩ < Ordinal.type rM :=
    Ordinal.typein_lt_type rM _
  have h3 : Ordinal.omega0 ≤ Ordinal.typein rM ⟨[false], (mem_M _).2 (Or.inl rfl)⟩ := by
    rw [← Ordinal.aleph0_le_card, Ordinal.card_typein]
    have hm : ∀ n : ℕ, List.replicate (n + 2) true ∈ M := fun n =>
      (mem_M _).2 (Or.inr ⟨by simp, by simp⟩)
    have : Infinite {y : Words M // rM y ⟨[false], (mem_M _).2 (Or.inl rfl)⟩} :=
      Infinite.of_injective
        (fun n : ℕ => (⟨⟨List.replicate (n + 2) true, hm n⟩, rM_top n (hm n)⟩ :
          {y : Words M // rM y ⟨[false], (mem_M _).2 (Or.inl rfl)⟩}))
        (by
          intro m n h
          have h2 := congrArg (fun y => y.val.val.length) h
          simpa using h2)
    exact Cardinal.aleph0_le_mk _
  exact lt_of_le_of_lt h3 (lt_of_lt_of_le h2 h1)

theorem max_unique (N : Language Bool) [Nonempty (Words N)] [Subsingleton (Words N)] :
    maximalType N = 1 := by
  have h : extensionTypes N = {1} := by
    ext o
    constructor
    · rintro ⟨r, hr, -, rfl⟩
      exact Ordinal.type_eq_one_of_unique r
    · intro ho
      rw [Set.mem_singleton_iff] at ho
      subst ho
      exact ⟨emptyRelation, inferInstance,
        fun a b _ hne => absurd (Subsingleton.elim a b) hne,
        Ordinal.type_eq_one_of_unique _⟩
  unfold maximalType
  rw [h, csSup_singleton]

theorem maxN : maximalType N1 = maximalType N2 := by
  have : Nonempty (Words N1) := ⟨⟨[], rfl⟩⟩
  have : Subsingleton (Words N1) :=
    ⟨fun a b => Subtype.ext (((mem_N1 _).1 a.2).trans ((mem_N1 _).1 b.2).symm)⟩
  have : Nonempty (Words N2) := ⟨⟨[false], rfl⟩⟩
  have : Subsingleton (Words N2) :=
    ⟨fun a b => Subtype.ext (((mem_N2 _).1 a.2).trans ((mem_N2 _).1 b.2).symm)⟩
  rw [max_unique N1, max_unique N2]

theorem profN : lengthProfile N1 ≠ lengthProfile N2 := by
  intro h
  have h0 := congrFun h 0
  unfold lengthProfile at h0
  have hA : Nat.card {w : List Bool // w ∈ N1 ∧ w.length = 0} = 1 := by
    have : Unique {w : List Bool // w ∈ N1 ∧ w.length = 0} :=
      ⟨⟨⟨[], rfl, rfl⟩⟩, fun w => Subtype.ext ((mem_N1 _).1 w.2.1)⟩
    exact Nat.card_unique
  have hB : Nat.card {w : List Bool // w ∈ N2 ∧ w.length = 0} = 0 := by
    have : IsEmpty {w : List Bool // w ∈ N2 ∧ w.length = 0} := ⟨fun w => by
      have h1 : w.val = [false] := (mem_N2 _).1 w.2.1
      have h2 := w.2.2
      rw [h1] at h2
      simp at h2⟩
    exact Nat.card_of_isEmpty
  rw [hA, hB] at h0
  exact absurd h0 (by decide)

end OMA.P237

theorem OMA.solution : type_of% @OMA.S_mo_237188.main := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e := h Bool OMA.P237.L OMA.P237.M OMA.P237.regL OMA.P237.regM
      (funext fun n => (OMA.P237.profL n).trans (OMA.P237.profM n).symm)
    have h1 := OMA.P237.maxM
    rw [← e] at h1
    exact absurd OMA.P237.maxL (not_le.2 h1)
  · exact OMA.P237.profN
      (h Bool OMA.P237.N1 OMA.P237.N2 OMA.P237.regN1 OMA.P237.regN2 OMA.P237.maxN)
