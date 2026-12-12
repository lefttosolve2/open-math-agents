import OMAStatements.S_mo_515077

-- Reduction mo-515077.R1 of Diameters and growths for $SL(2,Z/nZ)$ with simple generators - how much is known?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_515077_R1

open scoped MatrixGroups Pointwise
open OMA.S_mo_515077

/-- Within the finite search horizon, the successive new elements of the
    padded generator powers never increase after a strict decrease. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let A : Set (SL(2, ZMod n)) := insert 1 (generators n)
    let c : ℕ → ℕ := fun d =>
      if d = 0 then (A ^ d).ncard else (A ^ d \ A ^ (d - 1)).ncard
    ∀ i j : ℕ, i < j → j + 1 < n ^ 4 → c (i + 1) < c i → c (j + 1) ≤ c j

/-- A shortest word in a finite monoid has length below its cardinality. -/
def H2 : Prop :=
  ∀ (G : Type) [Monoid G] [Finite G] (S : Set G) (w : List G),
    (∀ a ∈ w, a ∈ S) →
    (∀ v : List G, v.length < w.length → (∀ a ∈ v, a ∈ S) → v.prod ≠ w.prod) →
    w.length < Nat.card G

theorem shortest_length : H2 := by
  intro G _ _ S w hw hmin
  let f : Fin (w.length + 1) → G := fun i => (w.take i).prod
  have hne (i j : Fin (w.length + 1)) (hij : i < j) : f i ≠ f j := by
    intro heq
    let v := w.take i ++ w.drop j
    have hi : (i : ℕ) ≤ w.length := Nat.le_of_lt_succ i.isLt
    have hj : (j : ℕ) ≤ w.length := Nat.le_of_lt_succ j.isLt
    have hlt : (i : ℕ) < (j : ℕ) := hij
    have hlen : v.length < w.length := by
      simp only [v, List.length_append, List.length_take, List.length_drop, min_eq_left hi]
      omega
    refine hmin v hlen (fun a ha => ?_) ?_
    · rcases List.mem_append.mp ha with ha | ha
      · exact hw a (List.mem_of_mem_take ha)
      · exact hw a (List.mem_of_mem_drop ha)
    · change (w.take i).prod = (w.take j).prod at heq
      change ((w.take i) ++ w.drop j).prod = w.prod
      rw [List.prod_append, heq, List.prod_take_mul_prod_drop]
  have hf : Function.Injective f := by
    intro i j heq
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (hne i j hij heq).elim
    · exact hij
    · exact (hne j i hji heq.symm).elim
  have hcard := Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_fin, Nat.succ_le_iff] using hcard

private theorem mem_ball {G : Type} [Monoid G] (S : Set G) (d : ℕ) (g : G) :
    g ∈ (insert 1 S) ^ d ↔
      ∃ w : List G, w.length ≤ d ∧ (∀ a ∈ w, a ∈ S) ∧ w.prod = g := by
  induction d generalizing g with
  | zero => simp [Set.mem_one, List.length_eq_zero_iff, eq_comm]
  | succ d ih =>
      rw [pow_succ']
      constructor
      · intro h
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp h
        obtain ⟨w, hlen, hw, rfl⟩ := (ih b).mp hb
        rcases Set.mem_insert_iff.mp ha with rfl | ha
        · exact ⟨w, hlen.trans (Nat.le_succ _), hw, (one_mul _).symm⟩
        · refine ⟨a :: w, by simpa using Nat.succ_le_succ hlen, ?_, rfl⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ha
          · exact hw x hx
      · rintro ⟨w, hlen, hw, rfl⟩
        cases w with
        | nil =>
            have hnil : (1 : G) ∈ (insert 1 S) ^ d :=
              (ih 1).mpr ⟨[], by simp, by simp, rfl⟩
            simpa using Set.mul_mem_mul (Set.mem_insert 1 S) hnil
        | cons a w =>
            have ha : a ∈ insert 1 S := Set.mem_insert_of_mem _ (hw a (by simp))
            have htail : w.prod ∈ (insert 1 S) ^ d :=
              (ih w.prod).mpr ⟨w, by simpa using hlen, fun x hx => hw x (by simp [hx]), rfl⟩
            exact Set.mul_mem_mul ha htail

private theorem layer_eq (n d : ℕ) :
    let A : Set (SL(2, ZMod n)) := insert 1 (generators n)
    layerSize n d = if d = 0 then (A ^ d).ncard else (A ^ d \ A ^ (d - 1)).ncard := by
  intro A
  change ({g | HasWordOfLength n g d ∧ ∀ e < d, ¬ HasWordOfLength n g e} :
    Set (SL(2, ZMod n))).ncard = _
  have ball (k : ℕ) (g : SL(2, ZMod n)) :
      g ∈ A ^ k ↔ ∃ e ≤ k, HasWordOfLength n g e := by
    rw [mem_ball]
    constructor
    · rintro ⟨w, hw, hS, hprod⟩
      exact ⟨w.length, hw, w, rfl, hS, hprod⟩
    · rintro ⟨e, he, w, rfl, hw, hprod⟩
      exact ⟨w, he, hw, hprod⟩
  by_cases hd : d = 0
  · subst d
    rw [if_pos rfl]
    apply congrArg Set.ncard
    ext g
    simp [HasWordOfLength, List.length_eq_zero_iff]
  · rw [if_neg hd]
    apply congrArg Set.ncard
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, ball]
    constructor
    · rintro ⟨hg, hmin⟩
      refine ⟨⟨d, le_rfl, hg⟩, ?_⟩
      rintro ⟨e, he, hew⟩
      exact hmin e (by omega) hew
    · rintro ⟨⟨e, he, hew⟩, hnone⟩
      have heq : e = d := by
        by_contra hne
        exact hnone ⟨e, by omega, hew⟩
      subst e
      exact ⟨hew, fun k hk hkw => hnone ⟨k, by omega, hkw⟩⟩

private theorem layer_zero (h₂ : H2) (n : ℕ) (hn : 2 ≤ n) (d : ℕ) (hd : n ^ 4 ≤ d) :
    layerSize n d = 0 := by
  let : NeZero n := ⟨by omega⟩
  have hcard : Nat.card (SL(2, ZMod n)) ≤ n ^ 4 := by
    calc
      _ ≤ Nat.card (Matrix (Fin 2) (Fin 2) (ZMod n)) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = n ^ 4 := by
        change Nat.card (Fin 2 → Fin 2 → ZMod n) = n ^ 4
        rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul]
  change ({g | HasWordOfLength n g d ∧ ∀ e < d, ¬ HasWordOfLength n g e} :
    Set (SL(2, ZMod n))).ncard = 0
  suffices he : ({g | HasWordOfLength n g d ∧ ∀ e < d, ¬ HasWordOfLength n g e} :
      Set (SL(2, ZMod n))) = ∅ by rw [he, Set.ncard_empty]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro g ⟨⟨w, rfl, hw, rfl⟩, hmin⟩
  have hlt := h₂ (SL(2, ZMod n)) (generators n) w hw
    (fun v hv hvS hprod => hmin v.length hv ⟨v, rfl, hvS, hprod⟩)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_515077.main := by
  intro h₁ h₂ n hn
  by_cases h : ∃ d, layerSize n (d + 1) < layerSize n d
  · refine ⟨Nat.find h, ?_, ?_⟩
    · exact fun d hd => le_of_not_gt (Nat.find_min h hd)
    · intro d hd
      by_cases heq : d = Nat.find h
      · subst d
        exact (Nat.find_spec h).le
      · by_cases hbound : d + 1 < n ^ 4
        · simpa only [← layer_eq] using
            h₁ n hn (Nat.find h) d (lt_of_le_of_ne hd (Ne.symm heq)) hbound (by
              simpa only [layer_eq] using Nat.find_spec h)
        · rw [layer_zero h₂ n hn (d + 1) (by omega)]
          exact Nat.zero_le _
  · refine ⟨n ^ 4, fun d _ => le_of_not_gt (fun hd => h ⟨d, hd⟩), ?_⟩
    intro d hd
    rw [layer_zero h₂ n hn d hd, layer_zero h₂ n hn (d + 1) (by omega)]

end OMA.R_mo_515077_R1
