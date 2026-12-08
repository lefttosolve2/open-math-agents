import OMAStatements.S_mo_449688
import Mathlib.Analysis.Complex.Polynomial.GaussLucas

namespace OmaLah
open Finset Polynomial OMA.S_mo_449688
variable {α β : Type*}
def Good (S : Finset (List α)) : Prop :=
  (∀ l ∈ S, l ≠ [] ∧ l.Nodup) ∧ ∀ a : α, ∃! l, l ∈ S ∧ a ∈ l
abbrev Parts (α : Type*) := {S : Finset (List α) // Good S}

noncomputable instance [Fintype α] : Fintype (Parts α) := by
  classical
  let e := Equiv.finsetSubtypeComm (fun l : List α => l.Nodup)
  apply Fintype.ofInjective (fun p : Parts α => e.symm ⟨p.val, fun l hl => (p.prop.1 l hl).2⟩)
  intro p q h
  have h' := e.symm.injective h
  exact Subtype.ext (congrArg (fun s : {s : Finset (List α) // ∀ l∈s, l.Nodup} => s.val) h')

lemma eq_block (p : Parts α) {a : α} {l k : List α}
    (hl : l ∈ p.val) (hk : k ∈ p.val) (ha : a ∈ l) (hb : a ∈ k) : l = k := by
  obtain ⟨_, _, h⟩ := p.prop.2 a
  exact (h _ ⟨hl, ha⟩).trans (h _ ⟨hk, hb⟩).symm

def HasHead (S : Parts α) (a : α) : Prop := ∃ l : List α, a :: l ∈ S.val
def Second (S : Parts α) (a b : α) : Prop := ∃ l : List α, a :: b :: l ∈ S.val

lemma second_unique (p : Parts α) {a b c : α} (h : Second p a b) (h' : Second p a c) : b = c := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'
  have he := eq_block p hl hk (show a ∈ a :: b :: l by simp) (by simp)
  exact (List.cons.inj (List.cons.inj he).2).1

lemma no_head_second (p : Parts α) {a b : α} (h : Second p a b) : ¬ HasHead p b := by
  obtain ⟨l, hl⟩ := h
  rintro ⟨k, hk⟩
  have e := eq_block p hl hk (show b ∈ a :: b :: l by simp) (by simp)
  have he := (List.cons.inj e).1
  subst a
  have hn := (p.prop.1 _ hl).2
  simp at hn

lemma head_or_second (p : Parts α) (a : α) : HasHead p a ↔ [a] ∈ p.val ∨ ∃ b, Second p a b := by
  constructor
  · rintro ⟨l, hl⟩
    cases l with
    | nil => exact Or.inl hl
    | cons b t => exact Or.inr ⟨b, t, hl⟩
  · rintro (hl | ⟨b, t, hl⟩)
    · exact ⟨[], hl⟩
    · exact ⟨b :: t, hl⟩

lemma solo_not_second (p : Parts α) {a : α} (h : [a] ∈ p.val) : ¬ ∃ b, Second p a b := by
  rintro ⟨b, l, hl⟩
  have he := eq_block p h hl (show a ∈ [a] by simp) (by simp)
  simp at he

def ins [DecidableEq α] (j : α) : List α → List (Option α)
  | [] => []
  | a :: l => some a :: (if a = j then none :: ins j l else ins j l)

def strip (l : List (Option α)) : List α := l.filterMap id
@[simp] lemma strip_nil : strip ([] : List (Option α)) = [] := rfl
@[simp] lemma strip_some (x : α) (l : List (Option α)) : strip (some x :: l) = x :: strip l := rfl
@[simp] lemma strip_none (l : List (Option α)) : strip (none :: l) = strip l := rfl

@[simp] lemma strip_ins [DecidableEq α] (j : α) (l : List α) : strip (ins j l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : a = j <;> simp [ins, h, ih]

@[simp] lemma some_mem_ins [DecidableEq α] (a j : α) (l : List α) : some a ∈ ins j l ↔ a ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x l ih => by_cases h : x = j <;> simp [ins, h, ih]

@[simp] lemma none_mem_ins [DecidableEq α] (j : α) (l : List α) : none ∈ ins j l ↔ j ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x l ih => by_cases h : x = j <;> simp [ins, h, Ne.symm, ih]

lemma ins_nodup [DecidableEq α] (j : α) {l : List α} (hl : l.Nodup) : (ins j l).Nodup := by
  induction l with
  | nil => simp [ins]
  | cons a l ih =>
    simp only [List.nodup_cons] at hl
    by_cases h : a = j
    · subst a; simp [ins, hl.1, ih hl.2]
    · simp [ins, h, hl.1, ih hl.2]

@[simp] lemma mem_strip (a : α) (l : List (Option α)) : a ∈ strip l ↔ some a ∈ l := by
  simp [strip, List.mem_filterMap]

lemma strip_nodup {l : List (Option α)} (h : l.Nodup) : (strip l).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.nodup_cons] at h; cases a <;> simp [h.1, ih h.2]

lemma strip_of_no_none {l : List (Option α)} (h : none ∉ l) : (strip l).map some = l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp_all

@[simp] lemma strip_map_some (l : List α) : strip (l.map some) = l := by
  induction l <;> simp_all

lemma ins_of_not_mem [DecidableEq α] {j : α} {l : List α} (h : j ∉ l) : ins j l = l.map some := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at h
    simp [ins, Ne.symm h.1, ih h.2]

def prevNone [DecidableEq α] : List (Option α) → Option α
  | [] => none
  | a::l => if l.head? = some none then a else prevNone l

lemma ins_head_ne [DecidableEq α] (j : α) (l : List α) : (ins j l).head? ≠ some none := by
  cases l <;> simp [ins]

lemma prevNone_ins [DecidableEq α] {j : α} {l : List α} (h : j ∈ l) : prevNone (ins j l) = some j := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases he : a = j
    · simp [ins, he, prevNone]
    · simp [ins, he, prevNone, ins_head_ne, ih (by simpa [Ne.symm he] using h)]

lemma ins_strip_of_tail [DecidableEq α] {l : List (Option α)}
    (hd : l.Nodup) (hl : none ∈ l) (hh : l.head? ≠ some none) : ∃ j : α, ins j (strip l) = l := by
  induction l with
  | nil => simp at hl
  | cons a l ih =>
    cases a with
    | none => simp at hh
    | some a =>
      rw [List.nodup_cons] at hd
      have hn : none ∈ l := by simpa using hl
      by_cases he : l.head? = some none
      · obtain ⟨t, rfl⟩ : ∃ t, l = none :: t := by
          cases l with
          | nil => simp at he
          | cons b t => simp at he; exact ⟨t, by rw [he]⟩
        have hnt : none ∉ t := (List.nodup_cons.mp hd.2).1
        have hat : a ∉ strip t := fun haz => hd.1 (by simp [(mem_strip _ _).mp haz])
        exact ⟨a, by simp [ins, ins_of_not_mem hat, strip_of_no_none hnt]⟩
      · obtain ⟨j, hj⟩ := ih hd.2 hn he
        have hjm : j ∈ strip l := (none_mem_ins _ _).mp (by rw [hj]; exact hn)
        have hja : a ≠ j := fun e => hd.1 (by rw [e]; exact (mem_strip _ _).mp hjm)
        exact ⟨j, by simp [ins, hja, hj]⟩

noncomputable def addAfter (j : α) (S : Parts α) : Parts (Option α) := by
  classical
  refine ⟨S.val.image (ins j), ?_⟩
  constructor
  · intro l hl
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hl
    refine ⟨fun h => (S.prop.1 _ hk).1 ?_, ins_nodup _ (S.prop.1 _ hk).2⟩
    simpa using congrArg strip h
  · intro a
    let b := a.getD j
    have hb (l : List α) : a ∈ ins j l ↔ b ∈ l := by cases a <;> simp [b]
    obtain ⟨l, hl, hu⟩ := S.prop.2 b
    refine ⟨ins j l, ⟨mem_image_of_mem _ hl.1, (hb _).2 hl.2⟩, ?_⟩
    rintro k ⟨hk, ha⟩
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hk
    rw [hu _ ⟨ht, (hb _).1 ha⟩]

noncomputable def stripParts (S : Parts (Option α)) : Parts α := by
  classical
  refine ⟨(S.val.image strip).erase [], ?_⟩
  constructor
  · intro l hl
    obtain ⟨hn, hl⟩ := mem_erase.mp hl
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hl
    exact ⟨hn, strip_nodup (S.prop.1 _ hk).2⟩
  · intro a
    obtain ⟨l, hl, hu⟩ := S.prop.2 (some a)
    have ha := (mem_strip a l).2 hl.2
    refine ⟨strip l, ⟨mem_erase.mpr ⟨fun h => by simp [h] at ha, mem_image_of_mem _ hl.1⟩, ha⟩, ?_⟩
    rintro k ⟨hk, ha'⟩
    obtain ⟨k', hk', rfl⟩ := mem_image.mp (mem_erase.mp hk).2
    rw [hu _ ⟨hk', (mem_strip _ _).1 ha'⟩]

@[simp] lemma stripParts_addAfter (j : α) (S : Parts α) : stripParts (addAfter j S) = S := by
  classical
  apply Subtype.ext
  ext l
  simp only [stripParts, addAfter, mem_erase, mem_image, Subtype.coe_mk]
  constructor
  · rintro ⟨_, k, ⟨t, ht, rfl⟩, rfl⟩; rwa [strip_ins]
  · intro hl; exact ⟨(S.prop.1 _ hl).1, ins j l, ⟨l, hl, rfl⟩, strip_ins _ _⟩

lemma addAfter_injective : Function.Injective (fun p : α × Parts α => addAfter p.1 p.2) := by
  classical
  rintro ⟨j, S⟩ ⟨k, T⟩ h
  change addAfter j S = addAfter k T at h
  have hs : S = T := by simpa using congrArg stripParts h
  subst T
  obtain ⟨l, hl, _⟩ := S.prop.2 j
  have hm : ins j l ∈ (addAfter k S).val := by
    rw [← h]
    exact mem_image_of_mem _ hl.1
  obtain ⟨t, ht, e⟩ := mem_image.mp hm
  have he : t = l := by simpa using congrArg strip e
  subst t
  have hk : k ∈ l := (none_mem_ins _ _).1 (by rw [e]; exact (none_mem_ins _ _).2 hl.2)
  have he := congrArg prevNone e
  rw [prevNone_ins hk, prevNone_ins hl.2, Option.some_inj] at he
  subst k
  rfl

lemma addAfter_second (j a : α) (S : Parts α) :
    Second (addAfter j S) (some a) none ↔ a = j ∧ HasHead S a := by
  classical
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨k, hk, he⟩ := mem_image.mp hl
    change ins j k = some a :: none :: l at he
    cases k with
    | nil => simp [ins] at he
    | cons x t =>
      by_cases hx : x = j
      · subst x
        simp only [ins, if_true, List.cons.injEq, Option.some.injEq] at he
        rcases he with ⟨rfl, _⟩
        exact ⟨rfl, t, hk⟩
      · simp only [ins, if_neg hx, List.cons.injEq, Option.some.injEq] at he
        exact False.elim (ins_head_ne j t (by rw [he.2]; rfl))
  · rintro ⟨rfl, l, hl⟩
    exact ⟨ins a l, mem_image.mpr ⟨a :: l, hl, by simp [ins]⟩⟩

lemma addAfter_noHead (j : α) (S : Parts α) : ¬ HasHead (addAfter j S) none := by
  classical
  rintro ⟨l, hl⟩
  obtain ⟨k, _, he⟩ := mem_image.mp hl
  exact ins_head_ne j k (by rw [he]; rfl)

lemma inv_nonhead (S : Parts (Option α)) (hn : ¬ HasHead S none) :
    ∃ j : α, addAfter j (stripParts S) = S := by
  classical
  obtain ⟨l, hl, hu⟩ := S.prop.2 none
  have hh : l.head? ≠ some none := by
    intro h
    cases l with
    | nil => simp at h
    | cons a t => simp at h; subst a; exact hn ⟨t, hl.1⟩
  obtain ⟨j, hj⟩ := ins_strip_of_tail (S.prop.1 _ hl.1).2 hl.2 hh
  have hs (k : List (Option α)) (hk : k ∈ S.val) : ins j (strip k) = k := by
    by_cases hkl : k = l
    · simpa [hkl] using hj
    have h0 : none ∉ k := fun hc => hkl (hu _ ⟨hk, hc⟩)
    have h1 : j ∉ strip k := by
      intro hc
      have haj := (none_mem_ins _ _).1 (show none ∈ ins j (strip l) by rw [hj]; exact hl.2)
      exact hkl (eq_block S hk hl.1 ((mem_strip _ _).mp hc) ((mem_strip _ _).mp haj))
    rw [ins_of_not_mem h1, strip_of_no_none h0]
  refine ⟨j, Subtype.ext ?_⟩
  ext k
  simp only [addAfter, stripParts, Subtype.coe_mk, mem_image, mem_erase]
  constructor
  · rintro ⟨v, ⟨_, w, hw, rfl⟩, rfl⟩; rwa [hs _ hw]
  · intro hk
    refine ⟨strip k, ⟨?_, k, hk, rfl⟩, hs _ hk⟩
    intro he
    exact (S.prop.1 _ hk).1 (by rw [← hs _ hk, he]; rfl)

noncomputable def addSolo (p : Parts α) : Parts (Option α) := by
  classical
  refine ⟨insert [none] (p.val.image (List.map some)), ?_⟩
  constructor
  · intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · simp
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hl
      exact ⟨by simpa using (p.prop.1 _ hk).1, (p.prop.1 _ hk).2.map (Option.some_injective _)⟩
  · intro a
    cases a with
    | none =>
      refine ⟨[none], ⟨mem_insert_self .., by simp⟩, ?_⟩
      rintro k ⟨hk, ha⟩
      rcases mem_insert.mp hk with rfl | hk'
      · rfl
      · obtain ⟨t, _, rfl⟩ := mem_image.mp hk'
        simp at ha
    | some a =>
      obtain ⟨l, hl, hu⟩ := p.prop.2 a
      refine ⟨l.map some, ⟨mem_insert_of_mem (mem_image_of_mem _ hl.1), List.mem_map_of_mem hl.2⟩, ?_⟩
      rintro k ⟨hk, ha⟩
      rcases mem_insert.mp hk with rfl | hk'
      · simp at ha
      · obtain ⟨t, ht, rfl⟩ := mem_image.mp hk'
        rw [hu _ ⟨ht, by simpa using ha⟩]

lemma addSolo_mem (p : Parts α) : [none] ∈ (addSolo p).val := by
  classical
  exact mem_insert_self ..

@[simp] lemma stripParts_addSolo (p : Parts α) : stripParts (addSolo p) = p := by
  classical
  apply Subtype.ext
  ext l
  simp only [stripParts, addSolo, Subtype.coe_mk, mem_erase, mem_image, mem_insert]
  constructor
  · rintro ⟨hne, k, (rfl | ⟨t, ht, rfl⟩), rfl⟩
    · exact False.elim (hne rfl)
    · simpa using ht
  · intro hl
    exact ⟨(p.prop.1 _ hl).1, l.map some, Or.inr ⟨l, hl, rfl⟩, strip_map_some _⟩

lemma addSolo_injective : Function.Injective (addSolo : Parts α → _) := fun _ _ h => by
  simpa using congrArg stripParts h

lemma inv_solo (p : Parts (Option α)) (h : [none] ∈ p.val) : addSolo (stripParts p) = p := by
  classical
  have hh (l : List (Option α)) (hl : l ∈ p.val) (hne : l ≠ [none]) : none ∉ l :=
    fun hn => hne (eq_block p hl h hn (by simp))
  apply Subtype.ext
  ext l
  simp only [addSolo, stripParts, Subtype.coe_mk, mem_insert, mem_image, mem_erase]
  constructor
  · rintro (rfl | ⟨v, ⟨hn, k, hk, rfl⟩, rfl⟩)
    · exact h
    · rw [strip_of_no_none (hh k hk (fun h' => hn (h' ▸ rfl)))]
      exact hk
  · intro hl
    by_cases h' : l = [none]
    · exact Or.inl h'
    have he := strip_of_no_none (hh l hl h')
    exact Or.inr ⟨strip l, ⟨fun e => (p.prop.1 _ hl).1 (by rw [e] at he; exact he.symm), l, hl, rfl⟩, he⟩

def listEmb (e : α ≃ β) : List α ↪ List β :=
  ⟨List.map e, fun _ _ h => by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map e.symm) h⟩
@[simp] lemma listEmb_apply (e : α ≃ β) (l : List α) : listEmb e l = l.map e := rfl

noncomputable def relabel (e : α ≃ β) (p : Parts α) : Parts β := by
  refine ⟨p.val.map (listEmb e), ?_⟩
  constructor
  · intro l hl
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hl
    obtain ⟨hne, hnd⟩ := p.prop.1 _ hk
    change k.map e ≠ [] ∧ (k.map e).Nodup
    exact ⟨by simpa, hnd.map e.injective⟩
  · intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    obtain ⟨k, hk, hu⟩ := p.prop.2 a
    refine ⟨k.map e, ⟨mem_map.mpr ⟨k, hk.1, rfl⟩, List.mem_map_of_mem hk.2⟩, ?_⟩
    rintro l ⟨hl, ha⟩
    obtain ⟨t, ht, rfl⟩ := mem_map.mp hl
    change e a ∈ t.map e at ha
    exact congrArg (List.map e) (hu _ ⟨ht, by simpa using ha⟩)

@[simp] lemma val_relabel (e : α ≃ β) (p : Parts α) : (relabel e p).val = p.val.map (listEmb e) := rfl

@[simp] lemma relabel_inv (e : α ≃ β) (p : Parts α) : relabel e.symm (relabel e p) = p := by
  apply Subtype.ext
  ext l
  simp [map_map, List.map_map, Function.comp_def]

lemma relabel_injective (e : α ≃ β) : Function.Injective (relabel e) :=
  fun _ _ h => by simpa using congrArg (relabel e.symm) h
lemma relabel_right (e : α ≃ β) (p : Parts β) : relabel e (relabel e.symm p) = p := by
  simpa using relabel_inv e.symm p

@[simp] lemma relabel_head (e : α ≃ β) (p : Parts α) (a : α) : HasHead (relabel e p) (e a) ↔ HasHead p a := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨k, hk, he⟩ := mem_map.mp hl
    change k.map e = e a :: l at he
    cases k with
    | nil => simp at he
    | cons b t =>
      simp only [List.map_cons, List.cons.injEq, Equiv.apply_eq_iff_eq] at he
      exact ⟨t, he.1 ▸ hk⟩
  · rintro ⟨l, hl⟩
    exact ⟨l.map e, mem_map.mpr ⟨a :: l, hl, rfl⟩⟩

@[simp] lemma relabel_second (e : α ≃ β) (p : Parts α) (a b : α) :
    Second (relabel e p) (e a) (e b) ↔ Second p a b := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨k, hk, he⟩ := mem_map.mp hl
    change k.map e = e a :: e b :: l at he
    cases k with
    | nil => simp at he
    | cons x k =>
      cases k with
      | nil => simp at he
      | cons y t =>
        simp only [List.map_cons, List.cons.injEq, Equiv.apply_eq_iff_eq] at he
        exact ⟨t, he.1 ▸ he.2.1 ▸ hk⟩
  · rintro ⟨l, hl⟩
    exact ⟨l.map e, mem_map.mpr ⟨a :: b :: l, hl, rfl⟩⟩

@[simp] lemma relabel_solo (e : α ≃ β) (p : Parts α) (a : α) : [e a] ∈ (relabel e p).val ↔ [a] ∈ p.val := by
  rw [val_relabel, mem_map]
  constructor
  · rintro ⟨l, hl, he⟩
    have h' : listEmb e l = listEmb e [a] := he
    rwa [show l = [a] from (listEmb e).injective h'] at hl
  · exact fun h => ⟨[a], h, rfl⟩

noncomputable def skip {n : ℕ} (i : Fin (n+1)) : Option (Fin n) ≃ Fin (n+1) :=
  Equiv.ofBijective (fun a => a.elim i i.succAbove) (by
    constructor
    · intro x y h; cases x <;> cases y <;> simp_all [Fin.succAbove_ne, Fin.ne_succAbove]
    · intro x
      by_cases h : x=i
      · exact ⟨none, h.symm⟩
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq_iff.mpr h
      exact ⟨some a, ha⟩)
@[simp] lemma skip_none {n : ℕ} (i : Fin (n+1)) : skip i none = i := rfl
@[simp] lemma skip_some {n : ℕ} (i : Fin (n+1)) (j : Fin n) : skip i (some j) = i.succAbove j := rfl

noncomputable def blockMass (f : α → α → ℂ) : List α → ℂ
  | [] => 1
  | a :: l => (l.map (f a)).prod
noncomputable def mass (f : α → α → ℂ) (p : Parts α) : Polynomial ℂ := ∏ l ∈ p.val, C (blockMass f l) * X

lemma relabel_mass (e : α ≃ β) (g : β → β → ℂ) (p : Parts α) :
    mass g (relabel e p) = mass (fun a b => g (e a) (e b)) p := by
  unfold mass
  rw [val_relabel, prod_map]
  apply prod_congr rfl
  intro l _
  change C (blockMass g (l.map e)) * X = _
  cases l <;> simp [List.map_map, Function.comp_def, blockMass]

lemma solo_mass (g : Option α → Option α → ℂ) (p : Parts α) :
    mass g (addSolo p) = X * mass (fun a b => g (some a) (some b)) p := by
  classical
  have hn : [none] ∉ p.val.image (List.map some) := by
    intro h
    obtain ⟨l, _, he⟩ := mem_image.mp h
    cases l <;> simp at he
  unfold mass
  change (∏ l ∈ insert [none] (p.val.image (List.map some)), C (blockMass g l) * X) = _
  rw [prod_insert hn, prod_image]
  · simp only [blockMass, List.map_nil, List.prod_nil, map_one, one_mul]
    congr 1
    apply prod_congr rfl
    intro l _
    cases l <;> simp [List.map_map, Function.comp_def]
  · intro l _ k _ he
    simpa using congrArg strip he

lemma tail_mass_ins [DecidableEq α] (g : Option α → ℂ) (j : α) (l : List α) (h : l.Nodup) :
    ((ins j l).map g).prod = (l.map (fun a => g (some a))).prod * (if j ∈ l then g none else 1) := by
  induction l with
  | nil => simp [ins]
  | cons a l ih =>
    rw [List.nodup_cons] at h
    by_cases he : a = j
    · subst a; simp [ins, h.1, ih h.2]; ring
    · simp [ins, he, Ne.symm he, ih h.2, mul_assoc]

lemma after_mass (g : Option α → Option α → ℂ) (p : Parts α) (j : α) (k : ℂ)
    (hk : ∀ a l, a :: l ∈ p.val → j ∈ a :: l → g (some a) none = k) :
    mass g (addAfter j p) = C k * mass (fun a b => g (some a) (some b)) p := by
  classical
  obtain ⟨L, hL, _⟩ := p.prop.2 j
  have he (l : List α) (hl : l ∈ p.val) : j ∈ l ↔ l = L :=
    ⟨fun hj => eq_block p hl hL.1 hj hL.2, fun e => e.symm ▸ hL.2⟩
  unfold mass
  change (∏ l ∈ p.val.image (ins j), C (blockMass g l) * X) = _
  rw [prod_image]
  · trans ∏ l ∈ p.val, (if l=L then C k else 1) * (C (blockMass (fun a b => g (some a) (some b)) l) * X)
    · apply prod_congr rfl
      intro l hl
      cases l with
      | nil => exact False.elim ((p.prop.1 _ hl).1 rfl)
      | cons a l =>
        have hd := List.nodup_cons.mp (p.prop.1 _ hl).2
        simp only [← he _ hl]
        by_cases h : a = j
        · subst a
          simp [ins, blockMass, tail_mass_ins, hd.1, hd.2, hk _ _ hl (by simp), map_mul]
          ring
        · by_cases h' : j ∈ l
          · simp [ins, blockMass, tail_mass_ins, hd.2, h, Ne.symm h, h', hk _ _ hl (by simp [h']), map_mul]
            ring
          · simp [ins, blockMass, tail_mass_ins, hd.2, h, Ne.symm h, h']
    · rw [prod_mul_distrib, prod_ite_eq', if_pos hL.1]
  · intro l _ t _ h
    simpa using congrArg strip h

noncomputable def score {n : ℕ} (a b : ℂ) (x y : Fin n) : ℂ := if y < x then b else a
lemma score_skip (a b : ℂ) {n : ℕ} (i : Fin (n+1)) (x y : Fin n) :
    score a b (skip i (some x)) (skip i (some y)) = score a b x y := by
  simp [score, ← Fin.succAboveOrderEmb_apply]

lemma sum_from_range {R : Type*} [AddCommMonoid R] [Fintype α] [Fintype β]
    (f : α → β) (hf : Function.Injective f) (q : β → Prop) [DecidablePred q]
    (hq : ∀ b, q b ↔ b ∈ Set.range f) (g : β → R) : (∑ b with q b, g b) = ∑ a, g (f a) := by
  classical
  rw [show univ.filter q = univ.image f by ext b; simp [hq b, Set.mem_range]]
  exact sum_image fun a _ b _ h => hf h

noncomputable def FF (a b : ℂ) (n : ℕ) : Polynomial ℂ := ∑ p : Parts (Fin n), mass (score a b) p
noncomputable def GG (a b : ℂ) (n : ℕ) : Polynomial ℂ := by
  classical
  exact ∑ p : Parts (Fin (n+1)) with HasHead p 0, mass (score a b) p

lemma FF_solo (a b : ℂ) (n : ℕ) :
    (∑ p : Parts (Fin (n+1)) with by classical exact [0] ∈ p.val, mass (score a b) p) = X * FF a b n := by
  classical
  let e := skip (0 : Fin (n+1))
  let f (p : Parts (Fin n)) := relabel e (addSolo p)
  have hq (p : Parts (Fin (n+1))) : [0] ∈ p.val ↔ p ∈ Set.range f := by
    constructor
    · intro h
      let q := relabel e.symm p
      have hp : relabel e q = p := relabel_right e p
      have h' : [none] ∈ q.val := (relabel_solo e q none).mp (by rw [hp]; exact h)
      exact ⟨stripParts q, by change relabel e (addSolo (stripParts q)) = p; rw [inv_solo q h', hp]⟩
    · rintro ⟨q, rfl⟩
      exact (relabel_solo e _ none).mpr (addSolo_mem q)
  rw [sum_from_range f ((relabel_injective e).comp addSolo_injective) _ hq, FF, mul_sum]
  apply Fintype.sum_congr
  intro p
  simp only [f, relabel_mass, solo_mass, e, score_skip]

lemma FF_tail (a b : ℂ) (n : ℕ) : FF a b (n+1) = C ((n : ℂ)*b) * FF a b n + GG a b n := by
  classical
  let e := skip (0 : Fin (n+1))
  let f (p : Fin n × Parts (Fin n)) := relabel e (addAfter p.1 p.2)
  let g (p : Parts (Fin (n+1))) := mass (score a b) p
  have hq (p : Parts (Fin (n+1))) : ¬ HasHead p 0 ↔ p ∈ Set.range f := by
    constructor
    · intro h
      let q := relabel e.symm p
      have hp : relabel e q = p := relabel_right e p
      have h' : ¬ HasHead q none := fun hh => h (hp ▸ (relabel_head e q none).mpr hh)
      obtain ⟨j, hj⟩ := inv_nonhead q h'
      exact ⟨⟨j, stripParts q⟩, by change relabel e (addAfter j (stripParts q)) = p; rw [hj, hp]⟩
    · rintro ⟨⟨j,q⟩, rfl⟩ h
      exact addAfter_noHead j q ((relabel_head e _ none).mp h)
  have hs : (∑ p with ¬ HasHead p 0, g p) = C ((n : ℂ)*b) * FF a b n := by
    rw [sum_from_range f ((relabel_injective e).comp addAfter_injective) _ hq, Fintype.sum_prod_type]
    have hm (j : Fin n) (p : Parts (Fin n)) : g (f (j,p)) = C b * mass (score a b) p := by
      dsimp only [f, g]
      rw [relabel_mass, after_mass _ _ _ b]
      · simp only [e, score_skip]
      · intro x l hl hj
        simp [e, score, show (0 : Fin (n+1)) < Fin.succ x by exact Fin.succ_pos x]
    simp only [hm, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, FF, map_mul, map_natCast]
    ring
  change (∑ p, g p) = C ((n : ℂ)*b) * FF a b n + GG a b n
  rw [← hs]
  exact ((add_comm _ _).trans (sum_filter_add_sum_filter_not univ (fun p => HasHead p 0) g)).symm

lemma FF_second (a b : ℂ) (n : ℕ) : GG a b (n+1) = X * FF a b (n+1) + C ((↑n+1)*a) * GG a b n := by
  classical
  let e (j : Fin (n+1)) := skip j.succ
  let H := {p : Parts (Fin (n+1)) // HasHead p 0}
  let f (p : Fin (n+1) × H) := relabel (e p.1) (addAfter 0 p.2.val)
  let g (p : Parts (Fin (n+2))) := mass (score a b) p
  have he (j : Fin (n+1)) : e j (some 0) = 0 := by
    change j.succ.succAbove 0 = 0
    exact Fin.succAbove_ne_zero_zero (by simp)
  have hf (u : Fin (n+1) × H) : Second (f u) 0 u.1.succ := by
    rw [← he u.1]
    exact (relabel_second (e u.1) _ (some 0) none).mpr ((addAfter_second _ _ _).mpr ⟨rfl,u.2.prop⟩)
  have hi : Function.Injective f := by
    rintro ⟨j,p⟩ ⟨k,q⟩ h
    have h' := second_unique _ (hf (j,p)) (h.symm ▸ hf (k,q))
    have hj : j = k := Fin.succ_injective _ h'
    subst k
    have hp := relabel_injective (e j) h
    have hq : p.val = q.val := by simpa using congrArg stripParts hp
    have : p = q := Subtype.ext hq
    subst q
    rfl
  have hq (p : Parts (Fin (n+2))) : (∃ j, Second p 0 j) ↔ p ∈ Set.range f := by
    constructor
    · rintro ⟨i, hs⟩
      have hne : i ≠ 0 := by
        rintro rfl
        obtain ⟨l, hl⟩ := hs
        exact no_head_second p (show Second p 0 0 from ⟨l, hl⟩) ⟨0::l, hl⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hne
      let q := relabel (e j).symm p
      have hp : relabel (e j) q = p := relabel_right (e j) p
      have h' : Second q (some 0) none := (relabel_second (e j) q _ _).mp (by rw [hp, he j]; exact hs)
      obtain ⟨k, hk⟩ := inv_nonhead q (no_head_second q h')
      have h'' := (addAfter_second k 0 (stripParts q)).mp (hk.symm ▸ h')
      obtain ⟨rfl, hh⟩ := h''
      exact ⟨(j, ⟨stripParts q, hh⟩), by change relabel (e j) (addAfter 0 (stripParts q)) = p; rw [hk, hp]⟩
    · rintro ⟨u, rfl⟩; exact ⟨_, hf u⟩
  have hm (j : Fin (n+1)) (p : H) : g (f (j,p)) = C a * mass (score a b) p.val := by
    dsimp only [f, g]
    rw [relabel_mass, after_mass _ _ _ a]
    · simp only [e, score_skip]
    · intro x l hl hx
      obtain ⟨k, hk⟩ := p.prop
      have h' : x = 0 := (List.cons.inj (eq_block p.val hl hk hx (by simp))).1
      subst x
      rw [he j]
      simp [score]
  have hsum : (∑ p with ∃ j, Second p 0 j, g p) = C ((↑n+1)*a) * GG a b n := by
    rw [sum_from_range f hi _ hq, Fintype.sum_prod_type]
    have hsub : (∑ p : H, mass (score a b) p.val) = GG a b n := by
      unfold GG
      symm
      apply sum_from_range Subtype.val Subtype.val_injective
      intro p
      exact ⟨fun h => ⟨⟨p,h⟩, rfl⟩, by rintro ⟨⟨q,hq⟩,rfl⟩; exact hq⟩
    simp only [hm, ← mul_sum, hsub, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [map_mul, Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
    ring
  rw [← FF_solo a b (n+1), ← hsum, ← sum_union]
  · unfold GG
    congr 1
    ext p
    simp only [mem_union, mem_filter, mem_univ, true_and]
    exact head_or_second p 0
  · apply disjoint_left.mpr
    intro p hp hp'
    exact solo_not_second p (mem_filter.mp hp).2 (mem_filter.mp hp').2

lemma FF_one (a b : ℂ) : FF a b 1 = X := by
  classical
  let p : Parts (Fin 1) := ⟨{[0]}, by
    constructor
    · simp
    · intro x
      have hx : x = 0 := Subsingleton.elim _ _
      subst x
      exact ⟨[0], by simp, fun y hy => mem_singleton.mp hy.1⟩⟩
  rw [FF, Fintype.sum_eq_single p]
  · simp [mass, p, blockMass]
  · intro q hq
    exfalso
    apply hq
    apply Subtype.ext
    have hl (l : List (Fin 1)) (hl : l ∈ q.val) : l = [0] := by
      obtain ⟨hne,hnd⟩ := q.prop.1 _ hl
      cases l with
      | nil => simp at hne
      | cons x l =>
        have hx : x = 0 := Subsingleton.elim _ _
        subst x
        cases l with
        | nil => rfl
        | cons y l => have hy : y = 0 := Subsingleton.elim _ _; simp [hy] at hnd
    obtain ⟨l, h, _⟩ := q.prop.2 0
    have hm : [0] ∈ q.val := hl l h.1 ▸ h.1
    ext l
    simpa [p] using (show l ∈ q.val ↔ l = [0] from ⟨hl l, fun e => e.symm ▸ hm⟩)

lemma FF_rec (a b : ℂ) (n : ℕ) : FF a b (n+2) =
    (C ((↑n+1)*(a+b)) + X) * FF a b (n+1) - C ((↑n+1)*(n:ℂ)*a*b) * FF a b n := by
  rw [show n+2=n+1+1 by omega, FF_tail a b (n+1), FF_second]
  have h : GG a b n = FF a b (n+1) - C ((n:ℂ)*b) * FF a b n := by rw [FF_tail a b n]; abel
  rw [h]
  push_cast
  simp only [map_mul, map_add]
  ring

lemma good_iff (n m : ℕ) (S : Finset (List (Fin n))) :
    IsOrderedPartition m S ↔ S.card = m ∧ Good S := by
  constructor
  · rintro ⟨hcard, hnd, hd, hc⟩
    exact ⟨hcard, hnd, fun a => by
      obtain ⟨l, hl, ha⟩ := hc a
      exact ⟨l, ⟨hl, ha⟩, fun l' h' => not_not.mp (fun hn => hd l' h'.1 l hl hn a h'.2 ha)⟩⟩
  · rintro ⟨hcard, hnd, hh⟩
    refine ⟨hcard, hnd, ?_, ?_⟩
    · intro l hl k hk hne a ha hb
      exact hne (eq_block ⟨S, hnd, hh⟩ hl hk ha hb)
    · intro a
      obtain ⟨l, hl, _⟩ := hh a
      exact ⟨l, hl⟩

lemma length_sum {n : ℕ} (p : Parts (Fin n)) : ∑ l ∈ p.val, l.length = n := by
  classical
  have he : p.val.biUnion List.toFinset = univ := by
    ext a
    simp only [mem_biUnion, mem_univ, iff_true, List.mem_toFinset]
    obtain ⟨l, hl, _⟩ := p.prop.2 a
    exact ⟨l, hl⟩
  have hd : (p.val : Set (List (Fin n))).PairwiseDisjoint List.toFinset := by
    intro l hl k hk hne
    refine disjoint_left.mpr ?_
    intro a ha hb
    exact hne (eq_block p hl hk (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb))
  have h := card_biUnion hd
  rw [he, card_univ, Fintype.card_fin] at h
  refine Eq.trans ?_ h.symm
  apply sum_congr rfl
  intro l hl
  exact (List.toFinset_card_of_nodup (p.prop.1 _ hl).2).symm

lemma list_prod_score {n : ℕ} (a b : ℂ) (x : Fin n) (l : List (Fin n)) :
    (l.map (score a b x)).prod = a^(l.length - (l.filter fun y => decide (y < x)).length) *
      b^((l.filter fun y => decide (y < x)).length) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have hlen := List.length_filter_le (fun y : Fin n => decide (y < x)) l
    by_cases hy : y < x
    · simp only [List.map_cons, List.prod_cons, ih, score, if_pos hy, List.filter_cons,
        decide_eq_true hy, if_true, List.length_cons, Nat.add_sub_add_right, pow_succ]
      ring
    · simp only [List.map_cons, List.prod_cons, ih, score, if_neg hy, List.filter_cons,
        decide_eq_false hy, Bool.false_eq_true, if_false, List.length_cons]
      rw [show l.length+1-(l.filter fun y => decide (y<x)).length =
        l.length-(l.filter fun y => decide (y<x)).length+1 by omega, pow_succ]
      ring

lemma block_mass_score {n : ℕ} (a b : ℂ) (l : List (Fin n)) :
    blockMass (score a b) l = a^(l.length-1-blockWeight l) * b^(blockWeight l) := by
  cases l with
  | nil => simp [blockMass, blockWeight]
  | cons j l => simpa [blockMass, blockWeight] using list_prod_score a b j l

lemma block_length {n : ℕ} (l : List (Fin n)) : blockWeight l ≤ l.length - 1 := by
  cases l with
  | nil => simp [blockWeight]
  | cons j l => simpa [blockWeight] using List.length_filter_le (fun y : Fin n => decide (y < j)) l

lemma exponents {n : ℕ} (p : Parts (Fin n)) :
    (∑ l ∈ p.val, (l.length-1-blockWeight l)) + p.val.card + weight p.val = n := by
  rw [weight, card_eq_sum_ones p.val, ← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ l ∈ p.val, l.length := by
      apply sum_congr rfl
      intro l hl
      have hb := block_length l
      have hp : 0 < l.length := List.length_pos_iff.mpr (p.prop.1 _ hl).1
      omega
    _ = _ := length_sum p

lemma mass_form {n : ℕ} (a b : ℂ) (p : Parts (Fin n)) :
    mass (score a b) p = C (a^(n-p.val.card-weight p.val) * b^(weight p.val)) * X^p.val.card := by
  unfold mass
  rw [prod_mul_distrib, prod_const, ← map_prod]
  simp only [block_mass_score, prod_mul_distrib, Finset.prod_pow_eq_pow_sum, weight]
  have hlen : (∑ l ∈ p.val, (l.length-1-blockWeight l)) = n-p.val.card-weight p.val := by
    have := exponents p
    omega
  rw [hlen]
  rfl

lemma W_card (l n m : ℕ) :
    W l n m = ((univ : Finset (Parts (Fin n))).filter fun p => p.val.card = m ∧ weight p.val = l).card := by
  classical
  let t := (univ : Finset (Parts (Fin n))).filter fun p => p.val.card = m ∧ weight p.val = l
  have hset : {S : Finset (List (Fin n)) | IsOrderedPartition m S ∧ weight S = l} = Subtype.val '' (t : Set (Parts (Fin n))) := by
    ext S
    constructor
    · rintro ⟨h, hw⟩
      obtain ⟨hc, hg⟩ := (good_iff n m S).mp h
      exact ⟨⟨S, hg⟩, mem_filter.mpr ⟨mem_univ _, hc, hw⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hc, hw⟩ := (mem_filter.mp hp).2
      exact ⟨(good_iff n m _).mpr ⟨hc, p.prop⟩, hw⟩
  change _ = t.card
  rw [W, hset, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

lemma count_coeff (a b : ℂ) (n m : ℕ) :
    (FF a b n).coeff m = ∑ l ∈ range (n-m+1), (W l n m : ℂ) * a^(n-m-l) * b^l := by
  classical
  let s := (univ : Finset (Parts (Fin n))).filter fun p => p.val.card = m
  let f := fun p : Parts (Fin n) => weight p.val
  let g := fun p : Parts (Fin n) => a^(n-m-f p) * b^(f p)
  have h₁ : (FF a b n).coeff m = ∑ p ∈ s, g p := by
    unfold FF
    rw [finsetSum_coeff, sum_filter]
    apply sum_congr rfl
    intro p hp
    rw [mass_form, coeff_C_mul, coeff_X_pow]
    by_cases h : p.val.card = m <;> simp [h, Ne.symm, g, f]
  have hmap : ∀ p ∈ s, f p ∈ range (n-m+1) := by
    intro p hp
    have hc : p.val.card = m := (mem_filter.mp hp).2
    have hw := exponents p
    rw [mem_range]
    dsimp [f]
    omega
  have hfilt : s.filter (fun p => f p ∈ range (n-m+1)) = s := filter_eq_self.mpr hmap
  rw [h₁, ← hfilt, ← sum_fiberwise_eq_sum_filter s (range (n-m+1)) f g]
  apply sum_congr rfl
  intro l hl
  rw [W_card]
  have he : (s.filter fun p => f p = l) = univ.filter (fun p : Parts (Fin n) => p.val.card = m ∧ weight p.val = l) := by
    ext p
    simp [s, f]
  trans ∑ _p ∈ s.filter (fun p => f p = l), a^(n-m-l) * b^l
  · apply sum_congr rfl
    intro p hp
    simp only [g, (mem_filter.mp hp).2]
  · rw [he, sum_const, nsmul_eq_mul]
    ring

lemma root_coeff (z a b : ℂ) (n m : ℕ) (hb : b = a*z)
    (hz : z ∈ (P n m).roots) : (FF a b n).coeff m = 0 := by
  have hv := (mem_roots'.mp hz).2
  change (P n m).eval z = 0 at hv
  rw [P, eval_finsetSum] at hv
  simp only [eval_mul, eval_C, eval_pow, eval_X] at hv
  rw [count_coeff, ← mul_zero (a^(n-m)), ← hv, mul_sum]
  apply sum_congr rfl
  intro l hl
  rw [hb, mul_pow]
  have h : n-m-l+l = n-m := by have := mem_range.mp hl; omega
  have hh : a^(n-m) = a^(n-m-l)*a^l := by rw [← pow_add, h]
  rw [hh]
  ring

noncomputable def recP (c : ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | 1 => C (2*c) + X
  | n+2 => (C (2*c) + X * C ((n+2 : ℂ)⁻¹)) * recP c (n+1) - C (c^2+1) * recP c n

lemma FF_normalize (c : ℂ) (n : ℕ) :
    FF (c-Complex.I) (c+Complex.I) (n+1) = C (n.factorial : ℂ) * (X * recP c n) := by
  have ha : c - Complex.I + (c + Complex.I) = 2*c := by ring
  have hb : (c - Complex.I) * (c + Complex.I) = c^2+1 := by
    linear_combination -Complex.I_sq
  induction n using Nat.twoStepInduction with
  | zero => simp [recP, FF_one]
  | one => simpa [recP, ha, FF_one, mul_comm] using FF_rec (c-Complex.I) (c+Complex.I) 0
  | more n h₁ h₂ =>
    rw [show n+2+1 = (n+1)+2 by omega, FF_rec, ha, mul_assoc (_*_) (c-Complex.I) (c+Complex.I), hb, h₂, h₁, recP]
    have hfa : ((n+1).factorial : ℂ) = (↑n+1)*(n.factorial : ℂ) := by simp [Nat.factorial_succ]
    have hfb : ((n+2).factorial : ℂ) = (↑n+2)*((n+1).factorial : ℂ) := by
      simp only [Nat.factorial_succ (n+1), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    rw [hfb, hfa, show (↑(n+1) + 1 : ℂ) = ↑n+2 by push_cast; ring]
    simp only [map_mul, Nat.cast_add, Nat.cast_one]
    have hnc : C (↑n + 2 : ℂ) * C ((↑n + 2 : ℂ)⁻¹) = (1 : Polynomial ℂ) := by
      rw [← map_mul, mul_inv_cancel₀, map_one]
      exact_mod_cast (show n+2 ≠ 0 by omega)
    linear_combination -(C (↑n+1 : ℂ) * C (n.factorial : ℂ) * X * X * recP c (n+1)) * hnc

lemma ratio (c r : ℂ) (hc : 0 < c.im) (hr : c.im < r.im) : ((c^2+1)/r).im < c.im := by
  have hv : 0 < r.im := hc.trans hr
  have hd : 0 < Complex.normSq r := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg r.re, sq_pos_of_pos hv]
  rw [Complex.div_im, ← sub_div, div_lt_iff₀ hd, Complex.normSq_apply]
  simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, add_zero]
  nlinarith [mul_nonneg hc.le (sq_nonneg (r.re-c.re)),
    mul_nonneg (sub_nonneg.mpr hr.le) (sq_nonneg c.re),
    mul_nonneg (mul_nonneg hc.le hv.le) (sub_nonneg.mpr hr.le)]

lemma recP_stable (c t : ℂ) (hc : 0 < c.im) (ht : 0 ≤ t.im) (n : ℕ) :
    (recP c n).eval t ≠ 0 ∧ c.im < (((recP c (n+1)).eval t) / ((recP c n).eval t)).im := by
  induction n with
  | zero =>
    simp only [recP, eval_one, eval_add, eval_C, eval_X, div_one]
    refine ⟨one_ne_zero, ?_⟩
    rw [Complex.add_im, Complex.mul_im]
    norm_num
    linarith
  | succ n ih =>
    obtain ⟨hn, hr⟩ := ih
    have hs : (recP c (n+1)).eval t ≠ 0 := by
      intro h
      rw [h, zero_div, Complex.zero_im] at hr
      linarith
    refine ⟨hs, ?_⟩
    rw [show n+1+1 = n+2 by omega, recP]
    simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X]
    have hq : (c^2+1) / (eval t (recP c (n+1)) / eval t (recP c n)) =
        (c^2+1) * (eval t (recP c n) / eval t (recP c (n+1))) := by rw [div_eq_mul_inv, inv_div]
    rw [sub_div, mul_div_cancel_right₀ _ hs, mul_div_assoc, ← hq, Complex.sub_im, Complex.add_im]
    have hbound := ratio c _ hc hr
    have ht' : 0 ≤ (t * (↑n + 2 : ℂ)⁻¹).im := by
      have h : (0 : ℝ) ≤ ((n : ℝ) + 2)⁻¹ := by positivity
      have he : (↑n + 2 : ℂ)⁻¹ = (((n : ℝ) + 2)⁻¹ : ℝ) := by push_cast; rfl
      rw [he, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      exact mul_nonneg ht h
    have hTwo : ((2:ℂ)*c).im = 2*c.im := by rw [Complex.mul_im]; norm_num
    rw [hTwo]
    linarith

lemma stable_deriv {p : Polynomial ℂ} (h : ∀ t : ℂ, 0 ≤ t.im → p.eval t ≠ 0)
    (hp : 0 < p.natDegree) (t : ℂ) (ht : 0 ≤ t.im) : p.derivative.eval t ≠ 0 := by
  intro hz
  have hdeg : 0 < p.degree := by
    rw [degree_eq_natDegree (fun e => h 0 (by simp) (by simp [e]))]
    exact_mod_cast hp
  have hroot : t ∈ p.derivative.rootSet ℂ := mem_rootSet.mpr
    ⟨derivative_ne_zero.mpr (Nat.ne_of_gt hp), by simpa using hz⟩
  have hsub : p.rootSet ℂ ⊆ {z : ℂ | z.im < 0} := by
    intro z hz
    exact lt_of_not_ge (fun h' => h z h' (by simpa using (mem_rootSet.mp hz).2))
  have hconv : Convex ℝ {z : ℂ | z.im < 0} := by
    intro x hx y hy a b ha hb hab
    change x.im < 0 at hx
    change y.im < 0 at hy
    change (a • x + b • y).im < 0
    rw [Complex.add_im, Complex.smul_im, Complex.smul_im]
    rcases ha.eq_or_lt with he | he
    · subst a; simp at hab; subst b; simpa using hy
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg he hx)
        (mul_nonpos_of_nonneg_of_nonpos hb hy.le)
  exact (not_lt_of_ge ht) (convexHull_min hsub hconv
    (rootSet_derivative_subset_convexHull_rootSet hdeg hroot))

lemma stable_coeff {p : Polynomial ℂ} (h : ∀ t : ℂ, 0 ≤ t.im → p.eval t ≠ 0)
    (k : ℕ) (hk : k ≤ p.natDegree) : p.coeff k ≠ 0 := by
  induction k generalizing p with
  | zero => rw [coeff_zero_eq_eval_zero]; exact h 0 (by simp)
  | succ k ih =>
    have hp : 0 < p.natDegree := by omega
    have hk' : k ≤ p.derivative.natDegree := by rw [natDegree_derivative]; omega
    have hn := ih (stable_deriv h hp) hk'
    rw [coeff_derivative] at hn
    exact fun hz => hn (by simp [hz])

lemma recP_degree (c : ℂ) (n : ℕ) : (recP c n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [recP]
  | one => simpa [recP, add_comm] using natDegree_X_add_C (2*c)
  | more n h₁ h₂ =>
    rw [recP]
    have hn : (↑n + 2 : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (show n + 2 ≠ 0 by omega))
    have hd : (C (2*c) + X * C ((n+2 : ℂ)⁻¹)).natDegree = 1 := by
      rw [mul_comm X, add_comm, natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X _ hn]
      rw [natDegree_C_mul_X _ hn, natDegree_C]; omega
    have he : (C (2*c) + X * C ((n+2 : ℂ)⁻¹)) ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hd; omega
    have hf : recP c (n+1) ≠ 0 := by
      intro h; rw [h, natDegree_zero] at h₂; omega
    have hh := natDegree_mul_le (p := C (c^2+1)) (q := recP c n)
    rw [natDegree_C, h₁, zero_add] at hh
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_mul he hf, hd, h₂]
    · omega
    · rw [natDegree_mul he hf, hd, h₂]; omega

lemma recP_map (c : ℂ) (n : ℕ) : map (starRingEnd ℂ) (recP c n) = recP (star c) n := by
  have h : (starRingEnd ℂ) (2 : ℂ) = 2 := _root_.map_ofNat (starRingEnd ℂ) 2
  induction n using Nat.twoStepInduction with
  | zero => simp [recP]
  | one => simp [recP, h]
  | more n h₁ h₂ => simp [recP, h₁, h₂, h]

lemma recP_coeff_ne (c : ℂ) (hc : c.im ≠ 0) (n k : ℕ) (hk : k ≤ n) : (recP c n).coeff k ≠ 0 := by
  rcases lt_or_gt_of_ne hc with h | h
  · have hh : 0 < (star c).im := by simpa using h
    have h' := stable_coeff (fun t ht => (recP_stable (star c) t hh ht n).1) k (by simpa [recP_degree] using hk)
    rw [← recP_map, coeff_map] at h'
    exact fun hz => h' (by simp [hz])
  · exact stable_coeff (fun t ht => (recP_stable c t h ht n).1) k (by simpa [recP_degree] using hk)

lemma transform (z : ℂ) (h : ‖z‖ ≠ 1) :
    ∃ c : ℂ, c.im ≠ 0 ∧ c + Complex.I = (c - Complex.I) * z := by
  have hz : z - 1 ≠ 0 := by intro he; exact h (by simp [sub_eq_zero.mp he])
  let c := Complex.I * (z + 1) / (z - 1)
  have hc : c * (z - 1) = Complex.I * (z + 1) := div_mul_cancel₀ _ hz
  have he : c + Complex.I = (c - Complex.I) * z := by linear_combination -hc
  have hci : c - Complex.I ≠ 0 := by
    intro e
    rw [e, zero_mul, sub_eq_zero.mp e] at he
    have hi := congrArg Complex.im he
    norm_num [Complex.add_im] at hi
  refine ⟨c, ?_, he⟩
  intro hr
  have hn : Complex.normSq (c + Complex.I) = Complex.normSq (c - Complex.I) := by
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, hr]
  rw [he, Complex.normSq_mul] at hn
  have hp : Complex.normSq (c - Complex.I) ≠ 0 := by simpa using hci
  have hns : Complex.normSq z = 1 := mul_left_cancel₀ hp (by simpa using hn)
  have hsq : ‖z‖ ^ 2 = 1 := by rw [Complex.sq_norm, hns]
  exact h (by nlinarith [norm_nonneg z])

lemma W_zero_blocks (l n : ℕ) (hn : 0 < n) : W l n 0 = 0 := by
  classical
  rw [W_card]
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have he : p.val = ∅ := card_eq_zero.mp (mem_filter.mp hp).2.1
  let x : Fin n := ⟨0, hn⟩
  obtain ⟨l', hl, _⟩ := p.prop.2 x
  simpa [he] using hl.1

end OmaLah

open OmaLah Polynomial OMA.S_mo_449688

theorem OMA.solution : type_of% @OMA.S_mo_449688.main := by
  intro n m z hz
  by_cases hnm : n ≤ m
  · simp [P, Nat.sub_eq_zero_of_le hnm] at hz
  have hn : 0 < n := by omega
  cases m with
  | zero => simp [P, W_zero_blocks _ _ hn] at hz
  | succ k =>
    cases n with
    | zero => omega
    | succ n =>
      by_contra h
      obtain ⟨c, hc, he⟩ := transform z h
      have hzero := root_coeff z (c-Complex.I) (c+Complex.I) (n+1) (k+1) he hz
      rw [FF_normalize, coeff_C_mul, coeff_X_mul] at hzero
      exact (mul_ne_zero (by exact_mod_cast (Nat.factorial_ne_zero n))
        (recP_coeff_ne c hc n k (by omega))) hzero