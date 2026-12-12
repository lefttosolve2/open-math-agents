import OMAStatements.S_mo_500253

open OMA.S_mo_500253 Set Cardinal Order

universe u

namespace UlamRecursion

variable {A B : Type u} [LinearOrder A] [WellFoundedLT A]

omit [WellFoundedLT A] in
lemma bound (f : B → A) (h : #B < Order.cof A) : ∃ x, ∀ i, f i < x := by
  by_contra! hn
  have hc : IsCofinal (range f) := by
    intro x
    obtain ⟨i, hi⟩ := hn x
    exact ⟨_, mem_range_self i, hi⟩
  exact h.not_ge ((Order.cof_le hc).trans mk_range_le)

lemma hit [Nonempty A] [NoMaxOrder A] (h : ℵ₀ < Order.cof A)
    {C : Set A} (hc : IsClub C) (a : A) :
    ∃ x ∈ C, a < x ∧ Order.cof (Iio x) = ℵ₀ := by
  have step : ∀ x : A, ∃ y ∈ C, x < y := by
    intro x
    obtain ⟨z, hz⟩ := exists_gt x
    obtain ⟨y, hy, hyz⟩ := hc.isCofinal z
    exact ⟨y, hy, hz.trans_le hyz⟩
  obtain ⟨b, hb, hab⟩ := step a
  choose g hg hgt using step
  let f : ℕ → A := Nat.rec b (fun _ x => g x)
  have inc (n : ℕ) : f n < f (n+1) := hgt _
  have sub : range f ⊆ C := by
    rintro _ ⟨_ | n, rfl⟩
    · exact hb
    · exact hg _
  have small : #(range f) ≤ ℵ₀ := mk_le_aleph0_iff.mpr (countable_range f)
  have ne : (upperBounds (range f)).Nonempty := by
    obtain ⟨x, hx⟩ := bound (fun i : range f => i.val) (small.trans_lt h)
    exact ⟨x, fun y hy => (hx ⟨y, hy⟩).le⟩
  let x := wellFounded_lt.min _ ne
  have lub : IsLUB (range f) x :=
    ⟨wellFounded_lt.min_mem _ ne, fun _ hy => wellFounded_lt.min_le hy⟩
  have lt (n : ℕ) : f n < x := (inc n).trans_le (lub.1 ⟨n + 1, rfl⟩)
  let v : ℕ → Iio x := fun n => ⟨f n, lt n⟩
  have co (y : Iio x) : ∃ n, y.val < f n := by
    by_contra! hn
    exact y.property.not_ge (lub.2 (by rintro _ ⟨n, rfl⟩; exact hn n))
  let : Nonempty (Iio x) := ⟨v 0⟩
  let : NoMaxOrder (Iio x) := ⟨fun y => by
    obtain ⟨n, hn⟩ := co y
    exact ⟨v n, hn⟩⟩
  refine ⟨x, hc.isLUB_mem sub (range_nonempty f) lub, hab.trans (lt 0), le_antisymm ?_ aleph0_le_cof⟩
  have cv : IsCofinal (range v) := by
    intro y
    obtain ⟨n, hn⟩ := co y
    exact ⟨v n, mem_range_self _, hn.le⟩
  exact (Order.cof_le cv).trans (mk_le_aleph0_iff.mpr (countable_range v))

lemma selectColumns [LinearOrder B] [WellFoundedLT B] {s : Set A}
    (hs : IsCofinal s) (h : #B < Order.cof A) :
    ∃ a : B → A, ∀ i, IsLeast {b | b ∈ s ∧ ∀ j < i, a j < b} (a i) := by
  let T (i : B) (f : ∀ j : B, j < i → A) := {b | b ∈ s ∧ ∀ j (hj : j < i), f j hj < b}
  have ne (i : B) (f : ∀ j : B, j < i → A) : (T i f).Nonempty := by
    obtain ⟨x, hx⟩ := bound (fun j : Iio i => f j j.property)
      ((mk_subtype_le _).trans_lt h)
    obtain ⟨y, hy, le⟩ := hs x
    exact ⟨y, hy, fun j hj => (hx ⟨j, hj⟩).trans_le le⟩
  let F (i : B) (f : ∀ j : B, j < i → A) := wellFounded_lt.min _ (ne i f)
  let a : B → A := wellFounded_lt.fix (C := fun _ => A) F
  refine ⟨a, fun i => ?_⟩
  have eq : a i = F i (fun j _ => a j) := WellFounded.fix_eq _ _ _
  rw [eq]
  exact ⟨wellFounded_lt.min_mem _ (ne i (fun j _ => a j)), fun _ hb =>
    wellFounded_lt.min_le (s := T i (fun j _ => a j)) hb⟩

lemma idxSize (K : Cardinal.{u}) : #(Idx K) = K := by
  rw [Idx, mk_toType, card_ord]

lemma inhabitedIdx {K : Cardinal.{u}} (h : ℵ₀ ≤ K) : Nonempty (Idx K) := by
  rw [← mk_ne_zero_iff, idxSize]
  exact (aleph0_pos.trans_le h).ne'

lemma matrices {L : Cardinal.{u}} : Nonempty (Matrix L) := by
  have aux (x : Idx (succ L)) : Nonempty (Iio x ↪ Idx L) := by
    rw [← le_def, idxSize, ← Order.lt_succ_iff]
    have h := Ordinal.typein_lt_type LT.lt x
    rw [Ordinal.type_toType, Cardinal.lt_ord, Ordinal.card_typein] at h
    exact h
  exact ⟨fun x => (aux x).some⟩

lemma row {L : Cardinal.{u}} (hL : ℵ₀ ≤ L) (e : Matrix L) :
    ∃ r, IsLeast {b | IsCofinal (good e b)} r := by
  have hc : Order.cof (Idx (succ L)) = succ L := by
    rw [← Ordinal.cof_type, Ordinal.type_toType, (isRegular_succ hL).cof_ord]
  have h : ℵ₀ < Order.cof (Idx (succ L)) := hc.symm ▸ hL.trans_lt (lt_succ L)
  let := inhabitedIdx (hL.trans (le_succ L))
  let : NoMaxOrder (Idx (succ L)) := ⟨fun x => by
    by_contra! hx
    exact (one_lt_aleph0.trans h).not_ge (cof_le_one_iff.mpr ⟨x, hx⟩)⟩
  have small : Cardinal.lift.{u} #(Idx L) < Cardinal.lift.{u} (Order.cof (Idx (succ L))) := by
    rw [idxSize, hc, lift_lt]
    exact lt_succ L
  have cover (a : Idx (succ L)) : ∃ r, IsStationary (cell e r a) := by
    apply (isStationary_iUnion_iff (f := fun r => cell e r a) h.ne' small).mp
    intro C hC
    obtain ⟨x, hx, ax, cx⟩ := hit h hC a
    exact ⟨x, mem_iUnion.mpr ⟨e x ⟨a, ax⟩, cx, ax, rfl⟩, hx⟩
  have all : IsStationary (⋃ r, good e r) := by
    apply IsStationary.univ.mono
    intro a _
    exact mem_iUnion.mpr (cover a)
  obtain ⟨r, hr⟩ := (isStationary_iUnion_iff h.ne' small).mp all
  have ne : {b | IsCofinal (good e b)}.Nonempty := by
    refine ⟨r, ?_⟩
    intro x
    have tail : IsClub (Ici x) := by
      constructor
      · intro t ht nt _ y hy
        obtain ⟨z, hz⟩ := nt
        exact le_trans (ht hz) (hy.1 hz)
      · intro y
        exact ⟨max x y, le_max_left x y, le_max_right x y⟩
    obtain ⟨y, hy, xy⟩ := hr tail
    exact ⟨y, hy, xy⟩
  exact ⟨_, wellFounded_lt.min_mem _ ne, fun _ hb => wellFounded_lt.min_le hb⟩

end UlamRecursion

open UlamRecursion

theorem OMA.solution : type_of% @OMA.S_mo_500253.main := by
  intro K L hk hkl
  refine ⟨matrices, fun e => ?_⟩
  obtain ⟨r, hr⟩ := row (hk.trans hkl) e
  have sz : #(Idx K) < Order.cof (Idx (succ L)) := by
    rw [idxSize, ← Ordinal.cof_type, Ordinal.type_toType,
      (isRegular_succ (hk.trans hkl)).cof_ord]
    exact hkl.trans_lt (lt_succ L)
  obtain ⟨a, ha⟩ := selectColumns (s := good e r) hr.1 sz
  have mono : StrictMono a := fun i j hij => (ha j).1.2 i hij
  let _ := inhabitedIdx hk
  let z : Idx K := wellFounded_lt.min univ univ_nonempty
  refine ⟨r, a, z, hr, ha, ⟨mem_univ _, fun _ hb => wellFounded_lt.min_le hb⟩, ?_, ?_, ?_⟩
  · intro i
    have st : IsStationary (cell e r (a i)) := (ha i).1.1
    exact st.mono (fun _ hx => Or.inl hx)
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · obtain ⟨_, hix, eqi⟩ := hi
      obtain ⟨_, hjx, eqj⟩ := hj
      exact hij (mono.injective (congrArg Subtype.val
        ((e x).injective (eqi.trans eqj.symm))))
    · exact hj.2.2 i hi
    · exact hi.2.2 j hj
    · exact hij (hi.1.trans hj.1.symm)
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hi | hi⟩
      · exact hi.1
      · exact hi.2.1
    · intro hx
      by_cases h : ∃ i, x ∈ cell e r (a i)
      · obtain ⟨i, hi⟩ := h
        exact ⟨i, Or.inl hi⟩
      · exact ⟨z, Or.inr ⟨rfl, hx, fun i hi => h ⟨i, hi⟩⟩⟩
