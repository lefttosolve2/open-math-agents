import OMAStatements.S_wp_does_there_exist_a_jonsson_algebra_on

-- Reduction wp-does-there-exist-a-jonsson-algebra-on.R1 of Does there exist a Jónsson algebra on ℵω?
-- Credit: @para1lel

namespace OMA.R_wp_does_there_exist_a_jonsson_algebra_on_R1

open Cardinal Ordinal

private lemma pad_with_larger_elements {X : Type} [LinearOrder X] [Nonempty X]
    {A : Set X} (hA : ∀ x : X, ∃ y ∈ A, x < y) (s : Finset X)
    (hs : (s : Set X) ⊆ A) (k : ℕ) :
    ∃ t : Finset X, (t : Set X) ⊆ A ∧ t.card = s.card + k ∧
      s.sort (· ≤ ·) <+: t.sort (· ≤ ·) := by
  classical
  induction k with
  | zero => exact ⟨s, hs, by simp, ⟨[], by simp⟩⟩
  | succ k ih =>
    obtain ⟨t, ht, hcard, hprefix⟩ := ih
    obtain ⟨b, hb⟩ := t.finite_toSet.bddAbove
    obtain ⟨y, hy, hby⟩ := hA b
    have hlt (x : X) (hx : x ∈ t) : x < y := (hb hx).trans_lt hby
    have hnot : y ∉ t := fun hy' => (lt_irrefl y) (hlt y hy')
    have hsort : (insert y t).sort (· ≤ ·) = t.sort (· ≤ ·) ++ [y] := by
      have hnodup : (t.sort (· ≤ ·) ++ [y]).Nodup := by
        simp [List.nodup_append', hnot]
      have hpair : (t.sort (· ≤ ·) ++ [y]).Pairwise (· ≤ ·) := by
        rw [List.pairwise_append]
        exact ⟨t.pairwise_sort _, by simp, fun x hx z hz => by
          obtain rfl : z = y := by simpa using hz
          exact (hlt x (Finset.mem_sort _ |>.mp hx)).le⟩
      simpa using (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair
    refine ⟨insert y t, ?_, ?_, hprefix.trans ⟨[y], hsort.symm⟩⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hy
      · exact ht hx
    · rw [Finset.card_insert_of_notMem hnot, hcard]
      omega

private lemma recover_subset {X : Type} [LinearOrder X] {s t u : Finset X}
    (hus : u ⊆ s) (hst : s.sort (· ≤ ·) <+: t.sort (· ≤ ·)) :
    (((u.toList.map fun x => (s.sort (· ≤ ·)).idxOf x).filterMap
        fun j => (t.sort (· ≤ ·))[j]?).toFinset) = u := by
  classical
  obtain ⟨extra, he⟩ := hst
  have hget (x : X) (hx : x ∈ u) :
      (t.sort (· ≤ ·))[(s.sort (· ≤ ·)).idxOf x]? = some x := by
    have hmem : x ∈ s.sort (· ≤ ·) := (Finset.mem_sort _).mpr (hus hx)
    rw [← he, List.getElem?_append_left (List.idxOf_lt_length_iff.mpr hmem)]
    exact List.getElem?_idxOf hmem
  ext x
  simp only [List.mem_toFinset, List.mem_filterMap, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, heq⟩
    have hyx : y = x := Option.some.inj ((hget y hy).symm.trans heq)
    exact hyx ▸ hy
  · intro hx
    exact ⟨_, ⟨x, hx, rfl⟩, hget x hx⟩

private lemma combine_palettes {X : Type} [LinearOrder X] [Nonempty X]
    (Y : ℕ → Type) (e : ∀ n, Y n → X) (cover : ∀ x, ∃ n y, e n y = x)
    (c : ∀ n, Finset X → Y n) (d : ∀ n, Finset (Y n) → Y n)
    (hd : ∀ n (B : Set (Y n)), Cardinal.mk B = Cardinal.mk (Y n) →
      ∀ y, ∃ t : Finset (Y n), (t : Set (Y n)) ⊆ B ∧ d n t = y) :
    ∃ f : Finset X → X, ∀ A : Set X, (∀ x : X, ∃ y ∈ A, x < y) →
      (∀ n, Cardinal.mk (c n '' {s : Finset X | (s : Set X) ⊆ A}) = Cardinal.mk (Y n)) →
      ∀ x : X, ∃ s : Finset X, (s : Set X) ⊆ A ∧ f s = x := by
  classical
  let f (s : Finset X) : X :=
    match Encodable.decode (α := ℕ × List (List ℕ)) (Nat.unpair s.card).1 with
    | none => Classical.choice inferInstance
    | some (n, program) =>
      e n (d n ((program.map fun js =>
        c n ((js.filterMap fun j => (s.sort (· ≤ ·))[j]?).toFinset)).toFinset))
  refine ⟨f, ?_⟩
  intro A hA hcard x
  obtain ⟨n, y, hy⟩ := cover x
  obtain ⟨t, ht, hdy⟩ := hd n _ (hcard n) y
  have hex (z : t) : ∃ u : Finset X, (u : Set X) ⊆ A ∧ c n u = z := ht z.property
  choose src hsrcA hsrc using hex
  let s : Finset X := t.attach.biUnion src
  have hsA : (s : Set X) ⊆ A := by
    intro a ha
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp ha
    exact hsrcA z hz
  have hsub (z : t) : src z ⊆ s := fun a ha =>
    Finset.mem_biUnion.mpr ⟨z, Finset.mem_attach _ _, ha⟩
  let code (z : t) := (src z).toList.map fun a => (s.sort (· ≤ ·)).idxOf a
  let program := t.attach.toList.map code
  let tag := Encodable.encode (n, program)
  let length := Nat.pair tag s.card
  have hle : s.card ≤ length := Nat.right_le_pair _ _
  obtain ⟨u, huA, huCard, huPrefix⟩ :=
    pad_with_larger_elements hA s hsA (length - s.card)
  have hlen : u.card = length := by omega
  have hstep (z : t) :
      c n (((code z).filterMap fun j => (u.sort (· ≤ ·))[j]?).toFinset) = z := by
    rw [show ((code z).filterMap fun j => (u.sort (· ≤ ·))[j]?).toFinset = src z from
      recover_subset (hsub z) huPrefix]
    exact hsrc z
  have hdecode : ((program.map fun js =>
      c n ((js.filterMap fun j => (u.sort (· ≤ ·))[j]?).toFinset)).toFinset) = t := by
    ext z
    simp only [program, List.map_map, List.mem_toFinset, List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨a, _, rfl⟩
      simpa only [Function.comp_apply, hstep] using a.property
    · intro hz
      exact ⟨⟨z, hz⟩, Finset.mem_attach _ _, hstep ⟨z, hz⟩⟩
  have htag : (Nat.unpair u.card).1 = tag := by
    rw [hlen, show length = Nat.pair tag s.card by rfl, Nat.unpair_pair]
  refine ⟨u, huA, ?_⟩
  dsimp only [f]
  rw [htag, show tag = Encodable.encode (n, program) by rfl, Encodable.encodek]
  change e n (d n _) = x
  rwa [hdecode, hdy]

/-- Every full-sized set generates a full-sized image in each finite-aleph palette. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ c : Finset (aleph.{0} omega0).ord.ToType → (aleph (↑(n + 2) : Ordinal.{0})).ord.ToType,
    ∀ A : Set (aleph.{0} omega0).ord.ToType, Cardinal.mk A = aleph omega0 →
      Cardinal.mk (c '' {s : Finset (aleph.{0} omega0).ord.ToType | (s : Set _) ⊆ A}) =
        aleph (↑(n + 2) : Ordinal)

/-- The finite successor alephs from ℵ₂ onward admit Jónsson colorings. -/
def H2 : Prop :=
  ∀ n : ℕ, ∃ d : Finset (aleph (↑(n + 2) : Ordinal.{0})).ord.ToType →
      (aleph (↑(n + 2) : Ordinal.{0})).ord.ToType,
    ∀ B : Set (aleph (↑(n + 2) : Ordinal.{0})).ord.ToType,
      Cardinal.mk B = aleph (↑(n + 2) : Ordinal) →
      ∀ y, ∃ t : Finset (aleph (↑(n + 2) : Ordinal.{0})).ord.ToType,
        (t : Set _) ⊆ B ∧ d t = y

theorem main : H1 → H2 → type_of% @OMA.S_wp_does_there_exist_a_jonsson_algebra_on.main := by
  classical
  intro h1 h2
  let κ : Cardinal.{0} := aleph omega0
  let X := κ.ord.ToType
  let α (n : ℕ) : Cardinal := aleph (↑(n + 2) : Ordinal)
  let Y (n : ℕ) := (α n).ord.ToType
  have hX : Cardinal.mk X = κ := mk_ord_toType κ
  have hY (n : ℕ) : Cardinal.mk (Y n) = α n := mk_ord_toType (α n)
  have hlt (n : ℕ) : (α n).ord < κ.ord :=
    ord_lt_ord.mpr (aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 (n + 2)))
  let e (n : ℕ) (y : Y n) : X :=
    let ξ := (Ordinal.ToType.mk (o := (α n).ord)).symm y
    Ordinal.ToType.mk ⟨ξ.val, (show ξ.val < (α n).ord from ξ.property).trans (hlt n)⟩
  have hcover (x : X) : ∃ n y, e n y = x := by
    let ξ := Ordinal.ToType.mk.symm x
    have hx : ξ.val < κ.ord := ξ.property
    have hκ : κ.ord = ⨆ n : ℕ, Ordinal.omega n :=
      (ord_aleph omega0).trans (Ordinal.apply_omega0_of_isNormal Ordinal.isNormal_omega).symm
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp (hx.trans_le hκ.le)
    have hn' : ξ.val < (α n).ord := by
      have hnle : Ordinal.omega (n : Ordinal) ≤ Ordinal.omega (↑(n + 2) : Ordinal) :=
        Ordinal.isNormal_omega.monotone (by exact_mod_cast Nat.le_add_right n 2)
      exact hn.trans_le (hnle.trans (ord_aleph (↑(n + 2) : Ordinal)).symm.le)
    refine ⟨n, Ordinal.ToType.mk ⟨ξ.val, hn'⟩, ?_⟩
    apply Ordinal.ToType.mk.symm.injective
    simp [e, ξ]
  obtain ⟨c, hc⟩ := Classical.axiomOfChoice h1
  obtain ⟨d, hd⟩ := Classical.axiomOfChoice h2
  have hd' (n : ℕ) (B : Set (Y n)) (hB : Cardinal.mk B = Cardinal.mk (Y n)) :=
    hd n B (hB.trans (hY n))
  have : Nonempty X := Cardinal.nonempty_ord_toType (Cardinal.aleph_pos _).ne'
  obtain ⟨f, hf⟩ := combine_palettes Y e hcover c d hd'
  refine ⟨X, f, hX, ?_⟩
  intro A hA
  have hcofinal (x : X) : ∃ y ∈ A, x < y := by
    by_contra! h
    have hsub : A ⊆ Set.Iio (α := X) x ∪ {x} := by
      intro y hy
      obtain hlt | rfl := lt_or_eq_of_le (h y hy)
      · exact Or.inl hlt
      · exact Or.inr rfl
    have hx : Cardinal.mk (Set.Iio x) < κ := by
      have hord : (Cardinal.mk X).ord = typeLT X :=
        (congrArg Cardinal.ord hX).trans (Ordinal.type_toType κ.ord).symm
      exact (Cardinal.mk_Iio_lt x hord).trans_le hX.le
    have hone : (1 : Cardinal) < κ := Cardinal.one_lt_aleph0.trans_le (aleph0_le_aleph _)
    have hbound : Cardinal.mk (Set.Iio x ∪ {x} : Set X) < κ := by
      refine (Cardinal.mk_union_le _ _).trans_lt ?_
      rw [Cardinal.mk_singleton]
      exact Cardinal.add_lt_of_lt (aleph0_le_aleph _) hx hone
    apply hbound.not_ge
    change aleph omega0 ≤ _
    rw [← hA]
    exact Cardinal.mk_le_mk_of_subset hsub
  exact hf A hcofinal fun n => (hc n A hA).trans (hY n).symm

end OMA.R_wp_does_there_exist_a_jonsson_algebra_on_R1
