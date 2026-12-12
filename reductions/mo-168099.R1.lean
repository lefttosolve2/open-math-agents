import OMAStatements.S_mo_168099

open OMA.S_mo_168099 Finset

namespace OMA.R_mo_168099_R1

/-!
The leaf bound supplies a single large layer in one extra dimension.
The combinatorial input is a sequence of lists of candidate children. It
only involves local overlap counts. In particular the last list must
contain *all* one-point extensions, so a pair of distinct parents shares
a candidate exactly when they differ by a single exchange.

The sum of the squared multiplicities of a union of lists is the sum of
their pairwise intersection sizes. Applying Cauchy–Schwarz to every
subfamily gives Hall's condition even after duplicating every parent.
This converts the local bounds to a simultaneous choice of children.
-/

def H1 : Prop :=
  ∀ d n : ℕ, 3 ≤ d → 2 ^ d ≤ ∑ i ∈ Icc d n, n.choose i →
    2 ^ (d + 1) ≤ (n + 1).choose d

def H2 : Prop :=
  ∀ d N : ℕ, 3 ≤ d → 2 ^ (d + 1) ≤ N.choose d →
    ∃ F : ℕ → Finset (Finset (Fin N)), (∅ : Finset (Fin N)) ∈ F 0 ∧
    ∀ i < d, ∃ (q : ℕ) (L : ↥(F i) → Finset (Finset (Fin N))),
      0 < q ∧ (i + 1 = d → q = N - i) ∧
      ∀ P, (L P).card = q ∧
        (∀ Q ∈ L P, Q ∈ F (i + 1) ∧ P.val ⊂ Q ∧ Q.card = i + 1) ∧
        2 * (∑ R : ↥(F i), (L P ∩ L R).card) ≤ q ^ 2

lemma hall_of_overlap {ι α : Type} [Fintype ι] [DecidableEq α]
    (L : ι → Finset α) (q : ℕ) (hq : 0 < q)
    (size : ∀ i, (L i).card = q)
    (overlap : ∀ i, (∑ j, (L i ∩ L j).card) ≤ q ^ 2) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp
  intro s
  by_cases hs : s.card = 0
  · simp [hs]
  let U := s.biUnion L
  let hit (i : ι) (x : α) : ℕ := if x ∈ L i then 1 else 0
  let m (x : α) := ∑ i ∈ s, hit i x
  have cover (i) (hi : i ∈ s) : L i ⊆ U :=
    fun _ hx => mem_biUnion.mpr ⟨i, hi, hx⟩
  have first : ∑ x ∈ U, m x = s.card * q := by
    unfold m
    rw [sum_comm]
    have row (i) (hi : i ∈ s) : ∑ x ∈ U, hit i x = q := by
      have eq : U.filter (fun x => x ∈ L i) = L i := by
        ext x
        exact mem_filter.trans (and_iff_right_of_imp (fun hx => cover i hi hx))
      simp only [hit, ← sum_filter, eq, sum_const, smul_eq_mul, mul_one, size]
    simpa using sum_congr (s₁ := s) (s₂ := s) rfl row
  have pair (i j) (hi : i ∈ s) :
      ∑ x ∈ U, hit i x * hit j x = (L i ∩ L j).card := by
    have eq : U.filter (fun x => x ∈ L i ∧ x ∈ L j) = L i ∩ L j := by
      ext x
      simp only [mem_filter, mem_inter]
      exact and_iff_right_of_imp (fun h => cover i hi h.1)
    calc
      _ = ∑ x ∈ U, if x ∈ L i ∧ x ∈ L j then 1 else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases hx : x ∈ L i <;> simp [hit, hx]
      _ = _ := by simp only [← sum_filter, eq, sum_const, smul_eq_mul, mul_one]
  have second : ∑ x ∈ U, m x ^ 2 ≤ s.card * q ^ 2 := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s, (L i ∩ L j).card := by
        simp only [m, sq, sum_mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i hi => ?_
        rw [sum_comm]
        exact sum_congr rfl fun j _ => pair i j hi
      _ ≤ ∑ _i ∈ s, q ^ 2 := by
        refine sum_le_sum fun i _ => ?_
        exact (sum_le_sum_of_subset (subset_univ s)).trans (overlap i)
      _ = _ := by simp
  have cs := sq_sum_le_card_mul_sum_sq (s := U) (f := m)
  rw [first, Nat.cast_id] at cs
  have bound := cs.trans (Nat.mul_le_mul_left U.card second)
  have hpos : 0 < s.card * q ^ 2 := Nat.mul_pos (Nat.pos_of_ne_zero hs) (by positivity)
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ = (s.card * q) ^ 2 := by ring
    _ ≤ _ := bound

lemma two_children {ι α : Type} [Fintype ι] [DecidableEq α]
    (L : ι → Finset α) (q : ℕ) (hq : 0 < q)
    (size : ∀ i, (L i).card = q)
    (overlap : ∀ i, 2 * (∑ j, (L i ∩ L j).card) ≤ q ^ 2) :
    ∃ g : ι × Bool → α, Function.Injective g ∧ ∀ a, g a ∈ L a.1 := by
  apply hall_of_overlap (fun a : ι × Bool => L a.1) q hq (fun a => size a.1)
  intro a
  simpa only [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib, two_mul] using
    overlap a.1

/-- Follow the chosen children from the root. Cardinality distinguishes
levels, and injectivity at each level recovers the parent and the last bit. -/
theorem embed_of_children {d N : ℕ} (F : ℕ → Finset (Finset (Fin N)))
    (root : (∅ : Finset (Fin N)) ∈ F 0)
    (hchild : ∀ i < d, ∃ g : (↥(F i) × Bool) → Finset (Fin N),
      Function.Injective g ∧ ∀ a, g a ∈ F (i + 1) ∧ a.1.val ⊂ g a ∧
        (g a).card = i + 1) :
    AdmitsMonotoneEmbedding d N := by
  classical
  choose g ginj gprop using hchild
  -- The fallback lets us fold over arbitrary words. It is never used on the tree.
  let step (s : Finset (Fin N)) (b : Bool) : Finset (Fin N) :=
    if hs : s.card < d ∧ s ∈ F s.card then g s.card hs.1 (⟨s, hs.2⟩, b) else ∅
  let f (w : List Bool) : Finset (Fin N) := w.foldl step ∅
  have child {w : List Bool} {i : ℕ} (hi : i < d) (hm : f w ∈ F i)
      (hc : (f w).card = i) (b : Bool) :
      f (w ++ [b]) = g i hi (⟨f w, hm⟩, b) := by
    have hfold : f (w ++ [b]) = step (f w) b := List.foldl_concat step ∅ b w
    subst i
    have hs : (f w).card < d ∧ f w ∈ F (f w).card := ⟨hi, hm⟩
    rw [hfold]
    simp only [step, dif_pos hs]
  have layer (w : List Bool) :
      w.length ≤ d → f w ∈ F w.length ∧ (f w).card = w.length := by
    induction w using List.reverseRecOn with
    | nil => exact fun _ => ⟨root, rfl⟩
    | append_singleton w b ih =>
      intro hw
      have hi : w.length < d := Nat.lt_of_succ_le (by simpa using hw)
      obtain ⟨hm, hc⟩ := ih hi.le
      have h := gprop w.length hi (⟨f w, hm⟩, b)
      rw [child hi hm hc b]
      simpa only [List.length_append, List.length_singleton] using And.intro h.1 h.2.2
  have unique_word (u : List Bool) :
      ∀ v : List Bool, u.length ≤ d → u.length = v.length → f u = f v → u = v := by
    induction u using List.reverseRecOn with
    | nil =>
      intro v _ hlen _
      exact (List.length_eq_zero_iff.mp hlen.symm).symm
    | append_singleton u a ih =>
      intro v hu hlen he
      rcases List.eq_nil_or_concat' v with rfl | ⟨v, b, rfl⟩
      · simp at hlen
      · have hi : u.length < d := Nat.lt_of_succ_le (by simpa using hu)
        have huv : v.length = u.length := by simpa using hlen.symm
        have hv : v.length ≤ d := huv.le.trans hi.le
        obtain ⟨hum, huc⟩ := layer u hi.le
        obtain ⟨hvm, hvc⟩ := layer v hv
        rw [huv] at hvm hvc
        rw [child hi hum huc a, child hi hvm hvc b] at he
        have hp := ginj u.length hi he
        have hf : f u = f v := congrArg Subtype.val (congrArg Prod.fst hp)
        have hb : a = b := congrArg Prod.snd hp
        rw [ih v hi.le huv.symm hf, hb]
  have hinj : Function.Injective (fun v : TreeVertex d => f v.val) := by
    intro u v he
    change f u.val = f v.val at he
    refine Subtype.ext (unique_word u.val v.val u.property ?_ he)
    calc
      u.val.length = (f u.val).card := (layer u.val u.property).2.symm
      _ = (f v.val).card := congrArg Finset.card he
      _ = v.val.length := (layer v.val v.property).2
  refine ⟨⟨fun v => f v.val, hinj⟩, ?_⟩
  intro v b hv
  change f v.val ⊂ f (v.val ++ [b])
  obtain ⟨hm, hc⟩ := layer v.val v.property
  rw [child hv hm hc b]
  exact (gprop v.val.length hv (⟨f v.val, hm⟩, b)).2.1

/-- A separate pair of coordinates for each step handles the short trees. -/
private lemma embed_pairs {d N : ℕ} (hn : 2 * d ≤ N) :
    AdmitsMonotoneEmbedding d N := by
  classical
  let F (i : ℕ) := (univ : Finset (Finset (Fin N))).filter
    (fun P => P.card = i ∧ ∀ x ∈ P, x.val < 2 * i)
  apply embed_of_children F (by simp [F])
  intro i hi
  let mark (b : Bool) : Fin N := ⟨2 * i + (if b then 1 else 0), by split <;> omega⟩
  have good (P : ↥(F i)) : P.val.card = i ∧ ∀ x ∈ P.val, x.val < 2 * i :=
    (mem_filter.mp P.property).2
  have fresh (P : ↥(F i)) (b : Bool) : mark b ∉ P.val := by
    intro hm
    have h := (good P).2 _ hm
    dsimp [mark] at h
    omega
  refine ⟨fun a => insert (mark a.2) a.1.val, ?_, ?_⟩
  · rintro ⟨P, a⟩ ⟨Q, b⟩ he
    change insert (mark a) P.val = insert (mark b) Q.val at he
    have hm : mark a ∈ insert (mark b) Q.val := he ▸ mem_insert_self _ _
    have hab : a = b := by
      have h := (mem_insert.mp hm).resolve_right (fresh Q a)
      have hv := congrArg Fin.val h
      cases a <;> cases b <;> simp [mark] at hv ⊢
    subst b
    have hh := congrArg (fun S : Finset (Fin N) => S.erase (mark a)) he
    have hpq : P.val = Q.val := by
      simpa only [erase_insert (fresh P a), erase_insert (fresh Q a)] using hh
    exact Prod.ext (Subtype.ext hpq) rfl
  · rintro ⟨P, b⟩
    have hc : (insert (mark b) P.val).card = i + 1 := by
      rw [card_insert_of_notMem (fresh P b), (good P).1]
    refine ⟨mem_filter.mpr ⟨mem_univ _, hc, ?_⟩, ssubset_insert (fresh P b), hc⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · cases b <;> simp [mark]
      omega
    · have := (good P).2 x h
      omega

private lemma least_leaf_dimension (d : ℕ) :
    ∃ n, IsLeast {m | SatisfiesLeafCount d m} n := by
  classical
  have possible : ∃ n, SatisfiesLeafCount d n := by
    refine ⟨d + 2 ^ d, ?_⟩
    unfold SatisfiesLeafCount
    calc
      2 ^ d ≤ ∑ _i ∈ Icc d (d + 2 ^ d), (1 : ℕ) := by
        simp only [sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
        omega
      _ ≤ _ := sum_le_sum fun i hi => Nat.choose_pos (mem_Icc.mp hi).2
  exact ⟨Nat.find possible, Nat.find_spec possible, fun _ h => Nat.find_min' possible h⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_168099.main := by
  intro capacity families d
  obtain ⟨n, hn⟩ := least_leaf_dimension d
  refine ⟨n, hn, ?_⟩
  have leaves : SatisfiesLeafCount d n := hn.1
  by_cases hd : d < 3
  · apply embed_pairs
    by_contra! hs
    have : n ≤ 2 := by omega
    unfold SatisfiesLeafCount at leaves
    interval_cases d <;> interval_cases n <;> first | omega | revert leaves; decide
  obtain ⟨F, root, lists⟩ := families d (n + 1) (by omega) (capacity d n (by omega) leaves)
  apply embed_of_children F root
  intro i hi
  obtain ⟨q, L, hq, _, good⟩ := lists i hi
  obtain ⟨g, inj, assigned⟩ := two_children L q hq (fun P => (good P).1) (fun P => (good P).2.2)
  exact ⟨g, inj, fun a => (good a.1).2.1 _ (assigned a)⟩

end OMA.R_mo_168099_R1
