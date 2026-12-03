import OMAStatements.S_mo_168637
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Set.Finite.Range

namespace OMA.S_mo_168637

open Finset

private theorem toggle_twice {V E F : Type} (P : Patch V E F) (a : F) (m : E → Bool) :
    P.toggle a (P.toggle a m) = m := by
  classical
  funext e
  by_cases h : P.OnFace a e <;> simp [Patch.toggle, h]

private theorem flip_involutive {V E F : Type} (P : Patch V E F) (a : F) :
    Function.Involutive (P.flip a) := by
  classical
  intro m
  by_cases h : P.IsMatching (P.toggle a m.val)
  · have hh : P.IsMatching (P.toggle a (P.toggle a m.val)) := by
      rw [toggle_twice]
      exact m.property
    simp only [Patch.flip, dif_pos h]
    rw [dif_pos hh]
    exact Subtype.ext (toggle_twice P a _)
  · simp [Patch.flip, h]

private theorem run_cons {V E F : Type} (P : Patch V E F) (x : Matching P)
    (a : F) (w : List F) : P.run x (a :: w) = P.run (P.flip a x) w := rfl

private theorem run_append {V E F : Type} (P : Patch V E F) (x : Matching P)
    (w u : List F) : P.run x (w ++ u) = P.run (P.run x w) u := by
  simp [Patch.run, List.foldl_append]

/-- For a fixed sequence of faces, at most one new starting state can leave the
chosen set per step. Every face flip is a permutation. -/
private theorem card_departures {V E F : Type} (P : Patch V E F)
    (A : Finset (Matching P)) (g : Matching P)
    (gate : ∀ (a : F) (x : Matching P), x ∈ A → P.flip a x ∉ A → x = g)
    (w : List F) :
    ((open scoped Classical in A.filter (fun x => P.run x w ∉ A))).card ≤ w.length := by
  classical
  induction w with
  | nil =>
    have h : A.filter (fun x => P.run x [] ∉ A) = ∅ := by
      ext x
      change x ∈ A.filter (fun x => x ∉ A) ↔ x ∈ ∅
      refine ⟨fun h => ?_, fun h => (notMem_empty x h).elim⟩
      have hh := mem_filter.mp h
      exact (hh.2 hh.1).elim
    simp [h]
  | cons a w ih =>
    let p := (flip_involutive P a).toPerm (P.flip a)
    let B := A.filter (fun x => P.run x w ∉ A)
    have hsub : A.filter (fun x => P.run x (a :: w) ∉ A) ⊆
        insert g (B.map p.symm.toEmbedding) := by
      intro x hx
      obtain ⟨hx, hw⟩ := mem_filter.mp hx
      by_cases h : P.flip a x ∈ A
      · apply mem_insert_of_mem
        apply mem_map.mpr
        refine ⟨P.flip a x, mem_filter.mpr ⟨h, hw⟩, ?_⟩
        exact p.symm_apply_apply x
      · exact mem_insert.mpr (Or.inl (gate a x hx h))
    calc
      _ ≤ (insert g (B.map p.symm.toEmbedding)).card := card_le_card hsub
      _ ≤ (B.map p.symm.toEmbedding).card + 1 := card_insert_le _ _
      _ ≤ w.length + 1 := by rw [card_map]; exact Nat.add_le_add_right ih 1
      _ = (a :: w).length := rfl

set_option maxHeartbeats 1000000 in
private theorem slow_from_gate {V E F : Type} [Fintype E] [Fintype F]
    (P : Patch V E F) (A : Finset (Matching P)) (g : Matching P)
    (hA : 0 < A.card) (hF : 0 < Fintype.card F)
    (half : Fintype.card (Matching P) = 2 * A.card)
    (gate : ∀ (a : F) (x : Matching P), x ∈ A → P.flip a x ∉ A → x = g)
    (t : ℕ) (ht : 8 * t ≤ A.card) :
    ∃ x : Matching P, (1 / 4 : ℚ) <
      (P.hits t x A : ℚ) / (Fintype.card F : ℚ) ^ t -
        (A.card : ℚ) / Fintype.card (Matching P) := by
  classical
  let D := (Fintype.card F) ^ t
  let H := Fin t → F
  have hD : 0 < D := pow_pos hF _
  have hH : Fintype.card H = D := by simp [H, D]
  let bad (x : Matching P) : ℕ :=
    (univ.filter (fun w : H => P.run x (List.ofFn w) ∉ A)).card
  have bad_sum : ∑ x ∈ A, bad x ≤ D * t := by
    calc
      _ = ∑ x ∈ A, ∑ w : H, if P.run x (List.ofFn w) ∉ A then 1 else 0 := by
        apply sum_congr rfl
        intro x _
        dsimp only [bad]
        rw [card_eq_sum_ones, sum_filter]
      _ = ∑ w : H, ∑ x ∈ A, if P.run x (List.ofFn w) ∉ A then 1 else 0 := sum_comm
      _ ≤ ∑ _w : H, t := by
        apply sum_le_sum
        intro w _
        have h := card_departures P A g gate (List.ofFn w)
        rw [card_eq_sum_ones, sum_filter, List.length_ofFn] at h
        refine le_trans ?_ h
        apply le_of_eq
        apply sum_congr rfl
        intro x _
        split <;> rfl
      _ = D * t := by simp [hH]
  have hex : ∃ x ∈ A, 4 * bad x < D := by
    by_contra! h
    have hlo : A.card * D ≤ 4 * (∑ x ∈ A, bad x) := by
      rw [mul_sum]
      simpa using (sum_le_sum (s := A) (fun x hx => h x hx))
    have h₁ : A.card * D ≤ (4 * t) * D := by
      calc
        _ ≤ 4 * (∑ x ∈ A, bad x) := hlo
        _ ≤ 4 * (D * t) := Nat.mul_le_mul_left _ bad_sum
        _ = (4 * t) * D := by ac_rfl
    have h₂ := Nat.le_of_mul_le_mul_right h₁ hD
    omega
  obtain ⟨x, _, hx⟩ := hex
  refine ⟨x, ?_⟩
  have htally : P.hits t x A + bad x = D := by
    let Q := fun w : H => P.run x (List.ofFn w) ∈ A
    have hp : P.hits t x A = (univ.filter Q).card := by
      unfold Patch.hits
      apply congrArg Finset.card
      ext w <;> simp [Q]
    have hm : bad x = (univ.filter (fun w => ¬ Q w)).card := rfl
    rw [hp, hm]
    have hd : Disjoint (univ.filter Q) (univ.filter (fun w => ¬ Q w)) := by
      exact disjoint_left.mpr (fun w hw hw' => (mem_filter.mp hw').2 (mem_filter.mp hw).2)
    have hu : (univ.filter Q) ∪ (univ.filter (fun w => ¬ Q w)) = univ := by
      ext w
      by_cases h : Q w <;> simp [h]
    rw [← card_union_of_disjoint hd, hu, card_univ]
    exact hH
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hAq : (0 : ℚ) < A.card := by exact_mod_cast hA
  have hh : (A.card : ℚ) / Fintype.card (Matching P) = 1 / 2 := by
    rw [half, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have hdcast : (D : ℚ) = (Fintype.card F : ℚ) ^ t := Nat.cast_pow _ _
  rw [hh, ← hdcast]
  have hxx : (4 : ℚ) * bad x < D := by exact_mod_cast hx
  have htallyQ : (P.hits t x A : ℚ) + bad x = D := by exact_mod_cast htally
  have hp : (3 / 4 : ℚ) < (P.hits t x A : ℚ) / D :=
    (lt_div_iff₀ hDq).2 (by linarith)
  linarith

/- The graph has a perimeter cycle and an octagonal face attached at each
selected perimeter edge. Each attachment adds a path of seven edges. -/

private abbrev Spine (n : ℕ) := Fin (36 * n + 2)
private abbrev Ear (n : ℕ) := Bool × Fin n
private abbrev Vert (n : ℕ) := Spine n ⊕ (Ear n × Fin 6)
private abbrev Edge (n : ℕ) := Spine n ⊕ (Ear n × Fin 7)
private abbrev Face (n : ℕ) := Option (Ear n)

private def earX {n : ℕ} (i : Ear n) : ℕ := 6 * i.2.val + 3 * i.1.toNat

private def anchor {n : ℕ} (i : Ear n) : Spine n :=
  ⟨3 * earX i, by
    obtain ⟨b, j⟩ := i
    have hj := j.isLt
    cases b <;> simp [earX] <;> omega⟩

private def previous {l : ℕ} (j : Fin l) : Fin l :=
  ⟨if j.val = 0 then l - 1 else j.val - 1, by have := j.isLt; split <;> omega⟩

private theorem next_previous {l : ℕ} (j : Fin l) : nextVertex (previous j) = j := by
  apply Fin.ext
  have hj := j.isLt
  unfold nextVertex previous
  dsimp only
  split
  · have h : l - 1 + 1 = l := by omega
    rw [h, Nat.mod_self]
    omega
  · have h : j.val - 1 + 1 = j.val := by omega
    rw [h, Nat.mod_eq_of_lt hj]

private theorem previous_next {l : ℕ} (j : Fin l) : previous (nextVertex j) = j := by
  apply Fin.ext
  have hj := j.isLt
  change (if (j.val + 1) % l = 0 then l - 1 else (j.val + 1) % l - 1) = j.val
  by_cases h : j.val + 1 < l
  · rw [Nat.mod_eq_of_lt h]
    simp
  · have he : j.val + 1 = l := by omega
    rw [he, Nat.mod_self, if_pos rfl]
    omega

private def src {n : ℕ} : Edge n → Vert n
  | .inl j => .inl j
  | .inr (i, j) => if h : j.val = 0 then .inl (anchor i)
    else .inr (i, ⟨j.val - 1, by have := j.isLt; omega⟩)

private def dst {n : ℕ} : Edge n → Vert n
  | .inl j => .inl (nextVertex j)
  | .inr (i, j) => if h : j.val < 6 then .inr (i, ⟨j.val, h⟩)
    else .inl (nextVertex (anchor i))

private theorem anchor_inj {n : ℕ} : Function.Injective (@anchor n) := by
  rintro ⟨b, i⟩ ⟨c, j⟩ h
  have he := congrArg Fin.val h
  change 3 * (6 * i.val + 3 * b.toNat) = 3 * (6 * j.val + 3 * c.toNat) at he
  cases b <;> cases c <;> simp at he ⊢ <;> omega

private theorem anchor_color_aux {n : ℕ} (i : Ear n) : (anchor i).val % 2 = i.1.toNat := by
  obtain ⟨b, j⟩ := i
  change (3 * (6 * j.val + 3 * b.toNat)) % 2 = b.toNat
  cases b <;> simp <;> omega

private def parity {n : ℕ} (j : Spine n) : Bool := decide (j.val % 2 = 1)

private theorem parity_anchor {n : ℕ} (i : Ear n) : parity (anchor i) = i.1 := by
  unfold parity
  rw [anchor_color_aux]
  cases i.1 <;> rfl

private theorem parity_next {n : ℕ} (j : Spine n) :
    parity (nextVertex j) = !parity j := by
  have hj := j.isLt
  change decide (((j.val + 1) % (36 * n + 2)) % 2 = 1) = !decide (j.val % 2 = 1)
  by_cases h : j.val + 1 < 36 * n + 2
  · rw [Nat.mod_eq_of_lt h]
    by_cases hi : j.val % 2 = 1
    · have ho : (j.val + 1) % 2 ≠ 1 := by omega
      simp [hi, ho]
    · have ho : (j.val + 1) % 2 = 1 := by omega
      simp [hi, ho]
  · have he : j.val + 1 = 36 * n + 2 := by omega
    rw [he, Nat.mod_self]
    have hi : j.val % 2 = 1 := by omega
    simp [hi]

private theorem previous_ne {n : ℕ} (j : Spine n) : previous j ≠ j := by
  intro h
  have he : nextVertex j = j := by simpa only [h] using next_previous j
  have he' := parity_next j
  rw [he] at he'
  cases hj : parity j <;> simp [hj] at he'

private theorem next_anchor_val {n : ℕ} (i : Ear n) :
    (nextVertex (anchor i)).val = (anchor i).val + 1 := by
  have h : (anchor i).val + 1 < 36 * n + 2 := by
    obtain ⟨b, j⟩ := i
    have hj := j.isLt
    change 3 * (6 * j.val + 3 * b.toNat) + 1 < _
    cases b <;> simp <;> omega
  exact Nat.mod_eq_of_lt h

private def spoke {n : ℕ} (i : Ear n) (j : Fin 7) : Edge n := .inr (i, j)

open scoped Classical in
private noncomputable def anchorAt {n : ℕ} (j : Spine n) : Option (Ear n) :=
  if h : ∃ i, anchor i = j then some (Classical.choose h) else none

private theorem anchorAt_some {n : ℕ} (j : Spine n) (i : Ear n) :
    anchorAt j = some i ↔ anchor i = j := by
  classical
  unfold anchorAt
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun hi => hi ▸ Classical.choose_spec h,
      fun hi => anchor_inj ((Classical.choose_spec h).trans hi.symm)⟩
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun hi => h ⟨i, hi⟩

private theorem anchorAt_anchor {n : ℕ} (i : Ear n) :
    anchorAt (anchor i) = some i := (anchorAt_some _ _).2 rfl

private noncomputable def poss {n : ℕ} (j : Spine n) (outgoing : Bool) : Finset (Edge n) := by
  classical
  exact insert (.inl j) (match anchorAt j with
    | none => ∅
    | some i => {spoke i (if outgoing then 0 else 6)})

private theorem mem_poss {n : ℕ} (j : Spine n) (outgoing : Bool) (a : Edge n) :
    a ∈ poss j outgoing ↔
      a = .inl j ∨ ∃ i, anchor i = j ∧ a = spoke i (if outgoing then 0 else 6) := by
  classical
  unfold poss
  rw [mem_insert]
  cases h : anchorAt j with
  | none =>
    simp only [notMem_empty, or_false]
    refine ⟨Or.inl, ?_⟩
    rintro (ha | ⟨i, hi, _⟩)
    · exact ha
    · rw [(anchorAt_some j i).2 hi] at h
      contradiction
  | some i =>
    simp only [mem_singleton]
    apply or_congr_right
    refine ⟨fun ha => ⟨i, (anchorAt_some j i).1 h, ha⟩, ?_⟩
    rintro ⟨i', hi', ha⟩
    have he : i = i' := anchor_inj ((anchorAt_some j i).1 h |>.trans hi'.symm)
    simpa only [he] using ha

private theorem poss_disj {n : ℕ} (j k : Spine n) (h : j ≠ k) (b c : Bool) :
    Disjoint (poss j b) (poss k c) := by
  apply disjoint_left.mpr
  intro a ha hb
  rcases (mem_poss _ _ _).1 ha with rfl | ⟨i, hi, rfl⟩ <;>
    rcases (mem_poss _ _ _).1 hb with he | ⟨i', hi', he⟩
  · exact h (Sum.inl.inj he)
  · cases he
  · cases he
  · exact h (hi.symm.trans ((congrArg anchor (congrArg Prod.fst (Sum.inr.inj he))).trans hi'))

private theorem incident_base {n : ℕ} (j : Spine n) (a : Edge n) :
    (src a = .inl j ∨ dst a = .inl j) ↔
      a ∈ poss j true ∨ a ∈ poss (previous j) false := by
  rw [mem_poss, mem_poss]
  have hn (k : Spine n) : nextVertex k = j ↔ k = previous j :=
    ⟨fun h => by rw [← h, previous_next], fun h => by rw [h, next_previous]⟩
  rcases a with k | ⟨i, k⟩
  · simp [src, dst, hn, spoke]
  · simp only [Sum.inr.injEq, reduceCtorEq, false_or, spoke]
    fin_cases k <;> simp [src, dst, hn, Fin.ext_iff]

private theorem incident_ear {n : ℕ} (i : Ear n) (j : Fin 6) (a : Edge n) :
    (src a = .inr (i, j) ∨ dst a = .inr (i, j)) ↔
      a = spoke i j.castSucc ∨ a = spoke i j.succ := by
  rcases a with k | ⟨u, k⟩
  · simp [src, dst, spoke]
  · simp only [src, dst, spoke, Sum.inr.injEq, Prod.mk.injEq]
    have hk := k.isLt
    have hj := j.isLt
    by_cases h : u = i <;>
      split_ifs <;> simp [h, Fin.ext_iff] <;> omega

private def bit (a : Bool) : ℕ := a.toNat

private theorem bit_eq_one (a : Bool) : bit a = 1 ↔ a = true := by cases a <;> decide

private theorem bit_add_eq_one (a b : Bool) : bit a + bit b = 1 ↔ b = !a := by
  cases a <;> cases b <;> decide

private theorem unique_iff_sum {E : Type} (s : Finset E) (m : E → Bool) :
    (∃! a, a ∈ s ∧ m a = true) ↔ (∑ a ∈ s, bit (m a)) = 1 := by
  classical
  have he : (∑ a ∈ s, bit (m a)) = (s.filter (fun a => m a = true)).card := by
    rw [card_eq_sum_ones, sum_filter]
    apply sum_congr rfl
    intro a _
    cases m a <;> rfl
  rw [he, card_eq_one]
  constructor
  · rintro ⟨a, ha, hu⟩
    exact ⟨a, by ext b; simp only [mem_filter, mem_singleton];
                 exact ⟨fun hb => hu b hb, fun hb => hb.symm ▸ ha⟩⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, mem_filter.mp (ha ▸ mem_singleton_self a), fun b hb =>
      mem_singleton.mp (ha ▸ mem_filter.mpr hb)⟩

private noncomputable def weight {n : ℕ} (m : Edge n → Bool) (j : Spine n) : ℕ :=
  bit (m (.inl j)) + match anchorAt j with
    | none => 0
    | some i => bit (m (spoke i 0))

private theorem sum_poss {n : ℕ} (m : Edge n → Bool) (j : Spine n) (b : Bool)
    (ends : ∀ i, m (spoke i 6) = m (spoke i 0)) :
    (∑ a ∈ poss j b, bit (m a)) = weight m j := by
  classical
  cases h : anchorAt j with
  | none => simp [poss, weight, h]
  | some i =>
    have hn (k : Fin 7) : Sum.inl j ∉ ({spoke i k} : Finset (Edge n)) := by
      simp [spoke]
    cases b <;> simp [poss, weight, h, sum_insert, hn, ends]

private def ValidMatching {n : ℕ} (m : Edge n → Bool) : Prop :=
  ∀ v, ∃! e, (src e = v ∨ dst e = v) ∧ m e = true

private def PathAlternates {n : ℕ} (m : Edge n → Bool) : Prop :=
  ∀ (i : Ear n) (j : Fin 6), m (spoke i j.succ) = !(m (spoke i j.castSucc))

private theorem path_eq {n : ℕ} {m : Edge n → Bool} (h : PathAlternates m)
    (i : Ear n) (j : Fin 7) :
    m (spoke i j) = if j.val % 2 = 0 then m (spoke i 0) else !(m (spoke i 0)) := by
  have h0 := h i 0
  have h1 := h i 1
  have h2 := h i 2
  have h3 := h i 3
  have h4 := h i 4
  have h5 := h i 5
  change m (spoke i 1) = !(m (spoke i 0)) at h0
  change m (spoke i 2) = !(m (spoke i 1)) at h1
  change m (spoke i 3) = !(m (spoke i 2)) at h2
  change m (spoke i 4) = !(m (spoke i 3)) at h3
  change m (spoke i 5) = !(m (spoke i 4)) at h4
  change m (spoke i 6) = !(m (spoke i 5)) at h5
  fin_cases j
  · rfl
  · change m (spoke i 1) = !(m (spoke i 0))
    exact h0
  · change m (spoke i 2) = m (spoke i 0)
    simp [h1, h0]
  · change m (spoke i 3) = !(m (spoke i 0))
    simp [h2, h1, h0]
  · change m (spoke i 4) = m (spoke i 0)
    simp [h3, h2, h1, h0]
  · change m (spoke i 5) = !(m (spoke i 0))
    simp [h4, h3, h2, h1, h0]
  · change m (spoke i 6) = m (spoke i 0)
    simp [h5, h4, h3, h2, h1, h0]

/-- An attachment has two possible alternating paths. It contributes at both
its endpoints or at neither endpoint. The remaining constraints are those
of a perfect matching on the perimeter cycle. -/
private theorem matching_iff {n : ℕ} (m : Edge n → Bool) :
    ValidMatching m ↔ PathAlternates m ∧ ∀ j, weight m j + weight m (previous j) = 1 := by
  classical
  have hear (i : Ear n) (j : Fin 6) :
      (∃! e, (src e = .inr (i, j) ∨ dst e = .inr (i, j)) ∧ m e = true) ↔
        m (spoke i j.succ) = !(m (spoke i j.castSucc)) := by
    have hne : spoke i j.castSucc ≠ spoke i j.succ := by
      simp [spoke, Fin.ext_iff]
    simp_rw [incident_ear]
    rw [← bit_add_eq_one]
    simpa only [sum_insert (notMem_singleton.mpr hne), sum_singleton, mem_insert, mem_singleton]
      using unique_iff_sum ({spoke i j.castSucc, spoke i j.succ} : Finset _) m
  have hbase (j : Spine n) (h : PathAlternates m) :
      (∃! e, (src e = .inl j ∨ dst e = .inl j) ∧ m e = true) ↔
        weight m j + weight m (previous j) = 1 := by
    have ends : ∀ i, m (spoke i 6) = m (spoke i 0) := by
      intro i
      simpa using path_eq h i 6
    simp_rw [incident_base, ← mem_union]
    rw [unique_iff_sum, sum_union (poss_disj _ _ (Ne.symm (previous_ne j)) _ _),
      sum_poss _ _ _ ends, sum_poss _ _ _ ends]
  constructor
  · intro h
    have hp : PathAlternates m := fun i j => (hear i j).1 (h (.inr (i, j)))
    exact ⟨hp, fun j => (hbase j hp).1 (h (.inl j))⟩
  · rintro ⟨hp, hb⟩ (j | ⟨i, j⟩)
    · exact (hbase j hp).2 (hb j)
    · exact (hear i j).2 (hp i j)

private def chosen {n : ℕ} (b : Bool) (j : Spine n) : Bool := parity j == b

private def detour {n : ℕ} (b : Bool) (u : Fin n → Bool) (i : Ear n) : Bool :=
  if i.1 = b then u i.2 else false

private noncomputable def encode {n : ℕ} (b : Bool) (u : Fin n → Bool) : Edge n → Bool
  | .inl j => chosen b j && !(match anchorAt j with
    | none => false
    | some i => detour b u i)
  | .inr (i, j) =>
      if j.val % 2 = 0 then detour b u i else !(detour b u i)

private theorem encode_base {n : ℕ} (b : Bool) (u : Fin n → Bool) (i : Ear n) :
    encode b u (.inl (anchor i)) = ((i.1 == b) && !(u i.2)) := by
  simp only [encode, anchorAt_anchor, chosen, parity_anchor, detour]
  cases i.1 <;> cases b <;> rfl

private theorem encode_start {n : ℕ} (b : Bool) (u : Fin n → Bool) (i : Ear n) :
    encode b u (spoke i 0) = detour b u i := rfl

private theorem encode_weight {n : ℕ} (b : Bool) (u : Fin n → Bool) (j : Spine n) :
    weight (encode b u) j = bit (chosen b j) := by
  cases h : anchorAt j with
  | none => simp [weight, encode, h]
  | some i =>
    obtain rfl := ((anchorAt_some j i).1 h).symm
    simp only [weight, anchorAt_anchor, encode_base, encode_start, chosen, parity_anchor, detour]
    cases i.1 <;> cases b <;> cases u i.2 <;> decide +revert

private theorem chosen_next {n : ℕ} (b : Bool) (j : Spine n) :
    chosen b (nextVertex j) = !(chosen b j) := by
  unfold chosen
  rw [parity_next]
  cases parity j <;> cases b <;> rfl

private theorem encode_valid {n : ℕ} (b : Bool) (u : Fin n → Bool) :
    ValidMatching (encode b u) := by
  apply (matching_iff _).2
  constructor
  · intro i j
    fin_cases j <;> simp [spoke, encode]
  · intro j
    rw [encode_weight, encode_weight, ← next_previous j, chosen_next, next_previous]
    cases chosen b (previous j) <;> rfl

private theorem alternating_weight {n : ℕ} (w : Spine n → ℕ)
    (h : ∀ j, w j + w (previous j) = 1) :
    ∃ b, ∀ j, w j = bit (chosen b j) := by
  let b : Bool := decide (w 0 = 0)
  refine ⟨b, ?_⟩
  have hzero : w 0 = bit (chosen b (0 : Spine n)) := by
    have hz := h 0
    change w 0 + w (previous 0) = 1 at hz
    have hv : w 0 ≤ 1 := by omega
    unfold b chosen parity
    by_cases he : w 0 = 0
    · simp [he]
      rfl
    · have ho : w 0 = 1 := by omega
      simp [ho]
      rfl
  have hall (k : ℕ) (hk : k < 36 * n + 2) :
      w ⟨k, hk⟩ = bit (chosen b ⟨k, hk⟩) := by
    induction k with
    | zero => exact hzero
    | succ k ih =>
      have hk' : k < 36 * n + 2 := by omega
      let j : Spine n := ⟨k, hk'⟩
      have hn : nextVertex j = ⟨k + 1, hk⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hk
      have hjw : w j = bit (chosen b j) := ih hk'
      rw [← hn, chosen_next]
      have hw := h (nextVertex j)
      rw [previous_next, hjw] at hw
      by_cases hc : chosen b j = true
      · rw [hc] at hw ⊢
        change w (nextVertex j) + 1 = 1 at hw
        change w (nextVertex j) = 0
        omega
      · have hfalse : chosen b j = false := by
          cases hb : chosen b j <;> simp_all
        rw [hfalse] at hw ⊢
        change w (nextVertex j) + 0 = 1 at hw
        change w (nextVertex j) = 1
        omega
  intro j
  exact hall j.val j.isLt

private theorem encode_surj {n : ℕ} {m : Edge n → Bool} (hm : ValidMatching m) :
    ∃ b u, encode b u = m := by
  classical
  obtain ⟨hp, hw⟩ := (matching_iff m).1 hm
  obtain ⟨b, hb⟩ := alternating_weight (weight m) hw
  let u : Fin n → Bool := fun k => m (spoke (b, k) 0)
  have hd (i : Ear n) : detour b u i = m (spoke i 0) := by
    rcases i with ⟨c, j⟩
    by_cases hc : c = b
    · subst c
      simp [detour, u]
    · have he := hb (anchor (c, j))
      rw [weight, anchorAt_anchor, chosen, parity_anchor] at he
      have hc' : (c == b) = false := by simpa using hc
      simp [detour, hc, hc', bit] at he ⊢
      cases hh : m (spoke (c, j) 0) <;> simp [hh] at he ⊢
  refine ⟨b, u, ?_⟩
  funext a
  rcases a with j | ⟨i, j⟩
  · have he := hb j
    unfold weight at he
    cases h : anchorAt j with
    | none =>
      simp [encode, h] at *
      cases hc : chosen b j <;> cases hh : m (.inl j) <;> simp [hc, hh, bit] at he ⊢
    | some i =>
      simp [encode, h, hd i] at *
      cases hc : chosen b j <;> cases hh : m (.inl j) <;> cases hi : m (spoke i 0) <;>
        simp [hc, hh, hi, bit] at he ⊢
  · change (if j.val % 2 = 0 then detour b u i else !detour b u i) = m (spoke i j)
    rw [hd i, ← path_eq hp i j]

private theorem encode_inj {n : ℕ} {b c : Bool} {u v : Fin n → Bool}
    (h : encode b u = encode c v) : b = c ∧ u = v := by
  have hh := congrArg (fun m => weight m (0 : Spine n)) h
  rw [encode_weight, encode_weight] at hh
  have hb : b = c := by
    cases b <;> cases c <;> first | rfl | contradiction
  subst c
  refine ⟨rfl, funext fun i => ?_⟩
  simpa [encode_start, detour] using congrFun h (spoke (b, i) 0)

private theorem too_many {n : ℕ} {m : Edge n → Bool} (i : Ear n)
    (h₁ : m (.inl (anchor i)) = true) (h₂ : m (spoke i 0) = true) :
    ¬ ValidMatching m := by
  intro h
  have hw := ((matching_iff m).1 h).2 (anchor i)
  simp only [weight, anchorAt_anchor, h₁, h₂] at hw
  change 2 + weight m (previous (anchor i)) = 1 at hw
  omega

/- The perimeter encloses a row of octagons. The attached octagons are
above the row, with their horizontal coordinates three units apart. -/

private def width (n : ℕ) : ℤ := 6 * n

private def railV (m j : ℤ) : Vertex :=
  if j < 3 * m then
    if j % 3 = 0 then (j / 3, 1, 0)
    else if j % 3 = 1 then (j / 3 + 1, 1, 2)
    else (j / 3 + 1, 1, 3)
  else if j = 3 * m then (m, 0, 1)
  else if j ≤ 6 * m then
    let k := j - (3 * m + 1)
    if k % 3 = 0 then (m - k / 3, 0, 2)
    else if k % 3 = 1 then (m - k / 3 - 1, 0, 0)
    else (m - k / 3 - 1, 0, 1)
  else (0, 1, 3)

private def railE (m j : ℤ) : LatticeEdge :=
  if j < 3 * m - 1 then
    if j % 3 = 0 then (j / 3, 1, 4)
    else if j % 3 = 1 then (j / 3 + 1, 1, 2)
    else (j / 3 + 1, 1, 3)
  else if j = 3 * m - 1 then (m, 0, 5)
  else if j = 3 * m then (m, 0, 1)
  else if j < 6 * m then
    let k := j - (3 * m + 1)
    if k % 3 = 0 then (m - k / 3 - 1, 0, 4)
    else if k % 3 = 1 then (m - k / 3 - 1, 0, 0)
    else (m - k / 3 - 1, 0, 1)
  else if j = 6 * m then (0, 0, 5)
  else (0, 1, 3)

private def pathV (x : ℤ) (j : Fin 6) : Vertex :=
  match j.val with
  | 0 => (x, 1, 1)
  | 1 => (x, 2, 3)
  | 2 => (x, 2, 0)
  | 3 => (x + 1, 2, 2)
  | 4 => (x + 1, 2, 3)
  | _ => (x + 1, 1, 1)

private def pathE (x : ℤ) (j : Fin 7) : LatticeEdge :=
  match j.val with
  | 0 => (x, 1, 0)
  | 1 => (x, 1, 5)
  | 2 => (x, 2, 3)
  | 3 => (x, 2, 4)
  | 4 => (x + 1, 2, 2)
  | 5 => (x + 1, 1, 5)
  | _ => (x + 1, 1, 1)

private def place {n : ℕ} : Vert n → Vertex
  | .inl j => railV (width n) j.val
  | .inr (i, j) => pathV (earX i) j

private def latticeEdge {n : ℕ} : Edge n → LatticeEdge
  | .inl j => railE (width n) j.val
  | .inr (i, j) => pathE (earX i) j

private theorem earX_range {n : ℕ} (i : Ear n) :
    (0 : ℤ) ≤ earX i ∧ (earX i : ℤ) < width n ∧ (earX i : ℤ) % 3 = 0 := by
  rcases i with ⟨b, i⟩
  have hi := i.isLt
  cases b <;> simp [earX, width] <;> omega

private theorem earX_asInt {n : ℕ} (i : Ear n) :
    (earX i : ℤ) = 6 * (i.2.val : ℤ) + 3 * (i.1.toNat : ℤ) := by
  simp [earX]

private theorem earX_inj {n : ℕ} : Function.Injective (fun i : Ear n => (earX i : ℤ)) := by
  intro i j h
  apply anchor_inj
  apply Fin.ext
  have he : earX i = earX j := Int.natCast_inj.mp h
  simp [anchor, he]

private theorem earX_surj {n : ℕ} (x : ℤ) (hx : 0 ≤ x) (hm : x < width n)
    (h3 : x % 3 = 0) : ∃ i : Ear n, (earX i : ℤ) = x := by
  have hm' : x < 6 * (n : ℤ) := hm
  let j : Fin n := ⟨(x / 6).toNat, by omega⟩
  refine ⟨(decide (x % 6 = 3), j), ?_⟩
  rw [earX_asInt]
  by_cases h : x % 6 = 3 <;> simp [h, j] <;> omega

open scoped Classical in
private noncomputable def earAtX (n : ℕ) (x : ℤ) : Option (Ear n) :=
  if h : ∃ i : Ear n, (earX i : ℤ) = x then some (Classical.choose h) else none

private theorem earAtX_some {n : ℕ} (x : ℤ) (i : Ear n) :
    earAtX n x = some i ↔ (earX i : ℤ) = x := by
  classical
  unfold earAtX
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun hi => hi ▸ Classical.choose_spec h,
      fun hi => earX_inj ((Classical.choose_spec h).trans hi.symm)⟩
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun hi => h ⟨i, hi⟩

private noncomputable def region (n : ℕ) : Tile → Option (Face n)
  | .square _ _ => none
  | .octagon x y =>
    if y = 0 ∧ 0 ≤ x ∧ x < width n then some none
    else if y = 1 then (earAtX n x).map some else none

private noncomputable def patch (n : ℕ) : Patch (Vert n) (Edge n) (Face n) :=
  ⟨place, latticeEdge, src, dst, region n⟩

private theorem core_region {n : ℕ} (x y : ℤ) :
    region n (.octagon x y) = some none ↔ y = 0 ∧ 0 ≤ x ∧ x < width n := by
  simp only [region]
  split_ifs <;> cases earAtX n x <;> simp_all

private theorem ear_region {n : ℕ} (i : Ear n) (x y : ℤ) :
    region n (.octagon x y) = some (some i) ↔ y = 1 ∧ x = earX i := by
  by_cases h : y = 1
  · subst y
    simp only [region, Int.reduceEq, false_and, if_false, if_true, true_and]
    generalize he : earAtX n x = a
    rcases a with _ | j
    · simp only [Option.map_none, reduceCtorEq, false_iff]
      intro hx
      have hh := (earAtX_some x i).2 hx.symm
      rw [he] at hh
      contradiction
    · simp only [Option.map_some, Option.some.injEq]
      exact ⟨fun hij => ((earAtX_some x j).1 he).symm.trans
        (congrArg (fun k : Ear n => (earX k : ℤ)) hij),
        fun hx => earX_inj (((earAtX_some x j).1 he).trans hx)⟩
  · simp only [region, h, if_false, false_and]
    split <;> simp

private theorem region_other {n : ℕ} (x y : ℤ) :
    region n (.octagon x y) = none ↔
      ¬(y = 0 ∧ 0 ≤ x ∧ x < width n) ∧
      ¬(y = 1 ∧ 0 ≤ x ∧ x < width n ∧ x % 3 = 0) := by
  constructor
  · intro h
    refine ⟨fun ht => by simpa [h] using (core_region x y).2 ht, ?_⟩
    rintro ⟨rfl, hx, hm, h3⟩
    obtain ⟨i, hi⟩ := earX_surj x hx hm h3
    have h' := (ear_region i x 1).2 ⟨rfl, hi.symm⟩
    rw [h] at h'
    contradiction
  · rintro ⟨h₁, h₂⟩
    generalize he : region n (.octagon x y) = o
    rcases o with _ | (_ | i)
    · rfl
    · exact (h₁ ((core_region x y).1 he)).elim
    · obtain ⟨rfl, rfl⟩ := (ear_region i x y).1 he
      obtain ⟨ha, hb, hc⟩ := earX_range i
      exact (h₂ ⟨rfl, ha, hb, hc⟩).elim

private def railVIndex (m : ℤ) (v : Vertex) : ℤ :=
  let (x, y, d) := v
  if y = 1 then
    if d = 0 then 3 * x
    else if d = 2 then 3 * x - 2
    else if x = 0 then 6 * m + 1 else 3 * x - 1
  else
    if d = 2 then 6 * m + 1 - 3 * x
    else if d = 0 then 6 * m - 1 - 3 * x
    else 6 * m - 3 * x

private theorem railV_index (m j : ℤ) (_hm : 0 < m) (hj : 0 ≤ j) (hJ : j ≤ 6 * m + 1) :
    railVIndex m (railV m j) = j := by
  dsimp only [railV]
  split_ifs <;> norm_num [railVIndex]
  all_goals (try split_ifs) <;> omega

private def railEIndex (m : ℤ) (a : LatticeEdge) : ℤ :=
  let (x, y, d) := a
  if y = 1 then
    if d = 4 then 3 * x
    else if d = 2 then 3 * x - 2
    else if x = 0 then 6 * m + 1 else 3 * x - 1
  else
    if d = 4 then 6 * m - 2 - 3 * x
    else if d = 0 then 6 * m - 1 - 3 * x
    else if d = 1 then 6 * m - 3 * x
    else if x = 0 then 6 * m else 3 * m - 1

private theorem railE_index (m j : ℤ) (hm : 0 < m) (hj : 0 ≤ j) (hJ : j ≤ 6 * m + 1) :
    railEIndex m (railE m j) = j := by
  dsimp only [railE]
  split_ifs <;> norm_num [railEIndex]
  all_goals (try split_ifs) <;> omega

private theorem railV_type (m j : ℤ) :
    (railV m j).2.1 = 0 ∨ ((railV m j).2.1 = 1 ∧ (railV m j).2.2 ≠ 1) := by
  dsimp only [railV]
  split_ifs <;> norm_num [Fin.ext_iff]

private theorem railE_type (m j : ℤ) :
    (railE m j).2.1 = 0 ∨
      ((railE m j).2.1 = 1 ∧ (railE m j).2.2 ≠ 0 ∧ (railE m j).2.2 ≠ 1 ∧
        (railE m j).2.2 ≠ 5) := by
  dsimp only [railE]
  split_ifs <;> norm_num [Fin.ext_iff]

private theorem place_inj {n : ℕ} (hn : 0 < n) : Function.Injective (@place n) := by
  rintro (j | ⟨i, j⟩) (k | ⟨u, k⟩) h
  · have h := congrArg (railVIndex (width n)) h
    change railVIndex (width n) (railV (width n) (j.val : ℤ)) =
      railVIndex (width n) (railV (width n) (k.val : ℤ)) at h
    have hj := j.isLt
    have hk := k.isLt
    have hm : 0 < width n := by unfold width; omega
    rw [railV_index _ _ hm (Int.natCast_nonneg _) (by unfold width; omega),
      railV_index _ _ hm (Int.natCast_nonneg _) (by unfold width; omega)] at h
    exact congrArg Sum.inl (Fin.ext (by omega))
  · have h' := railV_type (width n) j.val
    change railV (width n) j.val = pathV (earX u) k at h
    rw [h] at h'
    fin_cases k <;> norm_num [pathV, Fin.ext_iff] at h'
  · have h' := railV_type (width n) k.val
    change pathV (earX i) j = railV (width n) k.val at h
    rw [← h] at h'
    fin_cases j <;> norm_num [pathV, Fin.ext_iff] at h'
  · change pathV (earX i) j = pathV (earX u) k at h
    obtain ⟨_, _, hi⟩ := earX_range i
    obtain ⟨_, _, hu⟩ := earX_range u
    fin_cases j <;> fin_cases k <;> norm_num [pathV, Prod.mk.injEq, Fin.ext_iff] at h <;>
      first | (omega) | (have he := earX_inj (congrArg (fun z : ℕ => (z : ℤ)) h); subst u; rfl)

private theorem latticeEdge_inj {n : ℕ} (hn : 0 < n) : Function.Injective (@latticeEdge n) := by
  rintro (j | ⟨i, j⟩) (k | ⟨u, k⟩) h
  · have h := congrArg (railEIndex (width n)) h
    change railEIndex (width n) (railE (width n) (j.val : ℤ)) =
      railEIndex (width n) (railE (width n) (k.val : ℤ)) at h
    have hj := j.isLt
    have hk := k.isLt
    have hm : 0 < width n := by unfold width; omega
    rw [railE_index _ _ hm (Int.natCast_nonneg _) (by unfold width; omega),
      railE_index _ _ hm (Int.natCast_nonneg _) (by unfold width; omega)] at h
    exact congrArg Sum.inl (Fin.ext (by omega))
  · have h' := railE_type (width n) j.val
    change railE (width n) j.val = pathE (earX u) k at h
    rw [h] at h'
    fin_cases k <;> norm_num [pathE, Fin.ext_iff] at h'
  · have h' := railE_type (width n) k.val
    change pathE (earX i) j = railE (width n) k.val at h
    rw [← h] at h'
    fin_cases j <;> norm_num [pathE, Fin.ext_iff] at h'
  · change pathE (earX i) j = pathE (earX u) k at h
    obtain ⟨_, _, hi⟩ := earX_range i
    obtain ⟨_, _, hu⟩ := earX_range u
    fin_cases j <;> fin_cases k <;> norm_num [pathE, Prod.mk.injEq, Fin.ext_iff] at h <;>
      first | (omega) | (have he := earX_inj (congrArg (fun z : ℕ => (z : ℤ)) h); subst u; rfl)

private theorem railV_anchor {n : ℕ} (i : Ear n) :
    railV (width n) (anchor i).val = ((earX i : ℤ), 1, 0) := by
  obtain ⟨_, hi, _⟩ := earX_range i
  unfold railV
  have hx : ((anchor i).val : ℤ) = 3 * (earX i : ℤ) := by simp [anchor]
  rw [hx]
  split_ifs <;> simp_all

private theorem railV_anchor_next {n : ℕ} (i : Ear n) :
    railV (width n) (nextVertex (anchor i)).val = ((earX i : ℤ) + 1, 1, 2) := by
  obtain ⟨_, hi, _⟩ := earX_range i
  unfold railV
  have hx : ((nextVertex (anchor i)).val : ℤ) = 3 * (earX i : ℤ) + 1 := by
    rw [next_anchor_val]
    simp [anchor]
  rw [hx]
  split_ifs <;> simp_all <;> omega

private theorem railE_anchor {n : ℕ} (i : Ear n) :
    railE (width n) (anchor i).val = ((earX i : ℤ), 1, 4) := by
  obtain ⟨_, hi, _⟩ := earX_range i
  unfold railE
  have hx : ((anchor i).val : ℤ) = 3 * (earX i : ℤ) := by simp [anchor]
  rw [hx]
  split_ifs <;> simp_all <;> omega

set_option maxHeartbeats 3000000 in
private theorem rail_endpoints (m j : ℤ) (hm : 0 < m) (hj : 0 ≤ j) (hJ : j ≤ 6 * m + 1) :
    let k := if j = 6 * m + 1 then 0 else j + 1
    endpoints (railE m j) = (railV m j, railV m k) ∨
    endpoints (railE m j) = (railV m k, railV m j) := by
  dsimp only
  have facts (k : ℤ) :
      (k % 3 = 0 ∧ (k + 1) % 3 = 1 ∧ (k + 1) / 3 = k / 3) ∨
      (k % 3 = 1 ∧ (k + 1) % 3 = 2 ∧ (k + 1) / 3 = k / 3) ∨
      (k % 3 = 2 ∧ (k + 1) % 3 = 0 ∧ (k + 1) / 3 = k / 3 + 1) := by omega
  rcases (show j < 3*m - 1 ∨ j = 3*m - 1 ∨ j = 3*m ∨
      (3*m < j ∧ j < 6*m) ∨ j = 6*m ∨ j = 6*m+1 by omega) with
      ht | hleft | hcorner | hb | hright | hwrap
  · have h1 : j < 3*m := by omega
    have h2 : j+1 < 3*m := by omega
    have h3 : j ≠ 6*m+1 := by omega
    rcases facts j with ⟨hr, hs, hd⟩ | ⟨hr, hs, hd⟩ | ⟨hr, hs, hd⟩ <;>
      simp [railV, railE, ht, h1, h2, h3, hr, hs, hd, endpoints, Prod.mk.injEq]
  · have h1 : j < 3*m := by omega
    have h3 : j ≠ 6*m+1 := by omega
    have h4 : ¬j < 3*m-1 := by omega
    have h5 : j+1 = 3*m := by omega
    have hr : j % 3 = 2 := by omega
    have hd : j / 3 + 1 = m := by omega
    have e : railE m j = (m, 0, 5) := by simp only [railE, if_neg h4, if_pos hleft]
    have v : railV m j = (m, 1, 3) := by simp [railV, h1, hr, hd]
    have t : railV m (3*m) = (m, 0, 1) := by simp [railV]
    rw [if_neg h3, h5, e, v, t]
    exact Or.inr rfl
  · subst j
    have h1 : ¬3*m < 3*m-1 := by omega
    have h2 : 3*m ≠ 3*m-1 := by omega
    have h3 : 3*m ≠ 6*m+1 := by omega
    have h4 : 3*m+1 ≤ 6*m := by omega
    simp [railV, railE, h1, h2, h3, h4, endpoints]
  · have h1 : ¬j < 3*m-1 := by omega
    have h2 : j ≠ 3*m-1 := by omega
    have h3 : j ≠ 3*m := by omega
    have h4 : ¬j < 3*m := by omega
    have h5 : j ≤ 6*m := by omega
    have h6 : ¬j+1 < 3*m := by omega
    have h7 : j+1 ≠ 3*m := by omega
    have h8 : j+1 ≤ 6*m := by omega
    have h9 : j ≠ 6*m+1 := by omega
    let k := j - (3*m+1)
    have he : j+1-(3*m+1) = k+1 := by dsimp [k]; omega
    have he' : j-(3*m+1) = k := rfl
    rcases facts k with ⟨hr, hs, hd⟩ | ⟨hr, hs, hd⟩ | ⟨hr, hs, hd⟩ <;>
      simp [railV, railE, h1, h2, h3, h4, h5, h6, h7, h8, h9, hb.2,
        he, he', hr, hs, hd, endpoints, Prod.mk.injEq]
    all_goals omega
  · subst j
    have h1 : ¬6*m < 3*m-1 := by omega
    have h2 : 6*m ≠ 3*m-1 := by omega
    have h3 : 6*m ≠ 3*m := by omega
    have h4 : ¬6*m < 3*m := by omega
    have h5 : ¬6*m+1 < 3*m := by omega
    have h6 : 6*m+1 ≠ 3*m := by omega
    have he : 6*m-(3*m+1) = 3*m-1 := by omega
    have hr : (3*m-1) % 3 = 2 := by omega
    have hd : (3*m-1) / 3 = m-1 := by omega
    simp [railV, railE, h1, h2, h3, h4, h5, h6, he, hr, hd, endpoints]
  · subst j
    have h1 : ¬6*m+1 < 3*m-1 := by omega
    have h2 : 6*m+1 ≠ 3*m-1 := by omega
    have h3 : 6*m+1 ≠ 3*m := by omega
    have h4 : ¬6*m+1 < 3*m := by omega
    have h5 : 0 < 3*m := by omega
    simp [railV, railE, h1, h2, h3, h4, h5, endpoints]

private theorem patch_endpoints {n : ℕ} (hn : 0 < n) (a : Edge n) :
    endpoints (latticeEdge a) = (place (src a), place (dst a)) ∨
    endpoints (latticeEdge a) = (place (dst a), place (src a)) := by
  rcases a with j | ⟨i, j⟩
  · have hj := j.isLt
    have ht : (0 : ℤ) < width n := by unfold width; omega
    have hh := rail_endpoints (width n) (j.val : ℤ) ht (by omega) (by unfold width; omega)
    change endpoints (railE (width n) j.val) =
      (railV (width n) j.val, railV (width n) (nextVertex j).val) ∨ _
    have he : ((nextVertex j).val : ℤ) =
        if (j.val : ℤ) = 6 * width n + 1 then 0 else (j.val : ℤ) + 1 := by
      change (((j.val + 1) % (36 * n + 2) : ℕ) : ℤ) = _
      unfold width
      split
      · have h : j.val + 1 = 36 * n + 2 := by omega
        rw [h, Nat.mod_self]
        rfl
      · rw [Nat.mod_eq_of_lt (by omega)]
        simp
    change _ = (_, railV (width n) (nextVertex j).val) ∨
      _ = (railV (width n) (nextVertex j).val, _)
    rw [he]
    exact hh
  · fin_cases j <;>
      simp [latticeEdge, src, dst, place, pathV, pathE, endpoints,
        railV_anchor, railV_anchor_next]

private def rim (m : ℤ) (a : LatticeEdge) : Prop :=
  let (x, y, d) := a
  match d.val with
  | 0 => y = 0 ∧ 0 ≤ x ∧ x < m
  | 1 => y = 0 ∧ 0 < x ∧ x ≤ m
  | 2 => y = 1 ∧ 0 < x ∧ x ≤ m
  | 3 => y = 1 ∧ 0 ≤ x ∧ x < m
  | 4 => (y = 0 ∨ y = 1) ∧ 0 ≤ x ∧ x < m
  | _ => y = 0 ∧ (x = 0 ∨ x = m)

private theorem railE_rim (m j : ℤ) (hm : 0 < m) (hj : 0 ≤ j) (_hJ : j ≤ 6 * m + 1) :
    rim m (railE m j) := by
  dsimp only [railE]
  split_ifs <;> simp [rim] <;> omega

set_option maxHeartbeats 2000000 in
private theorem rim_railE (m : ℤ) (hm : 0 < m) (a : LatticeEdge) (ha : rim m a) :
    ∃ j : ℤ, 0 ≤ j ∧ j ≤ 6 * m + 1 ∧ railE m j = a := by
  rcases a with ⟨x, y, d⟩
  refine ⟨railEIndex m (x, y, d), ?_⟩
  fin_cases d <;> simp [rim] at ha
  all_goals rcases ha with ⟨hy, hx⟩
  all_goals rcases hy with rfl | rfl
  all_goals
    norm_num [railEIndex, Fin.ext_iff]
    dsimp only [railE]
    try split_ifs
    all_goals norm_num [Prod.mk.injEq, Fin.ext_iff] at * <;> omega

private theorem rim_iff {n : ℕ} (hn : 0 < n) (a : LatticeEdge) :
    rim (width n) a ↔ ∃ j : Spine n, railE (width n) j.val = a := by
  have hm : 0 < width n := by unfold width; omega
  constructor
  · intro h
    obtain ⟨j, hj, hJ, he⟩ := rim_railE _ hm a h
    refine ⟨⟨j.toNat, by unfold width at hJ; omega⟩, ?_⟩
    simpa [Int.toNat_of_nonneg hj] using he
  · rintro ⟨j, rfl⟩
    have hj := j.isLt
    exact railE_rim _ _ hm (by omega) (by unfold width; omega)

private theorem rim_sides {n : ℕ} (hn : 0 < n) (a : LatticeEdge) :
    rim (width n) a ↔
      (region n (sides a).1 = some none ∧ region n (sides a).2 ≠ some none) ∨
      (region n (sides a).2 = some none ∧ region n (sides a).1 ≠ some none) := by
  rcases a with ⟨x, y, d⟩
  have hm : 0 < width n := by unfold width; omega
  fin_cases d <;> simp [rim, sides, region] <;> omega

private theorem sides_ne (a : LatticeEdge) : (sides a).1 ≠ (sides a).2 := by
  rcases a with ⟨x, y, d⟩
  fin_cases d <;> simp [sides]

set_option maxHeartbeats 1000000 in
private theorem octagon_edges (x : ℤ) (a : LatticeEdge) :
    ((sides a).1 = .octagon x 1 ∨ (sides a).2 = .octagon x 1) ↔
      a = (x, 1, 4) ∨ ∃ j : Fin 7, a = pathE x j := by
  rcases a with ⟨u, v, d⟩
  have h : ∀ j : Fin 7, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by decide
  have he : (∃ j : Fin 7, (u, v, d) = pathE x j) ↔
      (u, v, d) = pathE x 0 ∨ (u, v, d) = pathE x 1 ∨
      (u, v, d) = pathE x 2 ∨ (u, v, d) = pathE x 3 ∨
      (u, v, d) = pathE x 4 ∨ (u, v, d) = pathE x 5 ∨
      (u, v, d) = pathE x 6 := by
    constructor
    · rintro ⟨j, hj⟩
      rcases h j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    · rintro (h | h | h | h | h | h | h)
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩, ⟨5, h⟩, ⟨6, h⟩]
  rw [he]
  fin_cases d <;> norm_num [sides, pathE, Prod.mk.injEq, Fin.ext_iff, Tile.octagon.injEq] <;>
    (try simp only [reduceCtorEq, false_or, false_implies]) <;> omega

private theorem ear_region_tile {n : ℕ} (i : Ear n) (u : Tile) :
    region n u = some (some i) ↔ u = .octagon (earX i) 1 := by
  cases u with
  | square x y => simp [region]
  | octagon x y => rw [ear_region]; simp [and_comm]

private theorem edge_separates {n : ℕ} (hn : 0 < n) (a : LatticeEdge) :
    region n (sides a).1 ≠ region n (sides a).2 ↔ ∃ e : Edge n, latticeEdge e = a := by
  have hc : rim (width n) a → ∃ e : Edge n, latticeEdge e = a := by
    intro h
    obtain ⟨j, hj⟩ := (rim_iff hn a).1 h
    exact ⟨.inl j, hj⟩
  have he (i : Ear n) (h : (sides a).1 = .octagon (earX i) 1 ∨
      (sides a).2 = .octagon (earX i) 1) : ∃ e : Edge n, latticeEdge e = a := by
    rcases (octagon_edges (earX i) a).1 h with ha | ⟨j, hj⟩
    · exact ⟨.inl (anchor i), (railE_anchor i).trans ha.symm⟩
    · exact ⟨spoke i j, hj.symm⟩
  constructor
  · intro h
    cases hl : region n (sides a).1 with
    | none =>
      cases hr : region n (sides a).2 with
      | none => exact (h (hl.trans hr.symm)).elim
      | some f =>
        cases f with
        | none => exact hc ((rim_sides hn a).2 (Or.inr ⟨hr, by simp [hl]⟩))
        | some i => exact he i (Or.inr ((ear_region_tile i _).1 hr))
    | some f =>
      cases f with
      | none => exact hc ((rim_sides hn a).2 (Or.inl ⟨hl, fun hr => h (hl.trans hr.symm)⟩))
      | some i => exact he i (Or.inl ((ear_region_tile i _).1 hl))
  · rintro ⟨e, rfl⟩
    rcases e with j | ⟨i, j⟩
    · have hr := (rim_sides hn (latticeEdge (.inl j : Edge n))).1
        ((rim_iff hn _).2 ⟨j, rfl⟩)
      rintro h
      rcases hr with ⟨hl, hr⟩ | ⟨hr, hl⟩
      · exact hr (h.symm.trans hl)
      · exact hl (h.trans hr)
    · have ht := (octagon_edges (earX i) (latticeEdge (spoke i j))).2 (Or.inr ⟨j, rfl⟩)
      intro h
      apply sides_ne (latticeEdge (spoke i j))
      have iff := ear_region_tile i
      rcases ht with ht | ht
      · have hh := (iff _).2 ht
        exact ht.trans ((iff _).1 (h.symm.trans hh)).symm
      · have hh := (iff _).2 ht
        exact ((iff _).1 (h.trans hh)).trans ht.symm

private theorem center_onFace {n : ℕ} (hn : 0 < n) (a : Edge n) :
    (patch n).OnFace none a ↔ ∃ j : Spine n, a = .inl j := by
  rcases a with j | ⟨i, j⟩
  · have ht := (rim_sides hn (latticeEdge (.inl j : Edge n))).1 ((rim_iff hn _).2 ⟨j, rfl⟩)
    have h : (patch n).OnFace none (.inl j) := by
      rcases ht with ⟨hl, _⟩ | ⟨hl, _⟩
      · exact Or.inl hl
      · exact Or.inr hl
    simp [h]
  · change (region n (sides (pathE (earX i) j)).1 = some none ∨
        region n (sides (pathE (earX i) j)).2 = some none) ↔ _
    fin_cases j <;> simp [pathE, sides, region]

private theorem ear_onFace {n : ℕ} (hn : 0 < n) (i : Ear n) (a : Edge n) :
    (patch n).OnFace (some i) a ↔ a = .inl (anchor i) ∨ ∃ j, a = spoke i j := by
  change (region n (sides (latticeEdge a)).1 = some (some i) ∨
    region n (sides (latticeEdge a)).2 = some (some i)) ↔ _
  simp only [ear_region_tile, octagon_edges]
  constructor
  · rintro (h | ⟨j, h⟩)
    · exact Or.inl (latticeEdge_inj hn (h.trans (railE_anchor i).symm))
    · exact Or.inr ⟨j, latticeEdge_inj hn h⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact Or.inl (railE_anchor i)
    · exact Or.inr ⟨j, rfl⟩

private theorem tileStep_symm {F : Type} (f : Tile → Option F) :
    Std.Symm (TileStep f) := ⟨by
  rintro _ _ ⟨h, e, he | he⟩
  · exact ⟨h.symm, e, Or.inr he⟩
  · exact ⟨h.symm, e, Or.inl he⟩⟩

private theorem tilePath_symm {F : Type} (f : Tile → Option F) :
    Std.Symm (Relation.ReflTransGen (TileStep f)) := ⟨by
  intro s t h
  induction h with
  | refl => exact .refl
  | tail _ ht ih => exact (Relation.ReflTransGen.single ((tileStep_symm f).symm _ _ ht)).trans ih⟩

private theorem horizontal {F : Type} (f : Tile → Option F) (x y : ℤ)
    (h : f (.octagon x y) = f (.octagon (x + 1) y)) :
    TileStep f (.octagon x y) (.octagon (x + 1) y) := by
  refine ⟨h, (x + 1, y, 5), Or.inl ?_⟩
  simp [sides]

private theorem vertical {F : Type} (f : Tile → Option F) (x y : ℤ)
    (h : f (.octagon x y) = f (.octagon x (y + 1))) :
    TileStep f (.octagon x y) (.octagon x (y + 1)) := by
  refine ⟨h, (x, y + 1, 4), Or.inl ?_⟩
  simp [sides]

private theorem int_segment {α : Type} {R : α → α → Prop} (f : ℤ → α)
    (hs : Std.Symm (Relation.ReflTransGen R)) (x y : ℤ)
    (h : ∀ z, min x y ≤ z → z < max x y → R (f z) (f (z + 1))) :
    Relation.ReflTransGen R (f x) (f y) := by
  suffices key : ∀ (u : ℤ) (k : ℕ),
      (∀ z, u ≤ z → z < u + k → R (f z) (f (z + 1))) →
      Relation.ReflTransGen R (f u) (f (u + k)) by
    by_cases hxy : x ≤ y
    · have ht : x + (↑(y - x).toNat : ℤ) = y := by omega
      have hh := key x (y - x).toNat (fun z h₁ h₂ =>
        h z (by omega) (by omega))
      rwa [ht] at hh
    · have ht : y + (↑(x - y).toNat : ℤ) = x := by omega
      have hh := key y (x - y).toNat (fun z h₁ h₂ =>
        h z (by omega) (by omega))
      rw [ht] at hh
      exact hs.symm _ _ hh
  intro u k
  induction k with
  | zero => intro _; simpa only [Nat.cast_zero, add_zero] using
      (Relation.ReflTransGen.refl : Relation.ReflTransGen R (f u) (f u))
  | succ k ih =>
    intro hk
    have hh := ih (fun z h₁ h₂ => hk z h₁ (by omega))
    have ht := hk (u + k) (by omega) (by omega)
    rw [show u + (↑(k+1) : ℤ) = u + k + 1 by omega]
    exact hh.tail ht

private theorem none_below {n : ℕ} (x y : ℤ) (h : y < 0) :
    region n (.octagon x y) = none := (region_other x y).2 (by omega)

private theorem none_above {n : ℕ} (x y : ℤ) (h : 1 < y) :
    region n (.octagon x y) = none := (region_other x y).2 (by omega)

private theorem none_left {n : ℕ} (x y : ℤ) (h : x < 0) :
    region n (.octagon x y) = none := (region_other x y).2 (by omega)

private theorem outside_oct {n : ℕ} (x y : ℤ) (h : region n (.octagon x y) = none) :
    Relation.ReflTransGen (TileStep (region n)) (.octagon x y) (.octagon (-1) (-1)) := by
  have symm := tilePath_symm (region n)
  have left_column (a b : ℤ) :
      Relation.ReflTransGen (TileStep (region n)) (.octagon (-1) a) (.octagon (-1) b) :=
    int_segment (Tile.octagon (-1)) symm a b (fun z _ _ =>
      vertical _ _ _ ((none_left (-1) z (by omega)).trans (none_left (-1) (z+1) (by omega)).symm))
  by_cases hy : y ≤ 0
  · have h₁ : Relation.ReflTransGen (TileStep (region n)) (.octagon x y) (.octagon x (-1)) :=
      int_segment (Tile.octagon x) symm y (-1) (by
        intro z hz hZ
        apply vertical
        have hzl : z < 0 := by omega
        rw [none_below x z hzl]
        by_cases he : z + 1 = y
        · rw [he, h]
        · exact (none_below x _ (by omega)).symm)
    have h₂ : Relation.ReflTransGen (TileStep (region n)) (.octagon x (-1)) (.octagon (-1) (-1)) :=
      int_segment (fun a => .octagon a (-1)) symm x (-1) (fun z _ _ =>
        horizontal _ _ _ ((none_below z (-1) (by omega)).trans (none_below (z+1) (-1) (by omega)).symm))
    exact h₁.trans h₂
  · have h₁ : Relation.ReflTransGen (TileStep (region n)) (.octagon x y) (.octagon x 2) :=
      int_segment (Tile.octagon x) symm y 2 (by
        intro z hz hZ
        apply vertical
        have hZu : 1 < z + 1 := by omega
        rw [none_above x _ hZu]
        by_cases he : z = y
        · rw [he, h]
        · exact none_above x _ (by omega))
    have h₂ : Relation.ReflTransGen (TileStep (region n)) (.octagon x 2) (.octagon (-1) 2) :=
      int_segment (fun a => .octagon a 2) symm x (-1) (fun z _ _ =>
        horizontal _ _ _ ((none_above z 2 (by omega)).trans (none_above (z+1) 2 (by omega)).symm))
    exact h₁.trans (h₂.trans (left_column 2 (-1)))

private theorem outside_square {n : ℕ} (x y : ℤ) :
    Relation.ReflTransGen (TileStep (region n)) (.square x y) (.octagon (-1) (-1)) := by
  have from_side (u v : ℤ) (d : Fin 6)
      (ha : sides (x, y, d) = (.square x y, .octagon u v))
      (h : region n (.octagon u v) = none) :
      Relation.ReflTransGen (TileStep (region n)) (.square x y) (.octagon (-1) (-1)) := by
    have ht : TileStep (region n) (.square x y) (.octagon u v) :=
      ⟨h.symm, (x, y, d), Or.inl ha⟩
    exact (Relation.ReflTransGen.single ht).trans (outside_oct u v h)
  by_cases hy : y ≤ 0
  · exact from_side x (y-1) 3 rfl (none_below _ _ (by omega))
  by_cases hY : 1 < y
  · exact from_side x y 0 rfl (none_above _ _ hY)
  have he : y = 1 := by omega
  subst y
  by_cases hx : x % 3 = 0
  · refine from_side (x-1) 1 1 rfl ((region_other _ _).2 ?_)
    omega
  · refine from_side x 1 0 rfl ((region_other _ _).2 ?_)
    omega

private theorem region_connected {n : ℕ} (s t : Tile) (h : region n s = region n t) :
    Relation.ReflTransGen (TileStep (region n)) s t := by
  cases hs : region n s with
  | none =>
    have ht : region n t = none := h.symm.trans hs
    have via (u : Tile) (hu : region n u = none) :
        Relation.ReflTransGen (TileStep (region n)) u (.octagon (-1) (-1)) := by
      cases u with
      | square x y => exact outside_square x y
      | octagon x y => exact outside_oct x y hu
    exact (via s hs).trans ((tilePath_symm _).symm _ _ (via t ht))
  | some f =>
    cases f with
    | some i =>
      have hs' := (ear_region_tile i s).1 hs
      have ht' := (ear_region_tile i t).1 (h.symm.trans hs)
      rw [hs', ht']
    | none =>
      have ht : region n t = some none := h.symm.trans hs
      rcases s with ⟨x, y⟩ | ⟨x, y⟩
      · contradiction
      rcases t with ⟨u, v⟩ | ⟨u, v⟩
      · contradiction
      obtain ⟨rfl, hx, hX⟩ := (core_region _ _).1 hs
      obtain ⟨rfl, hu, hU⟩ := (core_region _ _).1 ht
      apply int_segment (fun a => .octagon a 0) (tilePath_symm _) x u
      intro z hz hZ
      apply horizontal
      have hl := (core_region (n := n) z 0).2 (by omega)
      have hr := (core_region (n := n) (z+1) 0).2 (by omega)
      exact hl.trans hr.symm

private theorem region_finite {n : ℕ} (f : Face n) :
    {u | region n u = some f}.Finite := by
  cases f with
  | some i =>
    refine (Set.finite_singleton (.octagon (earX i) 1)).subset ?_
    intro u hu
    exact (ear_region_tile i u).1 hu
  | none =>
    refine (Set.finite_range (fun j : Fin (6*n) => Tile.octagon j.val 0)).subset ?_
    rintro (⟨x, y⟩ | ⟨x, y⟩) hu
    · contradiction
    · obtain ⟨rfl, hx, hX⟩ := (core_region _ _).1 hu
      refine ⟨⟨x.toNat, by unfold width at hX; omega⟩, ?_⟩
      simp [Int.toNat_of_nonneg hx]

private theorem patch_valid {n : ℕ} (hn : 0 < n) : (patch n).Valid := by
  refine ⟨place_inj hn, latticeEdge_inj hn, patch_endpoints hn, edge_separates hn,
    ?_, region_connected, region_finite, ?_⟩
  · intro f
    cases f with
    | none => exact ⟨.square 0 0, rfl⟩
    | some f =>
      cases f with
      | some i => exact ⟨.octagon (earX i) 1, (ear_region_tile i _).2 rfl⟩
      | none => exact ⟨.octagon 0 0, (core_region 0 0).2 ⟨rfl, by omega, by unfold width; omega⟩⟩
  · rintro (j | ⟨i, j⟩)
    · exact ⟨.inl j, Or.inl rfl⟩
    · exact ⟨spoke i j.castSucc, Or.inr (by simp [patch, dst, spoke])⟩

private def earCycleV {n : ℕ} (i : Ear n) (j : Fin 8) : Vert n :=
  if j.val = 0 then .inl (anchor i)
  else if h : j.val < 7 then .inr (i, ⟨j.val - 1, by omega⟩)
  else .inl (nextVertex (anchor i))

private def earCycleE {n : ℕ} (i : Ear n) (j : Fin 8) : Edge n :=
  if h : j.val < 7 then spoke i ⟨j.val, h⟩ else .inl (anchor i)

private theorem patch_cyclic {n : ℕ} (hn : 0 < n) : (patch n).CyclicFaces := by
  intro f
  cases f with
  | none =>
    refine ⟨36 * n + 2, by omega, ⟨18 * n + 1, by omega⟩,
      Sum.inl, Sum.inl, Sum.inl_injective, Sum.inl_injective, fun _ => Or.inl ⟨rfl, rfl⟩, ?_⟩
    intro e
    simpa [eq_comm] using center_onFace hn e
  | some i =>
    have hne : nextVertex (anchor i) ≠ anchor i := by
      intro h
      have he := congrArg Fin.val h
      rw [next_anchor_val] at he
      omega
    refine ⟨8, by decide, ⟨4, by decide⟩, earCycleV i, earCycleE i, ?_, ?_, ?_, ?_⟩
    · intro j k h
      fin_cases j <;> fin_cases k <;> simp [earCycleV, hne, Ne.symm hne] at h ⊢
    · intro j k h
      fin_cases j <;> fin_cases k <;> simp [earCycleE, spoke] at h ⊢
    · intro j
      fin_cases j <;> simp [patch, earCycleV, earCycleE, src, dst, spoke, nextVertex]
    · intro a
      rw [ear_onFace hn]
      constructor
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨7, rfl⟩
        · exact ⟨j.castSucc, by simp [earCycleE]⟩
      · rintro ⟨j, rfl⟩
        unfold earCycleE
        split <;> first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩

private noncomputable def state {n : ℕ} (b : Bool) (u : Fin n → Bool) :
    Matching (patch n) := ⟨encode b u, encode_valid b u⟩

private noncomputable def stateEquiv (n : ℕ) :
    (Bool × (Fin n → Bool)) ≃ Matching (patch n) :=
  Equiv.ofBijective (fun p => state p.1 p.2) (by
    constructor
    · rintro ⟨b, u⟩ ⟨c, v⟩ h
      obtain ⟨rfl, rfl⟩ := encode_inj (congrArg Subtype.val h)
      rfl
    · intro m
      obtain ⟨b, u, h⟩ := encode_surj (show ValidMatching m.val from m.property)
      exact ⟨(b, u), Subtype.ext h⟩)

private def zeroBits {n : ℕ} : Fin n → Bool := fun _ => false

private theorem toggle_center_base {n : ℕ} (hn : 0 < n) (m : Edge n → Bool) (j : Spine n) :
    (patch n).toggle none m (.inl j) = !(m (.inl j)) := by
  classical
  rw [Patch.toggle, if_pos ((center_onFace hn _).2 ⟨j, rfl⟩)]

private theorem toggle_center_ear {n : ℕ} (hn : 0 < n) (m : Edge n → Bool)
    (i : Ear n) (j : Fin 7) :
    (patch n).toggle none m (spoke i j) = m (spoke i j) := by
  classical
  have h : ¬(patch n).OnFace none (spoke i j) := by simp [center_onFace hn, spoke]
  rw [Patch.toggle, if_neg h]

private theorem center_at_zero {n : ℕ} (hn : 0 < n) (b : Bool) :
    (patch n).flip none (state b zeroBits) = state (!b) zeroBits := by
  classical
  have he : (patch n).toggle none (encode b zeroBits) = encode (!b) zeroBits := by
    funext a
    rcases a with j | ⟨i, j⟩
    · rw [toggle_center_base hn]
      simp only [encode]
      cases anchorAt j <;> simp [detour, zeroBits, chosen] <;>
        cases parity j <;> cases b <;> rfl
    · change (patch n).toggle none (encode b zeroBits) (spoke i j) = _
      rw [toggle_center_ear hn]
      simp [spoke, detour, zeroBits, encode]
  have hm : (patch n).IsMatching ((patch n).toggle none (state b zeroBits).val) := by
    change ValidMatching ((patch n).toggle none (encode b zeroBits))
    rw [he]
    exact encode_valid _ _
  rw [Patch.flip, dif_pos hm]
  exact Subtype.ext he

private theorem center_blocked {n : ℕ} (hn : 0 < n) (b : Bool) (u : Fin n → Bool)
    (h : u ≠ zeroBits) : (patch n).flip none (state b u) = state b u := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, u j = true := by
    by_contra! h'
    apply h
    funext j
    cases hu : u j <;> simp_all [zeroBits]
  let i : Ear n := (b, j)
  have ha : (patch n).toggle none (encode b u) (.inl (anchor i)) = true := by
    rw [toggle_center_base hn, encode_base]
    simp [i, hj]
  have hb : (patch n).toggle none (encode b u) (spoke i 0) = true := by
    rw [toggle_center_ear hn, encode_start]
    simp [i, detour, hj]
  have hm : ¬(patch n).IsMatching ((patch n).toggle none (state b u).val) :=
    too_many i ha hb
  rw [Patch.flip, dif_neg hm]

private theorem ear_blocked {n : ℕ} (hn : 0 < n) (b : Bool) (u : Fin n → Bool)
    (i : Ear n) (hi : i.1 ≠ b) : (patch n).flip (some i) (state b u) = state b u := by
  classical
  have ha : (patch n).toggle (some i) (encode b u) (.inl (anchor i)) = true := by
    rw [Patch.toggle, if_pos ((ear_onFace hn i _).2 (Or.inl rfl)), encode_base]
    simp [hi]
  have hb : (patch n).toggle (some i) (encode b u) (spoke i 0) = true := by
    rw [Patch.toggle, if_pos ((ear_onFace hn i _).2 (Or.inr ⟨0, rfl⟩)), encode_start]
    simp [detour, hi]
  rw [Patch.flip, dif_neg (show ¬(patch n).IsMatching
    ((patch n).toggle (some i) (state b u).val) from too_many i ha hb)]

private theorem detour_update {n : ℕ} (b : Bool) (u : Fin n → Bool) (j : Fin n) (i : Ear n) :
    detour b (Function.update u j (!u j)) i =
      if i = (b, j) then !(detour b u i) else detour b u i := by
  rcases i with ⟨c, k⟩
  by_cases hc : c = b
  · subst c
    by_cases hk : k = j
    · subst k
      simp [detour]
    · simp [detour, hk]
  · simp [detour, hc]

private theorem ear_active {n : ℕ} (hn : 0 < n) (b : Bool) (u : Fin n → Bool) (j : Fin n) :
    (patch n).flip (some (b, j)) (state b u) =
      state b (Function.update u j (!u j)) := by
  classical
  let i : Ear n := (b, j)
  have he : (patch n).toggle (some i) (encode b u) =
      encode b (Function.update u j (!u j)) := by
    funext a
    simp only [Patch.toggle, ear_onFace hn]
    rcases a with k | ⟨v, k⟩
    · simp only [spoke, Sum.inl.injEq, reduceCtorEq, exists_const, or_false]
      by_cases hk : k = anchor i
      · subst k
        simp only [if_true, encode_base]
        simp [i]
      · rw [if_neg hk]
        simp only [encode]
        cases ha : anchorAt k with
        | none => rfl
        | some v =>
          have hv : v ≠ (b, j) := by
            intro hv
            subst v
            exact hk ((anchorAt_some k i).1 ha).symm
          simp [detour_update, hv]
    · simp only [spoke, reduceCtorEq, false_or, Sum.inr.injEq, Prod.mk.injEq,
        encode, detour_update]
      by_cases hv : v = i
      · subst v
        have hh : ∃ l : Fin 7, i = i ∧ k = l := ⟨k, rfl, rfl⟩
        rw [if_pos hh]
        by_cases hk : k.val % 2 = 0 <;> simp [i, hk]
      · have hh : ¬ ∃ l : Fin 7, v = i ∧ k = l := fun ⟨_, h, _⟩ => hv h
        rw [if_neg hh]
        have hv' : v ≠ (b, j) := hv
        simp [hv']
  have hm : (patch n).IsMatching ((patch n).toggle (some i) (state b u).val) := by
    change ValidMatching ((patch n).toggle (some i) (encode b u))
    rw [he]
    exact encode_valid _ _
  change (patch n).flip (some i) (state b u) = _
  rw [Patch.flip, dif_pos hm]
  exact Subtype.ext he

private theorem add_bits {n : ℕ} (hn : 0 < n) (b : Bool) (S : Finset (Fin n)) :
    ∃ w, (patch n).run (state b zeroBits) w = state b (fun j => decide (j ∈ S)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp [Patch.run]; rfl⟩
  | insert j S hj ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w ++ [some (b, j)], ?_⟩
    rw [run_append, hw, run_cons, Patch.run, List.foldl_nil, ear_active hn]
    congr 1
    funext k
    by_cases hk : k = j
    · subst k
      simp [hj]
    · simp [hk]

private theorem from_zero {n : ℕ} (hn : 0 < n) (b : Bool) (u : Fin n → Bool) :
    ∃ w, (patch n).run (state b zeroBits) w = state b u := by
  classical
  obtain ⟨w, hw⟩ := add_bits hn b (univ.filter (fun j => u j = true))
  refine ⟨w, hw.trans ?_⟩
  congr 1
  funext j
  simp

private theorem reverse_run {V E F : Type} (P : Patch V E F) (x : Matching P)
    (w : List F) : P.run (P.run x w) w.reverse = x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [run_cons, List.reverse_cons, run_append, ih, run_cons, Patch.run, List.foldl_nil]
    exact flip_involutive P a x

private theorem can_reach {n : ℕ} (hn : 0 < n) (x y : Matching (patch n)) :
    ∃ w, (patch n).run x w = y := by
  obtain ⟨⟨b, u⟩, rfl⟩ := (stateEquiv n).surjective x
  obtain ⟨⟨c, v⟩, rfl⟩ := (stateEquiv n).surjective y
  change ∃ w, (patch n).run (state b u) w = state c v
  obtain ⟨w, hw⟩ := from_zero hn b u
  obtain ⟨z, hz⟩ := from_zero hn c v
  have hx : (patch n).run (state b u) w.reverse = state b zeroBits := by
    rw [← hw, reverse_run]
  have hbc : ∃ q, (patch n).run (state b zeroBits) q = state c zeroBits := by
    cases b <;> cases c
    · exact ⟨[], rfl⟩
    · exact ⟨[none], center_at_zero hn false⟩
    · exact ⟨[none], center_at_zero hn true⟩
    · exact ⟨[], rfl⟩
  obtain ⟨q, hq⟩ := hbc
  exact ⟨w.reverse ++ q ++ z, by rw [run_append, run_append, hx, hq, hz]⟩

private noncomputable def firstPhase (n : ℕ) : Finset (Matching (patch n)) :=
  univ.map ⟨state false, fun _ _ h => (encode_inj (congrArg Subtype.val h)).2⟩

private theorem mem_firstPhase {n : ℕ} (b : Bool) (u : Fin n → Bool) :
    state b u ∈ firstPhase n ↔ b = false := by
  constructor
  · intro h
    obtain ⟨v, _, hv⟩ := mem_map.mp h
    exact (encode_inj (congrArg Subtype.val hv)).1.symm
  · rintro rfl
    exact mem_map.mpr ⟨u, mem_univ _, rfl⟩

/-- The large face can flip only when every active attached octagon uses
its shared edge. This is the unique departure state in the chosen class. -/
private theorem first_gate {n : ℕ} (hn : 0 < n) (a : Face n) (x : Matching (patch n))
    (hx : x ∈ firstPhase n) (hy : (patch n).flip a x ∉ firstPhase n) :
    x = state false zeroBits := by
  obtain ⟨⟨b, u⟩, h⟩ := (stateEquiv n).surjective x
  change state b u = x at h
  subst x
  have hb := (mem_firstPhase b u).1 hx
  subst b
  cases a with
  | none =>
    by_cases hu : u = zeroBits
    · rw [hu]
    · exact (hy ((center_blocked hn false u hu).symm ▸ hx)).elim
  | some i =>
    rcases i with ⟨c, j⟩
    cases c
    · rw [ear_active hn] at hy
      exact (hy ((mem_firstPhase false _).2 rfl)).elim
    · exact (hy ((ear_blocked hn false u (true, j) (by simp)).symm ▸ hx)).elim

private theorem first_card (n : ℕ) : (firstPhase n).card = 2 ^ n := by
  simp [firstPhase]

private theorem total_card (n : ℕ) : Fintype.card (Matching (patch n)) = 2 * 2 ^ n := by
  rw [← Fintype.card_congr (stateEquiv n)]
  simp

end OMA.S_mo_168637

open OMA.S_mo_168637 in
theorem OMA.solution : type_of% @OMA.S_mo_168637.main := by
  refine ⟨49, ?_⟩
  intro n hn
  have hp : 0 < n := by omega
  have hf : 0 < Fintype.card (Face n) := Fintype.card_pos_iff.mpr ⟨none⟩
  refine ⟨Vert n, Edge n, Face n, inferInstance, inferInstance, inferInstance, patch n,
    ?_, ?_, hf, patch_valid hp, patch_cyclic hp, can_reach hp, ?_, ?_⟩
  · simp
    omega
  · simp
    omega
  · let j : Fin n := ⟨0, hp⟩
    exact ⟨state false zeroBits, some (true, j), ear_blocked hp false zeroBits (true, j) (by simp)⟩
  · intro t ht
    have ha : 0 < (firstPhase n).card := by rw [first_card]; exact pow_pos (by decide) _
    have hhalf : Fintype.card (Matching (patch n)) = 2 * (firstPhase n).card := by
      rw [first_card, total_card]
    obtain ⟨x, hx⟩ := slow_from_gate (patch n) (firstPhase n) (state false zeroBits)
      ha hf hhalf (first_gate hp) t (by rwa [first_card])
    exact ⟨x, firstPhase n, hx⟩
