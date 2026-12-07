import OMAStatements.S_mo_289686
import Mathlib
-- Credit: @hooplajoop (thanking @davidNbreslauer for formalizing the problem statement)

-- module MoA

open OMA.S_mo_289686

namespace Mo
noncomputable section
open Classical

def P (n : ℕ) : Finset Word := ((List.range n).permutations).toFinset

lemma mem_P {n : ℕ} {w : Word} : w ∈ P n ↔ valid n w := by
  simp [P, valid, List.mem_permutations]

lemma valid_iff {n : ℕ} {w : Word} : valid n w ↔ w.Nodup ∧ ∀ x, x ∈ w ↔ x < n := by
  constructor
  · intro h
    refine ⟨h.nodup_iff.2 List.nodup_range, fun x => by rw [h.mem_iff, List.mem_range]⟩
  · rintro ⟨h1, h2⟩
    exact (List.perm_ext_iff_of_nodup h1 List.nodup_range).2 (fun x => by rw [h2, List.mem_range])

lemma range_mem_P (n : ℕ) : List.range n ∈ P n := mem_P.2 (List.Perm.refl _)

lemma inv_cons (a : ℕ) (w : Word) :
    invCount (a :: w) = (w.filter fun x => x < a).length + invCount w := rfl

lemma inv_swap (pre post : Word) (a b : ℕ) (hab : a < b) :
    invCount (pre ++ b :: a :: post) = invCount (pre ++ a :: b :: post) + 1 := by
  induction pre with
  | nil =>
    simp only [List.nil_append, inv_cons, List.filter_cons]
    have h1 : ¬ (b < a) := by omega
    simp [h1, hab]
    omega
  | cons c pre ih =>
    simp only [List.cons_append, inv_cons]
    have hp : (pre ++ b :: a :: post).Perm (pre ++ a :: b :: post) :=
      List.Perm.append_left _ (List.Perm.swap _ _ _)
    rw [ih, (hp.filter _).length_eq]
    omega

lemma up_inv {u v : Word} (h : Up u v) : invCount v = invCount u + 1 := by
  obtain ⟨pre, a, b, post, hab, rfl, rfl⟩ := h
  exact inv_swap pre post a b hab

lemma up_perm {u v : Word} (h : Up u v) : v.Perm u := by
  obtain ⟨pre, a, b, post, _, rfl, rfl⟩ := h
  exact List.Perm.append_left _ (List.Perm.swap _ _ _)

lemma up_valid {n : ℕ} {u v : Word} (h : Up u v) : valid n u ↔ valid n v :=
  ⟨fun hu => (up_perm h).trans hu, fun hv => (up_perm h).symm.trans hv⟩

lemma exists_desc : ∀ w : Word, ¬ w.IsChain (· ≤ ·) →
    ∃ pre a b post, a < b ∧ w = pre ++ b :: a :: post
  | [] => by simp
  | [x] => by simp
  | x :: y :: rest => by
    intro h
    by_cases hxy : y < x
    · exact ⟨[], y, x, rest, hxy, rfl⟩
    · have : ¬ (y :: rest).IsChain (· ≤ ·) := by
        intro hc; apply h; exact List.IsChain.cons_cons (by omega) hc
      obtain ⟨pre, a, b, post, hab, he⟩ := exists_desc (y :: rest) this
      exact ⟨x :: pre, a, b, post, hab, by rw [he]; rfl⟩

lemma exists_pred {n : ℕ} {w : Word} (hw : valid n w) (hne : w ≠ List.range n) :
    ∃ u, Up u w := by
  by_contra hcon
  apply hne
  have hc : w.IsChain (· ≤ ·) := by
    by_contra h
    obtain ⟨pre, a, b, post, hab, he⟩ := exists_desc w h
    exact hcon ⟨pre ++ a :: b :: post, pre, a, b, post, hab, rfl, he⟩
  have hs : w.SortedLE := (List.isChain_iff_pairwise.1 hc).sortedLE
  exact List.Perm.eq_of_sortedLE hs (List.pairwise_le_range (n := n)).sortedLE hw

/-- heads along Up -/
lemma up_head_le {u v : Word} (h : Up u v) : u.headI ≤ v.headI := by
  obtain ⟨pre, a, b, post, hab, rfl, rfl⟩ := h
  cases pre with
  | nil => simp; omega
  | cons c pre => simp

lemma lex_lt_of_head {a b : ℕ} {l1 l2 : Word} (h : a < b) : a :: l1 < b :: l2 := List.Lex.rel h

lemma head_le_of_lex_le {a b : ℕ} {l1 l2 : Word} (h : a :: l1 ≤ b :: l2) : a ≤ b := by
  by_contra h'
  exact absurd h (not_le_of_gt (lex_lt_of_head (by omega)))

lemma ne_nil_of_valid {n : ℕ} {w : Word} (hw : valid n w) (hn : 0 < n) : w ≠ [] := by
  intro h; subst h
  have := (valid_iff.1 hw).2 0
  simp at this; omega

lemma headI_lt {n : ℕ} {w : Word} (hw : valid n w) (hn : 0 < n) : w.headI < n := by
  cases w with
  | nil => exact absurd rfl (ne_nil_of_valid hw hn)
  | cons a t => exact ((valid_iff.1 hw).2 a).1 (by simp)

/-- head order from lex order -/
lemma headI_le_of_le {u v : Word} (hu : u ≠ []) (hv : v ≠ []) (h : u ≤ v) : u.headI ≤ v.headI := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a l1 =>
    cases v with
    | nil => exact absurd rfl hv
    | cons b l2 => exact head_le_of_lex_le h

lemma lt_of_headI_lt {u v : Word} (hu : u ≠ []) (hv : v ≠ []) (h : u.headI < v.headI) : u < v := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a l1 =>
    cases v with
    | nil => exact absurd rfl hv
    | cons b l2 => exact lex_lt_of_head h

/-! key order -/
def key (u : Word) : ℕ ×ₗ Word := toLex (invCount u, u)

lemma key_le_iff (u v : Word) :
    key u ≤ key v ↔ invCount u < invCount v ∨ (invCount u = invCount v ∧ u ≤ v) := by
  simp [key, Prod.Lex.le_iff]

lemma key_lt_iff (u v : Word) :
    key u < key v ↔ invCount u < invCount v ∨ (invCount u = invCount v ∧ u < v) := by
  simp [key, Prod.Lex.lt_iff]

lemma key_inj : Function.Injective key := by
  intro u v h
  have := congrArg (fun p => (ofLex p).2) h
  simpa [key] using this

lemma firstIn_iff (A : Set Word) (u : Word) : firstIn A u ↔ u ∈ A ∧ ∀ v ∈ A, key u ≤ key v := by
  simp only [firstIn, key_le_iff]

lemma firstIn_unique {A : Set Word} {u v : Word} (hu : firstIn A u) (hv : firstIn A v) : u = v := by
  rw [firstIn_iff] at hu hv
  exact key_inj (le_antisymm (hu.2 v hv.1) (hv.2 u hu.1))

lemma next_of_first {A : Set Word} {u : Word} (hu : firstIn A u) : next A = advance A u := by
  have h : ∃ u, firstIn A u := ⟨u, hu⟩
  unfold next
  rw [dif_pos h, firstIn_unique h.choose_spec hu]

lemma next_of_none {A : Set Word} (h : ¬ ∃ u, firstIn A u) : next A = A := by
  unfold next
  rw [dif_neg h]

end
end Mo

-- module MoB

open OMA.S_mo_289686

namespace Mo
noncomputable section
open Classical

def F (n : ℕ) (D : Finset Word) : Set Word :=
  {x | x ∈ P n ∧ x ∉ D ∧ (x = List.range n ∨ ∃ y ∈ D, Up y x)}

def DC (n : ℕ) (D : Finset Word) : Prop :=
  D ⊆ P n ∧ ∀ x ∈ D, ∀ y ∈ P n, key y < key x → y ∈ D

lemma F_empty (n : ℕ) : F n ∅ = {List.range n} := by
  ext x
  simp only [F, Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.notMem_empty, not_false_eq_true,
    true_and]
  constructor
  · rintro ⟨_, h | ⟨y, hy, _⟩⟩
    · exact h
    · exact hy.elim
  · rintro rfl; exact ⟨range_mem_P n, Or.inl rfl⟩

lemma F_full {n : ℕ} {D : Finset Word} (h : P n ⊆ D) : F n D = ∅ := by
  ext x
  simp only [F, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2, _⟩; exact h2 (h h1)

lemma F_sub (n : ℕ) (D : Finset Word) : F n D ⊆ ↑(P n) := fun _ hx => hx.1

lemma no_first_empty : ¬ ∃ u, firstIn (∅ : Set Word) u := by
  rintro ⟨u, hu, _⟩; exact hu

lemma DC_mem_lt {n : ℕ} {D : Finset Word} (hD : DC n D) {w : Word} (hw : w ∈ P n) (hwD : w ∉ D)
    {d : Word} (hd : d ∈ D) : key d < key w := by
  rcases lt_trichotomy (key d) (key w) with h | h | h
  · exact h
  · exact absurd (key_inj h ▸ hd) hwD
  · exact absurd (hD.2 d hd w hw h) hwD

lemma step {n : ℕ} {D : Finset Word} (hD : DC n D) {w : Word} (hwP : w ∈ P n) (hwD : w ∉ D)
    (hmin : ∀ v ∈ P n, v ∉ D → key w ≤ key v) :
    next (F n D) = F n (insert w D) ∧ DC n (insert w D) := by
  have hwF : w ∈ F n D := by
    refine ⟨hwP, hwD, ?_⟩
    by_cases hid : w = List.range n
    · exact Or.inl hid
    · right
      obtain ⟨y, hy⟩ := exists_pred (mem_P.1 hwP) hid
      refine ⟨y, ?_, hy⟩
      have hyP : y ∈ P n := mem_P.2 ((up_valid hy).2 (mem_P.1 hwP))
      by_contra hyD
      have h1 := hmin y hyP hyD
      rw [key_le_iff] at h1
      have := up_inv hy
      omega
  have hfirst : firstIn (F n D) w := (firstIn_iff _ _).2 ⟨hwF, fun v hv => hmin v hv.1 hv.2.1⟩
  refine ⟨?_, ?_⟩
  · rw [next_of_first hfirst]
    ext x
    simp only [advance, F, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Finset.mem_insert]
    constructor
    · rintro (⟨⟨h1, h2, h3⟩, h4⟩ | h)
      · refine ⟨h1, ?_, ?_⟩
        · rintro (h5 | h5)
          · exact h4 h5
          · exact h2 h5
        · rcases h3 with h3 | ⟨y, hy, hyx⟩
          · exact Or.inl h3
          · exact Or.inr ⟨y, Or.inr hy, hyx⟩
      · have hxP : x ∈ P n := mem_P.2 ((up_valid h).1 (mem_P.1 hwP))
        have hinv := up_inv h
        refine ⟨hxP, ?_, Or.inr ⟨w, Or.inl rfl, h⟩⟩
        rintro (h5 | hxD)
        · subst h5; omega
        · have h6 := DC_mem_lt hD hwP hwD hxD
          rw [key_lt_iff] at h6; omega
    · rintro ⟨h1, h2, h3⟩
      have h2a : x ≠ w := fun h => h2 (Or.inl h)
      have h2b : x ∉ D := fun h => h2 (Or.inr h)
      rcases h3 with h3 | ⟨y, hy | hy, hyx⟩
      · exact Or.inl ⟨⟨h1, h2b, Or.inl h3⟩, h2a⟩
      · subst hy; exact Or.inr hyx
      · exact Or.inl ⟨⟨h1, h2b, Or.inr ⟨y, hy, hyx⟩⟩, h2a⟩
  · refine ⟨Finset.insert_subset hwP hD.1, ?_⟩
    intro x hx y hy hyx
    rw [Finset.mem_insert] at hx ⊢
    rcases hx with rfl | hx
    · right; by_contra hyD; exact absurd (hmin y hy hyD) (not_le_of_gt hyx)
    · right; exact hD.2 x hx y hy hyx

lemma pending_inv (n : ℕ) : ∀ t, ∃ D, DC n D ∧ D.card = min t (P n).card ∧ pending n t = F n D
  | 0 => ⟨∅, ⟨Finset.empty_subset _, by simp⟩, by simp, by rw [F_empty]; rfl⟩
  | t+1 => by
    obtain ⟨D, hD, hc, hp⟩ := pending_inv n t
    by_cases hfull : P n ⊆ D
    · refine ⟨D, hD, ?_, ?_⟩
      · have : D = P n := Finset.Subset.antisymm hD.1 hfull
        rw [this] at hc ⊢; omega
      · show next (pending n t) = F n D
        rw [hp, F_full hfull, next_of_none no_first_empty]
    · obtain ⟨x, hxP, hxD⟩ := Finset.not_subset.1 hfull
      have hne : ((P n).filter (· ∉ D)).Nonempty := ⟨x, Finset.mem_filter.2 ⟨hxP, hxD⟩⟩
      obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image _ key hne
      rw [Finset.mem_filter] at hw
      obtain ⟨hnext, hD'⟩ :=
        step hD hw.1 hw.2 (fun v hv hvD => hmin v (Finset.mem_filter.2 ⟨hv, hvD⟩))
      refine ⟨insert w D, hD', ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hw.2]
        have : D.card < (P n).card := Finset.card_lt_card ⟨hD.1, hfull⟩
        omega
      · show next (pending n t) = _
        rw [hp, hnext]

lemma DC_eq {n : ℕ} {D D' : Finset Word} (h : DC n D) (h' : DC n D') (hc : D.card = D'.card) :
    D = D' := by
  have hk : D ⊆ D' ∨ D' ⊆ D := by
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨x, hx, hx'⟩ := Finset.not_subset.1 hcon.1
    obtain ⟨y, hy, hy'⟩ := Finset.not_subset.1 hcon.2
    rcases lt_trichotomy (key x) (key y) with hl | hl | hl
    · exact hx' (h'.2 y hy x (h.1 hx) hl)
    · exact hx' (key_inj hl ▸ hy)
    · exact hy' (h.2 x hx y (h'.1 hy) hl)
  rcases hk with hs | hs
  · exact Finset.eq_of_subset_of_card_le hs hc.ge
  · exact (Finset.eq_of_subset_of_card_le hs hc.le).symm

lemma reach {n : ℕ} {D : Finset Word} (hD : DC n D) : ∃ t, pending n t = F n D := by
  obtain ⟨D', hD', hc, hp⟩ := pending_inv n D.card
  have : D.card ≤ (P n).card := Finset.card_le_card hD.1
  refine ⟨D.card, ?_⟩
  rw [hp, DC_eq hD' hD (by rw [hc]; omega)]

end
end Mo

-- module MoC

open OMA.S_mo_289686

namespace Mo
noncomputable section
open Classical

def rl (a x : ℕ) : ℕ := if a < x then x - 1 else x
def ur (a x : ℕ) : ℕ := if a ≤ x then x + 1 else x
def phi (u : Word) : Word := u.tail.map (rl u.headI)
def psi (a : ℕ) (u : Word) : Word := a :: u.map (ur a)

lemma rl_ur (a x : ℕ) : rl a (ur a x) = x := by unfold rl ur; split_ifs <;> omega
lemma ur_rl {a x : ℕ} (h : x ≠ a) : ur a (rl a x) = x := by unfold rl ur; split_ifs <;> omega
lemma rl_lt_iff {a x y : ℕ} (hx : x ≠ a) (hy : y ≠ a) : rl a x < rl a y ↔ x < y := by
  unfold rl; split_ifs <;> omega
lemma ur_ne (a x : ℕ) : ur a x ≠ a := by unfold ur; split_ifs <;> omega

lemma inv_map {f : ℕ → ℕ} : ∀ {l : Word}, (∀ x ∈ l, ∀ y ∈ l, (f x < f y ↔ x < y)) →
    invCount (l.map f) = invCount l
  | [], _ => rfl
  | a :: t, hf => by
    simp only [List.map_cons, inv_cons]
    rw [inv_map (fun x hx y hy => hf x (by simp [hx]) y (by simp [hy]))]
    congr 1
    rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro x hx
    simp only [Function.comp_apply, decide_eq_decide]
    exact hf x (by simp [hx]) a (by simp)

lemma inv_sorted : ∀ {l : Word}, l.Pairwise (· < ·) → invCount l = 0
  | [], _ => rfl
  | a :: t, h => by
    rw [List.pairwise_cons] at h
    rw [inv_cons, inv_sorted h.2]
    simp only [Nat.add_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
    intro x hx; have := h.1 x hx; omega

lemma inv_range (n : ℕ) : invCount (List.range n) = 0 := inv_sorted List.pairwise_lt_range

lemma cons_valid {n a : ℕ} {t : Word} (h : valid (n+1) (a :: t)) :
    a ≤ n ∧ t.Nodup ∧ a ∉ t ∧ ∀ x, x ∈ t ↔ (x < n+1 ∧ x ≠ a) := by
  obtain ⟨hnd, hm⟩ := valid_iff.1 h
  rw [List.nodup_cons] at hnd
  refine ⟨by have := (hm a).1 (by simp); omega, hnd.2, hnd.1, fun x => ?_⟩
  constructor
  · intro hx; refine ⟨(hm x).1 (by simp [hx]), ?_⟩; rintro rfl; exact hnd.1 hx
  · rintro ⟨h1, h2⟩
    have := (hm x).2 h1
    simp only [List.mem_cons] at this
    rcases this with h3 | h3
    · exact absurd h3 h2
    · exact h3

lemma phi_valid {n : ℕ} {u : Word} (h : valid (n+1) u) : valid n (phi u) := by
  cases u with
  | nil => exact absurd rfl (ne_nil_of_valid h (Nat.succ_pos n))
  | cons a t =>
    obtain ⟨ha, hnd, hat, hm⟩ := cons_valid h
    simp only [phi, List.headI_cons, List.tail_cons]
    rw [valid_iff]
    refine ⟨List.Nodup.map_on (fun x hx y hy hxy => ?_) hnd, fun y => ?_⟩
    · have hxa : x ≠ a := fun e => hat (e ▸ hx)
      have hya : y ≠ a := fun e => hat (e ▸ hy)
      rw [← ur_rl hxa, ← ur_rl hya, hxy]
    · rw [List.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨h1, h2⟩ := (hm x).1 hx
        unfold rl; split_ifs <;> omega
      · intro hy
        refine ⟨ur a y, (hm _).2 ⟨?_, ur_ne a y⟩, rl_ur a y⟩
        unfold ur; split_ifs <;> omega

lemma filter_lt_len {n a : ℕ} {t : Word} (h : valid (n+1) (a :: t)) :
    (t.filter fun x => x < a).length = a := by
  obtain ⟨ha, hnd, hat, hm⟩ := cons_valid h
  have hp : (t.filter fun x => x < a).Perm (List.range a) := by
    rw [List.perm_ext_iff_of_nodup (hnd.filter _) List.nodup_range]
    intro x
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro hx; exact ⟨(hm x).2 ⟨by omega, by omega⟩, hx⟩
  rw [hp.length_eq, List.length_range]

lemma inv_phi {n : ℕ} {u : Word} (h : valid (n+1) u) : invCount u = u.headI + invCount (phi u) := by
  cases u with
  | nil => exact absurd rfl (ne_nil_of_valid h (Nat.succ_pos n))
  | cons a t =>
    obtain ⟨ha, hnd, hat, hm⟩ := cons_valid h
    simp only [phi, List.headI_cons, List.tail_cons]
    rw [inv_cons, filter_lt_len h, inv_map]
    intro x hx y hy
    exact rl_lt_iff (fun e => hat (e ▸ hx)) (fun e => hat (e ▸ hy))

lemma psi_valid {n a : ℕ} (ha : a ≤ n) {u : Word} (h : valid n u) : valid (n+1) (psi a u) := by
  obtain ⟨hnd, hm⟩ := valid_iff.1 h
  rw [valid_iff]
  refine ⟨?_, fun y => ?_⟩
  · simp only [psi, List.nodup_cons, List.mem_map]
    refine ⟨?_, List.Nodup.map (fun x y hxy => ?_) hnd⟩
    · rintro ⟨x, _, hx⟩; exact ur_ne a x hx
    · rw [← rl_ur a x, hxy, rl_ur]
  · simp only [psi, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · omega
      · have := (hm x).1 hx; unfold ur; split_ifs <;> omega
    · intro hy
      by_cases hya : y = a
      · exact Or.inl hya
      · right; refine ⟨rl a y, (hm _).2 ?_, ur_rl hya⟩
        unfold rl; split_ifs <;> omega

lemma phi_psi (a : ℕ) (u : Word) : phi (psi a u) = u := by
  simp only [phi, psi, List.headI_cons, List.tail_cons, List.map_map]
  conv_rhs => rw [← List.map_id u]
  apply List.map_congr_left
  intro x _
  simp [rl_ur]

lemma psi_phi {n : ℕ} {u : Word} (h : valid (n+1) u) : psi u.headI (phi u) = u := by
  cases u with
  | nil => exact absurd rfl (ne_nil_of_valid h (Nat.succ_pos n))
  | cons a t =>
    obtain ⟨ha, hnd, hat, hm⟩ := cons_valid h
    simp only [phi, psi, List.headI_cons, List.tail_cons, List.map_map, List.cons.injEq, true_and]
    conv_rhs => rw [← List.map_id t]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp_apply, id]
    exact ur_rl (fun e => hat (e ▸ hx))

lemma card_fiber (n a : ℕ) (ha : a ≤ n) (S : ℕ → Prop) (Q : Word → Prop) :
    ((P (n+1)).filter (fun u => u.headI = a ∧ S (invCount u) ∧ Q (phi u))).card =
    ((P n).filter (fun u => S (a + invCount u) ∧ Q u)).card := by
  apply Finset.card_nbij' phi (psi a)
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_filter] at hu ⊢
    obtain ⟨hP, hh, hk, hQ⟩ := hu
    refine ⟨mem_P.2 (phi_valid (mem_P.1 hP)), ?_, hQ⟩
    rw [inv_phi (mem_P.1 hP), hh] at hk; exact hk
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_filter] at hu ⊢
    obtain ⟨hP, hk, hQ⟩ := hu
    have hv := psi_valid ha (mem_P.1 hP)
    refine ⟨mem_P.2 hv, rfl, ?_, by rw [phi_psi]; exact hQ⟩
    rw [inv_phi hv, phi_psi]; exact hk
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_filter] at hu
    have := psi_phi (mem_P.1 hu.1)
    rw [hu.2.1] at this; exact this
  · intro u _
    exact phi_psi a u

lemma card_split (n : ℕ) (S : ℕ → Prop) (R : ℕ → Prop) (Q : ℕ → Word → Prop) :
    ((P (n+1)).filter (fun u => S (invCount u) ∧ R u.headI ∧ Q u.headI (phi u))).card =
    ∑ a ∈ (Finset.range (n+1)).filter R,
      ((P n).filter (fun u => S (a + invCount u) ∧ Q a u)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun u => u.headI) (t := (Finset.range (n+1)).filter R)]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    rw [← card_fiber n a (by omega) S (Q a), Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro u _
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨h4, h1, ?_⟩
      rw [← h4]; exact h3
    · rintro ⟨h4, h1, h3⟩
      refine ⟨⟨h1, by rw [h4]; exact ha.2, ?_⟩, h4⟩
      rw [h4]; exact h3
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_filter] at hu
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨headI_lt (mem_P.1 hu.1) (Nat.succ_pos n), hu.2.2.1⟩

/-- count of words of length n with inversion count j (integer-indexed) -/
def cnt (n : ℕ) (j : ℤ) : ℕ := ((P n).filter (fun u => (invCount u : ℤ) = j)).card

lemma card_le_cnt (n a : ℕ) (k : ℕ) (Q : Word → Prop) :
    ((P n).filter (fun u => a + invCount u = k ∧ Q u)).card ≤ cnt n ((k:ℤ) - a) := by
  apply Finset.card_le_card
  intro u
  simp only [Finset.mem_filter]
  rintro ⟨h1, h2, _⟩
  exact ⟨h1, by omega⟩

lemma card_eq_cnt (n a : ℕ) (k : ℕ) :
    ((P n).filter (fun u => a + invCount u = k ∧ True)).card = cnt n ((k:ℤ) - a) := by
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro u _
  constructor
  · rintro ⟨h, _⟩; omega
  · intro h; exact ⟨by omega, trivial⟩

lemma cnt_succ (n : ℕ) (j : ℤ) : cnt (n+1) j = ∑ a ∈ Finset.range (n+1), cnt n (j - a) := by
  have h := card_split n (fun i => (i:ℤ) = j) (fun _ => True) (fun _ _ => True)
  unfold cnt
  convert h using 1
  · congr 1; ext u; simp
  · refine Finset.sum_congr (by ext; simp) ?_
    intro a _
    congr 1; ext u
    simp only [Finset.mem_filter, and_true]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

lemma cnt_zero (j : ℤ) : cnt 0 j = if j = 0 then 1 else 0 := by
  have hP : P 0 = {[]} := by
    ext w; rw [mem_P, Finset.mem_singleton]; simp [valid]
  unfold cnt
  rw [hP]
  split_ifs with h
  · subst h; rfl
  · simp [Finset.filter_singleton, invCount, eq_comm, h]

end
end Mo

-- module MoD1

namespace Mo
noncomputable section

def SLC (f : ℤ → ℝ) : Prop := ∀ (u : ℤ) (i j : ℕ), f u * f (u + i + j) ≤ f (u + i) * f (u + j)

lemma rowsum (p : ℤ → ℝ) (L i r : ℕ) (hr : r ≤ i) (c : ℤ) :
    ∑ k ∈ Finset.Ico (0:ℤ) (i + L), (if (r:ℤ) ≤ k ∧ k < r + L then (1:ℝ) else 0) * p (c - k)
      = ∑ a ∈ Finset.range L, p (c - r - a) := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have : (Finset.Ico (0:ℤ) (i + L)).filter (fun k => (r:ℤ) ≤ k ∧ k < r + L)
      = Finset.Ico (r:ℤ) (r + L) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  rw [this]
  apply Finset.sum_nbij' (fun k : ℤ => (k - r).toNat) (fun a : ℕ => (r:ℤ) + a)
  · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
  · intro a ha; simp only [Finset.mem_range] at ha; simp only [Finset.mem_Ico]; omega
  · intro k hk; simp only [Finset.mem_Ico] at hk; omega
  · intro a _; omega
  · intro k hk; simp only [Finset.mem_Ico] at hk; congr 1; omega

lemma conv_SLC (p : ℤ → ℝ) (hp : SLC p) (L : ℕ) :
    SLC (fun x => ∑ a ∈ Finset.range L, p (x - a)) := by
  intro u i j
  simp only
  set W := Finset.Ico (0:ℤ) (i + L) with hW
  set A : ℕ → ℤ → ℝ := fun r k => if (r:ℤ) ≤ k ∧ k < r + L then 1 else 0 with hA
  have hrow : ∀ r ≤ i, ∀ c, ∑ k ∈ W, A r k * p (c - k) = ∑ a ∈ Finset.range L, p (c - r - a) :=
    fun r hr c => rowsum p L i r hr c
  have e1 : ∑ a ∈ Finset.range L, p (u + i - a) = ∑ k ∈ W, A 0 k * p (u + i - k) := by
    rw [hrow 0 (Nat.zero_le _)]; simp
  have e2 : ∑ a ∈ Finset.range L, p (u + j - a) = ∑ k ∈ W, A i k * p (u + i + j - k) := by
    rw [hrow i le_rfl]; apply Finset.sum_congr rfl; intro a _; congr 1; ring
  have e3 : ∑ a ∈ Finset.range L, p (u - a) = ∑ k ∈ W, A i k * p (u + i - k) := by
    rw [hrow i le_rfl]; apply Finset.sum_congr rfl; intro a _; congr 1; ring
  have e4 : ∑ a ∈ Finset.range L, p (u + i + j - a) = ∑ k ∈ W, A 0 k * p (u + i + j - k) := by
    rw [hrow 0 (Nat.zero_le _)]; simp
  set X : ℤ → ℤ → ℝ := fun k l => A 0 k * A i l with hX
  set G : ℤ → ℤ → ℝ := fun k l => p (u + i - k) * p (u + i + j - l) - p (u + i + j - k) * p (u + i - l)
    with hGdef
  have hG : ∀ k l, G l k = - G k l := by intro k l; simp only [hGdef]; ring
  have hhalf : ∀ k l, k ≤ l → X l k ≤ X k l ∧ 0 ≤ G k l := by
    intro k l hkl
    constructor
    · simp only [hX, hA, Nat.cast_zero, zero_add]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · obtain ⟨d, hd⟩ := Int.le.dest hkl
      have h := hp (u + i - l) d j
      have e5 : u + (i:ℤ) - l + d = u + i - k := by omega
      rw [e5, show u + (i:ℤ) - k + j = u + i + j - k by ring,
        show u + (i:ℤ) - l + j = u + i + j - l by ring] at h
      simp only [hGdef]; linarith
  have hterm : ∀ k l, 0 ≤ (X k l - X l k) * G k l := by
    intro k l
    rcases le_or_gt k l with hkl | hkl
    · obtain ⟨h1, h2⟩ := hhalf k l hkl
      exact mul_nonneg (by linarith) h2
    · obtain ⟨h1, h2⟩ := hhalf l k hkl.le
      have := hG l k
      apply mul_nonneg_of_nonpos_of_nonpos <;> linarith
  have hS : 0 ≤ ∑ k ∈ W, ∑ l ∈ W, X k l * G k l := by
    have h3 : ∑ k ∈ W, ∑ l ∈ W, X l k * G k l = - ∑ k ∈ W, ∑ l ∈ W, X k l * G k l := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro k _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro l _
      rw [hG]; ring
    have h2 : ∑ k ∈ W, ∑ l ∈ W, (X k l - X l k) * G k l
        = 2 * ∑ k ∈ W, ∑ l ∈ W, X k l * G k l := by
      simp only [sub_mul, Finset.sum_sub_distrib, h3]; ring
    have h4 : 0 ≤ ∑ k ∈ W, ∑ l ∈ W, (X k l - X l k) * G k l :=
      Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun l _ => hterm k l))
    linarith
  have key : (∑ a ∈ Finset.range L, p (u + i - a)) * (∑ a ∈ Finset.range L, p (u + j - a))
      - (∑ a ∈ Finset.range L, p (u + i + j - a)) * (∑ a ∈ Finset.range L, p (u - a))
      = ∑ k ∈ W, ∑ l ∈ W, X k l * G k l := by
    rw [e1, e2, e3, e4, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro l _
    simp only [hX, hGdef]; ring
  have : ∀ a b : ℝ, a * b = b * a := fun a b => mul_comm a b
  rw [this (∑ a ∈ Finset.range L, p (u - a))]
  linarith

end
end Mo

-- module MoD2

namespace Mo
noncomputable section
open Classical

def g (n : ℕ) (j : ℤ) : ℝ := (cnt n j : ℝ)
def Dn (n : ℕ) : ℕ := n * (n - 1) / 2

lemma g_succ (n : ℕ) (j : ℤ) : g (n+1) j = ∑ a ∈ Finset.range (n+1), g n (j - a) := by
  simp [g, cnt_succ]

lemma g_zero (j : ℤ) : g 0 j = if j = 0 then 1 else 0 := by
  simp only [g, cnt_zero]; split_ifs <;> simp

lemma g_nonneg (n : ℕ) (j : ℤ) : 0 ≤ g n j := Nat.cast_nonneg _

lemma Dn_succ (n : ℕ) : Dn (n+1) = Dn n + n := by
  unfold Dn
  have h : (n+1) * (n+1-1) = n * (n-1) + 2 * n := by
    cases n with
    | zero => simp
    | succ m => rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]; ring
  generalize (n+1) * (n+1-1) = A at h ⊢
  generalize n * (n-1) = B at h ⊢
  omega

lemma g_supp_neg : ∀ n, ∀ j : ℤ, j < 0 → g n j = 0
  | 0, j, hj => by rw [g_zero, if_neg (by omega)]
  | n+1, j, hj => by
    rw [g_succ]
    exact Finset.sum_eq_zero (fun a _ => g_supp_neg n _ (by omega))

lemma g_supp_big : ∀ n, ∀ j : ℤ, (Dn n : ℤ) < j → g n j = 0
  | 0, j, hj => by rw [g_zero, if_neg (by simp [Dn] at hj; omega)]
  | n+1, j, hj => by
    rw [g_succ]
    refine Finset.sum_eq_zero (fun a ha => g_supp_big n _ ?_)
    rw [Finset.mem_range] at ha
    rw [Dn_succ] at hj; push_cast at hj; omega

lemma g_symm : ∀ n (j : ℤ), g n ((Dn n : ℤ) - j) = g n j
  | 0, j => by
    simp [g_zero, Dn]
  | n+1, j => by
    rw [g_succ, g_succ]
    have h := Finset.sum_range_reflect (fun a : ℕ => g n (j - a)) (n+1)
    rw [← h]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_range] at ha
    rw [← g_symm n (↑(Dn (n+1)) - j - ↑a)]
    congr 1
    rw [Dn_succ]
    have : ((n + 1 - 1 - a : ℕ) : ℤ) = n - a := by omega
    rw [this]; push_cast; ring

lemma g_SLC : ∀ n, SLC (g n)
  | 0 => by
    intro u i j
    simp only [g_zero]
    split_ifs <;> first | (exfalso; omega) | norm_num
  | n+1 => by
    have : g (n+1) = fun x => ∑ a ∈ Finset.range (n+1), g n (x - a) := funext (g_succ n)
    rw [this]; exact conv_SLC _ (g_SLC n) _

def T (n : ℕ) (h : ℤ → ℝ) : ℝ := ∑ j ∈ Finset.Icc (0:ℤ) (Dn n), h j * g n j

lemma T_shift (n a : ℕ) (ha : a ≤ n) (h : ℤ → ℝ) :
    ∑ j ∈ Finset.Icc (0:ℤ) (Dn (n+1)), h j * g n (j - a) = T n (fun j => h (j + a)) := by
  unfold T
  rw [← Finset.sum_subset (s₁ := Finset.Icc (a:ℤ) (Dn n + a))]
  · apply Finset.sum_nbij' (fun j : ℤ => j - a) (fun j : ℤ => j + a)
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j _; ring
    · intro j _; ring
    · intro j _; simp
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; rw [Dn_succ]; push_cast; omega
  · intro j hj hj'
    simp only [Finset.mem_Icc, not_and_or, not_le] at hj hj'
    rcases hj' with h1 | h1
    · rw [g_supp_neg n _ (by omega), mul_zero]
    · rw [g_supp_big n _ (by omega), mul_zero]

lemma T_succ (n : ℕ) (h : ℤ → ℝ) :
    T (n+1) h = ∑ a ∈ Finset.range (n+1), T n (fun j => h (j + a)) := by
  have : T (n+1) h = ∑ a ∈ Finset.range (n+1),
      ∑ j ∈ Finset.Icc (0:ℤ) (Dn (n+1)), h j * g n (j - a) := by
    unfold T
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [g_succ, Finset.mul_sum]
  rw [this]
  apply Finset.sum_congr rfl; intro a ha
  exact T_shift n a (by simp at ha; omega) h

lemma T_zero (f : ℤ → ℝ) : T 0 f = f 0 := by
  simp [T, Dn, g_zero]

def cc (n : ℕ) : ℝ := (Dn n : ℝ) / 2
def Z (n : ℕ) : ℝ := T n (fun _ => 1)
def M1 (n : ℕ) : ℝ := T n (fun j => (j:ℝ) - cc n)
def V (n : ℕ) : ℝ := T n (fun j => ((j:ℝ) - cc n)^2)
def Wv (n : ℕ) : ℝ := (n:ℝ) * (n - 1) * (2 * n + 5) / 72

lemma cc_succ (n : ℕ) : cc (n+1) = cc n + n / 2 := by
  simp only [cc, Dn_succ]; push_cast; ring

lemma Z_succ (n : ℕ) : Z (n+1) = (n+1) * Z n := by
  unfold Z; rw [T_succ]; simp

lemma Z_pos : ∀ n, 0 < Z n
  | 0 => by simp [Z, T_zero]
  | n+1 => by rw [Z_succ]; have := Z_pos n; positivity

lemma sum_id (N : ℕ) : ∑ a ∈ Finset.range N, (a:ℝ) = N * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_sq (N : ℕ) : ∑ a ∈ Finset.range N, (a:ℝ)^2 = (N - 1) * N * (2 * N - 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma T_quad (n a : ℕ) : T n (fun j => (((j + a : ℤ) : ℝ) - cc (n+1))^2)
    = V n + 2 * ((a:ℝ) - n/2) * M1 n + ((a:ℝ) - n/2)^2 * Z n := by
  unfold V M1 Z T
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  rw [cc_succ]; push_cast; ring

lemma V_eq : ∀ n, V n = Z n * Wv n
  | 0 => by simp [V, Z, Wv, T_zero, cc, Dn]
  | n+1 => by
    have h1 : V (n+1) = ∑ a ∈ Finset.range (n+1),
        (V n + 2 * ((a:ℝ) - n/2) * M1 n + ((a:ℝ) - n/2)^2 * Z n) := by
      rw [show V (n+1) = T (n+1) (fun j => ((j:ℝ) - cc (n+1))^2) from rfl, T_succ]
      apply Finset.sum_congr rfl; intro a _
      exact T_quad n a
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have e1 : ∑ a ∈ Finset.range (n+1), 2 * ((a:ℝ) - n/2) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_id]; simp; ring
    have e2 : ∑ a ∈ Finset.range (n+1), ((a:ℝ) - n/2)^2 = (n:ℝ) * (n+1) * (n+2) / 12 := by
      have : ∀ a : ℕ, ((a:ℝ) - n/2)^2 = (a:ℝ)^2 - (n:ℝ) * a + (n:ℝ)^2/4 := fun a => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sq,
        sum_id, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    rw [e1, e2, V_eq n, Z_succ]
    simp only [Wv]; push_cast; ring

lemma T_nat (n : ℕ) (f : ℤ → ℝ) :
    T n f = ∑ k ∈ Finset.range (Dn n + 1), f k * g n k := by
  unfold T
  apply Finset.sum_nbij' (fun j : ℤ => j.toNat) (fun k : ℕ => (k:ℤ))
  · intro j hj; simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]; omega
  · intro k hk; simp only [Finset.mem_range] at hk
    simp only [Finset.mem_Icc]; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj; omega
  · intro k _; simp
  · intro j hj; simp only [Finset.mem_Icc] at hj; rw [Int.toNat_of_nonneg hj.1]

end
end Mo

-- module MoE

namespace Mo
noncomputable section

lemma max_mid (p : ℕ → ℝ) (D : ℕ) (hp0 : ∀ k, 0 ≤ p k) (hsupp : ∀ k, D < k → p k = 0)
    (hsym : ∀ k ≤ D, p (D - k) = p k)
    (hlc : ∀ u i j, p u * p (u+i+j) ≤ p (u+i) * p (u+j)) (k : ℕ) : p k ≤ p (D/2) := by
  by_cases hk : D < k
  · rw [hsupp k hk]; exact hp0 _
  push Not at hk
  have key : ∀ k', k' ≤ D → D - D/2 ≤ k' → p k' ≤ p (D/2) := by
    intro k' hk'D hk'm
    have h := hlc (D - k') (D/2 - (D - k')) (k' - D/2)
    have e2 : D - k' + (D/2 - (D - k')) + (k' - D/2) = k' := by omega
    rw [e2] at h
    have e1 : D - k' + (D/2 - (D - k')) = D/2 := by omega
    have e3 : D - k' + (k' - D/2) = D - D/2 := by omega
    rw [e1, e3, hsym k' hk'D, hsym (D/2) (by omega)] at h
    exact (mul_self_le_mul_self_iff (hp0 _) (hp0 _)).2 h
  by_cases h2 : D - D/2 ≤ k
  · exact key k hk h2
  · rw [← hsym k hk]; exact key (D - k) (by omega) (by omega)

lemma geom_sum_bound (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) (J : ℕ) :
    ∑ j ∈ Finset.range J, ((j:ℝ) + 1)^2 * y^j ≤ 2 / (1 - y)^3 := by
  have hn : ‖y‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hy0]; exact hy1
  have hs := summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) 2 hn
  have ht := tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hn
  calc ∑ j ∈ Finset.range J, ((j:ℝ) + 1)^2 * y^j
      ≤ ∑ j ∈ Finset.range J, 2 * ((((j + 2).choose 2 : ℕ) : ℝ) * y^j) := by
        apply Finset.sum_le_sum; intro j _
        rw [Nat.cast_choose_two]
        have hy := pow_nonneg hy0 j
        push_cast
        have e : 2 * (((j:ℝ) + 2) * ((j:ℝ) + 2 - 1) / 2 * y ^ j)
            = ((j:ℝ) + 1)^2 * y^j + ((j:ℝ) + 1) * y^j := by ring
        rw [e]
        have : 0 ≤ ((j:ℝ) + 1) * y^j := by positivity
        linarith
    _ = 2 * ∑ j ∈ Finset.range J, (((j + 2).choose 2 : ℕ) : ℝ) * y^j := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑' j, (((j + 2).choose 2 : ℕ) : ℝ) * y^j := by
        have := hs.sum_le_tsum (Finset.range J) (fun j _ => by positivity)
        linarith
    _ = 2 / (1 - y)^3 := by rw [ht]; ring

lemma sum_blocks (F : ℕ → ℝ) (s0 : ℕ) : ∀ J, ∑ d ∈ Finset.range (J * s0), F d =
    ∑ j ∈ Finset.range J, ∑ r ∈ Finset.range s0, F (j * s0 + r)
  | 0 => by simp
  | J+1 => by rw [Nat.succ_mul, Finset.sum_range_add, sum_blocks F s0 J, Finset.sum_range_succ]

lemma tail_bound (p : ℕ → ℝ) (m s0 : ℕ) (y A : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) (hs0 : 0 < s0)
    (hp0 : ∀ k, 0 ≤ p k) (hiter : ∀ j r, p (m + j * s0 + r) ≤ y^j * A) (R : ℕ) :
    ∑ d ∈ Finset.range R, ((d:ℝ) + 1)^2 * p (m + d) ≤ (s0:ℝ)^3 * A * (2 / (1 - y)^3) := by
  have hA : 0 ≤ A := by
    have := hiter 0 0; simp at this; linarith [hp0 m]
  have hR : R ≤ R * s0 := Nat.le_mul_of_pos_right R hs0
  have hb := sum_blocks (fun d : ℕ => ((d:ℝ)+1)^2 * p (m+d)) s0 R
  calc ∑ d ∈ Finset.range R, ((d:ℝ) + 1)^2 * p (m + d)
      ≤ ∑ d ∈ Finset.range (R * s0), ((d:ℝ) + 1)^2 * p (m + d) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hR)
          (fun d _ _ => mul_nonneg (by positivity) (hp0 _))
    _ = ∑ j ∈ Finset.range R, ∑ r ∈ Finset.range s0,
          (((j * s0 + r : ℕ) : ℝ) + 1)^2 * p (m + (j * s0 + r)) := hb
    _ ≤ ∑ j ∈ Finset.range R, ∑ r ∈ Finset.range s0, (((j:ℝ) + 1) * s0)^2 * (y^j * A) := by
        apply Finset.sum_le_sum; intro j _; apply Finset.sum_le_sum; intro r hr
        rw [Finset.mem_range] at hr
        apply mul_le_mul _ _ (hp0 _) (by positivity)
        · have h1 : j * s0 + r + 1 ≤ (j + 1) * s0 := by rw [Nat.succ_mul]; omega
          have h2 : ((j * s0 + r : ℕ) : ℝ) + 1 ≤ ((j:ℝ) + 1) * s0 := by exact_mod_cast h1
          have h0 : (0:ℝ) ≤ ((j * s0 + r : ℕ) : ℝ) + 1 := by positivity
          exact pow_le_pow_left₀ h0 h2 2
        · rw [← add_assoc]; exact hiter j r
    _ = (s0:ℝ)^3 * A * ∑ j ∈ Finset.range R, ((j:ℝ) + 1)^2 * y^j := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ (s0:ℝ)^3 * A * (2 / (1 - y)^3) :=
        mul_le_mul_of_nonneg_left (geom_sum_bound y hy0 hy1 R) (mul_nonneg (by positivity) hA)

lemma decay (p : ℕ → ℝ) (D : ℕ) (hp0 : ∀ k, 0 ≤ p k) (hsupp : ∀ k, D < k → p k = 0)
    (hsym : ∀ k ≤ D, p (D - k) = p k)
    (hlc : ∀ u i j, p u * p (u+i+j) ≤ p (u+i) * p (u+j))
    (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1/2) (s : ℕ)
    (hV : 8 * (s:ℝ)^2 * (∑ k ∈ Finset.range (D+1), p k)
      < ε^3 * ∑ k ∈ Finset.range (D+1), ((k:ℝ) - D/2)^2 * p k) :
    ∀ t ≤ s, (1 - ε) * p (D/2) ≤ p (D/2 + t) := by
  have hmax := max_mid p D hp0 hsupp hsym hlc
  by_contra hcon
  push Not at hcon
  have hex : ∃ t, p (D/2 + t) < (1 - ε) * p (D/2) := by
    obtain ⟨t, _, ht⟩ := hcon; exact ⟨t, ht⟩
  set m := D / 2 with hm
  have hm2 : 2 * m ≤ D ∧ D ≤ 2 * m + 1 := by omega
  set s0 := Nat.find hex with hs0
  have hs0spec : p (m + s0) < (1 - ε) * p m := Nat.find_spec hex
  have hs0min : ∀ t < s0, (1 - ε) * p m ≤ p (m + t) := fun t ht => by
    have := Nat.find_min hex ht; push Not at this; exact this
  have hs0le : s0 ≤ s := by
    obtain ⟨t, ht, ht'⟩ := hcon; exact le_trans (Nat.find_min' hex ht') ht
  have hpm : 0 < p m := by
    have := hp0 (m + s0); nlinarith
  have hs0pos : 0 < s0 := by
    rcases Nat.eq_zero_or_pos s0 with h | h
    · rw [h, Nat.add_zero] at hs0spec; nlinarith
    · exact h
  set y := 1 - ε with hy
  have hy0 : 0 ≤ y := by linarith
  have hy1 : y < 1 := by linarith
  have hstep : ∀ x, m ≤ x → p (x + s0) ≤ y * p x := by
    intro x hx
    have h := hlc m s0 (x - m)
    rw [show m + s0 + (x - m) = x + s0 by omega, show m + (x - m) = x by omega] at h
    have h2 : p (m + s0) * p x ≤ y * p m * p x := mul_le_mul_of_nonneg_right hs0spec.le (hp0 x)
    have h3 : p m * p (x + s0) ≤ p m * (y * p x) := by nlinarith
    exact le_of_mul_le_mul_left h3 hpm
  have hiter : ∀ j r, p (m + j * s0 + r) ≤ y^j * p m := by
    intro j
    induction j with
    | zero => intro r; simp only [Nat.zero_mul, Nat.add_zero, pow_zero, one_mul]; exact hmax _
    | succ j ih =>
      intro r
      have := hstep (m + j * s0 + r) (by omega)
      rw [show m + (j+1) * s0 + r = m + j * s0 + r + s0 by rw [Nat.succ_mul]; omega]
      calc p (m + j * s0 + r + s0) ≤ y * p (m + j*s0 + r) := this
        _ ≤ y * (y^j * p m) := mul_le_mul_of_nonneg_left (ih r) hy0
        _ = y^(j+1) * p m := by ring
  have htail := tail_bound p m s0 y (p m) hy0 hy1 hs0pos hp0 hiter (D + 1 - m)
  -- split sums
  have hsplit : ∀ F : ℕ → ℝ, ∑ k ∈ Finset.range (D+1), F k =
      ∑ k ∈ Finset.range m, F k + ∑ d ∈ Finset.range (D + 1 - m), F (m + d) := by
    intro F
    have := Finset.sum_range_add F m (D + 1 - m)
    rw [show m + (D + 1 - m) = D + 1 by omega] at this
    exact this
  -- variance bound
  have hV2 : ∑ k ∈ Finset.range (D+1), ((k:ℝ) - D/2)^2 * p k
      ≤ 2 * ((s0:ℝ)^3 * p m * (2 / (1 - y)^3)) := by
    rw [hsplit]
    have hmr : (m:ℝ) * 2 ≤ D ∧ (D:ℝ) ≤ m * 2 + 1 := by
      constructor <;> norm_cast <;> omega
    have hA : ∑ d ∈ Finset.range (D + 1 - m), (((m + d : ℕ) : ℝ) - D/2)^2 * p (m + d)
        ≤ ∑ d ∈ Finset.range (D + 1 - m), ((d:ℝ) + 1)^2 * p (m + d) := by
      apply Finset.sum_le_sum; intro d _
      apply mul_le_mul_of_nonneg_right _ (hp0 _)
      push_cast
      apply sq_le_sq' <;> nlinarith
    have hB : ∑ k ∈ Finset.range m, ((k:ℝ) - D/2)^2 * p k
        ≤ ∑ d ∈ Finset.range (D + 1 - m), ((d:ℝ) + 1)^2 * p (m + d) := by
      have hr := Finset.sum_range_reflect (fun d : ℕ => ((d:ℝ) + 1)^2 * p (m + d)) (D + 1 - m)
      rw [← hr]
      calc ∑ k ∈ Finset.range m, ((k:ℝ) - D/2)^2 * p k
          ≤ ∑ k ∈ Finset.range m, (((D + 1 - m - 1 - k : ℕ) : ℝ) + 1)^2 * p (m + (D + 1 - m - 1 - k)) := by
            apply Finset.sum_le_sum; intro k hk
            rw [Finset.mem_range] at hk
            have e : m + (D + 1 - m - 1 - k) = D - k := by omega
            rw [e, hsym k (by omega)]
            apply mul_le_mul_of_nonneg_right _ (hp0 _)
            have e2 : ((D + 1 - m - 1 - k : ℕ) : ℝ) = (D:ℝ) - m - k := by
              rw [show D + 1 - m - 1 - k = D - m - k by omega]
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            rw [e2]
            have hk' : (k:ℝ) + 1 ≤ m := by exact_mod_cast hk
            apply sq_le_sq' <;> nlinarith
        _ ≤ ∑ k ∈ Finset.range (D + 1 - m), (((D + 1 - m - 1 - k : ℕ) : ℝ) + 1)^2 * p (m + (D + 1 - m - 1 - k)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              (fun d _ _ => mul_nonneg (by positivity) (hp0 _))
    linarith
  -- mass bound
  have hZ : (s0:ℝ) * y * p m ≤ ∑ k ∈ Finset.range (D+1), p k := by
    rw [hsplit]
    have h1 : 0 ≤ ∑ k ∈ Finset.range m, p k := Finset.sum_nonneg (fun k _ => hp0 k)
    have hs0D : s0 ≤ D + 1 - m := by
      by_contra hc
      push Not at hc
      have := hs0min (D + 1 - m) hc
      rw [hsupp (m + (D + 1 - m)) (by omega)] at this
      nlinarith
    have h2 : ∑ d ∈ Finset.range s0, p (m + d) ≤ ∑ d ∈ Finset.range (D + 1 - m), p (m + d) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs0D) (fun d _ _ => hp0 _)
    have h3 : ∑ d ∈ Finset.range s0, y * p m ≤ ∑ d ∈ Finset.range s0, p (m + d) :=
      Finset.sum_le_sum (fun d hd => hs0min d (Finset.mem_range.1 hd))
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
    nlinarith
  -- contradiction
  have hy3 : (1 - y)^3 = ε^3 := by rw [hy]; ring
  rw [hy3] at hV2
  have hε3 : 0 < ε^3 := by positivity
  have hfin : ε^3 * ∑ k ∈ Finset.range (D+1), ((k:ℝ) - D/2)^2 * p k ≤ 4 * (s0:ℝ)^3 * p m := by
    have := mul_le_mul_of_nonneg_left hV2 hε3.le
    rw [show ε ^ 3 * (2 * ((s0:ℝ) ^ 3 * p m * (2 / ε ^ 3))) = 4 * (s0:ℝ)^3 * p m by
      field_simp; ring] at this
    exact this
  have hss : (s0:ℝ) ≤ s := by exact_mod_cast hs0le
  have hs0r : (0:ℝ) < s0 := by exact_mod_cast hs0pos
  have hsq : (s0:ℝ)^2 ≤ (s:ℝ)^2 := pow_le_pow_left₀ hs0r.le hss 2
  have hy2 : (1:ℝ)/2 ≤ y := by linarith
  have hZ0 : 0 ≤ (s0:ℝ) * y * p m := by positivity
  have : 4 * (s0:ℝ)^3 * p m ≤ 8 * (s:ℝ)^2 * ∑ k ∈ Finset.range (D+1), p k := by
    calc 4 * (s0:ℝ)^3 * p m = 8 * (s0:ℝ)^2 * ((s0:ℝ) * (1/2) * p m) := by ring
      _ ≤ 8 * (s0:ℝ)^2 * ((s0:ℝ) * y * p m) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hpm.le
          exact mul_le_mul_of_nonneg_left hy2 hs0r.le
      _ ≤ 8 * (s:ℝ)^2 * ((s0:ℝ) * y * p m) := by
          apply mul_le_mul_of_nonneg_right _ hZ0; linarith
      _ ≤ 8 * (s:ℝ)^2 * ∑ k ∈ Finset.range (D+1), p k :=
          mul_le_mul_of_nonneg_left hZ (by positivity)
  linarith

end
end Mo

-- module MoH

open OMA.S_mo_289686

namespace Mo
noncomputable section
open Classical

lemma card_sub_split (n : ℕ) (S R : ℕ → Prop) (Q : ℕ → Word → Prop) (X : Finset Word)
    (hX : ∀ u ∈ X, u ∈ P (n+1) ∧ S (invCount u) ∧ R u.headI ∧ Q u.headI (phi u)) :
    X.card ≤ ∑ a ∈ (Finset.range (n+1)).filter R,
      ((P n).filter (fun u => S (a + invCount u) ∧ Q a u)).card := by
  rw [← card_split]
  apply Finset.card_le_card
  intro u hu
  rw [Finset.mem_filter]
  exact hX u hu

lemma card_sup_split (n : ℕ) (S R : ℕ → Prop) (Q : ℕ → Word → Prop) (X : Finset Word)
    (hX : ∀ u ∈ P (n+1), S (invCount u) → R u.headI → Q u.headI (phi u) → u ∈ X) :
    ∑ a ∈ (Finset.range (n+1)).filter R,
      ((P n).filter (fun u => S (a + invCount u) ∧ Q a u)).card ≤ X.card := by
  rw [← card_split]
  apply Finset.card_le_card
  intro u hu
  rw [Finset.mem_filter] at hu
  exact hX u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2

lemma le_cnt_of (n : ℕ) (j : ℤ) (X : Finset Word)
    (h : ∀ u ∈ X, u ∈ P n ∧ (invCount u : ℤ) = j) : X.card ≤ cnt n j := by
  unfold cnt; apply Finset.card_le_card; intro u hu; rw [Finset.mem_filter]; exact h u hu

lemma cnt_le_of (n : ℕ) (j : ℤ) (X : Finset Word)
    (h : ∀ u ∈ P n, (invCount u : ℤ) = j → u ∈ X) : cnt n j ≤ X.card := by
  unfold cnt; apply Finset.card_le_card; intro u hu; rw [Finset.mem_filter] at hu
  exact h u hu.1 hu.2

lemma card_filter_ge (N m0 : ℕ) {inst : DecidablePred (fun a : ℕ => m0 ≤ a)} :
    ((Finset.range N).filter (fun a => m0 ≤ a)).card = N - m0 := by
  have : (Finset.range N).filter (fun a => m0 ≤ a) = Finset.Ico m0 N := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]

lemma card_filter_gt (N m0 : ℕ) {inst : DecidablePred (fun a : ℕ => m0 < a)} :
    ((Finset.range N).filter (fun a => m0 < a)).card = N - (m0 + 1) := by
  have : (Finset.range N).filter (fun a => m0 < a) = Finset.Ico (m0+1) N := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]

lemma card_filter_le (N m0 : ℕ) {inst : DecidablePred (fun a : ℕ => a ≤ m0)} :
    ((Finset.range N).filter (fun a => a ≤ m0)).card ≤ m0 + 1 := by
  have : (Finset.range N).filter (fun a => a ≤ m0) ⊆ Finset.range (m0+1) := by
    intro a; simp only [Finset.mem_filter, Finset.mem_range]; omega
  exact (Finset.card_le_card this).trans (by simp)

lemma card_filter_lt (N m0 : ℕ) (h : m0 ≤ N) {inst : DecidablePred (fun a : ℕ => a < m0)} :
    ((Finset.range N).filter (fun a => a < m0)).card = m0 := by
  have : (Finset.range N).filter (fun a => a < m0) = Finset.range m0 := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

lemma upper_F (n2 : ℕ) (B1 B2 : ℕ) (h1 : ∀ j, cnt (n2+1) j ≤ B1) (h2 : ∀ j, cnt n2 j ≤ B2)
    (D : Finset Word) (hD : DC (n2+2) D) :
    ∃ m0, m0 < n2 + 2 ∧
      Nat.card (F (n2+2) D) ≤ (n2+3) * B1 + (n2+1-m0) * ((m0+1) * B2) := by
  by_cases hfull : P (n2+2) ⊆ D
  · refine ⟨0, by omega, ?_⟩; rw [F_full hfull]; simp
  obtain ⟨x0, hxP0, hxD0⟩ := Finset.not_subset.1 hfull
  have hne : ((P (n2+2)).filter (· ∉ D)).Nonempty := ⟨x0, Finset.mem_filter.2 ⟨hxP0, hxD0⟩⟩
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image _ key hne
  rw [Finset.mem_filter] at hw
  have hmin' : ∀ v ∈ P (n2+2), v ∉ D → key w ≤ key v :=
    fun v hv hvD => hmin v (Finset.mem_filter.2 ⟨hv, hvD⟩)
  have hm0 : w.headI < n2 + 2 := headI_lt (mem_P.1 hw.1) (by omega)
  have hwne : w ≠ [] := ne_nil_of_valid (mem_P.1 hw.1) (by omega)
  refine ⟨w.headI, hm0, ?_⟩
  set k := invCount w with hk
  set m0 := w.headI with hm0def
  set A1 := (P (n2+2)).filter (fun u => invCount u = k ∧ m0 ≤ u.headI) with hA1
  set A2 := (P (n2+2)).filter (fun u => invCount u = k + 1 ∧ u.headI ≤ m0) with hA2
  set A3 := (P (n2+2)).filter
    (fun u => invCount u = k + 1 ∧ m0 < u.headI ∧ (phi u).headI ≤ m0) with hA3
  have hsub : F (n2+2) D ⊆ ↑(A1 ∪ A2 ∪ A3) := by
    intro x hx
    obtain ⟨hxP, hxD, hx3⟩ := hx
    have hxne : x ≠ [] := ne_nil_of_valid (mem_P.1 hxP) (by omega)
    have hwx := hmin' x hxP hxD
    rw [key_le_iff] at hwx
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, hA1, hA2, hA3, Finset.mem_filter]
    by_cases hk' : invCount x = k
    · left; left
      refine ⟨hxP, hk', ?_⟩
      rcases hwx with h | h
      · omega
      · exact headI_le_of_le hwne hxne h.2
    · rcases hx3 with hxr | ⟨y, hyD, hyx⟩
      · exfalso
        have : invCount x = 0 := by rw [hxr]; exact inv_range _
        rcases hwx with h | h
        · omega
        · exact hk' h.1.symm
      · have hyw := DC_mem_lt hD hw.1 hw.2 hyD
        rw [key_lt_iff] at hyw
        have hinv := up_inv hyx
        have hyP : y ∈ P (n2+2) := hD.1 hyD
        have hyne : y ≠ [] := ne_nil_of_valid (mem_P.1 hyP) (by omega)
        have hk1 : invCount x = k + 1 := by
          rcases hwx with h | h
          · rcases hyw with h' | h'
            · omega
            · have := h'.1; omega
          · exact absurd h.1.symm hk'
        have hylt : y < w := by
          rcases hyw with h | h
          · omega
          · exact h.2
        have hyh : y.headI ≤ m0 := headI_le_of_le hyne hwne hylt.le
        obtain ⟨pre, a, b, post, hab, rfl, rfl⟩ := hyx
        cases pre with
        | nil =>
          simp only [List.nil_append, List.headI_cons] at hyh ⊢
          by_cases hb : b ≤ m0
          · left; right; exact ⟨hxP, hk1, hb⟩
          · right
            refine ⟨hxP, hk1, by omega, ?_⟩
            simp only [phi, List.headI_cons, List.tail_cons, List.map_cons, rl]
            rw [if_neg (by omega)]; exact hyh
        | cons c pre' =>
          simp only [List.cons_append, List.headI_cons] at hyh ⊢
          left; right; exact ⟨hxP, hk1, hyh⟩
  have hfin : (↑(A1 ∪ A2 ∪ A3) : Set Word).Finite := Finset.finite_toSet _
  have hc : Nat.card (F (n2+2) D) ≤ (A1 ∪ A2 ∪ A3).card := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub hfin
  have hu : (A1 ∪ A2 ∪ A3).card ≤ A1.card + A2.card + A3.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have c1 : A1.card ≤ (n2 + 2 - m0) * B1 := by
    refine le_trans (card_sub_split (n2+1) (fun i => i = k) (fun a => m0 ≤ a)
      (fun _ _ => True) A1 ?_) ?_
    · intro u hu; simp only [hA1, Finset.mem_filter] at hu; exact ⟨hu.1, hu.2.1, hu.2.2, trivial⟩
    · refine le_trans (Finset.sum_le_card_nsmul _ _ B1 ?_) ?_
      · intro a _
        exact le_trans (le_cnt_of (n2+1) ((k:ℤ) - a) _ (fun u hu => by
          simp only [Finset.mem_filter] at hu; exact ⟨hu.1, by omega⟩)) (h1 _)
      · rw [smul_eq_mul, card_filter_ge]
  have c2 : A2.card ≤ (m0 + 1) * B1 := by
    refine le_trans (card_sub_split (n2+1) (fun i => i = k + 1) (fun a => a ≤ m0)
      (fun _ _ => True) A2 ?_) ?_
    · intro u hu; simp only [hA2, Finset.mem_filter] at hu; exact ⟨hu.1, hu.2.1, hu.2.2, trivial⟩
    · refine le_trans (Finset.sum_le_card_nsmul _ _ B1 ?_) ?_
      · intro a _
        exact le_trans (le_cnt_of (n2+1) ((k:ℤ) + 1 - a) _ (fun u hu => by
          simp only [Finset.mem_filter] at hu; exact ⟨hu.1, by omega⟩)) (h1 _)
      · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_filter_le _ _)
  have c3 : A3.card ≤ (n2 + 1 - m0) * ((m0 + 1) * B2) := by
    refine le_trans (card_sub_split (n2+1) (fun i => i = k + 1) (fun a => m0 < a)
      (fun _ w => w.headI ≤ m0) A3 ?_) ?_
    · intro u hu; simp only [hA3, Finset.mem_filter] at hu
      exact ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2⟩
    · refine le_trans (Finset.sum_le_card_nsmul _ _ ((m0+1) * B2) ?_) ?_
      · intro a _
        refine le_trans (card_sub_split n2 (fun i => a + i = k + 1) (fun b => b ≤ m0)
          (fun _ _ => True) _ ?_) ?_
        · intro u hu; simp only [Finset.mem_filter] at hu
          exact ⟨hu.1, hu.2.1, hu.2.2, trivial⟩
        · refine le_trans (Finset.sum_le_card_nsmul _ _ B2 ?_) ?_
          · intro b _
            exact le_trans (le_cnt_of n2 ((k:ℤ) + 1 - a - b) _ (fun u hu => by
              simp only [Finset.mem_filter] at hu; exact ⟨hu.1, by omega⟩)) (h2 _)
          · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_filter_le _ _)
      · rw [smul_eq_mul, card_filter_gt]
        apply le_of_eq; congr 1; omega
  have e : (n2 + 2 - m0) * B1 + (m0 + 1) * B1 = (n2 + 3) * B1 := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

lemma lower_F (n2 K m0 : ℕ) (B1 B2 : ℕ) (hm0 : m0 ≤ n2)
    (h1 : ∀ j : ℤ, (K:ℤ) - (n2+2) ≤ j → j ≤ K + 1 → B1 ≤ cnt (n2+1) j)
    (h2 : ∀ j : ℤ, (K:ℤ) - 2*(n2+2) ≤ j → j ≤ K + 1 → B2 ≤ cnt n2 j) :
    ∃ t, (n2+2) * B1 + (n2+1-m0) * (m0 * B2) ≤ Nat.card (pending (n2+2) t) := by
  set D0 := (P (n2+2)).filter (fun y => invCount y < K ∨ (invCount y = K ∧ y.headI < m0))
    with hD0
  have hDC : DC (n2+2) D0 := by
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro x hx y hy hyx
    rw [hD0, Finset.mem_filter] at hx ⊢
    refine ⟨hy, ?_⟩
    rw [key_lt_iff] at hyx
    have hxne := ne_nil_of_valid (mem_P.1 hx.1) (by omega)
    have hyne := ne_nil_of_valid (mem_P.1 hy) (by omega)
    rcases hx.2 with h | h
    · left
      rcases hyx with h' | h'
      · omega
      · have := h'.1; omega
    · rcases hyx with h' | h'
      · left; omega
      · right; refine ⟨by have := h'.1; omega, ?_⟩
        have := headI_le_of_le hyne hxne h'.2.le; omega
  obtain ⟨t, ht⟩ := reach hDC
  refine ⟨t, ?_⟩
  rw [ht]
  set L1 := (P (n2+2)).filter (fun u => invCount u = K ∧ m0 ≤ u.headI) with hL1
  set L2 := (P (n2+2)).filter (fun u => invCount u = K + 1 ∧ u.headI < m0) with hL2
  set L3 := (P (n2+2)).filter
    (fun u => invCount u = K + 1 ∧ m0 < u.headI ∧ (phi u).headI < m0) with hL3
  have hsub : (↑(L1 ∪ L2 ∪ L3) : Set Word) ⊆ F (n2+2) D0 := by
    intro x hx
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, hL1, hL2, hL3,
      Finset.mem_filter] at hx
    have hxP : x ∈ P (n2+2) := by rcases hx with (h | h) | h <;> exact h.1
    refine ⟨hxP, ?_, ?_⟩
    · rw [hD0, Finset.mem_filter]; rintro ⟨_, h⟩
      rcases hx with (h' | h') | h' <;> rcases h with h | h
      · omega
      · have := h.1; have := h.2; omega
      · omega
      · have := h.1; omega
      · omega
      · have := h.1; omega
    · rcases hx with (h' | h') | h'
      · by_cases hid : x = List.range (n2+2)
        · exact Or.inl hid
        · obtain ⟨y, hy⟩ := exists_pred (mem_P.1 hxP) hid
          right; refine ⟨y, ?_, hy⟩
          rw [hD0, Finset.mem_filter]
          refine ⟨mem_P.2 ((up_valid hy).2 (mem_P.1 hxP)), Or.inl ?_⟩
          have := up_inv hy; have := h'.2.1; omega
      · have hid : x ≠ List.range (n2+2) := by
          rintro rfl; rw [inv_range] at h'; have := h'.2.1; omega
        obtain ⟨y, hy⟩ := exists_pred (mem_P.1 hxP) hid
        right; refine ⟨y, ?_, hy⟩
        rw [hD0, Finset.mem_filter]
        refine ⟨mem_P.2 ((up_valid hy).2 (mem_P.1 hxP)), Or.inr ⟨?_, ?_⟩⟩
        · have := up_inv hy; have := h'.2.1; omega
        · have := up_head_le hy; have := h'.2.2; omega
      · right
        obtain ⟨_, hk, hb, ha⟩ := h'
        have hlen : x.length = n2 + 2 := by
          have := (mem_P.1 hxP).length_eq; simpa using this
        have hnd := (valid_iff.1 (mem_P.1 hxP)).1
        rcases x with _ | ⟨b, _ | ⟨a, post⟩⟩
        · simp at hlen
        · simp at hlen
        · simp only [List.headI_cons, phi, List.tail_cons, List.map_cons, rl] at hb ha
          have hab : a < b := by
            split_ifs at ha with hba
            · omega
            · have : a ≠ b := by
                intro e; subst e; simp at hnd
              omega
          rw [if_neg (by omega)] at ha
          have hup : Up (a :: b :: post) (b :: a :: post) := ⟨[], a, b, post, hab, rfl, rfl⟩
          refine ⟨a :: b :: post, ?_, hup⟩
          rw [hD0, Finset.mem_filter]
          refine ⟨mem_P.2 ((up_valid hup).2 (mem_P.1 hxP)), Or.inr ⟨?_, ?_⟩⟩
          · have := up_inv hup; omega
          · simpa using ha
  have hFfin : (F (n2+2) D0).Finite := (Finset.finite_toSet _).subset (F_sub _ D0)
  have hc : (L1 ∪ L2 ∪ L3).card ≤ Nat.card (F (n2+2) D0) := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub hFfin
  have hd12 : Disjoint L1 L2 := Finset.disjoint_left.2 (fun u h1 h2 => by
    simp only [hL1, hL2, Finset.mem_filter] at h1 h2; omega)
  have hd123 : Disjoint (L1 ∪ L2) L3 := Finset.disjoint_left.2 (fun u h h3 => by
    simp only [hL1, hL2, hL3, Finset.mem_union, Finset.mem_filter] at h h3
    rcases h with h | h <;> omega)
  have hcard : (L1 ∪ L2 ∪ L3).card = L1.card + L2.card + L3.card := by
    rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have c1 : (n2 + 2 - m0) * B1 ≤ L1.card := by
    refine le_trans ?_ (card_sup_split (n2+1) (fun i => i = K) (fun a => m0 ≤ a)
      (fun _ _ => True) L1 ?_)
    · refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ B1 ?_)
      · rw [smul_eq_mul, card_filter_ge]
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_range] at ha
        refine le_trans (h1 ((K:ℤ) - a) (by omega) (by omega)) (cnt_le_of _ _ _ ?_)
        intro u hu hj
        simp only [Finset.mem_filter]; exact ⟨hu, by omega, trivial⟩
    · intro u hu h1' h2' _
      simp only [hL1, Finset.mem_filter]; exact ⟨hu, h1', h2'⟩
  have c2 : m0 * B1 ≤ L2.card := by
    refine le_trans ?_ (card_sup_split (n2+1) (fun i => i = K + 1) (fun a => a < m0)
      (fun _ _ => True) L2 ?_)
    · refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ B1 ?_)
      · rw [smul_eq_mul, card_filter_lt _ _ (by omega)]
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_range] at ha
        refine le_trans (h1 ((K:ℤ) + 1 - a) (by omega) (by omega)) (cnt_le_of _ _ _ ?_)
        intro u hu hj
        simp only [Finset.mem_filter]; exact ⟨hu, by omega, trivial⟩
    · intro u hu h1' h2' _
      simp only [hL2, Finset.mem_filter]; exact ⟨hu, h1', h2'⟩
  have c3 : (n2 + 1 - m0) * (m0 * B2) ≤ L3.card := by
    refine le_trans ?_ (card_sup_split (n2+1) (fun i => i = K + 1) (fun a => m0 < a)
      (fun _ w => w.headI < m0) L3 ?_)
    · refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ (m0 * B2) ?_)
      · rw [smul_eq_mul, card_filter_gt]; apply le_of_eq; congr 1; omega
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_range] at ha
        refine le_trans ?_ (card_sup_split n2 (fun i => a + i = K + 1) (fun b => b < m0)
          (fun _ _ => True) _ ?_)
        · refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ B2 ?_)
          · rw [smul_eq_mul, card_filter_lt _ _ (by omega)]
          · intro b hb
            simp only [Finset.mem_filter, Finset.mem_range] at hb
            refine le_trans (h2 ((K:ℤ) + 1 - a - b) (by omega) (by omega)) (cnt_le_of _ _ _ ?_)
            intro u hu hj
            simp only [Finset.mem_filter]; exact ⟨hu, by omega, trivial⟩
        · intro u hu h1' h2' _
          simp only [Finset.mem_filter]; exact ⟨hu, h1', h2'⟩
    · intro u hu h1' h2' h3'
      simp only [hL3, Finset.mem_filter]; exact ⟨hu, h1', h2', h3'⟩
  have e : (n2 + 2 - m0) * B1 + m0 * B1 = (n2 + 2) * B1 := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

end
end Mo

-- module MoG

open OMA.S_mo_289686

namespace Mo
noncomputable section
open Classical

def mid (N : ℕ) : ℕ := N * (N - 1) / 4
def AA (N : ℕ) : ℝ := g N (mid N)

lemma mid_eq (N : ℕ) : mid N = Dn N / 2 := by
  unfold mid Dn; rw [Nat.div_div_eq_div_mul]

lemma mid_q (N : ℕ) : mid N = N * (N - 1) / 4 ∧ mid (N+1) = (N * (N - 1) + 2 * N) / 4 ∧
    mid (N+2) = (N * (N - 1) + 4 * N + 2) / 4 := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold mid; congr 1
    cases N with
    | zero => simp
    | succ m => rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]; ring
  · unfold mid; congr 1
    cases N with
    | zero => simp
    | succ m => rw [show m + 1 + 2 - 1 = m + 2 by omega, show m + 1 - 1 = m by omega]; ring

lemma pg_supp (N k : ℕ) (h : Dn N < k) : g N (k:ℤ) = 0 := g_supp_big N k (by exact_mod_cast h)
lemma pg_sym (N k : ℕ) (h : k ≤ Dn N) : g N ((Dn N - k : ℕ) : ℤ) = g N k := by
  rw [Nat.cast_sub h]; exact g_symm N k
lemma pg_lc (N u i j : ℕ) :
    g N (u:ℤ) * g N ((u+i+j : ℕ):ℤ) ≤ g N ((u+i : ℕ):ℤ) * g N ((u+j:ℕ):ℤ) := by
  push_cast; exact g_SLC N u i j

lemma g_le_A (N : ℕ) (j : ℤ) : g N j ≤ AA N := by
  rcases lt_or_ge j 0 with h | h
  · rw [g_supp_neg N j h]; exact g_nonneg _ _
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have := max_mid (fun k : ℕ => g N k) (Dn N) (fun k => g_nonneg _ _) (pg_supp N) (pg_sym N)
      (pg_lc N) k
    unfold AA; rw [mid_eq]; exact this

lemma AA_nonneg (N : ℕ) : 0 ≤ AA N := g_nonneg _ _

lemma Z_nat (N : ℕ) : Z N = ∑ k ∈ Finset.range (Dn N + 1), g N k := by
  unfold Z; rw [T_nat]; simp

lemma V_nat (N : ℕ) : V N = ∑ k ∈ Finset.range (Dn N + 1), ((k:ℝ) - (Dn N : ℝ)/2)^2 * g N k := by
  unfold V; rw [T_nat]; simp [cc]

lemma AA_pos (N : ℕ) : 0 < AA N := by
  have h := Z_pos N
  rw [Z_nat] at h
  have : ∑ k ∈ Finset.range (Dn N + 1), g N k ≤ ∑ k ∈ Finset.range (Dn N + 1), AA N :=
    Finset.sum_le_sum (fun k _ => g_le_A N k)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  by_contra hc; push Not at hc
  have : ((Dn N : ℝ) + 1) * AA N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
  push_cast at *
  linarith

lemma window (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1/2) :
    ∃ N0 : ℕ, ∀ N ≥ N0, ∀ j : ℤ, (mid N : ℤ) - (3*N+6) ≤ j → j ≤ (mid N : ℤ) + (3*N+6) →
      (1 - ε) * AA N ≤ g N j := by
  refine ⟨⌈4608 / ε^3⌉₊ + 30, ?_⟩
  intro N hN j hj1 hj2
  have hε3 : 0 < ε^3 := by positivity
  have hNr : (4608:ℝ) / ε^3 + 30 ≤ N := by
    have h1 : (⌈4608 / ε^3⌉₊ : ℝ) + 30 ≤ N := by exact_mod_cast hN
    linarith [Nat.le_ceil (4608 / ε^3)]
  have hk : (4608:ℝ) ≤ ε^3 * (N - 1) := by
    have : (4608:ℝ) / ε^3 ≤ N - 1 := by linarith
    rw [div_le_iff₀ hε3] at this; linarith
  have hN30 : (30:ℝ) ≤ N := by have := div_nonneg (by norm_num : (0:ℝ) ≤ 4608) hε3.le; linarith
  have hW : 8 * ((3 * N + 7 : ℕ) : ℝ)^2 < ε^3 * Wv N := by
    unfold Wv; push_cast
    have h2 : ε^3 * ((N:ℝ) * (N - 1) * (2 * N + 5) / 72) = (ε^3 * (N - 1)) * ((N:ℝ) * (2 * N + 5) / 72) := by ring
    rw [h2]
    have h3 : 4608 * ((N:ℝ) * (2 * N + 5) / 72) ≤ (ε^3 * (N - 1)) * ((N:ℝ) * (2 * N + 5) / 72) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    nlinarith
  have hdec := decay (fun k : ℕ => g N k) (Dn N) (fun k => g_nonneg _ _) (pg_supp N) (pg_sym N)
    (pg_lc N) ε hε hε2 (3 * N + 7) (by
      have hZ := Z_pos N
      rw [← Z_nat, ← V_nat, V_eq]
      calc 8 * ((3 * N + 7 : ℕ) : ℝ)^2 * Z N = (8 * ((3 * N + 7 : ℕ) : ℝ)^2) * Z N := by ring
        _ < (ε^3 * Wv N) * Z N := mul_lt_mul_of_pos_right hW hZ
        _ = ε^3 * (Z N * Wv N) := by ring)
  have hmid : mid N = Dn N / 2 := mid_eq N
  have hNn : 30 ≤ N := by exact_mod_cast hN30
  have hbig : 4 * (3 * N + 6) + 3 ≤ N * (N - 1) := by
    have : 30 * (N - 1) ≤ N * (N - 1) := Nat.mul_le_mul_right _ hNn
    omega
  have hmbig : 3 * N + 6 ≤ mid N := by
    unfold mid; generalize N * (N - 1) = q at hbig; omega
  have hD2 : 2 * (Dn N / 2) ≤ Dn N ∧ Dn N ≤ 2 * (Dn N / 2) + 1 := by omega
  unfold AA
  rw [hmid] at hj1 hj2 hmbig ⊢
  rcases le_or_gt ((Dn N / 2 : ℕ) : ℤ) j with h | h
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, j = ((Dn N / 2 + t : ℕ) : ℤ) := ⟨(j - (Dn N / 2 : ℕ)).toNat, by omega⟩
    rw [ht]; exact hdec t (by omega)
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, j = (k : ℤ) := ⟨j.toNat, by omega⟩
    have hkD : k ≤ Dn N := by omega
    rw [hk, ← pg_sym N k hkD]
    have e : Dn N - k = Dn N / 2 + (Dn N - k - Dn N / 2) := by omega
    rw [e]; exact hdec _ (by omega)

lemma AA_succ_le (N : ℕ) : AA (N+1) ≤ (N+1) * AA N := by
  unfold AA; rw [g_succ]
  calc ∑ a ∈ Finset.range (N+1), g N ((mid (N+1) : ℤ) - a)
      ≤ ∑ a ∈ Finset.range (N+1), AA N := Finset.sum_le_sum (fun a _ => g_le_A N _)
    _ = (N+1) * AA N := by simp

lemma AA_succ2_le (N : ℕ) : AA (N+2) ≤ (N+2) * (N+1) * AA N := by
  unfold AA; rw [g_succ]
  calc ∑ a ∈ Finset.range (N+1+1), g (N+1) ((mid (N+2) : ℤ) - a)
      = ∑ a ∈ Finset.range (N+2), ∑ b ∈ Finset.range (N+1), g N ((mid (N+2) : ℤ) - a - b) := by
        apply Finset.sum_congr rfl; intro a _; rw [g_succ]
    _ ≤ ∑ a ∈ Finset.range (N+2), ∑ b ∈ Finset.range (N+1), AA N :=
        Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => g_le_A N _))
    _ = (N+2) * (N+1) * AA N := by simp; ring

lemma AA_succ_ge (N : ℕ) (ε : ℝ)
    (hw : ∀ j : ℤ, (mid N : ℤ) - (3*N+6) ≤ j → j ≤ (mid N : ℤ) + (3*N+6) → (1 - ε) * AA N ≤ g N j) :
    (1 - ε) * ((N+1) * AA N) ≤ AA (N+1) := by
  obtain ⟨e0, e1, _⟩ := mid_q N
  unfold AA; rw [g_succ]
  calc (1 - ε) * ((N+1) * g N (mid N : ℤ)) = ∑ a ∈ Finset.range (N+1), (1 - ε) * AA N := by
        simp [AA]; ring
    _ ≤ ∑ a ∈ Finset.range (N+1), g N ((mid (N+1) : ℤ) - a) := by
        apply Finset.sum_le_sum; intro a ha
        rw [Finset.mem_range] at ha
        apply hw
        · rw [e0, e1]; generalize N * (N - 1) = q; omega
        · rw [e0, e1]; generalize N * (N - 1) = q; omega

lemma AA_succ2_ge (N : ℕ) (ε : ℝ)
    (hw : ∀ j : ℤ, (mid N : ℤ) - (3*N+6) ≤ j → j ≤ (mid N : ℤ) + (3*N+6) → (1 - ε) * AA N ≤ g N j) :
    (1 - ε) * ((N+2) * (N+1) * AA N) ≤ AA (N+2) := by
  obtain ⟨e0, _, e2⟩ := mid_q N
  unfold AA; rw [g_succ]
  calc (1 - ε) * ((N+2) * (N+1) * g N (mid N : ℤ))
      = ∑ a ∈ Finset.range (N+2), ∑ b ∈ Finset.range (N+1), (1 - ε) * AA N := by
        simp [AA]; ring
    _ ≤ ∑ a ∈ Finset.range (N+2), ∑ b ∈ Finset.range (N+1), g N ((mid (N+2) : ℤ) - a - b) := by
        apply Finset.sum_le_sum; intro a ha; apply Finset.sum_le_sum; intro b hb
        rw [Finset.mem_range] at ha hb
        apply hw
        · rw [e0, e2]; generalize N * (N - 1) = q; omega
        · rw [e0, e2]; generalize N * (N - 1) = q; omega
    _ = ∑ a ∈ Finset.range (N+1+1), g (N+1) ((mid (N+2) : ℤ) - a) := by
        apply Finset.sum_congr rfl; intro a _; rw [g_succ]

lemma middleSize_eq (n : ℕ) : (middleSize n : ℝ) = AA n := by
  have h1 : level n (n*(n-1)/4) = ↑((P n).filter (fun w => (invCount w : ℤ) = (mid n : ℤ))) := by
    ext w
    simp only [level, Set.mem_ofPred_eq, Finset.coe_filter, mem_P, Nat.cast_inj, mid]
  unfold middleSize AA g cnt
  rw [h1, Nat.card_coe_set_eq, Set.ncard_coe_finset]

lemma card_pending_le (N t : ℕ) :
    (Nat.card (pending (N+2) t) : ℝ) ≤ (N+3) * AA (N+1) + ((N:ℝ)+2)^2/4 * AA N := by
  obtain ⟨D, hD, _, hp⟩ := pending_inv (N+2) t
  have h1 : ∀ j, cnt (N+1) j ≤ cnt (N+1) (mid (N+1)) := fun j => by
    have := g_le_A (N+1) j; unfold AA g at this; exact_mod_cast this
  have h2 : ∀ j, cnt N j ≤ cnt N (mid N) := fun j => by
    have := g_le_A N j; unfold AA g at this; exact_mod_cast this
  obtain ⟨m0, hm0, hc⟩ := upper_F N _ _ h1 h2 D hD
  rw [hp]
  have hc' : (Nat.card (F (N+2) D) : ℝ) ≤
      (N+3) * AA (N+1) + ((N+1-m0 : ℕ) : ℝ) * ((m0+1) * AA N) := by
    have := (Nat.cast_le (α := ℝ)).2 hc
    push_cast at this
    unfold AA g; exact this
  have hq : ((N+1-m0 : ℕ) : ℝ) * (m0+1) ≤ ((N:ℝ)+2)^2/4 := by
    rw [Nat.cast_sub (by omega)]; push_cast
    nlinarith [sq_nonneg ((N:ℝ) + 1 - m0 - (m0 + 1))]
  have hA := AA_nonneg N
  have := mul_le_mul_of_nonneg_right hq hA
  nlinarith

lemma maxSpace_le (N : ℕ) :
    BddAbove (Set.range fun t => Nat.card (pending (N+2) t)) ∧
    (maxSpace (N+2) : ℝ) ≤ (N+3) * AA (N+1) + ((N:ℝ)+2)^2/4 * AA N := by
  set U := (N+3) * AA (N+1) + ((N:ℝ)+2)^2/4 * AA N
  have hU0 : 0 ≤ U := by have := AA_nonneg N; have := AA_nonneg (N+1); positivity
  have hb : ∀ t, Nat.card (pending (N+2) t) ≤ ⌊U⌋₊ := fun t => Nat.le_floor (card_pending_le N t)
  have hbdd : BddAbove (Set.range fun t => Nat.card (pending (N+2) t)) := by
    refine ⟨⌊U⌋₊, ?_⟩; rintro x ⟨t, rfl⟩; exact hb t
  refine ⟨hbdd, ?_⟩
  have : maxSpace (N+2) ≤ ⌊U⌋₊ := by
    unfold maxSpace
    apply csSup_le (Set.range_nonempty _)
    rintro x ⟨t, rfl⟩; exact hb t
  calc (maxSpace (N+2) : ℝ) ≤ (⌊U⌋₊ : ℝ) := by exact_mod_cast this
    _ ≤ U := Nat.floor_le hU0

lemma maxSpace_ge (N : ℕ) (ε : ℝ) (m0 : ℕ) (hm0 : m0 ≤ N)
    (hw1 : ∀ j : ℤ, (mid (N+2) : ℤ) - (N+2) ≤ j → j ≤ mid (N+2) + 1 →
      (1-ε) * AA (N+1) ≤ g (N+1) j)
    (hw2 : ∀ j : ℤ, (mid (N+2) : ℤ) - 2*(N+2) ≤ j → j ≤ mid (N+2) + 1 →
      (1-ε) * AA N ≤ g N j) :
    (N+2) * ((1-ε) * AA (N+1)) + ((N+1-m0 : ℕ) : ℝ) * (m0 * ((1-ε) * AA N))
      ≤ maxSpace (N+2) := by
  set B1 := ⌈(1-ε) * AA (N+1)⌉₊
  set B2 := ⌈(1-ε) * AA N⌉₊
  have h1 : ∀ j : ℤ, (mid (N+2) : ℤ) - (N+2) ≤ j → j ≤ mid (N+2) + 1 → B1 ≤ cnt (N+1) j :=
    fun j a b => Nat.ceil_le.2 (hw1 j a b)
  have h2 : ∀ j : ℤ, (mid (N+2) : ℤ) - 2*(N+2) ≤ j → j ≤ mid (N+2) + 1 → B2 ≤ cnt N j :=
    fun j a b => Nat.ceil_le.2 (hw2 j a b)
  obtain ⟨t, ht⟩ := lower_F N (mid (N+2)) m0 B1 B2 hm0 h1 h2
  have hle : Nat.card (pending (N+2) t) ≤ maxSpace (N+2) := le_csSup (maxSpace_le N).1 ⟨t, rfl⟩
  have h3 : ((N+2) * B1 + (N+1-m0) * (m0 * B2) : ℕ) ≤ (maxSpace (N+2) : ℝ) := by
    exact_mod_cast ht.trans hle
  push_cast at h3
  have hB1 : (1-ε) * AA (N+1) ≤ (B1 : ℝ) := Nat.le_ceil _
  have hB2 : (1-ε) * AA N ≤ (B2 : ℝ) := Nat.le_ceil _
  have hx : (0:ℝ) ≤ ((N+1-m0 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm : (0:ℝ) ≤ (m0:ℝ) := Nat.cast_nonneg _
  have e1 := mul_le_mul_of_nonneg_left hB1 (by positivity : (0:ℝ) ≤ (N:ℝ) + 2)
  have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB2 hm) hx
  rw [Nat.cast_sub (by omega)] at e2 hx h3 ⊢
  push_cast at e2 h3 ⊢
  linarith

end
end Mo

-- module MoFin

open OMA.S_mo_289686 Filter Topology

namespace Mo
noncomputable section

lemma mid_rel1 (N : ℕ) : mid (N+2) = ((N+1)*N + 2*(N+1))/4 ∧ mid (N+1) = (N+1)*N/4 := by
  constructor
  · unfold mid; congr 1; rw [show N + 2 - 1 = N + 1 by omega]; ring
  · unfold mid; rw [show N + 1 - 1 = N by omega]

lemma mid_rel2 (N : ℕ) : mid (N+2) = (N*(N-1) + 4*N + 2)/4 ∧ mid N = N*(N-1)/4 :=
  ⟨(mid_q N).2.2, rfl⟩

theorem main' : Tendsto (fun n : ℕ => (maxSpace n : ℝ)/(middleSize n : ℝ)) atTop (𝓝 (5/4 : ℝ)) := by
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set d := 5/4 - a' with hd
    have hd0 : 0 < d := by linarith
    set ε := min (1/2) (d/4) with hε
    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε2 : ε ≤ 1/2 := min_le_left _ _
    have hεd : ε ≤ d/4 := min_le_right _ _
    obtain ⟨N0, hN0⟩ := window ε hε0 hε2
    rw [Filter.eventually_atTop]
    refine ⟨N0 + ⌈1/d⌉₊ + 3, fun n hn => ?_⟩
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
    have hNd : (1:ℝ)/d ≤ N := by
      have h1 : ((N0 + ⌈1/d⌉₊ + 3 : ℕ) : ℝ) ≤ N + 2 := by exact_mod_cast hn
      push_cast at h1
      have := Nat.le_ceil (1/d)
      have : (0:ℝ) ≤ N0 := Nat.cast_nonneg _
      linarith
    have hdN : 1 ≤ d * N := by rw [div_le_iff₀ hd0] at hNd; linarith
    have hN1 : 1 ≤ N := by
      by_contra hc; push Not at hc
      have : (N:ℝ) < 1 := by exact_mod_cast hc
      nlinarith
    set m0 := (N+1)/2 with hm0
    have hw1 : ∀ j : ℤ, (mid (N+2) : ℤ) - (N+2) ≤ j → j ≤ mid (N+2) + 1 →
        (1-ε) * AA (N+1) ≤ g (N+1) j := by
      intro j h1 h2
      obtain ⟨e1, e0⟩ := mid_rel1 N
      apply hN0 (N+1) (by omega) j
      · rw [e1] at h1; rw [e0]; generalize (N+1)*N = q at h1 ⊢; push_cast; omega
      · rw [e1] at h2; rw [e0]; generalize (N+1)*N = q at h2 ⊢; push_cast; omega
    have hw2 : ∀ j : ℤ, (mid (N+2) : ℤ) - 2*(N+2) ≤ j → j ≤ mid (N+2) + 1 →
        (1-ε) * AA N ≤ g N j := by
      intro j h1 h2
      obtain ⟨e2, e0⟩ := mid_rel2 N
      apply hN0 N (by omega) j
      · rw [e2] at h1; rw [e0]; generalize N*(N-1) = q at h1 ⊢; omega
      · rw [e2] at h2; rw [e0]; generalize N*(N-1) = q at h2 ⊢; omega
    have hge := maxSpace_ge N ε m0 (by omega) hw1 hw2
    have ha := AA_pos (N+2)
    have hb := AA_nonneg (N+1)
    have hc := AA_nonneg N
    have hab : AA (N+2) ≤ (N+2) * AA (N+1) := by
      have := AA_succ_le (N+1); push_cast at this; linarith
    have hac : AA (N+2) ≤ (N+2) * (N+1) * AA N := AA_succ2_le N
    have hxm : (N:ℝ) * (N+2) ≤ 4 * (((N+1-m0 : ℕ) : ℝ) * m0) := by
      rw [Nat.cast_sub (by omega)]; push_cast
      rcases Nat.even_or_odd (N+1) with ⟨r, hr⟩ | ⟨r, hr⟩
      · have : m0 = r := by omega
        have hr' : (N:ℝ) + 1 = r + r := by exact_mod_cast hr
        rw [this]; nlinarith
      · have : m0 = r := by omega
        have hr' : (N:ℝ) + 1 = 2 * r + 1 := by exact_mod_cast hr
        rw [this]; nlinarith
    rw [middleSize_eq, lt_div_iff₀ ha]
    have hlow : (1-ε) * (5 * N + 4) * AA (N+2) ≤ 4 * (N+1) * maxSpace (N+2) := by
      have hε1 : 0 ≤ 1 - ε := by linarith
      have k1 : (1-ε) * (4 * (N+1) * AA (N+2)) ≤ (1-ε) * (4 * (N+1) * ((N+2) * AA (N+1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab (by positivity)) hε1
      have k2 : (1-ε) * (N * AA (N+2)) ≤
          (1-ε) * (4 * (N+1) * (((N+1-m0 : ℕ) : ℝ) * (m0 * AA N))) := by
        apply mul_le_mul_of_nonneg_left _ hε1
        have := mul_le_mul_of_nonneg_left hac (Nat.cast_nonneg N : (0:ℝ) ≤ N)
        have h5 := mul_le_mul_of_nonneg_right hxm (by positivity : (0:ℝ) ≤ (N+1) * AA N)
        nlinarith
      nlinarith
    have hcoef : 5 * N + 5 - 4 * d * (N+1) < (1-ε) * (5 * N + 4) := by
      have := mul_le_mul_of_nonneg_right hεd (by positivity : (0:ℝ) ≤ 5 * N + 4)
      nlinarith
    have hfin : 4 * (N+1) * (a' * AA (N+2)) < 4 * (N+1) * maxSpace (N+2) := by
      have := mul_lt_mul_of_pos_right hcoef ha
      have e : 4 * (N+1) * (a' * AA (N+2)) = (5 * N + 5 - 4 * d * (N+1)) * AA (N+2) := by
        rw [hd]; ring
      push_cast
      linarith
    have h4 : (0:ℝ) < 4 * (N+1) := by positivity
    push_cast at hfin
    exact lt_of_mul_lt_mul_left hfin h4.le
  · intro b' hb'
    set d := b' - 5/4 with hd
    have hd0 : 0 < d := by linarith
    set ε := min (1/8) (d/8) with hε
    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε8 : ε ≤ 1/8 := min_le_left _ _
    have hεd : ε ≤ d/8 := min_le_right _ _
    obtain ⟨N0, hN0⟩ := window ε hε0 (by linarith)
    rw [Filter.eventually_atTop]
    refine ⟨N0 + ⌈2/d⌉₊ + 3, fun n hn => ?_⟩
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
    have hNd : (2:ℝ)/d ≤ N := by
      have h1 : ((N0 + ⌈2/d⌉₊ + 3 : ℕ) : ℝ) ≤ N + 2 := by exact_mod_cast hn
      push_cast at h1
      have := Nat.le_ceil (2/d)
      have : (0:ℝ) ≤ N0 := Nat.cast_nonneg _
      linarith
    have hdN : 2 ≤ d * N := by rw [div_le_iff₀ hd0] at hNd; linarith
    have hN1 : 1 ≤ N := by
      by_contra hc; push Not at hc
      have : (N:ℝ) < 1 := by exact_mod_cast hc
      nlinarith
    have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN1
    have hX : (1-ε) * ((N+2) * AA (N+1)) ≤ AA (N+2) := by
      have := AA_succ_ge (N+1) ε (hN0 (N+1) (by omega)); push_cast at this
      linarith
    have hY : (1-ε) * ((N+2) * (N+1) * AA N) ≤ AA (N+2) := AA_succ2_ge N ε (hN0 N (by omega))
    have hup := (maxSpace_le N).2
    have ha := AA_pos (N+2)
    have hb := AA_nonneg (N+1)
    have hc := AA_nonneg N
    have hε1 : 0 < 1 - ε := by linarith
    rw [middleSize_eq, div_lt_iff₀ ha]
    have hkey : N * (1-ε) * maxSpace (N+2) ≤ 5/4 * (N+1) * AA (N+2) := by
      have k0 : N * (1-ε) * maxSpace (N+2) ≤
          N * (1-ε) * ((N+3) * AA (N+1) + ((N:ℝ)+2)^2/4 * AA N) :=
        mul_le_mul_of_nonneg_left hup (by positivity)
      have hb' : 0 ≤ (1-ε) * AA (N+1) := mul_nonneg hε1.le hb
      have hc' : 0 ≤ (1-ε) * AA N := mul_nonneg hε1.le hc
      have k1 : N * ((1-ε) * AA (N+1)) ≤ (N+2) * ((1-ε) * AA (N+1)) :=
        mul_le_mul_of_nonneg_right (by linarith) hb'
      have k2 : N * ((N+2) * ((1-ε) * AA N)) ≤ (N+1) * ((N+2) * ((1-ε) * AA N)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have k3 : N * ((1 - ε) * ((N + 2) * AA (N + 1))) ≤ N * AA (N+2) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
      have k4 : N * ((1 - ε) * ((N + 2) * (N + 1) * AA N)) ≤ N * AA (N+2) :=
        mul_le_mul_of_nonneg_left hY (by positivity)
      nlinarith
    have hcoef : 5/4 * ((N:ℝ)+1) < N * ((1-ε) * b') := by
      have e1 := mul_le_mul_of_nonneg_right hεd (by positivity : (0:ℝ) ≤ N * b')
      have e2 : b' = 5/4 + d := by rw [hd]; ring
      rw [e2] at e1 ⊢
      nlinarith
    have hfin : N * (1-ε) * maxSpace (N+2) < N * (1-ε) * (b' * AA (N+2)) := by
      have := mul_lt_mul_of_pos_right hcoef ha
      nlinarith
    have h4 : (0:ℝ) < N * (1-ε) := by positivity
    exact lt_of_mul_lt_mul_left hfin h4.le

end
end Mo

theorem OMA.solution : type_of% @OMA.S_mo_289686.main := Mo.main'
