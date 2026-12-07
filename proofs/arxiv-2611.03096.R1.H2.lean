import OMAReductions.R_arxiv_2611_03096_R1
import Mathlib

namespace Blanc
open OMA.S_arxiv_2611_03096 OMA.R_arxiv_2611_03096_R1

abbrev Event (word : List Crossing) := Fin word.length
abbrev Edge (n : ℕ) (word : List Crossing) := Fin n × Event word × Event word
abbrev Face (n : ℕ) (word : List Crossing) := Fin (n-1) × Event word × Event word

def label (n : ℕ) (word : List Crossing) (t s : ℕ) : ℕ :=
  ((word.take t).foldl reverseBlock (List.range n)).getD s 0

def hit (word : List Crossing) (j : Event word) (s : ℕ) : Prop :=
  (word.get j).startSlot ≤ s ∧ s < (word.get j).startSlot + (word.get j).width

def slot (word : List Crossing) (upper : Bool) (j : Event word) : ℕ :=
  (word.get j).startSlot + (if upper then 0 else 1)

def Seg {n : ℕ} {word : List Crossing} (e : Edge n word) : Prop :=
  e.2.1 < e.2.2 ∧ hit word e.2.1 e.1 ∧ hit word e.2.2 e.1 ∧
    ∀ k, e.2.1 < k → k < e.2.2 → ¬hit word k e.1

def Borders {n : ℕ} {word : List Crossing} (e : Edge n word) (g : ℕ) (f l : Event word) : Prop :=
  (e.1.val = g ∨ e.1.val = g + 1) ∧ f ≤ e.2.1 ∧ e.2.2 ≤ l

/-- The chosen side of a wire at a crossing. The other wire occupies the segment.
At its first endpoint the reference wire is in the selected slot before the swap,
and at its last endpoint the reference wire is in that slot after the swap. -/
def Ray {n : ℕ} {word : List Crossing} (L : Fin n) (upper : Bool) (j : Event word)
    (e : Edge n word) : Prop :=
  Seg e ∧ e.1.val = slot word upper j ∧
    ((j = e.2.1 ∧ label n word j.val e.1.val = L.val) ∨
     (j = e.2.2 ∧ label n word (j.val + 1) e.1.val = L.val))

def TriRay {n : ℕ} {word : List Crossing} (L : Fin n) (upper : Bool)
    (g : ℕ) (f l j : Event word) : Prop :=
  ∃ e, Ray L upper j e ∧ Borders e g f l

end Blanc
/-! ### The unique crossing of each pair of wires -/

namespace Blanc

open OMA.S_arxiv_2611_03096 OMA.R_arxiv_2611_03096_R1
open scoped Classical


def ord (n : ℕ) (word : List Crossing) (t : ℕ) :=
  (word.take t).foldl reverseBlock (List.range n)

def pos (n : ℕ) (word : List Crossing) (t : ℕ) (u : Fin n) :=
  (ord n word t).idxOf u.val

variable {n : ℕ} {word : List Crossing}

theorem pos_lt (t : ℕ) (u : Fin n) : pos n word t u < n := by
  have hp := foldl_reverseBlock_perm n (word.take t)
  have hmem := hp.mem_iff.mpr (List.mem_range.mpr u.isLt)
  simpa only [pos, ord, foldl_reverseBlock_length] using List.idxOf_lt_length_of_mem hmem

theorem ord_pos (t : ℕ) (u : Fin n) : (ord n word t).getD (pos n word t u) 0 = u.val := by
  have h : pos n word t u < (ord n word t).length := by
    simpa only [ord, foldl_reverseBlock_length] using pos_lt (word := word) t u
  rw [← List.getElem_eq_getD (h := h)]
  exact List.getElem_idxOf h

theorem pos_inj (t : ℕ) : Function.Injective (pos n word t) := by
  intro u v h
  apply Fin.ext
  rw [← ord_pos (word := word) t u, h, ord_pos]

theorem pos_of_val (t : ℕ) {u : Fin n} {s : ℕ} (hs : s < n)
    (h : (ord n word t).getD s 0 = u.val) : pos n word t u = s := by
  have hlen : s < (ord n word t).length := by simpa [ord, foldl_reverseBlock_length] using hs
  have hnd : (ord n word t).Nodup :=
    (foldl_reverseBlock_perm n (word.take t)).nodup_iff.mpr List.nodup_range
  rw [pos, ← h, ← List.getElem_eq_getD (h := hlen)]
  exact hnd.idxOf_getElem s hlen

theorem pos_surj (t : ℕ) {s : ℕ} (hs : s < n) : ∃ u : Fin n, pos n word t u = s := by
  have hlen : s < (ord n word t).length := by simpa [ord, foldl_reverseBlock_length] using hs
  have hm := (foldl_reverseBlock_perm n (word.take t)).mem_iff.mp
    (List.getElem_mem (l := ord n word t) (n := s) hlen)
  refine ⟨⟨_, List.mem_range.mp hm⟩, pos_of_val t hs ?_⟩
  exact (List.getElem_eq_getD 0).symm

theorem pos_zero (u : Fin n) : pos n word 0 u = u.val := by
  apply pos_of_val _ u.isLt
  simp [ord, List.getD_eq_getElem?_getD]

theorem pos_end (hC : Complete n word) (u : Fin n) :
    pos n word word.length u = n - 1 - u.val := by
  have hu := u.isLt
  apply pos_of_val _ (by omega)
  rw [ord, List.take_length, hC.2, List.getD_eq_getElem?_getD,
    List.getElem?_reverse (by simp; omega), List.length_range,
    List.getElem?_range (by omega)]
  simp only [Option.getD_some]
  omega

theorem pos_step (hC : Complete n word) (hw : ∀ j : Fin word.length, (word.get j).width = 2)
    (j : Fin word.length) (u : Fin n) :
    pos n word (j.val + 1) u =
      if pos n word j.val u = (word.get j).startSlot then (word.get j).startSlot + 1
      else if pos n word j.val u = (word.get j).startSlot + 1 then (word.get j).startSlot
      else pos n word j.val u := by
  have hb := (hC.1 j).2.1
  have hwj := hw j
  have hp := pos_lt (word := word) j.val u
  have hv := ord_pos (word := word) j.val u
  unfold ord at hv
  apply pos_of_val _ (by split_ifs <;> omega)
  rw [ord, foldl_take_succ n word j, reverseBlock_getD _ _ (foldl_reverseBlock_length n _) hb
    (by split_ifs <;> omega)]
  split_ifs <;> first | exact hv | (convert hv using 2 <;> omega)

theorem ascending (hC : Complete n word) {j : Fin word.length} {u v : Fin n}
    (hu : hit word j (pos n word j.val u)) (hv : hit word j (pos n word j.val v))
    (h : pos n word j.val u < pos n word j.val v) : u < v := by
  have hp := (hC.1 j).2.2 _ _ hu.1 h hv.2
  change (ord n word j.val).getD _ 0 < (ord n word j.val).getD _ 0 at hp
  change u.val < v.val
  simpa only [ord_pos] using hp


theorem label_pos (t : ℕ) (u : Fin n) : label n word t (pos n word t u) = u.val :=
  ord_pos t u

theorem label_iff_pos (t : ℕ) {u : Fin n} {s : ℕ} (hs : s < n) :
    label n word t s = u.val ↔ pos n word t u = s := by
  exact ⟨pos_of_val t hs, fun e => e ▸ label_pos t u⟩

theorem ordered_step (hC : Complete n word) (hw : ∀ j : Fin word.length, (word.get j).width = 2)
    (j : Fin word.length) {u v : Fin n} (huv : u < v) :
    (pos n word (j.val + 1) v < pos n word (j.val + 1) u ↔
      pos n word j.val v < pos n word j.val u ∨
      (hit word j (pos n word j.val u) ∧ hit word j (pos n word j.val v))) := by
  have hd := (pos_inj (word := word) j.val).ne (ne_of_lt huv)
  have ha : ¬ (hit word j (pos n word j.val v) ∧ hit word j (pos n word j.val u) ∧
      pos n word j.val v < pos n word j.val u) :=
    fun ⟨hv, hu, h⟩ => (not_lt_of_ge huv.le) (ascending hC hv hu h)
  rw [pos_step hC hw j v, pos_step hC hw j u]
  simp only [hit, hw] at ha ⊢
  split_ifs <;> omega

theorem inverted_mono (hC : Complete n word) (hw : ∀ j : Fin word.length, (word.get j).width = 2)
    {u v : Fin n} (huv : u < v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ word.length)
    (ha : pos n word a v < pos n word a u) : pos n word b v < pos n word b u := by
  induction b with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hab; exact ha
  | succ b ih =>
    rcases eq_or_lt_of_le hab with e|e
    · simpa [← e] using ha
    · exact (ordered_step hC hw ⟨b, by omega⟩ huv).2 (Or.inl (ih (by omega) (by omega)))

theorem cross_exists_lt (hC : Complete n word) (hw : ∀ j : Fin word.length, (word.get j).width = 2)
    {u v : Fin n} (huv : u < v) :
    ∃ j : Fin word.length, hit word j (pos n word j.val u) ∧ hit word j (pos n word j.val v) := by
  by_contra hex
  have inv : ∀ t ≤ word.length, ¬ (pos n word t v < pos n word t u) := by
    intro t ht
    induction t with
    | zero => simpa [pos_zero] using not_lt_of_ge huv.le
    | succ t ih =>
      intro h
      rcases (ordered_step hC hw ⟨t, by omega⟩ huv).1 h with hp|hc
      · exact ih (by omega) hp
      · exact hex ⟨_, hc⟩
  have hend := inv _ (Nat.le_refl _)
  rw [pos_end hC, pos_end hC] at hend
  have hval : u.val < v.val := huv
  have := v.isLt
  omega

theorem cross_exists (hC : Complete n word) (hw : ∀ j : Fin word.length, (word.get j).width = 2)
    {u v : Fin n} (hne : u ≠ v) :
    ∃ j : Fin word.length, hit word j (pos n word j.val u) ∧ hit word j (pos n word j.val v) := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact cross_exists_lt hC hw h
  · obtain ⟨j, hv, hu⟩ := cross_exists_lt hC hw h
    exact ⟨j, hu, hv⟩

theorem order_at_cross_lt (hC : Complete n word) (hw : ∀ j : Fin word.length, (word.get j).width = 2)
    {u v : Fin n} (huv : u < v) (j : Fin word.length)
    (hu : hit word j (pos n word j.val u)) (hv : hit word j (pos n word j.val v))
    (t : ℕ) (ht : t ≤ word.length) :
    (pos n word t v < pos n word t u ↔ j.val < t) := by
  constructor
  · intro hinv
    by_contra! h
    have ho := inverted_mono hC hw huv h j.isLt.le hinv
    exact huv.not_gt (ascending hC hv hu ho)
  · intro hj
    exact inverted_mono hC hw huv (by omega : j.val+1 ≤ t) ht
      ((ordered_step hC hw j huv).2 (Or.inr ⟨hu,hv⟩))

theorem order_at_cross (hC : Complete n word) (hw : ∀ j : Fin word.length, (word.get j).width = 2)
    {u v : Fin n} (hne : u ≠ v) (j : Fin word.length)
    (hu : hit word j (pos n word j.val u)) (hv : hit word j (pos n word j.val v))
    (t : ℕ) (ht : t ≤ word.length) :
    (pos n word t u < pos n word t v ↔ if t ≤ j.val then u < v else v < u) := by
  have hne' := (pos_inj (word := word) t).ne hne
  rcases lt_or_gt_of_ne hne with h|h
  · have ho := order_at_cross_lt hC hw h j hu hv t ht
    by_cases he : t ≤ j.val
    · rw [if_pos he]
      have hni : ¬ pos n word t v < pos n word t u := fun hh => (not_lt.mpr he) (ho.mp hh)
      exact iff_of_true (by omega) h
    · rw [if_neg he]
      exact iff_of_false (not_lt_of_gt (ho.mpr (lt_of_not_ge he))) h.not_gt
  · have ho := order_at_cross_lt hC hw h j hv hu t ht
    by_cases he : t ≤ j.val
    · rw [if_pos he]
      exact iff_of_false (fun hh => (not_lt.mpr he) (ho.mp hh)) h.not_gt
    · rw [if_neg he]
      exact iff_of_true (ho.mpr (lt_of_not_ge he)) h


theorem cross_unique (hC : Complete n word) (hw : ∀ j : Fin word.length, (word.get j).width = 2)
    {u v : Fin n} (hne : u ≠ v) {i j : Fin word.length}
    (hiu : hit word i (pos n word i.val u)) (hiv : hit word i (pos n word i.val v))
    (hju : hit word j (pos n word j.val u)) (hjv : hit word j (pos n word j.val v)) :
    i = j := by
  have aux {a b : Fin n} (hab : a < b)
      (hia : hit word i (pos n word i.val a)) (hib : hit word i (pos n word i.val b))
      (hja : hit word j (pos n word j.val a)) (hjb : hit word j (pos n word j.val b)) : i = j := by
    have hi := order_at_cross_lt hC hw hab i hia hib j.val j.isLt.le
    have hj := order_at_cross_lt hC hw hab j hja hjb j.val j.isLt.le
    have hi' := order_at_cross_lt hC hw hab i hia hib i.val i.isLt.le
    have hj' := order_at_cross_lt hC hw hab j hja hjb i.val i.isLt.le
    apply Fin.ext
    omega
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux h hiu hiv hju hjv
  · exact aux h hiv hiu hjv hju

theorem partner (hC : Complete n word) (hw : ∀ j : Fin word.length, (word.get j).width = 2)
    (j : Fin word.length) {u : Fin n} (hu : hit word j (pos n word j.val u)) :
    ∃ v : Fin n, v ≠ u ∧ hit word j (pos n word j.val v) := by
  have hb := (hC.1 j).2.1
  have hwj := hw j
  unfold hit at hu
  let p := if pos n word j.val u = (word.get j).startSlot then (word.get j).startSlot+1
    else (word.get j).startSlot
  obtain ⟨v, hv⟩ := pos_surj (n := n) (word := word) j.val (s := p) (by dsimp only [p]; split <;> omega)
  refine ⟨v, ?_, ?_⟩
  · rintro rfl
    dsimp only [p] at hv
    split at hv <;> omega
  · rw [hit, hv]
    dsimp only [p]
    split <;> omega

theorem partner_unique (hw : ∀ j : Fin word.length, (word.get j).width = 2)
    (j : Fin word.length) {u v w : Fin n} (hv : v ≠ u) (hw' : w ≠ u)
    (hu : hit word j (pos n word j.val u)) (hvh : hit word j (pos n word j.val v))
    (hwh : hit word j (pos n word j.val w)) : v = w := by
  have hinj := pos_inj (word := word) (n := n) j.val
  have hvne := hinj.ne hv
  have hwne := hinj.ne hw'
  apply hinj
  unfold hit at *
  have := hw j
  omega

theorem card_hit (hC : Complete n word) (hw : ∀ j : Fin word.length, (word.get j).width = 2)
    (u : Fin n) : (Finset.univ.filter (fun j : Fin word.length =>
      hit word j (pos n word j.val u))).card = n-1 := by
  classical
  let S := (Finset.univ : Finset (Fin n)).erase u
  let J := Finset.univ.filter (fun j : Fin word.length => hit word j (pos n word j.val u))
  have hex (v : Fin n) (hv : v ∈ S) := cross_exists hC hw (Finset.ne_of_mem_erase hv : v ≠ u)
  let f (v : Fin n) (hv : v ∈ S) := Classical.choose (hex v hv)
  have fs (v : Fin n) (hv : v ∈ S) :
      hit word (f v hv) (pos n word (f v hv).val v) ∧ hit word (f v hv) (pos n word (f v hv).val u) :=
    Classical.choose_spec (hex v hv)
  have heq : S.card = J.card := by
    apply Finset.card_bij f
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (fs v hv).2⟩
    · intro v hv w hwm eq
      have hwf := (fs w hwm).1
      rw [← eq] at hwf
      exact partner_unique hw _ (Finset.ne_of_mem_erase hv) (Finset.ne_of_mem_erase hwm)
        (fs v hv).2 (fs v hv).1 hwf
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      obtain ⟨v, hv, hvj⟩ := partner hC hw j hj'
      have hm : v ∈ S := Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩
      exact ⟨v, hm, cross_unique hC hw hv (fs v hm).1 (fs v hm).2 hvj hj'⟩
  have hSc : S.card = n - 1 := by simp [S]
  exact heq.symm.trans hSc

theorem odd_hit (hn : Even n) (hC : Complete n word) (hw : ∀ j : Fin word.length, (word.get j).width = 2)
    (u : Fin n) : Odd (Finset.univ.filter (fun j : Fin word.length =>
      hit word j (pos n word j.val u))).card := by
  rw [card_hit hC hw]
  obtain ⟨q, hq⟩ := hn
  have := u.isLt
  exact ⟨q-1, by omega⟩

end Blanc
/-! ### Bounded segments on one common side of a fixed wire -/

namespace Blanc

open OMA.S_arxiv_2611_03096 OMA.R_arxiv_2611_03096_R1
variable {n : ℕ} {word : List Crossing}

private theorem pos_between (hC : Complete n word)
    (hw : ∀ j : Event word, (word.get j).width = 2) (u : Fin n)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ word.length)
    (hn : ∀ j : Event word, a ≤ j.val → j.val < b → ¬hit word j (pos n word j.val u)) :
    pos n word b u = pos n word a u := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    rfl
  | succ b ih =>
    by_cases heq : a = b + 1
    · rw [heq]
    let j : Event word := ⟨b, by omega⟩
    have hj := hn j (by dsimp [j]; omega) (by dsimp [j]; omega)
    have hstep := pos_step hC hw j u
    rw [hit, hw j] at hj
    change pos n word (b+1) u = _ at hstep
    rw [hstep, if_neg (by omega), if_neg (by omega)]
    exact ih (by omega) (by omega) (fun k ha hk => hn k ha (by omega))

private theorem pos_post_hit (hC : Complete n word)
    (hw : ∀ j : Event word, (word.get j).width = 2) (u : Fin n) (j : Event word)
    (hj : hit word j (pos n word j.val u)) : hit word j (pos n word (j.val+1) u) := by
  rw [hit, hw j] at hj ⊢
  rw [pos_step hC hw]
  split_ifs <;> omega

private theorem seg_consecutive (hC : Complete n word)
    (hw : ∀ j : Event word, (word.get j).width = 2) (u : Fin n)
    {i j : Event word} (hij : i < j) (hi : hit word i (pos n word i.val u))
    (hj : hit word j (pos n word j.val u))
    (hn : ∀ k : Event word, i < k → k < j → ¬hit word k (pos n word k.val u)) :
    let s : Fin n := ⟨pos n word j.val u, pos_lt (word := word) j.val u⟩
    pos n word (i.val+1) u = s.val ∧ Seg (s,i,j) := by
  have heq (t : Event word) (hit' : i < t) (htj : t ≤ j) :
      pos n word t.val u = pos n word (i.val+1) u := by
    apply pos_between hC hw u (Nat.succ_le_of_lt (show i.val < t.val from hit')) t.isLt.le
    intro k hk hkt
    exact hn k (show i.val < k.val from hk) (lt_of_lt_of_le hkt (show t.val ≤ j.val from htj))
  have h := heq j hij le_rfl
  refine ⟨h.symm, hij, ?_, hj, ?_⟩
  · change hit word i (pos n word j.val u)
    rw [h]
    exact pos_post_hit hC hw u i hi
  · intro k hik hkj
    change ¬hit word k (pos n word j.val u)
    rw [h, ←heq k hik hkj.le]
    exact hn k hik hkj

private theorem nearest_right {m : ℕ} {i j : Fin m}
    (P : Fin m → Prop) (hij : i < j) (hj : P j) :
    ∃ k, i < k ∧ P k ∧ ∀ t, i < t → t < k → ¬P t := by
  classical
  let A := Finset.univ.filter (fun t => i < t ∧ P t)
  have hA : A.Nonempty := ⟨j, by simpa [A] using And.intro hij hj⟩
  let k := A.min' hA
  have h : i < k ∧ P k := (Finset.mem_filter.mp (A.min'_mem hA)).2
  refine ⟨k, h.1, h.2, fun t hit htk ht => ?_⟩
  have htA : t ∈ A := by simpa [A] using And.intro hit ht
  exact (not_le_of_gt htk) (A.min'_le t htA)

private theorem nearest_left {m : ℕ} {i j : Fin m}
    (P : Fin m → Prop) (hij : i < j) (hi : P i) :
    ∃ k, k < j ∧ P k ∧ ∀ t, k < t → t < j → ¬P t := by
  classical
  let A := Finset.univ.filter (fun t => t < j ∧ P t)
  have hA : A.Nonempty := ⟨i, by simpa [A] using And.intro hij hi⟩
  let k := A.max' hA
  have h : k < j ∧ P k := (Finset.mem_filter.mp (A.max'_mem hA)).2
  refine ⟨k, h.1, h.2, fun t hkt htj ht => ?_⟩
  have htA : t ∈ A := by simpa [A] using And.intro htj ht
  exact (not_le_of_gt hkt) (A.le_max' t htA)

private def onSide (upper : Bool) (u L : ℕ) : Prop :=
  if upper then u < L else L < u

private theorem side_slots (hC : Complete n word)
    (hw : ∀ j : Event word, (word.get j).width = 2) (upper : Bool)
    (j : Event word) (u L : Fin n) (hu : hit word j (pos n word j.val u))
    (hL : hit word j (pos n word j.val L))
    (hs : onSide upper (pos n word j.val u) (pos n word j.val L)) :
    pos n word j.val u = slot word upper j ∧
    pos n word (j.val+1) L = slot word upper j := by
  have h := pos_step hC hw j L
  rw [hit, hw j] at hu hL
  cases upper <;> simp only [onSide, slot, Bool.false_eq_true, if_false, if_true, Nat.add_zero] at hs ⊢ <;> split_ifs at h <;> omega

/-- A crossing on the chosen side supplies a neighboring crossing of the same wire. -/
private theorem ray_of_cross (hC : Complete n word)
    (hw : ∀ j : Event word, (word.get j).width = 2) (upper : Bool)
    {u L : Fin n} (hne : u ≠ L) {j k : Event word} (hjk : j ≠ k)
    (hu : hit word j (pos n word j.val u)) (hL : hit word j (pos n word j.val L))
    (hk : hit word k (pos n word k.val u))
    (hs : onSide upper (pos n word k.val u) (pos n word k.val L)) :
    ∃ e, Ray L upper j e := by
  have h0 := order_at_cross hC hw hne j hu hL j.val j.isLt.le
  have ht := order_at_cross hC hw hne j hu hL k.val k.isLt.le
  simp only [le_refl, if_true] at h0
  have ne0 := fun h => hne (pos_inj (word := word) j.val h)
  have net := fun h => hne (pos_inj (word := word) k.val h)
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hsk : onSide upper (pos n word j.val L) (pos n word j.val u) := by
      rw [if_neg (not_le_of_gt (show j.val < k.val from hlt))] at ht
      cases upper <;> simp [onSide] at * <;> omega
    obtain ⟨hLj,huj⟩ := side_slots hC hw upper j L u hL hu hsk
    obtain ⟨t,hjt,ht',hn⟩ := nearest_right (fun t : Event word => hit word t (pos n word t.val u)) hlt hk
    obtain ⟨hpos,hseg⟩ := seg_consecutive hC hw u hjt hu ht' hn
    let s : Fin n := ⟨pos n word t.val u, pos_lt (word := word) t.val u⟩
    have heq : s.val = slot word upper j := hpos.symm.trans huj
    refine ⟨(s,j,t), hseg, heq, Or.inl ⟨rfl, ?_⟩⟩
    change label n word j.val s.val = L.val
    rw [heq, ←hLj, label_pos]
  · have hsk : onSide upper (pos n word j.val u) (pos n word j.val L) := by
      rw [if_pos (le_of_lt (show k.val < j.val from hgt))] at ht
      cases upper <;> simp [onSide] at * <;> omega
    obtain ⟨huj,hLj⟩ := side_slots hC hw upper j u L hu hL hsk
    obtain ⟨t,htj,ht',hn⟩ := nearest_left (fun t : Event word => hit word t (pos n word t.val u)) hgt hk
    obtain ⟨_,hseg⟩ := seg_consecutive hC hw u htj ht' hu hn
    let s : Fin n := ⟨pos n word j.val u, pos_lt (word := word) j.val u⟩
    refine ⟨(s,t,j), hseg, huj, Or.inr ⟨rfl, ?_⟩⟩
    change label n word (j.val+1) (pos n word j.val u) = L.val
    rw [huj, ←hLj, label_pos]

/-- A missing ray gives a wire with no crossing on this side away from the line. -/
private theorem missing_ray (hC : Complete n word)
    (hw : ∀ j : Event word, (word.get j).width = 2) (L : Fin n) (upper : Bool)
    (hbad : ¬∀ j : Event word, hit word j (pos n word j.val L) → ∃ e, Ray L upper j e) :
    ∃ u : Fin n, u ≠ L ∧ ∀ k : Event word, hit word k (pos n word k.val u) →
      ¬hit word k (pos n word k.val L) → ¬onSide upper (pos n word k.val u) (pos n word k.val L) := by
  classical
  push Not at hbad
  obtain ⟨j,hj,hbad⟩ := hbad
  obtain ⟨u,hne,hu⟩ := partner hC hw j hj
  refine ⟨u,hne,fun k hk hL hs => ?_⟩
  have hjk : j ≠ k := fun h => hL (h ▸ hj)
  obtain ⟨e,he⟩ := ray_of_cross hC hw upper hne hjk hu hj hk hs
  exact hbad e he

/-- Both wires at a crossing lie on the same side of every third wire. -/
private theorem sides_at_cross (hC : Complete n word)
    (hw : ∀ j : Event word, (word.get j).width = 2) {u v L : Fin n}
    (huv : u ≠ v) (huL : u ≠ L) (hvL : v ≠ L) :
    ∃ k : Event word, hit word k (pos n word k.val u) ∧ hit word k (pos n word k.val v) ∧
      ¬hit word k (pos n word k.val L) ∧
      ((pos n word k.val u < pos n word k.val L ∧ pos n word k.val v < pos n word k.val L) ∨
       (pos n word k.val L < pos n word k.val u ∧ pos n word k.val L < pos n word k.val v)) := by
  obtain ⟨k,hu,hv⟩ := cross_exists hC hw huv
  refine ⟨k,hu,hv,?_⟩
  have hi := pos_inj (n := n) (word := word) k.val
  have h1 := hi.ne huv
  have h2 := hi.ne huL
  have h3 := hi.ne hvL
  rw [hit, hw k] at hu hv ⊢
  omega

/-- On one side of the line every crossing has a bounded outgoing or incoming ray. -/
theorem uniform_ray {n : ℕ} {word : List Crossing} (hn : 6 ≤ n)
    (hC : Complete n word) (hw : ∀ j : Event word, (word.get j).width = 2) (L : Fin n) :
    ∃ upper : Bool, ∀ j : Event word, hit word j (pos n word j.val L) → ∃ e, Ray L upper j e := by
  classical
  by_contra hnothing
  rw [not_exists] at hnothing
  obtain ⟨u, hu, hup⟩ := missing_ray hC hw L true (hnothing true)
  obtain ⟨v, hv, hdown⟩ := missing_ray hC hw L false (hnothing false)
  simp only [onSide, if_true, Bool.false_eq_true, if_false] at hup hdown
  by_cases huv : u = v
  · subst v
    have hsmall : ({u,L} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      simp [hu] <;> omega
    obtain ⟨w, _, hw'⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    obtain ⟨k,hu',_,hL,h⟩ := sides_at_cross hC hw (Ne.symm hw'.1) hu hw'.2
    have h1 := hup k hu' hL
    have h2 := hdown k hu' hL
    omega
  · obtain ⟨k,hu',hv',hL,h⟩ := sides_at_cross hC hw huv hu hv
    have h1 := hup k hu' hL
    have h2 := hdown k hv' hL
    omega

end Blanc
/-! ### Each triangle accounts for an even number of selected endpoints -/

namespace Blanc
open OMA.S_arxiv_2611_03096 OMA.R_arxiv_2611_03096_R1
open scoped Classical

private theorem tri_seg_iff {n : ℕ} {w : List Crossing} {f m l : Event w} {g : ℕ}
    {a b : Fin n} (fm : f < m) (ml : m < l)
    (ab : ∀ s : ℕ, (s = g ∨ s = g + 1) ↔ (s = a.val ∨ s = b.val))
    (fa : hit w f a) (fb : hit w f b) (la : hit w l a) (lb : hit w l b)
    (mb : hit w m b)
    (na : ∀ k, f < k → k < l → ¬hit w k a)
    (nb : ∀ k, f < k → k < l → hit w k b → k = m)
    (e : Edge n w) :
    (Seg e ∧ Borders e g f l) ↔
      e = (a, f, l) ∨ e = (b, f, m) ∨ e = (b, m, l) := by
  obtain ⟨s,i,k⟩ := e
  simp only [Seg, Borders, Prod.mk.injEq, ab, Fin.val_inj]
  constructor
  · rintro ⟨⟨hik,hi,hk,hno⟩,(rfl|rfl),hfi,hkl⟩
    · have h1 : f = i := by
        by_contra h; exact na i (lt_of_le_of_ne hfi h) (lt_of_lt_of_le hik hkl) hi
      have h2 : k = l := by
        by_contra h; exact na k (lt_of_le_of_lt hfi hik) (lt_of_le_of_ne hkl h) hk
      exact Or.inl ⟨rfl, h1.symm, h2⟩
    · have hi' : i = f ∨ i = m := by
        rcases eq_or_lt_of_le hfi with h|h
        · exact Or.inl h.symm
        · exact Or.inr (nb i h (lt_of_lt_of_le hik hkl) hi)
      have hk' : k = l ∨ k = m := by
        rcases eq_or_lt_of_le hkl with h|h
        · exact Or.inl h
        · exact Or.inr (nb k (lt_of_le_of_lt hfi hik) h hk)
      have hskip := hno m
      grind
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · exact ⟨⟨lt_trans fm ml, fa, la, na⟩, Or.inl rfl, le_rfl, le_rfl⟩
    · exact ⟨⟨fm, fb, mb, fun k h₁ h₂ hk => (ne_of_lt h₂) (nb k h₁ (lt_trans h₂ ml) hk)⟩,
        Or.inr rfl, le_rfl, ml.le⟩
    · exact ⟨⟨ml, mb, lb, fun k h₁ h₂ hk => (ne_of_gt h₁) (nb k (lt_trans fm h₁) h₂ hk)⟩,
        Or.inr rfl, fm.le, le_rfl⟩

private theorem tri_ray_form {n : ℕ} {w : List Crossing} {g : ℕ} {f m l : Event w}
    {a b : Fin n}
    (pat : ∀ e : Edge n w, (Seg e ∧ Borders e g f l) ↔
      e = (a,f,l) ∨ e = (b,f,m) ∨ e = (b,m,l))
    (L : Fin n) (u : Bool)
    (sf : slot w u f = a.val ∨ slot w u f = b.val)
    (sl : slot w u l = slot w u f)
    (j : Event w) :
    TriRay L u g f l j ↔
      (j = f ∧ label n w f.val (slot w u f) = L.val) ∨
      (j = l ∧ label n w (l.val+1) (slot w u f) = L.val) ∨
      (j = m ∧ slot w u m = b.val ∧
        (label n w m.val b.val = L.val ∨ label n w (m.val+1) b.val = L.val)) := by
  let E (e : Edge n w) := e.1.val = slot w u j ∧
      ((j = e.2.1 ∧ label n w j.val e.1.val = L.val) ∨
       (j = e.2.2 ∧ label n w (j.val+1) e.1.val = L.val))
  have eqn : TriRay L u g f l j ↔ E (a,f,l) ∨ E (b,f,m) ∨ E (b,m,l) := by
    constructor
    · rintro ⟨e, ⟨he, h⟩, hb⟩
      have hh : E e := h
      rcases (pat e).mp ⟨he,hb⟩ with rfl|rfl|rfl
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
      · exact Or.inr (Or.inr hh)
    · have mk : ∀ (e : Edge n w), (e = (a,f,l) ∨ e = (b,f,m) ∨ e = (b,m,l)) →
          E e → TriRay L u g f l j := by
        intro e h hh
        obtain ⟨h₁,h₂⟩ := (pat e).mpr h
        exact ⟨e, ⟨h₁,hh⟩, h₂⟩
      rintro (h|h|h)
      · exact mk _ (Or.inl rfl) h
      · exact mk _ (Or.inr (Or.inl rfl)) h
      · exact mk _ (Or.inr (Or.inr rfl)) h
  rw [eqn]
  dsimp [E]
  clear eqn pat
  constructor
  · rintro (⟨hs,h⟩|⟨hs,h⟩|⟨hs,h⟩) <;> rcases h with ⟨hj,h⟩|⟨hj,h⟩ <;> subst j <;> grind only
  · rintro (⟨hj,h⟩|⟨hj,h⟩|⟨hj,hs,h|h⟩) <;> subst j <;> rcases sf with hp|hp <;> grind only

private theorem three_even {α : Type*} [Fintype α] [DecidableEq α] {f m l : α}
    (fm : f ≠ m) (ml : m ≠ l) (fl : f ≠ l)
    (P : α → Prop) (F M T : Prop)
    (hp : ∀ j, P j ↔ (j = f ∧ F) ∨ (j = l ∧ T) ∨ (j = m ∧ M))
    (hx : M ↔ ¬ (F ↔ T)) : Even (Finset.univ.filter P).card := by
  classical
  have hsets : Finset.univ.filter P =
      (if F then {f} else ∅) ∪ (if T then {l} else ∅) ∪ (if M then {m} else ∅) := by
    ext j
    by_cases hF : F <;> by_cases hT : T <;> by_cases hM : M <;> simp [hp, hF, hT, hM]
  rw [hsets]
  by_cases hF : F <;> by_cases hT : T <;>
    simp_all [Ne.symm ml]

private theorem tri_label_along {n : ℕ} {w : List Crossing} (hc : Complete n w)
    {s : Fin n} {i k : Event w} (hi : i < k)
    (hno : ∀ j, i < j → j < k → ¬hit w j s) :
    label n w k.val s = label n w (i.val+1) s := by
  apply foldl_getD_eq_of_no_inB hc s.isLt (by exact hi) (by omega)
  intro j hij hjk
  exact hno j hij hjk

private theorem tri_pattern_even {n : ℕ} {w : List Crossing} (hc : Complete n w)
    {g : ℕ} {f m l : Event w} {a b : Fin n} (fm : f < m) (ml : m < l)
    (ab : ∀ s : ℕ, (s = g ∨ s = g + 1) ↔ (s = a.val ∨ s = b.val))
    (fa : hit w f a) (fb : hit w f b) (la : hit w l a) (lb : hit w l b)
    (mb : hit w m b)
    (na : ∀ k, f < k → k < l → ¬hit w k a)
    (nb : ∀ k, f < k → k < l → hit w k b → k = m)
    (swapF : label n w (f.val+1) b = label n w f.val a ∧
      label n w (f.val+1) a = label n w f.val b)
    (swapL : label n w (l.val+1) b = label n w l.val a ∧
      label n w (l.val+1) a = label n w l.val b)
    (changeM : label n w m.val b ≠ label n w (m.val+1) b)
    (L : Fin n) (u : Bool)
    (sf : slot w u f = a.val ∨ slot w u f = b.val)
    (sl : slot w u l = slot w u f)
    (sm : slot w u m = b.val ↔ slot w u f = a.val)
    (ne : a ≠ b) :
    Even (Finset.univ.filter (fun j => TriRay L u g f l j)).card := by
  have pat := tri_seg_iff fm ml ab fa fb la lb mb na nb
  have desc := tri_ray_form pat L u sf sl
  have t1 := tri_label_along hc (lt_trans fm ml) na
  have t2 := tri_label_along (s := b) hc fm (fun k h₁ h₂ hk =>
    (ne_of_lt h₂) (nb k h₁ (lt_trans h₂ ml) hk))
  have t3 := tri_label_along (s := b) hc ml (fun k h₁ h₂ hk =>
    (ne_of_gt h₁) (nb k (lt_trans fm h₁) h₂ hk))
  apply three_even fm.ne ml.ne (lt_trans fm ml).ne _ _ _ _ desc
  have ne' : a.val ≠ b.val := fun h => ne (Fin.ext h)
  rcases sf with hs|hs <;> grind


theorem even_triRay {n : ℕ} {w : List Crossing} (hc : Complete n w)
    (hw : ∀ j : Event w, (w.get j).width = 2) {g : ℕ} {f l : Event w}
    (hg : g < n - 1) (ht : Triangle w g f l) (L : Fin n) (u : Bool) :
    Even (Finset.univ.filter (fun j => TriRay L u g f l j)).card := by
  obtain ⟨_,hf,hl,hn,m,⟨fm,ml,hm⟩,hu⟩ := ht
  have hf' : (w.get f).startSlot = g := by
    have := hw f
    unfold ClosesFace at hf
    omega
  have hl' : (w.get l).startSlot = g := by
    have := hw l
    unfold ClosesFace at hl
    omega
  have hits : ∀ k, f < k → k < l → (hit w k g ∨ hit w k (g+1)) → k = m := by
    intro k hfk hkl hh
    apply hu k ⟨hfk,hkl,?_⟩
    have hnc := hn k hfk hkl
    have := hw k
    unfold ClosesFace at hnc
    unfold TouchesFace
    unfold hit at hh
    omega
  have S (j : Event w) (p : ℕ) (hp : (w.get j).startSlot = p) :
      label n w (j.val+1) p = label n w j.val (p+1) ∧
      label n w (j.val+1) (p+1) = label n w j.val p :=
    ord_after_width_two hc j hp (hw j)
  have inc : label n w m.val (w.get m).startSlot <
      label n w m.val ((w.get m).startSlot+1) := by
    apply ord_before_closes hc m
    unfold ClosesFace
    rw [hw]
    omega
  let g₀ : Fin n := ⟨g,by omega⟩
  let g₁ : Fin n := ⟨g+1,by omega⟩
  have hf0 : hit w f g := by unfold hit; rw [hf', hw]; omega
  have hf1 : hit w f (g+1) := by unfold hit; rw [hf', hw]; omega
  have hl0 : hit w l g := by unfold hit; rw [hl', hw]; omega
  have hl1 : hit w l (g+1) := by unfold hit; rw [hl', hw]; omega
  have hswf := S f g hf'
  have hswl := S l g hl'
  have sfl : slot w u l = slot w u f := by unfold slot; rw [hf',hl']
  rcases hm with hright | hleft
  · have hm' : hit w m (g+1) := by unfold hit; rw [hright,hw]; omega
    have hm0 : ¬ hit w m g := by unfold hit; rw [hright]; omega
    have hswm := S m (g+1) hright
    rw [hright] at inc
    refine tri_pattern_even (a:=g₀) (b:=g₁) hc fm ml (fun _ => Iff.rfl)
      hf0 hf1 hl0 hl1 hm' ?_ ?_ hswf.symm hswl.symm ?_ L u ?_ sfl ?_ ?_
    · intro k h1 h2 h3
      exact hm0 ((hits k h1 h2 (Or.inl h3)) ▸ h3)
    · exact fun k h1 h2 h3 => hits k h1 h2 (Or.inr h3)
    · exact fun h => inc.ne (h.trans hswm.1)
    · unfold slot; rw [hf']; cases u <;> simp [g₀, g₁]
    · unfold slot; rw [hf', hright]; cases u <;> simp [g₀, g₁]
    · intro h
      have := congrArg Fin.val h
      dsimp [g₀, g₁] at this
      omega
  · have hmpos : (w.get m).startSlot + 1 = g := by have := hw m; omega
    have hm' : hit w m g := by unfold hit; rw [hw]; omega
    have hm1 : ¬hit w m (g+1) := by unfold hit; rw [hw]; omega
    have hswm := S m (w.get m).startSlot rfl
    rw [hmpos] at inc hswm
    refine tri_pattern_even (a:=g₁) (b:=g₀) hc fm ml (fun _ => or_comm)
      hf1 hf0 hl1 hl0 hm' ?_ ?_ hswf hswl ?_ L u ?_ sfl ?_ ?_
    · intro k h1 h2 h3
      exact hm1 ((hits k h1 h2 (Or.inr h3)) ▸ h3)
    · exact fun k h1 h2 h3 => hits k h1 h2 (Or.inl h3)
    · exact fun h => inc.ne (h.trans hswm.2).symm
    · unfold slot; rw [hf']; cases u <;> simp [g₀, g₁]
    · unfold slot; rw [hf']; cases u
      · change (w.get m).startSlot + 1 = g ↔ g + 1 = g + 1
        exact iff_of_true hmpos rfl
      · change (w.get m).startSlot + 0 = g ↔ g + 0 = g + 1
        omega
    · intro h
      have := congrArg Fin.val h
      dsimp [g₀,g₁] at this
      omega

end Blanc
/-! ### Parity on each wire and counting the unused segments -/

namespace Blanc
open OMA.S_arxiv_2611_03096 OMA.R_arxiv_2611_03096_R1
open scoped Classical

def Unused {n : ℕ} {word : List Crossing} (e : Edge n word) : Prop :=
  Seg e ∧ ∀ (g : ℕ) (f l : Event word), g < n - 1 → Triangle word g f l → ¬Borders e g f l

lemma endpoint_swap {n : ℕ} {word : List Crossing} (hC : Complete n word)
    (hw : ∀ j : Event word, (word.get j).width = 2) (j : Event word) (u : Bool) :
    label n word (j.val+1) (slot word u j) = label n word j.val (slot word (!u) j) := by
  have h := ord_after_width_two hC j rfl (hw j)
  cases u
  · exact h.2
  · exact h.1

lemma changed_label {n : ℕ} {word : List Crossing} (hC : Complete n word)
    (hw : ∀ j : Event word, (word.get j).width = 2) (j : Event word) (u : Bool) :
    label n word j.val (slot word u j) ≠ label n word (j.val+1) (slot word u j) := by
  rw [endpoint_swap hC hw]
  have h := ord_before_closes hC j (g := (word.get j).startSlot)
    (show ClosesFace _ _ from ⟨le_rfl, by rw [hw]; omega⟩)
  cases u
  · exact h.ne'
  · exact h.ne

lemma seg_unique_start {n : ℕ} {word : List Crossing} {e d : Edge n word}
    (he : Seg e) (hd : Seg d) (hs : e.1 = d.1) (hj : e.2.1 = d.2.1) : e = d := by
  obtain ⟨s, i, k⟩ := e
  obtain ⟨s', i', k'⟩ := d
  change s = s' at hs
  change i = i' at hj
  subst s'; subst i'
  have hk : k = k' := by
    rcases lt_trichotomy k k' with h | h | h
    · exact False.elim (hd.2.2.2 k he.1 h he.2.2.1)
    · exact h
    · exact False.elim (he.2.2.2 k' hd.1 h hd.2.2.1)
  subst k'; rfl

lemma seg_unique_end {n : ℕ} {word : List Crossing} {e d : Edge n word}
    (he : Seg e) (hd : Seg d) (hs : e.1 = d.1) (hj : e.2.2 = d.2.2) : e = d := by
  obtain ⟨s, i, k⟩ := e
  obtain ⟨s', i', k'⟩ := d
  change s = s' at hs
  change k = k' at hj
  subst s'; subst k'
  have hi : i = i' := by
    rcases lt_trichotomy i i' with h | h | h
    · exact False.elim (he.2.2.2 i' h hd.1 hd.2.1)
    · exact h
    · exact False.elim (hd.2.2.2 i h he.1 he.2.1)
  subst i'; rfl

lemma unique_ray {n : ℕ} {word : List Crossing} (hC : Complete n word)
    (hw : ∀ j : Event word, (word.get j).width = 2)
    {L : Fin n} {u : Bool} {j : Event word} {e d : Edge n word}
    (he : Ray L u j e) (hd : Ray L u j d) : e = d := by
  obtain ⟨he, hse, ha⟩ := he
  obtain ⟨hd, hsd, hb⟩ := hd
  have hs := Fin.ext (hse.trans hsd.symm)
  rw [hse] at ha
  rw [hsd] at hb
  have hne := changed_label hC hw j u
  rcases ha with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases hb with ⟨h3,h4⟩ | ⟨h3,h4⟩
  · exact seg_unique_start he hd hs (h1.symm.trans h3)
  · exact False.elim (hne (h2.trans h4.symm))
  · exact False.elim (hne (h4.trans h2.symm))
  · exact seg_unique_end he hd hs (h1.symm.trans h3)

lemma unique_face {n : ℕ} {word : List Crossing} (hC : Complete n word)
    (hw : ∀ j : Event word, (word.get j).width = 2)
    {e : Edge n word} (he : Seg e) {a b : Face n word}
    (ha : Triangle word a.1.val a.2.1 a.2.2) (hb : Triangle word b.1.val b.2.1 b.2.2)
    (hea : Borders e a.1.val a.2.1 a.2.2) (heb : Borders e b.1.val b.2.1 b.2.2) : a = b := by
  obtain ⟨g, f, l⟩ := a
  obtain ⟨g', f', l'⟩ := b
  change Triangle word g.val f l at ha
  change Triangle word g'.val f' l' at hb
  obtain ⟨hs, hfi, hjl⟩ := hea
  obtain ⟨hs', hfi', hjl'⟩ := heb
  change e.1.val = g.val ∨ e.1.val = g.val + 1 at hs
  change e.1.val = g'.val ∨ e.1.val = g'.val + 1 at hs'
  have nodbl {x y : Fin (n-1)} {f₁ l₁ f₂ l₂ : Event word}
      (hx : e.1.val = x.val + 1) (hy : e.1.val = y.val)
      (t₁ : Triangle word x.val f₁ l₁) (t₂ : Triangle word y.val f₂ l₂)
      (a₁ : f₁ ≤ e.2.1) (b₁ : e.2.2 ≤ l₁) (a₂ : f₂ ≤ e.2.1) (b₂ : e.2.2 ≤ l₂) : False := by
    apply no_double_of_width_two hC (s := e.1.val) (by omega) (by omega) he.1
      he.2.1 he.2.2.1 (hw _) (hw _) _ a₁ b₁ _ a₂ b₂
    · simpa only [hx, Nat.add_sub_cancel] using t₁
    · simpa only [hy] using t₂
  have hgg : g = g' := by
    rcases hs with hs | hs <;> rcases hs' with hs' | hs'
    · exact Fin.ext (by omega)
    · exact (nodbl hs' hs hb ha hfi' hjl' hfi hjl).elim
    · exact (nodbl hs hs' ha hb hfi hjl hfi' hjl').elim
    · exact Fin.ext (by omega)
  subst g'
  obtain ⟨rfl, rfl⟩ := triangle_closing_unique ha hb he.1 hfi hjl hfi' hjl'
  rfl

/-- If every chosen segment were used, the triangles would partition the odd set
of crossings on the reference wire into sets of even cardinality. -/
lemma unused_of_odd {n : ℕ} {word : List Crossing} (hC : Complete n word)
    (hw : ∀ j : Event word, (word.get j).width = 2)
    (L : Fin n) (u : Bool) (A : Finset (Event word)) (hodd : Odd A.card)
    (hcover : ∀ j ∈ A, ∃ e, Ray L u j e)
    (hmem : ∀ j e, Ray L u j e → j ∈ A)
    (heven : ∀ (a : Face n word), Triangle word a.1.val a.2.1 a.2.2 →
      Even (Finset.univ.filter (fun j => TriRay L u a.1.val a.2.1 a.2.2 j)).card) :
    ∃ e : Edge n word, Unused e ∧ ∃ j, Ray L u j e := by
  classical
  by_contra! hbad
  let T := Finset.univ.filter (fun a : Face n word => Triangle word a.1.val a.2.1 a.2.2)
  let B := fun a : Face n word =>
    Finset.univ.filter (fun j => TriRay L u a.1.val a.2.1 a.2.2 j)
  have equality : A = T.biUnion B := by
    ext j
    rw [Finset.mem_biUnion]
    constructor
    · intro hj
      obtain ⟨e, re⟩ := hcover j hj
      have hu : ¬Unused e := fun h => hbad e h j re
      have ht : ∃ (g : ℕ) (f l : Event word), g < n-1 ∧ Triangle word g f l ∧ Borders e g f l := by
        by_contra! hn
        exact hu ⟨re.1, hn⟩
      obtain ⟨g,f,l,hg,ht,hb⟩ := ht
      exact ⟨(⟨g,hg⟩,f,l), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, re, hb⟩⟩
    · rintro ⟨a, _, hj⟩
      obtain ⟨e, he, _⟩ := (Finset.mem_filter.mp hj).2
      exact hmem j e he
  have hdis : (T : Set (Face n word)).PairwiseDisjoint B := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro j hja hjb
    obtain ⟨e, he, ea⟩ := (Finset.mem_filter.mp hja).2
    obtain ⟨d, hd, db⟩ := (Finset.mem_filter.mp hjb).2
    obtain rfl := unique_ray hC hw he hd
    exact hab (unique_face hC hw he.1 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 ea db)
  have hE : Even A.card := by
    rw [equality, Finset.card_biUnion hdis]
    exact Finset.even_sum _ fun a ha => heven a (Finset.mem_filter.mp ha).2
  exact (Nat.not_even_iff_odd.mpr hodd) hE

/-- The reference wires charged to a segment occur among its two endpoint labels. -/
lemma count_unused {n : ℕ} {word : List Crossing}
    (h : ∀ L : Fin n, ∃ (e : Edge n word), Unused e ∧ ∃ (u : Bool) (j : Event word), Ray L u j e) :
    n / 2 ≤ {e : Edge n word | Unused e}.ncard := by
  classical
  let U := Finset.univ.filter (fun e : Edge n word => Unused e)
  let ends := fun e : Edge n word =>
    ({label n word e.2.1.val e.1.val, label n word (e.2.2.val+1) e.1.val} : Finset ℕ)
  have hsub : Finset.range n ⊆ U.biUnion ends := by
    intro i hi
    obtain ⟨e, he, u, j, _, _, hr⟩ := h ⟨i, Finset.mem_range.mp hi⟩
    refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, ?_⟩
    rcases hr with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact Finset.mem_insert.mpr (Or.inl h.symm)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h.symm))
  have hn := Finset.card_le_card hsub
  have hsize : (U.biUnion ends).card ≤ U.card * 2 := by
    apply Finset.card_biUnion_le_card_mul
    intro i _
    exact Finset.card_le_two
  have hcard : {e : Edge n word | Unused e}.ncard = U.card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext e
    simp [U]
  rw [hcard]
  rw [Finset.card_range] at hn
  omega

end Blanc

namespace Blanc
open OMA.S_arxiv_2611_03096 OMA.R_arxiv_2611_03096_R1
open scoped Classical

lemma ray_hits_line {n : ℕ} {word : List Crossing} (hC : Complete n word)
    (hw : ∀ j : Event word, (word.get j).width = 2)
    {L : Fin n} {u : Bool} {j : Event word} {e : Edge n word} (he : Ray L u j e) :
    hit word j (pos n word j.val L) := by
  have hslot (b : Bool) : hit word j (slot word b j) := by
    unfold hit slot
    rw [hw]
    cases b <;> dsimp <;> omega
  have hlt (b : Bool) : slot word b j < n :=
    lt_of_lt_of_le (hslot b).2 (hC.1 j).2.1
  obtain ⟨_, hs, ha | hb⟩ := he
  · rw [hs] at ha
    rw [(label_iff_pos j.val (hlt u)).mp ha.2]
    exact hslot u
  · rw [hs, endpoint_swap hC hw] at hb
    rw [(label_iff_pos j.val (hlt (!u))).mp hb.2]
    exact hslot (!u)

end Blanc

open Blanc OMA.S_arxiv_2611_03096 OMA.R_arxiv_2611_03096_R1 in
theorem OMA.solution : OMA.R_arxiv_2611_03096_R1.H2 := by
  classical
  intro n word hn he hC hw
  have h := count_unused (n := n) (word := word) (by
    intro L
    obtain ⟨u, hu⟩ := uniform_ray hn hC hw L
    let A := Finset.univ.filter (fun j : Event word => hit word j (pos n word j.val L))
    obtain ⟨e, he, j, hr⟩ := unused_of_odd hC hw L u A (odd_hit he hC hw L)
      (fun j hj => hu j (Finset.mem_filter.mp hj).2)
      (fun j e h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ray_hits_line hC hw h⟩)
      (fun a ha => even_triRay hC hw a.1.isLt ha L u)
    exact ⟨e, he, u, j, hr⟩)
  simpa only [Unused, Seg, hit, Borders, and_assoc] using h
