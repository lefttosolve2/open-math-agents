import OMAReductions.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Odd regular graphs with two groups of matching defects.

Use the alternating Hamilton path 0, 1, −1, 2, −2, …, −j in ZMod (2j+1).
Its successive pairs have sums 1 and 0, so their midpoints are exactly
the labels of the two endpoints, in reverse order. Pack defect pairs of
each group from one end. A free endpoint requires skipping one edge of its
group. When both endpoints are free, reverse the two blocks inside the path
so that the first and last positions both stay unused.

The alternating-path idea is from @PandaWill's reduction (PR 260263).
The matching coordinates, counting argument, rotational coloring and
line-graph transport adapt @PandaWill's one-group proof (PR 260267).
-/
namespace OneFactorization.TwoGroups

open SimpleGraph Finset
open scoped Classical

private def slot (j : ℕ) (l r g : Bool) (i : ℕ) : ℕ :=
  if g then (if l then i else if r then i+1 else j-(i+1))
  else (if r then j-i else if l then j-(i+1) else i+1)

private def pos (k : ℕ) (g head : Bool) : ℕ :=
  if head then 2*k else if g then 2*k+1 else 2*k-1

private theorem slot_bounds (j : ℕ) (l r g : Bool) (i : ℕ)
    (hi : i < j) (hs : l = true ∧ r = true ∨ i+1 < j) :
    let k := slot j l r g i
    k ≤ j ∧ (g = true → k < j) ∧ (g = false → 0 < k) ∧
      (k = 0 → l = true) ∧ (k = j → r = true) := by
  cases l <;> cases r <;> cases g <;> simp [slot] at * <;> omega

private theorem same_group (j : ℕ) (l r g b c : Bool) (i h : ℕ)
    (hi : i < j) (hh : h < j)
    (si : l = true ∧ r = true ∨ i+1 < j) (sh : l = true ∧ r = true ∨ h+1 < j)
    (he : pos (slot j l r g i) g b = pos (slot j l r g h) g c) : i = h ∧ b = c := by
  have bi := slot_bounds j l r g i hi si
  have bh := slot_bounds j l r g h hh sh
  have eq : slot j l r g i = slot j l r g h ∧ b = c := by
    cases b <;> cases c <;> cases g <;> simp [pos] at * <;> omega
  refine ⟨?_, eq.2⟩
  cases l <;> cases r <;> cases g <;> simp [slot] at * <;> omega

private theorem distinct_groups (j : ℕ) (l r b c : Bool) (i h : ℕ)
    (hi : i+h+2 ≤ j) (hs : l = true ∧ r = true ∨ i+h+2 < j) :
    pos (slot j l r true i) true b ≠ pos (slot j l r false h) false c := by
  cases l <;> cases r <;> cases b <;> cases c <;> simp [pos, slot] at * <;> omega

private def path (j i : ℕ) : ZMod (2*j+1) :=
  if i % 2 = 0 then -((i / 2 : ℕ) : ZMod (2*j+1))
  else (((i+1) / 2 : ℕ) : ZMod (2*j+1))

private theorem path_inj (j i h : ℕ) (hi : i ≤ 2*j) (hh : h ≤ 2*j)
    (he : path j i = path j h) : i = h := by
  have eq (a b : ℕ) (ha : a ≤ j) (hb : b ≤ j) (e : (a : ZMod (2*j+1)) = b) : a = b := by
    have z := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (by omega : a < 2*j+1),
      ZMod.val_natCast_of_lt (by omega : b < 2*j+1)] at z
    exact z
  have dis (a b : ℕ) (ha : a ≤ j) (hb : b ≤ j) (hpos : 0 < b)
      (e : -(a : ZMod (2*j+1)) = b) : False := by
    have hz : ((a+b : ℕ) : ZMod (2*j+1)) = 0 := by rw [Nat.cast_add, ← e, add_neg_cancel]
    have hu := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (by omega : a+b < 2*j+1), ZMod.val_zero] at hu
    omega
  unfold path at he
  split_ifs at he with h1 h2 h3
  · have z := eq (i / 2) (h / 2) (by omega) (by omega) (neg_injective he)
    omega
  · exact (dis (i / 2) ((h+1)/2) (by omega) (by omega) (by omega) he).elim
  · exact (dis (h / 2) ((i+1)/2) (by omega) (by omega) (by omega) he.symm).elim
  · have z := eq ((i+1)/2) ((h+1)/2) (by omega) (by omega) he
    omega

private theorem path_pair (j k : ℕ) (g : Bool) (hk : g = false → 0 < k) :
    path j (pos k g true) + path j (pos k g false) =
      2 * path j (if g then 2*j else 0) := by
  have ev (u : ℕ) : path j (2*u) = -(u : ZMod (2*j+1)) := by
    simp [path]
  have od (u : ℕ) : path j (2*u+1) = ((u+1 : ℕ) : ZMod (2*j+1)) := by
    unfold path
    rw [if_neg (by omega : (2*u+1) % 2 ≠ 0), show (2*u+1+1)/2 = u+1 by omega]
  cases g
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (hk rfl))
    simp only [pos, Bool.false_eq_true, if_false, if_true, show 2*(u+1)-1 = 2*u+1 by omega]
    rw [ev, od]
    simp [path]
  · simp only [pos, Bool.false_eq_true, if_false, if_true]
    rw [ev, od, ev]
    have hz : ((2*j+1 : ℕ) : ZMod (2*j+1)) = 0 := ZMod.natCast_self _
    push_cast at hz ⊢
    linear_combination hz

private theorem ranks {I : Type} [Fintype I] (S : Finset I) (z : I) :
    ∃ r : I → ℕ, (∀ a ∈ S, r a < S.card) ∧ Set.InjOn r S ∧ (z ∈ S → r z = 0) := by
  let e0 := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  have ex : ∃ e : S ≃ Fin S.card, ∀ h : z ∈ S, (e ⟨z, h⟩).val = 0 := by
    by_cases h : z ∈ S
    · let u : Fin S.card := ⟨0, card_pos.mpr ⟨z,h⟩⟩
      exact ⟨e0.trans (Equiv.swap (e0 ⟨z,h⟩) u), fun _ => by simp [u]⟩
    · exact ⟨e0, fun hz => (h hz).elim⟩
  obtain ⟨e, he⟩ := ex
  refine ⟨fun a => if h : a ∈ S then (e ⟨a,h⟩).val else 0, ?_, ?_, ?_⟩
  · intro a ha
    simpa only [dif_pos ha] using (e ⟨a,ha⟩).isLt
  · intro a ha b hb hab
    have ha' : a ∈ S := ha
    have hb' : b ∈ S := hb
    simp only [dif_pos ha', dif_pos hb'] at hab
    exact congrArg Subtype.val (e.injective (Fin.ext hab))
  · intro hz
    simpa only [dif_pos hz] using he hz

private theorem orient {I : Type} [Fintype I] (m : I → I) (hm : Function.Involutive m)
    (z w : I) (hw : m z ≠ w) :
    ∃ b : I → Bool, b z = true ∧ b w = true ∧ ∀ a, m a ≠ a → b (m a) = !b a := by
  let ord := Fintype.equivFin I
  let b (a : I) := decide (a = z ∨ a = w ∨ (m a ≠ z ∧ m a ≠ w ∧ ord a < ord (m a)))
  have hw' : m w ≠ z := fun h => hw ((congrArg m h).symm.trans (hm w))
  refine ⟨b, by simp [b], by simp [b], ?_⟩
  intro a ha
  by_cases az : a = z
  · subst a; simp [b, ha, hw, hm z]
  by_cases aw : a = w
  · subst a; simp [b, ha, hw', hm w]
  by_cases mz : m a = z
  · simp [b, az, aw, mz]
  by_cases mw : m a = w
  · simp [b, az, aw, mw]
  have ne := ord.injective.ne ha
  rcases lt_or_gt_of_ne ne with h|h
  · simp [b, hm a, az, aw, mz, mw, h, not_lt_of_ge h.le]
  · simp [b, hm a, az, aw, mz, mw, h, not_lt_of_ge h.le]

private theorem pair_count {I : Type} [Fintype I] [DecidableEq I]
    (m : I → I) (hm : Function.Involutive m) (b g : I → Bool)
    (flip : ∀ a, m a ≠ a → b (m a) = !b a) :
    let leaders (d : Bool) := univ.filter fun a => m a ≠ a ∧ b a = true ∧ g a = d
    (univ.filter fun a => m a ≠ a).card = 2 * ((leaders true).card + (leaders false).card) := by
  intro leaders
  let s := univ.filter fun a => m a ≠ a
  let u := s.filter (fun a => b a = true)
  let v := s.filter (fun a => ¬ b a = true)
  have huv : u.card = v.card := by
    refine card_bij' (fun a _ => m a) (fun a _ => m a) ?_ ?_ (fun a _ => hm a) (fun a _ => hm a)
    · intro a ha
      simp only [u, s, mem_filter, mem_univ, true_and] at ha
      simp [v, s, hm a, Ne.symm ha.1, flip a ha.1, ha.2]
    · intro a ha
      simp only [v, s, mem_filter, mem_univ, true_and] at ha
      simp [u, s, hm a, Ne.symm ha.1, flip a ha.1, ha.2]
  have hst : u.card + v.card = s.card := card_filter_add_card_filter_not _
  have h1 : u.filter (fun a => g a = true) = leaders true := by
    ext a; simp [leaders, u, s, and_assoc]
  have h2 : u.filter (fun a => ¬ g a = true) = leaders false := by
    ext a; simp [leaders, u, s, and_assoc]
  rw [← h1, ← h2, card_filter_add_card_filter_not]
  change s.card = 2 * u.card
  omega

private theorem slots_injective (j : ℕ) (l r : Bool) (n : Bool → ℕ)
    (cap : n true + n false ≤ j) (small : l = true ∧ r = true ∨ n true + n false < j)
    (g d b c : Bool) (i h : ℕ) (hi : i < n g) (hh : h < n d)
    (he : pos (slot j l r g i) g b = pos (slot j l r d h) d c) :
    g = d ∧ i = h ∧ b = c := by
  by_cases gd : g = d
  · subst d
    refine ⟨rfl, same_group j l r g b c i h ?_ ?_ ?_ ?_ he⟩ <;> cases g <;> rcases small with h0|h0 <;> first | exact Or.inl h0 | omega
  cases g <;> cases d
  · contradiction
  · exact (distinct_groups j l r c b h i (by omega) (small.imp_right (fun _ => by omega)) he.symm).elim
  · exact (distinct_groups j l r b c i h (by omega) (small.imp_right (fun _ => by omega)) he).elim
  · contradiction

set_option maxHeartbeats 950000 in
private theorem pack {I : Type} [Fintype I] [DecidableEq I] (j : ℕ) (hj : 0 < j)
    (card : Fintype.card I = 2*j+1) (z w : I) (ne : z ≠ w)
    (m : I → I) (hm : Function.Involutive m) (g : I → Bool)
    (same : ∀ a, m a ≠ a → g a = g (m a)) (left : m z ≠ z → g z = true)
    (right : m w ≠ w → g w = false)
    (room : (univ.filter fun a => m a ≠ a).card < 2*j ∨ (m z ≠ z ∧ m w ≠ w)) :
    ∃ e : I ≃ ZMod (2*j+1), ∀ a, m a ≠ a →
      e a + e (m a) = 2 * e (if g a then w else z) := by
  have hw : m z ≠ w := by
    intro h
    have a : m z ≠ z := fun e => ne (e.symm.trans h)
    have b : m w = z := (congrArg m h).symm.trans (hm z)
    have c : m w ≠ w := fun e => ne (b.symm.trans e)
    have eq := same z a
    rw [h, left a, right c] at eq
    contradiction
  obtain ⟨b, bz, bw, flip⟩ := orient m hm z w hw
  let S (d : Bool) := univ.filter fun a => m a ≠ a ∧ b a = true ∧ g a = d
  let n (d) := (S d).card
  have hc : (univ.filter fun a => m a ≠ a).card = 2 * (n true + n false) := pair_count m hm b g flip
  have cap : n true + n false ≤ j := by
    have h := card_filter_le univ (fun a => m a ≠ a)
    rw [card_univ, card, hc] at h
    omega
  let l := decide (m z ≠ z)
  let r := decide (m w ≠ w)
  have small : l = true ∧ r = true ∨ n true + n false < j := by
    rcases room with h|h
    · right; omega
    · left; simp [l, r, h.1, h.2]
  choose rank lim inj anchor using fun d : Bool => ranks (S d) (if d then z else w)
  let rep (a : I) := if b a then a else m a
  have has (a) (ha : m a ≠ a) : rep a ∈ S (g a) := by
    by_cases h : b a = true
    · simp [rep, S, h, ha]
    · simp [rep, S, h, hm a, Ne.symm ha, flip a ha, same a ha]
  let idx (a) := rank (g a) (rep a)
  have inside (a) (ha : m a ≠ a) : idx a < n (g a) := lim _ _ (has a ha)
  let k (a) := slot j l r (g a) (idx a)
  let point (a) := pos (k a) (g a) (b a)
  have bounds (a) (ha : m a ≠ a) :
      k a ≤ j ∧ (g a = true → k a < j) ∧ (g a = false → 0 < k a) ∧
      (k a = 0 → l = true) ∧ (k a = j → r = true) := by
    have h := inside a ha
    apply slot_bounds
    · cases h' : g a <;> rw [h'] at h <;> omega
    · apply small.imp_right; cases h' : g a <;> rw [h'] at h <;> omega
  have atMost (a) (ha : m a ≠ a) : point a ≤ 2*j ∧
      (point a = 0 → l = true) ∧ (point a = 2*j → r = true) := by
    have h := bounds a ha
    refine ⟨?_, ?_, ?_⟩
    · cases hg : g a <;> cases hb : b a <;> simp [point, pos, hg, hb] at h ⊢ <;> omega
    · intro e; apply h.2.2.2.1
      cases hg : g a <;> cases hb : b a <;> simp [point, pos, hg, hb] at h e <;> omega
    · intro e; apply h.2.2.2.2
      cases hg : g a <;> cases hb : b a <;> simp [point, pos, hg, hb] at h e <;> omega
  have unique (a c) (ha : m a ≠ a) (hc' : m c ≠ c) (e : point a = point c) : a = c := by
    obtain ⟨eq, er, eb⟩ := slots_injective j l r n cap small _ _ _ _ _ _
      (inside a ha) (inside c hc') e
    have h := has c hc'
    unfold idx at er
    rw [← eq] at h er
    have sameRep := inj (g a) (has a ha) h er
    by_cases hb : b c = true
    · simpa [rep, eb, hb] using sameRep
    · exact hm.injective (by simpa [rep, eb, hb] using sameRep)
  let raw (a) := if m a ≠ a then point a else if a = z then 0 else 2*j
  let s : Set I := {a | m a ≠ a ∨ a = z ∨ a = w}
  have valid (a) (_hs : a ∈ s) : raw a ≤ 2*j := by
    by_cases h : m a ≠ a
    · simpa only [raw, if_pos h] using (atMost a h).1
    · unfold raw; rw [if_neg h]; split <;> omega
  have avoids (a c) (ha : m a ≠ a) (hs : c ∈ s) (hh : ¬m c ≠ c) : raw a ≠ raw c := by
    have h := atMost a ha
    simp only [raw, if_pos ha, if_neg hh]
    rcases (show m c ≠ c ∨ c = z ∨ c = w from hs).resolve_left hh with rfl|rfl
    · simp only [if_true]
      exact fun hz => hh (of_decide_eq_true (h.2.1 hz))
    · rw [if_neg ne.symm]
      exact fun hz => hh (of_decide_eq_true (h.2.2 hz))
  have pinj : Set.InjOn (fun a => path j (raw a)) s := by
    intro a ha c hc' he
    have e := path_inj j _ _ (valid a ha) (valid c hc') he
    by_cases ma : m a ≠ a <;> by_cases mc : m c ≠ c
    · exact unique a c ma mc (by simpa only [raw, if_pos ma, if_pos mc] using e)
    · exact (avoids a c ma hc' mc e).elim
    · exact (avoids c a mc ha ma e.symm).elim
    · change m a ≠ a ∨ a = z ∨ a = w at ha
      change m c ≠ c ∨ c = z ∨ c = w at hc'
      simp only [raw, if_neg ma, if_neg mc] at e
      split_ifs at e <;> first | omega | grind
  have hN : Fintype.card I = (univ : Finset (ZMod (2*j+1))).card := by simp [card, ZMod.card]
  obtain ⟨e, he⟩ := exists_equiv_extend_of_card_eq hN
    (subset_univ (s.toFinset.image fun a => path j (raw a)))
    (show Set.InjOn (fun a => path j (raw a)) (s.toFinset : Set I) by simpa using pinj)
  let E := e.trans (Equiv.subtypeUnivEquiv mem_univ)
  have exactAt (a) (ha : a ∈ s) : E a = path j (raw a) := he a (by simpa using ha)
  have ez : E z = path j 0 := by
    rw [exactAt _ (Or.inr (Or.inl rfl))]
    by_cases h : m z ≠ z
    · have hr := anchor true (by simpa [rep, bz, left h] using has z h)
      simp [raw, point, k, slot, pos, idx, rep, h, bz, left h, l, show rank true z = 0 from hr]
    · simp only [raw, if_neg h, if_true]
  have ew : E w = path j (2*j) := by
    rw [exactAt _ (Or.inr (Or.inr rfl))]
    by_cases h : m w ≠ w
    · have hr := anchor false (by simpa [rep, bw, right h] using has w h)
      simp [raw, point, k, slot, pos, idx, rep, h, bw, right h, r, show rank false w = 0 from hr]
    · simp only [raw, if_neg h, if_neg ne.symm]
  refine ⟨E, fun a ha => ?_⟩
  have hma : m (m a) ≠ m a := by rw [hm]; exact Ne.symm ha
  have hh : rep (m a) = rep a := by
    cases hb : b a <;> simp [rep, flip a ha, hm a, hb]
  have kk : k (m a) = k a := by simp only [k, idx, ← same a ha, hh]
  rw [exactAt _ (Or.inl ha), exactAt _ (Or.inl hma)]
  simp only [raw, if_pos ha, if_pos hma, point, kk, ← same a ha, flip a ha]
  have hh' := path_pair j (k a) (g a) (bounds a ha).2.2.1
  have last : E (if g a then w else z) = path j (if g a then 2*j else 0) := by
    cases g a <;> simp [ez, ew]
  rw [last]
  cases b a
  · exact (add_comm _ _).trans hh'
  · exact hh'

private theorem rotational {I : Type} (j : ℕ) (e : I ≃ ZMod (2*j+1)) :
    ∃ c : I → I → I, (∀ a b, c a b = c b a) ∧
      (∀ a b d, c a b = c a d → b = d) ∧ (∀ a, c a a = a) ∧
      (∀ a b d, e a + e b = 2 * e d → c a b = d) := by
  let h : ZMod (2*j+1) := ((j+1 : ℕ) : ZMod (2*j+1))
  have h2 : 2 * h = 1 := by
    have hz : ((2*j+1 : ℕ) : ZMod (2*j+1)) = 0 := ZMod.natCast_self _
    simp only [h]; push_cast at hz ⊢; linear_combination hz
  have cancel : Function.Injective (h * ·) := fun _ _ eq => by
    have he := congrArg (2 * ·) eq
    change 2 * (h * _) = 2 * (h * _) at he
    simpa only [← mul_assoc, h2, one_mul] using he
  refine ⟨fun a b => e.symm (h * (e a + e b)), ?_, ?_, ?_, ?_⟩
  · intro a b
    exact congrArg (fun z => e.symm (h * z)) (add_comm (e a) (e b))
  · intro a b d he
    exact e.injective (add_left_cancel (cancel (e.symm.injective he)))
  · intro a
    change e.symm (h * (e a + e a)) = a
    rw [← two_mul, ← mul_assoc, mul_comm h 2, h2, one_mul, e.symm_apply_apply]
  · intro a b d he
    change e.symm (h * (e a + e b)) = d
    rw [he, ← mul_assoc, mul_comm h 2, h2, one_mul, e.symm_apply_apply]

private theorem sideColour {I : Type} [Fintype I] [DecidableEq I]
    (j : ℕ) (hj : 0 < j) (hI : Fintype.card I = 2*j+1) (z w : I) (ne : z ≠ w)
    (g : I → Bool) (inner cross : I → I → Prop)
    [DecidableRel inner] [DecidableRel cross]
    (symm : ∀ {a b}, inner a b → inner b a)
    (degree : ∀ a, Fintype.card {b // inner a b} + Fintype.card {b // cross a b} = 2*j+1)
    (diagonal : ∀ a, cross a a)
    (missing : ∀ a b d, a ≠ b → a ≠ d → ¬inner a b → ¬inner a d → b = d)
    (groups : ∀ a b, a ≠ b → ¬inner a b →
      g a = g b ∧ (a = z → g a = true) ∧ (a = w → g a = false))
    (space : (univ.filter fun a => ∃ b, a ≠ b ∧ ¬inner a b).card < 2*j ∨
      ((∃ b, z ≠ b ∧ ¬inner z b) ∧ (∃ b, w ≠ b ∧ ¬inner w b))) :
    ∃ c : I → I → I, (∀ a b, c a b = c b a) ∧ (∀ a b d, c a b = c a d → b = d) ∧
      (∀ a, c a a = a) ∧
      (∀ a b d, cross a b → cross a d → a ≠ b → a ≠ d → b = d) ∧
      (∀ a d, cross a d → a ≠ d → (if g a then w else z) ≠ a) ∧
      (∀ a b d, inner a b → cross a d → a ≠ d → c a b ≠ (if g a then w else z)) := by
  classical
  let m (a : I) : I := if h : ∃ b, a ≠ b ∧ ¬inner a b then h.choose else a
  have spec (a b : I) (hab : a ≠ b) (h : ¬inner a b) : m a = b := by
    have hex : ∃ b, a ≠ b ∧ ¬inner a b := ⟨b, hab, h⟩
    exact (dif_pos hex).trans
      (missing a _ b hex.choose_spec.1 hab hex.choose_spec.2 h)
  have mne (a : I) (ha : m a ≠ a) : ¬inner a (m a) := by
    by_cases h : ∃ b, a ≠ b ∧ ¬inner a b
    · have he : m a = h.choose := dif_pos h
      rw [he]
      exact h.choose_spec.2
    · exact (ha (dif_neg h)).elim
  have hm : Function.Involutive m := by
    intro a
    by_cases ha : m a = a
    · exact (congrArg m ha).trans ha
    · exact spec (m a) a ha (fun h => mne a ha (symm h))
  have cardCross (a : I) :
      Fintype.card {b // cross a b} = Fintype.card {b // ¬inner a b} := by
    have h := Fintype.card_congr (Equiv.sumCompl (inner a))
    rw [Fintype.card_sum, hI] at h
    have hd := degree a
    omega
  have cardMissing (a : I) : Fintype.card {b // ¬inner a b} ≤ 2 := by
    let f (b : {b // ¬inner a b}) : Bool := decide (a = b.val)
    have inj : Function.Injective f := by
      intro b d he
      apply Subtype.ext
      have h : (a = (b : I)) ↔ a = (d : I) := by
        simpa only [f, decide_eq_decide] using he
      by_cases hb : a = b.val
      · exact hb.symm.trans (h.mp hb)
      · exact missing a b d hb (fun hd => hb (h.mpr hd)) b.property d.property
    simpa using Fintype.card_le_of_injective f inj
  have crossNe (a d : I) (hd : cross a d) (hne : a ≠ d) : m a ≠ a := by
    intro ha
    have missSubsingleton : Subsingleton {b // ¬inner a b} := ⟨fun b d => by
      have eq (b : {b // ¬inner a b}) : a = b.val := by
        by_contra h
        exact h (ha.symm.trans (spec a b h b.property))
      exact Subtype.ext ((eq b).symm.trans (eq d))⟩
    have hc : Fintype.card {b // cross a b} ≤ 1 :=
      (cardCross a).trans_le (Fintype.card_le_one_iff_subsingleton.mpr missSubsingleton)
    have : Subsingleton {b // cross a b} := Fintype.card_le_one_iff_subsingleton.mp hc
    exact hne (congrArg Subtype.val (Subsingleton.elim
      (⟨a, diagonal a⟩ : {b // cross a b}) ⟨d, hd⟩))
  have moves (a) : m a ≠ a ↔ ∃ b, a ≠ b ∧ ¬inner a b := by
    constructor
    · intro h; exact ⟨m a, Ne.symm h, mne _ h⟩
    · rintro ⟨b, hb, bad⟩ e
      exact hb (e.symm.trans (spec a b hb bad))
  have room : (univ.filter fun a => m a ≠ a).card < 2*j ∨ m z ≠ z ∧ m w ≠ w := by
    simpa only [moves] using space
  have eqg (a) (h : m a ≠ a) := groups a (m a) (Ne.symm h) (mne a h)
  obtain ⟨e, he⟩ := pack j hj hI z w ne m hm g (fun a h => (eqg a h).1)
    (fun h => (eqg _ h).2.1 rfl) (fun h => (eqg _ h).2.2 rfl) room
  obtain ⟨c, sym, inj, dc, mid⟩ := rotational j e
  refine ⟨c, sym, inj, dc, ?_, ?_, ?_⟩
  · intro a b d hb hd hab had
    by_contra hbd
    let f (i : Fin 3) : {b // cross a b} :=
      (![⟨a, diagonal a⟩, ⟨b, hb⟩, ⟨d, hd⟩] : Fin 3 → {b // cross a b}) i
    have inj : Function.Injective f := by
      intro i k h
      have hv := congrArg (Subtype.val : {b // cross a b} → I) h
      fin_cases i <;> fin_cases k <;> simp [f] at hv ⊢ <;> grind
    have hc := Fintype.card_le_of_injective f inj
    rw [Fintype.card_fin, cardCross] at hc
    have hBound := cardMissing a
    omega
  · intro a d hd had h
    have h0 := eqg a (crossNe a d hd had)
    split at h
    · rename_i hg; exact Bool.noConfusion (hg.symm.trans (h0.2.2 h.symm))
    · rename_i hg; exact hg (h0.2.1 h.symm)
  · intro a b d hab hd had h
    have ha := crossNe a d hd had
    have mm := mid _ _ _ (he a ha)
    exact mne a ha ((inj _ _ _ (h.trans mm.symm)) ▸ hab)

private def colour {I : Type} [DecidableEq I] (bonus : I → I)
    (left right : I → I → I) : Sum I I → Sum I I → I
  | .inl a, .inl b => left a b
  | .inr a, .inr b => right a b
  | .inl a, .inr b => if a = b then a else bonus a
  | .inr b, .inl a => if a = b then a else bonus a

private theorem incident {I : Type} [DecidableEq I] (bonus : I → I)
    (inner : I → I → Prop) (cross : I → I → Prop) (c : I → I → I)
    (injectiveOnNeighbours : ∀ a b d, inner a b → inner a d → c a b = c a d → b = d)
    (avoidDiagonal : ∀ a b, inner a b → c a b ≠ a)
    (avoidBonus : ∀ a b d, inner a b → cross a d → a ≠ d → c a b ≠ bonus a)
    (uniqueExtra : ∀ a b d, cross a b → cross a d → a ≠ b → a ≠ d → b = d)
    (unused : ∀ a d, cross a d → a ≠ d → bonus a ≠ a)
    (a : I) (u v : Sum I I) :
    (Sum.elim (inner a) (cross a) u) → (Sum.elim (inner a) (cross a) v) →
    Sum.elim (c a) (fun b => if a = b then a else bonus a) u =
      Sum.elim (c a) (fun b => if a = b then a else bonus a) v → u = v := by
  cases u with
  | inl b =>
    cases v with
    | inl d =>
      intro hb hd he
      exact congrArg Sum.inl (injectiveOnNeighbours a b d hb hd he)
    | inr d =>
      intro hb hd he
      by_cases h : a = d
      · exact (avoidDiagonal a b hb (by simpa [h] using he)).elim
      · exact (avoidBonus a b d hb hd h (by simpa [h] using he)).elim
  | inr b =>
    cases v with
    | inl d =>
      intro hb hd he
      by_cases h : a = b
      · exact (avoidDiagonal a d hd (by simpa [h] using he.symm)).elim
      · exact (avoidBonus a d b hd hb h (by simpa [h] using he.symm)).elim
    | inr d =>
      intro hb hd he
      change cross a b at hb
      change cross a d at hd
      change (if a = b then a else bonus a) = (if a = d then a else bonus a) at he
      by_cases hab : a = b <;> by_cases had : a = d
      · exact congrArg Sum.inr (hab.symm.trans had)
      · have haz : a = bonus a := by simpa only [if_pos hab, if_neg had] using he
        exact (unused a d hd had haz.symm).elim
      · have haz : a = bonus a := by simpa only [if_neg hab, if_pos had] using he.symm
        exact (unused a b hb hab haz.symm).elim
      · exact congrArg Sum.inr (uniqueExtra a b d hb hd hab had)

private theorem matching_pair {I : Type} [Fintype I] [DecidableEq I]
    (j : ℕ) (hj : 0 < j) (hI : Fintype.card I = 2*j+1) (G : SimpleGraph (Sum I I))
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree (2*j+1)) (z w : I) (ne : z ≠ w)
    (gL gR : I → Bool)
    (crossMatching : ∀ a : I, G.Adj (.inl a) (.inr a))
    (missingL : ∀ a b d : I, a ≠ b → a ≠ d →
      ¬G.Adj (.inl a) (.inl b) → ¬G.Adj (.inl a) (.inl d) → b = d)
    (missingR : ∀ a b d : I, a ≠ b → a ≠ d →
      ¬G.Adj (.inr a) (.inr b) → ¬G.Adj (.inr a) (.inr d) → b = d)
    (groupsL : ∀ a b : I, a ≠ b → ¬G.Adj (.inl a) (.inl b) →
      gL a = gL b ∧ (a = z → gL a = true) ∧ (a = w → gL a = false))
    (groupsR : ∀ a b : I, a ≠ b → ¬G.Adj (.inr a) (.inr b) →
      gR a = gR b ∧ (a = z → gR a = true) ∧ (a = w → gR a = false))
    (link : ∀ a b : I, G.Adj (.inl a) (.inr b) → a ≠ b → gL a = gR b)
    (spaceL : (univ.filter fun a : I => ∃ b, a ≠ b ∧ ¬G.Adj (.inl a) (.inl b)).card < 2*j ∨
      ((∃ b, z ≠ b ∧ ¬G.Adj (.inl z) (.inl b)) ∧ (∃ b, w ≠ b ∧ ¬G.Adj (.inl w) (.inl b))))
    (spaceR : (univ.filter fun a : I => ∃ b, a ≠ b ∧ ¬G.Adj (.inr a) (.inr b)).card < 2*j ∨
      ((∃ b, z ≠ b ∧ ¬G.Adj (.inr z) (.inr b)) ∧ (∃ b, w ≠ b ∧ ¬G.Adj (.inr w) (.inr b)))) :
    ∃ c : Sum I I → Sum I I → I, (∀ a b, c a b = c b a) ∧
      ∀ a b d, G.Adj a b → G.Adj a d → c a b = c a d → b = d := by
  have deg (v : Sum I I) :
      Fintype.card {b : I // G.Adj v (.inl b)} +
        Fintype.card {b : I // G.Adj v (.inr b)} = 2*j+1 := by
    have he := Fintype.card_congr (Equiv.subtypeSum (p := G.Adj v))
    rw [Fintype.card_sum] at he
    exact he.symm.trans ((G.card_neighborSet_eq_degree v).trans (hG.degree_eq v))
  obtain ⟨l, ls, li, ld, ul, fl, al⟩ := sideColour j hj hI z w ne gL
    (fun a b => G.Adj (.inl a) (.inl b)) (fun a b => G.Adj (.inl a) (.inr b))
    (fun h => G.adj_symm h) (fun a => deg (.inl a)) crossMatching missingL groupsL spaceL
  obtain ⟨r, rs, ri, rd, ur, fr, ar⟩ := sideColour j hj hI z w ne gR
    (fun a b => G.Adj (.inr a) (.inr b)) (fun a b => G.Adj (.inr a) (.inl b))
    (fun h => G.adj_symm h) (fun a => (Nat.add_comm _ _).trans (deg (.inr a)))
    (fun a => G.adj_symm (crossMatching a)) missingR groupsR spaceR
  let bl (a) := if gL a then w else z
  let br (a) := if gR a then w else z
  refine ⟨colour bl l r, ?_, ?_⟩
  · rintro (a | a) (b | b)
    · exact ls a b
    · rfl
    · rfl
    · exact rs a b
  intro a b d hab had he
  cases a with
  | inl a =>
    have h := incident bl (fun a b => G.Adj (.inl a) (.inl b))
      (fun a b => G.Adj (.inl a) (.inr b)) l (fun a b d _ _ => li a b d)
      (fun a b u v => G.ne_of_adj u (congrArg Sum.inl (li a b a (v.trans (ld a).symm)).symm))
      al ul fl a b d
    exact h (by cases b <;> exact hab) (by cases d <;> exact had) (by cases b <;> cases d <;> exact he)
  | inr a =>
    have eqv (b : Sum I I) (h : G.Adj (.inr a) b) : colour bl l r (.inr a) b =
        Sum.elim (fun b => if a = b then a else br a) (r a) b := by
      cases b with
      | inl b =>
        by_cases e : b = a
        · simp [colour, e]
        · simp [colour, e, Ne.symm e, bl, br, link b a h.symm e]
      | inr b => rfl
    have h := incident br (fun a b => G.Adj (.inr a) (.inr b))
      (fun a b => G.Adj (.inr a) (.inl b)) r (fun a b d _ _ => ri a b d)
      (fun a b u v => G.ne_of_adj u (congrArg Sum.inr (ri a b a (v.trans (rd a).symm)).symm))
      ar ur fr a b.swap d.swap
    have h' := h (by cases b <;> exact hab) (by cases d <;> exact had)
      (by rw [eqv b hab, eqv d had] at he; cases b <;> cases d <;> exact he)
    simpa using congrArg Sum.swap h'

lemma coloring_of_pair' {V α : Type*} (G : SimpleGraph V) (c : V → V → α) (hs : ∀ x y, c x y = c y x)
    (hc : ∀ v y z, G.Adj v y → G.Adj v z → c v y = c v z → y = z) :
    Nonempty (G.lineGraph.Coloring α) := by
  refine ⟨Coloring.mk (fun e => Sym2.lift ⟨c, hs⟩ e.val) ?_⟩
  rintro ⟨e1, h1⟩ ⟨e2, h2⟩ hadj heq
  rw [lineGraph_adj_iff_exists] at hadj
  obtain ⟨hne, v, hv1, hv2⟩ := hadj
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hv1
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hv2
  simp only [Sym2.lift_mk] at heq
  obtain rfl := hc v y z h1 h2 heq
  exact hne rfl

private theorem transport {V I : Type} [Fintype I] [DecidableEq V] [DecidableEq I]
    (S : Finset V) (f : I → V) (hi : Function.Injective f) (inS : ∀ i, f i ∈ S)
    (onto : ∀ x ∈ S, ∃ i, f i = x) (G : SimpleGraph V) [DecidableRel G.Adj]
    (z w : I) (j : ℕ)
    (room : (S.filter fun x => ∃ y ∈ S, y ≠ x ∧ ¬G.Adj x y).card < 2*j ∨
      (∃ y ∈ S, ∃ v ∈ S, y ≠ f z ∧ v ≠ f w ∧ ¬G.Adj (f z) y ∧ ¬G.Adj (f w) v)) :
    (univ.filter fun a => ∃ b, a ≠ b ∧ ¬G.Adj (f a) (f b)).card < 2*j ∨
      ((∃ b, z ≠ b ∧ ¬G.Adj (f z) (f b)) ∧ (∃ b, w ≠ b ∧ ¬G.Adj (f w) (f b))) := by
  rcases room with h|⟨y, hy, v, hv, ney, nev, nay, nav⟩
  · left
    refine lt_of_le_of_lt (card_le_card_of_injOn f ?_ hi.injOn) h
    intro a ha
    obtain ⟨b, hne, hn⟩ := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨inS a, f b, inS b, Ne.symm (hi.ne hne), hn⟩
  · obtain ⟨a, rfl⟩ := onto _ hy
    obtain ⟨b, rfl⟩ := onto _ hv
    right
    exact ⟨⟨a, fun h => ney (congrArg f h.symm), nay⟩, ⟨b, fun h => nev (congrArg f h.symm), nav⟩⟩

end OneFactorization.TwoGroups

open OneFactorization.TwoGroups SimpleGraph Finset

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hodd hn G _ hreg A f grp a0 a1 hA hf hinj hm link groups h0 h1 hne roomA roomB
  classical
  obtain ⟨j, hj⟩ := hodd
  let I := {x // x ∈ A}
  have hIn : Fintype.card I = n := by simp [I, hA]
  have hI : Fintype.card I = 2 * j + 1 := hIn.trans hj
  have fout : ∀ a : I, f a.1 ∈ Aᶜ := fun a => Finset.mem_compl.2 (hf a.1 a.2).1
  let e : Sum I I → Fin (2 * n) := Sum.elim (fun a => a.1) (fun a => f a.1)
  have einj : Function.Injective e := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · have h' : a.1 = f b.1 := h
      exact ((hf b.1 b.2).1 (h' ▸ a.2)).elim
    · have h' : f a.1 = b.1 := h
      exact ((hf a.1 a.2).1 (h'.symm ▸ b.2)).elim
    · exact congrArg Sum.inr (Subtype.ext (hinj a.2 b.2 h))
  have ebij : Function.Bijective e := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨einj, ?_⟩
    simp only [Fintype.card_sum, hIn, Fintype.card_fin]; ring
  let E := Equiv.ofBijective e ebij
  have hE : ∀ u, E u = e u := fun _ => rfl
  let G' : SimpleGraph (Sum I I) := G.comap e
  have hreg' : G'.IsRegularOfDegree (2 * j + 1) := by
    intro u
    have hdeg : G'.degree u = G.degree (e u) := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
      exact Fintype.card_congr (Equiv.subtypeEquiv E (fun v => Iff.rfl))
    rw [hdeg, hreg (e u), hj]
  have ne_of : ∀ a b : I, a ≠ b → a.1 ≠ b.1 := fun a b h h' => h (Subtype.ext h')
  have fne_of : ∀ a b : I, a ≠ b → f a.1 ≠ f b.1 := fun a b h h' => h (Subtype.ext (hinj a.2 b.2 h'))
  let z : I := ⟨a0,h0⟩
  let w : I := ⟨a1,h1⟩
  let gL (a : I) := grp a.1
  let gR (a : I) := grp (f a.1)
  have out (a : I) := (hf a.1 a.2).1
  have onto (x) (hx : x ∈ Aᶜ) : ∃ a : I, f a.1 = x := by
    obtain ⟨a|a, ha⟩ := ebij.2 x
    · exact (mem_compl.mp hx (by rw [← ha]; exact a.2)).elim
    · exact ⟨a, ha⟩
  have hsize : n-1 = 2*j := by omega
  rw [hsize] at roomA roomB
  have spaceL := transport A (fun a : I => a.1) (fun _ _ h => Subtype.ext h)
    (fun a => a.2) (fun x hx => ⟨⟨x,hx⟩,rfl⟩) G z w j (by
      rcases roomA with h|h
      · left; refine lt_of_eq_of_lt (congrArg Finset.card ?_) h
        congr 1
      · exact Or.inr h)
  have spaceR := transport Aᶜ (fun a : I => f a.1) (fun a b h => Subtype.ext (hinj a.2 b.2 h))
    fout onto G z w j (by
      rcases roomB with h|h
      · left; refine lt_of_eq_of_lt (congrArg Finset.card ?_) h
        congr 1
      · right; simpa only [z, w, mem_compl] using h)
  have sameL (a b : I) : a.1 ∈ A ↔ b.1 ∈ A := iff_of_true a.2 b.2
  have sameR (a b : I) : f a.1 ∈ A ↔ f b.1 ∈ A := iff_of_false (out a) (out b)
  have missL (a b d : I) (hab : a ≠ b) (had : a ≠ d)
      (h : ¬G.Adj a.1 b.1) (h' : ¬G.Adj a.1 d.1) : b = d :=
    Subtype.ext (hm _ _ _ (sameL a b) (sameL a d) (ne_of a b hab) (ne_of a d had) h h')
  have missR (a b d : I) (hab : a ≠ b) (had : a ≠ d)
      (h : ¬G.Adj (f a.1) (f b.1)) (h' : ¬G.Adj (f a.1) (f d.1)) : b = d :=
    Subtype.ext (hinj b.2 d.2 (hm _ _ _ (sameR a b) (sameR a d) (fne_of a b hab) (fne_of a d had) h h'))
  have groupsL (a b : I) (hab : a ≠ b) (h : ¬G.Adj a.1 b.1) :
      gL a = gL b ∧ (a = z → gL a = true) ∧ (a = w → gL a = false) := by
    obtain ⟨hg, hz, hw⟩ := groups _ _ (sameL a b) (ne_of a b hab) h
    exact ⟨hg, fun e => hz (Or.inl (congrArg Subtype.val e)), fun e => hw (Or.inl (congrArg Subtype.val e))⟩
  have groupsR (a b : I) (hab : a ≠ b) (h : ¬G.Adj (f a.1) (f b.1)) :
      gR a = gR b ∧ (a = z → gR a = true) ∧ (a = w → gR a = false) := by
    obtain ⟨hg, hz, hw⟩ := groups _ _ (sameR a b) (fne_of a b hab) h
    exact ⟨hg, fun e => hz (Or.inr (congrArg (fun c : I => f c.1) e)),
      fun e => hw (Or.inr (congrArg (fun c : I => f c.1) e))⟩
  obtain ⟨c, hcs, hcp⟩ := matching_pair j (by omega) hI G' hreg' z w
    (fun e => hne (congrArg Subtype.val e)) gL gR (fun a => (hf _ a.2).2)
    missL missR groupsL groupsR (fun a b h hab => link _ a.2 _ (out b) h (Ne.symm (fne_of a b hab)))
    spaceL spaceR
  let q : I ≃ Fin n := Fintype.equivFinOfCardEq hIn
  refine coloring_of_pair' G (fun x y => q (c (E.symm x) (E.symm y))) (fun x y => by rw [hcs]) ?_
  intro v y w hvy hvw h
  have h' := q.injective h
  have ad : ∀ x : Fin (2 * n), G.Adj v x → G'.Adj (E.symm v) (E.symm x) := by
    intro x hx
    change G.Adj (e (E.symm v)) (e (E.symm x))
    rw [← hE, ← hE, E.apply_symm_apply, E.apply_symm_apply]; exact hx
  have := hcp _ _ _ (ad y hvy) (ad w hvw) h'
  simpa using congrArg E this
