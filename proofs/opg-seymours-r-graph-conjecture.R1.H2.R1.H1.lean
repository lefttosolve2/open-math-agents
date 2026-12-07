import OMAReductions.R_opg_seymours_r_graph_conjecture_R1_H2_R1

namespace VizingProof

section Graph
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (ends : E → Sym2 V) {k : ℕ}

def Proper (c : E → Option (Fin k)) : Prop :=
  ∀ e f, e ≠ f → (∃ v, v ∈ ends e ∧ v ∈ ends f) → ∀ a, c e = some a → c f ≠ some a

def Free (c : E → Option (Fin k)) (v : V) (a : Fin k) : Prop :=
  ∀ e, v ∈ ends e → c e ≠ some a

lemma exists_free (hdeg : ∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card + 1 ≤ k)
    (c : E → Option (Fin k)) (v : V) : ∃ a : Fin k, Free ends c v a := by
  classical
  let inc : Finset E := Finset.univ.filter fun e => v ∈ ends e
  let used : Finset (Fin k) := Finset.univ.filter fun a => ∃ e ∈ inc, c e = some a
  have hle : used.card ≤ inc.card := by
    have hsub : used ⊆ inc.biUnion (fun e => match c e with | some a => {a} | none => ∅) := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨_, e, he, hce⟩
      exact Finset.mem_biUnion.mpr ⟨e, he, by simp [hce]⟩
    calc used.card
        ≤ (inc.biUnion (fun e => match c e with | some a => {a} | none => ∅)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ e ∈ inc, (match c e with | some a => ({a} : Finset (Fin k)) | none => ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ inc, 1 := by
          refine Finset.sum_le_sum fun e _ => ?_
          cases c e <;> simp
      _ = inc.card := by simp
  have hlt : used.card < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h1 := hdeg v
    have h2 : inc.card = (Finset.univ.filter fun e => v ∈ ends e).card := rfl
    omega
  have hex : ∃ a : Fin k, a ∉ used := by
    by_contra h
    push Not at h
    exact (not_le_of_gt hlt) (Finset.card_le_card fun a _ => h a)
  rcases hex with ⟨a, ha⟩
  refine ⟨a, fun e he hce => ha ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, hce⟩

lemma sym2_exists_eq (z : Sym2 V) : ∃ a b : V, z = s(a, b) :=
  Sym2.ind (f := fun z => ∃ a b : V, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) z

lemma getElem_congr_idx {l : List V} {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (h : i = j) : l[i] = l[j] := by
  subst h; rfl

def ABAdj (c : E → Option (Fin k)) (α β : Fin k) (x y : V) : Prop :=
  ∃ e, ends e = s(x, y) ∧ (c e = some α ∨ c e = some β)

lemma abAdj_symm {c : E → Option (Fin k)} {α β : Fin k} {x y : V}
    (h : ABAdj ends c α β x y) : ABAdj ends c α β y x := by
  rcases h with ⟨e, he, hc⟩
  exact ⟨e, by rw [he, Sym2.eq_swap], hc⟩

lemma abAdj_ne (hloop : ∀ e, ¬ (ends e).IsDiag) {c : E → Option (Fin k)} {α β : Fin k} {x y : V}
    (h : ABAdj ends c α β x y) : x ≠ y := by
  rcases h with ⟨e, he, _⟩
  intro hxy
  subst hxy
  exact hloop e (by rw [he]; simp)

lemma abAdj_unique_of_color (hloop : ∀ e, ¬ (ends e).IsDiag)
    {c : E → Option (Fin k)} (hprop : Proper ends c) {a : Fin k} {x y z : V}
    {e1 e2 : E} (h1 : ends e1 = s(x, y)) (h2 : ends e2 = s(x, z))
    (hc1 : c e1 = some a) (hc2 : c e2 = some a) : y = z := by
  have heq : e1 = e2 := by
    by_contra hne
    exact hprop e1 e2 hne ⟨x, by rw [h1]; simp, by rw [h2]; simp⟩ a hc1 hc2
  subst heq
  rw [h1] at h2
  rcases Sym2.eq_iff.mp h2 with ⟨_, hyz⟩ | ⟨hxz, hxy⟩
  · exact hyz
  · exfalso
    exact hloop e1 (by rw [h1, hxy]; simp)

lemma abAdj_at_most_one_of_free (hloop : ∀ e, ¬ (ends e).IsDiag)
    {c : E → Option (Fin k)} (hprop : Proper ends c) {α β : Fin k}
    {x y z : V} (hfree : Free ends c x α ∨ Free ends c x β)
    (hy : ABAdj ends c α β x y) (hz : ABAdj ends c α β x z) : y = z := by
  rcases hy with ⟨e1, he1, hc1⟩
  rcases hz with ⟨e2, he2, hc2⟩
  rcases hfree with hα | hβ
  · have h1 : c e1 = some β := hc1.resolve_left (hα e1 (by rw [he1]; simp))
    have h2 : c e2 = some β := hc2.resolve_left (hα e2 (by rw [he2]; simp))
    exact abAdj_unique_of_color ends hloop hprop he1 he2 h1 h2
  · have h1 : c e1 = some α := hc1.resolve_right (hβ e1 (by rw [he1]; simp))
    have h2 : c e2 = some α := hc2.resolve_right (hβ e2 (by rw [he2]; simp))
    exact abAdj_unique_of_color ends hloop hprop he1 he2 h1 h2

lemma abAdj_at_most_two (hloop : ∀ e, ¬ (ends e).IsDiag)
    {c : E → Option (Fin k)} (hprop : Proper ends c) {α β : Fin k}
    {x y1 y2 y3 : V}
    (h1 : ABAdj ends c α β x y1) (h2 : ABAdj ends c α β x y2) (h3 : ABAdj ends c α β x y3) :
    y1 = y2 ∨ y1 = y3 ∨ y2 = y3 := by
  rcases h1 with ⟨e1, he1, hc1⟩
  rcases h2 with ⟨e2, he2, hc2⟩
  rcases h3 with ⟨e3, he3, hc3⟩
  rcases hc1 with hc1 | hc1 <;> rcases hc2 with hc2 | hc2 <;> rcases hc3 with hc3 | hc3
  · exact Or.inl (abAdj_unique_of_color ends hloop hprop he1 he2 hc1 hc2)
  · exact Or.inl (abAdj_unique_of_color ends hloop hprop he1 he2 hc1 hc2)
  · exact Or.inr (Or.inl (abAdj_unique_of_color ends hloop hprop he1 he3 hc1 hc3))
  · exact Or.inr (Or.inr (abAdj_unique_of_color ends hloop hprop he2 he3 hc2 hc3))
  · exact Or.inr (Or.inr (abAdj_unique_of_color ends hloop hprop he2 he3 hc2 hc3))
  · exact Or.inr (Or.inl (abAdj_unique_of_color ends hloop hprop he1 he3 hc1 hc3))
  · exact Or.inl (abAdj_unique_of_color ends hloop hprop he1 he2 hc1 hc2)
  · exact Or.inl (abAdj_unique_of_color ends hloop hprop he1 he2 hc1 hc2)


def IsPath (R : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => R x y ∧ IsPath R (y :: rest)

lemma isPath_getElem {R : V → V → Prop} : ∀ {l : List V}, IsPath R l →
    ∀ i (hi : i + 1 < l.length), R l[i] l[i + 1]
  | [], _, i, hi => by simp at hi
  | [_], _, i, hi => by simp at hi
  | x :: y :: rest, ⟨hxy, hrest⟩, 0, _ => hxy
  | x :: y :: rest, ⟨_, hrest⟩, i + 1, hi => isPath_getElem hrest i (by simpa using hi)

lemma isPath_cons {R : V → V → Prop} {x y : V} : ∀ {T : List V},
    IsPath R T → T.head? = some y → R x y → IsPath R (x :: T)
  | [], _, h, _ => by simp at h
  | y' :: T', hT, h, hr => by
    simp only [List.head?_cons, Option.some.injEq] at h
    rw [← h] at hr
    show R x y' ∧ IsPath R (y' :: T')
    exact ⟨hr, hT⟩

lemma isPath_append {R : V → V → Prop} {b c : V} (hr : R b c) : ∀ {l : List V},
    IsPath R l → l.getLast? = some b → IsPath R (l ++ [c])
  | [], _, h => by simp at h
  | [x], _, h => by
    simp at h
    rw [h]
    show R b c ∧ IsPath R [c]
    exact ⟨hr, trivial⟩
  | x :: y :: rest, hp, h => by
    have hp' : R x y ∧ IsPath R (y :: rest) := hp
    rw [List.getLast?_cons_cons] at h
    have ih := isPath_append hr hp'.2 h
    show R x y ∧ IsPath R (y :: rest ++ [c])
    exact ⟨hp'.1, ih⟩

lemma isPath_drop {R : V → V → Prop} : ∀ (r : List V) (n : ℕ), IsPath R r → IsPath R (r.drop n)
  | [], _, _ => by simp [IsPath]
  | _ :: _, 0, h => h
  | [_], _ + 1, _ => by simp [IsPath]
  | x :: y :: ys, n + 1, h => by
    have h' : R x y ∧ IsPath R (y :: ys) := h
    exact isPath_drop (y :: ys) n h'.2

lemma isPath_shortcut {R : V → V → Prop} : ∀ (a : ℕ) (m : List V) (b : ℕ) (hab : a < b)
    (hb : b < m.length), IsPath R m → m[a]'(Nat.lt_trans hab hb) = m[b] →
    IsPath R (m.take a ++ m.drop b)
  | 0, m, b, _, _, hp, _ => by simpa using isPath_drop m b hp
  | _ + 1, [], _, _, hb, _, _ => by simp at hb
  | _ + 1, _ :: _, 0, hab, _, _, _ => by omega
  | a + 1, x :: xs, b + 1, hab, hb, hp, heq => by
    have hb' : b < xs.length := by simpa using hb
    have hpxs : IsPath R xs := isPath_drop (x :: xs) 1 hp
    have heq' : xs[a]'(by omega) = xs[b] := by simpa using heq
    have ih := isPath_shortcut a xs b (by omega) hb' hpxs heq'
    have hx0 : 0 < xs.length := by omega
    have hr : R x (xs[0]'hx0) := by
      have := isPath_getElem hp 0 (by simp only [List.length_cons]; omega)
      simpa using this
    show IsPath R (x :: (xs.take a ++ xs.drop b))
    refine isPath_cons ih ?_ hr
    cases a with
    | zero =>
      rw [List.take_zero, List.nil_append, List.head?_drop, List.getElem?_eq_getElem hb', ← heq']
    | succ a' =>
      cases xs with
      | nil => simp at hx0
      | cons y ys => simp

lemma exists_nodup_path {R : V → V → Prop} {u v : V}
    (h : Relation.ReflTransGen R u v) :
    ∃ l : List V, l.Nodup ∧ IsPath R l ∧ l.head? = some u ∧ l.getLast? = some v := by
  classical
  have hex : ∃ n, ∃ l : List V, l.length = n ∧ IsPath R l ∧ l.head? = some u ∧
      l.getLast? = some v := by
    induction h with
    | refl => exact ⟨1, [u], rfl, trivial, rfl, rfl⟩
    | @tail b c _ hstep ih =>
      rcases ih with ⟨n, l, hlen, hp, hhead, hlast⟩
      refine ⟨n + 1, l ++ [c], by simp [hlen], isPath_append hstep hp hlast, ?_, by simp⟩
      cases l with
      | nil => simp at hhead
      | cons x xs => simpa using hhead
  obtain ⟨l, hlen, hp, hhead, hlast⟩ := Nat.find_spec hex
  refine ⟨l, ?_, hp, hhead, hlast⟩
  by_contra hnd
  have hex2 : ∃ i j, ∃ (hi : i < l.length) (hj : j < l.length), l[i] = l[j] ∧ i < j := by
    by_contra hcon
    apply hnd
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    rcases Nat.lt_trichotomy a.1 b.1 with h1 | h1 | h1
    · exact (hcon ⟨a.1, b.1, a.2, b.2, hab, h1⟩).elim
    · exact Fin.ext h1
    · exact (hcon ⟨b.1, a.1, b.2, a.2, hab.symm, h1⟩).elim
  obtain ⟨i, j, hi, hj, heq, hij⟩ := hex2
  have hl'_lt : (l.take i ++ l.drop j).length < Nat.find hex := by
    have h1 : (l.take i ++ l.drop j).length = min i l.length + (l.length - j) := by simp
    omega
  have hl'_path : IsPath R (l.take i ++ l.drop j) := isPath_shortcut i l j hij hj hp heq
  have hl0 : ∀ h0 : 0 < l.length, l[0] = u := by
    intro h0
    cases l with
    | nil => simp at h0
    | cons x xs => simpa using hhead
  have hl'_head : (l.take i ++ l.drop j).head? = some u := by
    cases i with
    | zero =>
      rw [List.take_zero, List.nil_append, List.head?_drop, List.getElem?_eq_getElem hj, ← heq,
        hl0]
    | succ i' =>
      cases l with
      | nil => simp at hhead
      | cons x xs => simpa using hhead
  have hl'_last : (l.take i ++ l.drop j).getLast? = some v := by
    rw [List.getLast?_append, List.getLast?_drop, if_neg (show ¬ l.length ≤ j by omega), hlast]
    rfl
  exact Nat.find_min hex hl'_lt ⟨_, rfl, hl'_path, hl'_head, hl'_last⟩

lemma kempe_aux (hloop : ∀ e, ¬ (ends e).IsDiag)
    {c : E → Option (Fin k)} (hprop : Proper ends c) {α β : Fin k}
    {u v1 v2 : V} (hvne : v1 ≠ v2)
    (hu : Free ends c u α) (h1 : Free ends c v1 β)
    (p q : List V) (hpnd : p.Nodup) (hpp : IsPath (ABAdj ends c α β) p)
    (hph : p.head? = some u) (hpl : p.getLast? = some v1)
    (hqnd : q.Nodup) (hqp : IsPath (ABAdj ends c α β) q)
    (hqh : q.head? = some u) (hql : q.getLast? = some v2)
    (hlen : p.length ≤ q.length) : False := by
  have hp0 : ∀ h : 0 < p.length, p[0] = u := by
    intro h
    cases p with
    | nil => simp at h
    | cons x xs => simpa using hph
  have hq0 : ∀ h : 0 < q.length, q[0] = u := by
    intro h
    cases q with
    | nil => simp at h
    | cons x xs => simpa using hqh
  have hprefix : ∀ i (hi : i < p.length), p[i] = q[i]'(Nat.lt_of_lt_of_le hi hlen) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      match i, ih with
      | 0, _ =>
        intro hi
        rw [hp0 hi, hq0 (Nat.lt_of_lt_of_le hi hlen)]
      | 1, _ =>
        intro hi
        have ha1 : ABAdj ends c α β u p[1] := by
          have := isPath_getElem hpp 0 hi
          rwa [hp0 (by omega)] at this
        have ha2 : ABAdj ends c α β u (q[1]'(Nat.lt_of_lt_of_le hi hlen)) := by
          have := isPath_getElem hqp 0 (Nat.lt_of_lt_of_le hi hlen)
          rwa [hq0 (by omega)] at this
        exact abAdj_at_most_one_of_free ends hloop hprop (Or.inl hu) ha1 ha2
      | i' + 2, ih =>
        intro hi
        have hprev : p[i' + 1] = q[i' + 1]'(by omega) := ih (i' + 1) (by omega) (by omega)
        have hprev2 : p[i'] = q[i']'(by omega) := ih i' (by omega) (by omega)
        have ha0 : ABAdj ends c α β p[i' + 1] p[i'] :=
          abAdj_symm ends (isPath_getElem hpp i' (by omega))
        have ha1 : ABAdj ends c α β p[i' + 1] p[i' + 2] := isPath_getElem hpp (i' + 1) hi
        have ha2 : ABAdj ends c α β p[i' + 1] (q[i' + 2]'(by omega)) := by
          rw [hprev]
          exact isPath_getElem hqp (i' + 1) (by omega)
        rcases abAdj_at_most_two ends hloop hprop ha0 ha1 ha2 with h | h | h
        · exact absurd ((hpnd.getElem_inj_iff).mp h) (by omega)
        · rw [hprev2] at h
          exact absurd ((hqnd.getElem_inj_iff).mp h) (by omega)
        · exact h
  have hp_pos : 0 < p.length := by
    cases p with
    | nil => simp at hph
    | cons x xs => simp
  have hplast : p[p.length - 1] = v1 := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (l := p) (i := p.length - 1) (by omega)] at hpl
    exact Option.some.inj hpl
  rcases Nat.lt_or_eq_of_le hlen with hlt | heq
  · have hq_at : q[p.length - 1]'(by omega) = v1 := by
      rw [← hprefix (p.length - 1) (by omega)]
      exact hplast
    by_cases h1len : p.length = 1
    · have hu1 : u = v1 := by
        rw [← hp0 hp_pos, ← hplast]
        exact getElem_congr_idx hp_pos (by omega) (by omega)
      have hadj : ABAdj ends c α β u (q[1]'(by omega)) := by
        have := isPath_getElem hqp 0 (by omega)
        rwa [hq0 (by omega)] at this
      rcases hadj with ⟨e, he, hc | hc⟩
      · exact hu e (by rw [he]; simp) hc
      · exact h1 e (by rw [he, ← hu1]; simp) hc
    · have ha1 : ABAdj ends c α β v1 (q[p.length - 2]'(by omega)) := by
        have h := abAdj_symm ends (isPath_getElem hqp (p.length - 2) (by omega))
        rwa [getElem_congr_idx (l := q) (i := p.length - 2 + 1) (j := p.length - 1)
          (by omega) (by omega) (by omega), hq_at] at h
      have ha2 : ABAdj ends c α β v1 (q[p.length]'(by omega)) := by
        have h := isPath_getElem hqp (p.length - 1) (by omega)
        rwa [getElem_congr_idx (l := q) (i := p.length - 1 + 1) (j := p.length)
          (by omega) (by omega) (by omega), hq_at] at h
      have heq_n := abAdj_at_most_one_of_free ends hloop hprop (Or.inr h1) ha1 ha2
      have := (hqnd.getElem_inj_iff).mp heq_n
      omega
  · have hqlast : q[q.length - 1]'(by omega) = v2 := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (l := q) (i := q.length - 1) (by omega)] at hql
      exact Option.some.inj hql
    have h := hprefix (p.length - 1) (by omega)
    rw [hplast, getElem_congr_idx (l := q) (i := p.length - 1) (j := q.length - 1)
      (by omega) (by omega) (by omega), hqlast] at h
    exact hvne h

lemma kempe_disjoint_endpoints (hloop : ∀ e, ¬ (ends e).IsDiag)
    {c : E → Option (Fin k)} (hprop : Proper ends c) {α β : Fin k}
    {u v1 v2 : V} (hvne : v1 ≠ v2)
    (hu : Free ends c u α) (h1 : Free ends c v1 β) (h2 : Free ends c v2 β)
    (hr1 : Relation.ReflTransGen (ABAdj ends c α β) u v1)
    (hr2 : Relation.ReflTransGen (ABAdj ends c α β) u v2) : False := by
  obtain ⟨p, hpnd, hpp, hph, hpl⟩ := exists_nodup_path hr1
  obtain ⟨q, hqnd, hqp, hqh, hql⟩ := exists_nodup_path hr2
  rcases le_total p.length q.length with hlen | hlen
  · exact kempe_aux ends hloop hprop hvne hu h1 p q hpnd hpp hph hpl hqnd hqp hqh hql hlen
  · exact kempe_aux ends hloop hprop hvne.symm hu h2 q p hqnd hqp hqh hql hpnd hpp hph hpl hlen

noncomputable def swapComp (c : E → Option (Fin k)) (α β : Fin k) (u : V) (e : E) :
    Option (Fin k) :=
  haveI := Classical.propDecidable
    (∃ v, v ∈ ends e ∧ Relation.ReflTransGen (ABAdj ends c α β) u v)
  if ∃ v, v ∈ ends e ∧ Relation.ReflTransGen (ABAdj ends c α β) u v then
    (if c e = some α then some β else if c e = some β then some α else c e)
  else c e

lemma swapComp_pos {c : E → Option (Fin k)} {α β : Fin k} {u : V} {e : E}
    (h : ∃ v, v ∈ ends e ∧ Relation.ReflTransGen (ABAdj ends c α β) u v) :
    swapComp ends c α β u e =
      (if c e = some α then some β else if c e = some β then some α else c e) := by
  rw [swapComp, if_pos h]

lemma swapComp_neg {c : E → Option (Fin k)} {α β : Fin k} {u : V} {e : E}
    (h : ¬ ∃ v, v ∈ ends e ∧ Relation.ReflTransGen (ABAdj ends c α β) u v) :
    swapComp ends c α β u e = c e := by
  rw [swapComp, if_neg h]

lemma swapComp_ab_iff {c : E → Option (Fin k)} {α β : Fin k} {u v : V} {e : E}
    (hv : v ∈ ends e) (hce : c e = some α ∨ c e = some β) :
    (∃ w, w ∈ ends e ∧ Relation.ReflTransGen (ABAdj ends c α β) u w) ↔
      Relation.ReflTransGen (ABAdj ends c α β) u v := by
  constructor
  · rintro ⟨w, hw, hrw⟩
    by_cases hvw : w = v
    · rw [← hvw]; exact hrw
    · have hpair : ends e = s(w, v) := (Sym2.mem_and_mem_iff hvw).mp ⟨hw, hv⟩
      exact Relation.ReflTransGen.tail hrw ⟨e, hpair, hce⟩
  · intro hrv
    exact ⟨v, hv, hrv⟩

lemma swapComp_other_color {c : E → Option (Fin k)} {α β : Fin k} {u : V} {e : E}
    (h1 : c e ≠ some α) (h2 : c e ≠ some β) :
    swapComp ends c α β u e = c e := by
  classical
  by_cases h : ∃ v, v ∈ ends e ∧ Relation.ReflTransGen (ABAdj ends c α β) u v
  · rw [swapComp_pos ends h, if_neg h1, if_neg h2]
  · exact swapComp_neg ends h

lemma swapComp_reach_α {c : E → Option (Fin k)} {α β : Fin k} {u v : V} {e : E}
    (hv : v ∈ ends e) (hr : Relation.ReflTransGen (ABAdj ends c α β) u v)
    (hc : c e = some α) : swapComp ends c α β u e = some β := by
  rw [swapComp_pos ends ⟨v, hv, hr⟩, if_pos hc]

lemma swapComp_reach_β {c : E → Option (Fin k)} {α β : Fin k} (hab : α ≠ β) {u v : V} {e : E}
    (hv : v ∈ ends e) (hr : Relation.ReflTransGen (ABAdj ends c α β) u v)
    (hc : c e = some β) : swapComp ends c α β u e = some α := by
  have hcα : c e ≠ some α := by
    rw [hc]; intro h; exact hab (Option.some.inj h).symm
  rw [swapComp_pos ends ⟨v, hv, hr⟩, if_neg hcα, if_pos hc]

lemma swapComp_unreach {c : E → Option (Fin k)} {α β : Fin k} {u v : V} {e : E}
    (hv : v ∈ ends e) (hr : ¬ Relation.ReflTransGen (ABAdj ends c α β) u v) :
    swapComp ends c α β u e = c e := by
  classical
  by_cases hce : c e = some α ∨ c e = some β
  · exact swapComp_neg ends (fun h => hr ((swapComp_ab_iff ends hv hce).mp h))
  · have h' := not_or.mp hce
    exact swapComp_other_color ends h'.1 h'.2

lemma swapComp_reach_some {c : E → Option (Fin k)} {α β : Fin k} (hab : α ≠ β) {u v : V} {g : E}
    (hv : v ∈ ends g) (hr : Relation.ReflTransGen (ABAdj ends c α β) u v) {a : Fin k}
    (h : swapComp ends c α β u g = some a) :
    c g = some (if a = α then β else if a = β then α else a) := by
  classical
  by_cases h1 : c g = some α
  · rw [swapComp_reach_α ends hv hr h1] at h
    have ha : a = β := (Option.some.inj h).symm
    rw [ha, if_neg (Ne.symm hab), if_pos rfl, h1]
  · by_cases h2 : c g = some β
    · rw [swapComp_reach_β ends hab hv hr h2] at h
      have ha : a = α := (Option.some.inj h).symm
      rw [ha, if_pos rfl, h2]
    · rw [swapComp_other_color ends h1 h2] at h
      have ha1 : a ≠ α := fun h' => h1 (by rw [← h']; exact h)
      have ha2 : a ≠ β := fun h' => h2 (by rw [← h']; exact h)
      rw [if_neg ha1, if_neg ha2, h]

lemma swapComp_proper {c : E → Option (Fin k)} (hprop : Proper ends c)
    {α β : Fin k} (hab : α ≠ β) (u : V) : Proper ends (swapComp ends c α β u) := by
  classical
  intro e f hef ⟨v, hve, hvf⟩ a ha hf
  by_cases hrv : Relation.ReflTransGen (ABAdj ends c α β) u v
  · exact hprop e f hef ⟨v, hve, hvf⟩ _ (swapComp_reach_some ends hab hve hrv ha)
      (swapComp_reach_some ends hab hvf hrv hf)
  · rw [swapComp_unreach ends hve hrv] at ha
    rw [swapComp_unreach ends hvf hrv] at hf
    exact hprop e f hef ⟨v, hve, hvf⟩ a ha hf

lemma swapComp_eq_none_iff {c : E → Option (Fin k)} {α β : Fin k} {u : V} {e : E} :
    swapComp ends c α β u e = none ↔ c e = none := by
  classical
  by_cases h1 : c e = some α
  · by_cases h : ∃ v, v ∈ ends e ∧ Relation.ReflTransGen (ABAdj ends c α β) u v
    · rw [swapComp_pos ends h, if_pos h1, h1]; simp
    · rw [swapComp_neg ends h]
  · by_cases h2 : c e = some β
    · by_cases h : ∃ v, v ∈ ends e ∧ Relation.ReflTransGen (ABAdj ends c α β) u v
      · rw [swapComp_pos ends h, if_neg h1, if_pos h2, h2]; simp
      · rw [swapComp_neg ends h]
    · rw [swapComp_other_color ends h1 h2]

lemma swapComp_free_in {c : E → Option (Fin k)} {α β : Fin k} (hab : α ≠ β) {u v : V}
    (hrv : Relation.ReflTransGen (ABAdj ends c α β) u v) :
    (Free ends c v α → Free ends (swapComp ends c α β u) v β) ∧
    (Free ends c v β → Free ends (swapComp ends c α β u) v α) := by
  classical
  constructor
  · intro hf e hve hce
    have h := swapComp_reach_some ends hab hve hrv hce
    rw [if_neg (Ne.symm hab), if_pos rfl] at h
    exact hf e hve h
  · intro hf e hve hce
    have h := swapComp_reach_some ends hab hve hrv hce
    rw [if_pos rfl] at h
    exact hf e hve h

lemma swapComp_free_out {c : E → Option (Fin k)} {α β : Fin k} {u v : V}
    (hrv : ¬ Relation.ReflTransGen (ABAdj ends c α β) u v) (a : Fin k) :
    Free ends c v a → Free ends (swapComp ends c α β u) v a := by
  intro hf e hve hce
  rw [swapComp_unreach ends hve hrv] at hce
  exact hf e hve hce

lemma swapComp_free_other {c : E → Option (Fin k)} {α β : Fin k} {u v : V} {γ : Fin k}
    (hγα : γ ≠ α) (hγβ : γ ≠ β) :
    Free ends c v γ → Free ends (swapComp ends c α β u) v γ := by
  classical
  intro hf e hve hce
  by_cases h1 : c e = some α
  · have : swapComp ends c α β u e = some β ∨ swapComp ends c α β u e = some α := by
      by_cases h : ∃ v, v ∈ ends e ∧ Relation.ReflTransGen (ABAdj ends c α β) u v
      · left; rw [swapComp_pos ends h, if_pos h1]
      · right; rw [swapComp_neg ends h, h1]
    rcases this with h | h
    · rw [h] at hce; exact hγβ (Option.some.inj hce).symm
    · rw [h] at hce; exact hγα (Option.some.inj hce).symm
  · by_cases h2 : c e = some β
    · have : swapComp ends c α β u e = some α ∨ swapComp ends c α β u e = some β := by
        by_cases h : ∃ v, v ∈ ends e ∧ Relation.ReflTransGen (ABAdj ends c α β) u v
        · left; rw [swapComp_pos ends h, if_neg h1, if_pos h2]
        · right; rw [swapComp_neg ends h, h2]
      rcases this with h | h
      · rw [h] at hce; exact hγα (Option.some.inj hce).symm
      · rw [h] at hce; exact hγβ (Option.some.inj hce).symm
    · rw [swapComp_other_color ends h1 h2] at hce
      exact hf e hve hce

def IsFan (c : E → Option (Fin k)) (u : V) (L : List V) : Prop :=
  L.Nodup ∧
  (∀ v ∈ L, ∃ e, ends e = s(u, v)) ∧
  (∀ h : 0 < L.length, ∃ e, ends e = s(u, L[0]) ∧ c e = none) ∧
  (∀ i (hi : i + 1 < L.length),
    ∃ e a, ends e = s(u, L[i + 1]) ∧ c e = some a ∧ Free ends c L[i] a)

lemma shift_fan (hloop : ∀ e, ¬ (ends e).IsDiag) :
    ∀ (n : ℕ) (L : List V) (hlen : L.length = n) (hn : 0 < n)
      (c : E → Option (Fin k)) (u : V) (e0 : E) (γ : Fin k),
      Proper ends c →
      IsFan ends c u L →
      ends e0 = s(u, L[0]'(Nat.lt_of_lt_of_eq hn hlen.symm)) →
      c e0 = none →
      Free ends c u γ →
      Free ends c (L[n - 1]'(Nat.lt_of_lt_of_eq (Nat.sub_lt hn Nat.one_pos) hlen.symm)) γ →
      ∃ c' : E → Option (Fin k), Proper ends c' ∧
        (∀ e, c' e = none ↔ c e = none ∧ e ≠ e0) := by
  classical
  intro n
  induction n with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro L hlen _ c u e0 γ hprop hfan he0 hce0 hfu hflast
    cases m with
    | zero =>
      have hflast' : Free ends c (L[0]'(by omega)) γ := hflast
      let c' : E → Option (Fin k) := fun e => if e = e0 then some γ else c e
      have hγ : ∀ f, f ≠ e0 → ∀ v, v ∈ ends e0 → v ∈ ends f → c f ≠ some γ := by
        intro f _ v hv0 hvf hcf
        rw [he0, Sym2.mem_iff] at hv0
        rcases hv0 with hv | hv
        · rw [hv] at hvf
          exact hfu f hvf hcf
        · rw [hv] at hvf
          exact hflast' f hvf hcf
      refine ⟨c', ?_, ?_⟩
      · intro e f hef ⟨v, hve, hvf⟩ b hb hf
        by_cases he : e = e0
        · have hf0 : f ≠ e0 := fun h => hef (he.trans h.symm)
          have hb' : some γ = some b := by rw [← hb]; simp [c', he]
          have hf' : c f = some b := by rw [← hf]; simp [c', hf0]
          rw [← Option.some.inj hb'] at hf'
          exact hγ f hf0 v (he ▸ hve) hvf hf'
        · by_cases hf0 : f = e0
          · have hb' : c e = some b := by rw [← hb]; simp [c', he]
            have hf' : some γ = some b := by rw [← hf]; simp [c', hf0]
            rw [← Option.some.inj hf'] at hb'
            exact hγ e he v (hf0 ▸ hvf) hve hb'
          · have hb' : c e = some b := by rw [← hb]; simp [c', he]
            have hf' : c f = some b := by rw [← hf]; simp [c', hf0]
            exact hprop e f hef ⟨v, hve, hvf⟩ b hb' hf'
      · intro e
        by_cases he : e = e0
        · simp [c', he]
        · simp [c', he]
    | succ m' =>
      obtain ⟨v0, rest, rfl⟩ : ∃ v0 rest, L = v0 :: rest := by
        cases L with
        | nil => simp at hlen
        | cons v0 rest => exact ⟨v0, rest, rfl⟩
      have hlen_rest : rest.length = m' + 1 := by simpa using hlen
      obtain ⟨hnd, hadj, _, hstep⟩ := hfan
      obtain ⟨e1, a, he1, hce1, hfa⟩ := hstep 0 (by simp only [List.length_cons]; omega)
      have he1' : ends e1 = s(u, rest[0]'(by omega)) := by simpa using he1
      have hfa' : Free ends c v0 a := by simpa using hfa
      have he0' : ends e0 = s(u, v0) := by simpa using he0
      have hflast' : Free ends c (rest[m']'(by omega)) γ := by simpa using hflast
      have he10 : e1 ≠ e0 := by
        intro h; rw [h, hce0] at hce1; simp at hce1
      have haγ : a ≠ γ := by
        intro h; rw [h] at hce1; exact hfu e1 (by rw [he1']; simp) hce1
      have hu_not_mem : ∀ v ∈ v0 :: rest, v ≠ u := by
        intro v hv hvu
        obtain ⟨e, he⟩ := hadj v hv
        rw [hvu] at he
        exact hloop e (by rw [he]; simp)
      have hv0_not_mem : v0 ∉ rest := (List.nodup_cons.mp hnd).1
      let c1 : E → Option (Fin k) := fun e =>
        if e = e0 then some a else if e = e1 then none else c e
      have hc1_0 : c1 e0 = some a := by simp [c1]
      have hc1_1 : c1 e1 = none := by simp [c1, he10]
      have hc1_o : ∀ e, e ≠ e0 → e ≠ e1 → c1 e = c e := by
        intro e h0 h1; simp [c1, h0, h1]
      have ha_e0 : ∀ f, f ≠ e0 → f ≠ e1 → ∀ v, v ∈ ends e0 → v ∈ ends f → c f ≠ some a := by
        intro f _ hf1 v hv0 hvf hcf
        rw [he0', Sym2.mem_iff] at hv0
        rcases hv0 with hv | hv
        · rw [hv] at hvf
          exact hprop f e1 hf1 ⟨u, hvf, by rw [he1']; simp⟩ a hcf hce1
        · rw [hv] at hvf
          exact hfa' f hvf hcf
      have hprop1 : Proper ends c1 := by
        intro e f hef ⟨v, hve, hvf⟩ b hb hf
        by_cases he0'' : e = e0
        · rw [he0'', hc1_0] at hb
          have hf0 : f ≠ e0 := fun h => hef (he0''.trans h.symm)
          by_cases hf1 : f = e1
          · rw [hf1, hc1_1] at hf; simp at hf
          · rw [hc1_o f hf0 hf1, ← hb] at hf
            exact ha_e0 f hf0 hf1 v (he0'' ▸ hve) hvf hf
        · by_cases he1'' : e = e1
          · rw [he1'', hc1_1] at hb; simp at hb
          · rw [hc1_o e he0'' he1''] at hb
            by_cases hf0 : f = e0
            · rw [hf0, hc1_0] at hf
              rw [← hf] at hb
              exact ha_e0 e he0'' he1'' v (hf0 ▸ hvf) hve hb
            · by_cases hf1 : f = e1
              · rw [hf1, hc1_1] at hf; simp at hf
              · rw [hc1_o f hf0 hf1] at hf
                exact hprop e f hef ⟨v, hve, hvf⟩ b hb hf
      have hfu1 : Free ends c1 u γ := by
        intro e hve hce
        by_cases h0 : e = e0
        · rw [h0, hc1_0] at hce; exact haγ (Option.some.inj hce)
        · by_cases h1 : e = e1
          · rw [h1, hc1_1] at hce; simp at hce
          · rw [hc1_o e h0 h1] at hce; exact hfu e hve hce
      have he0_not_at : ∀ i (hi : i < rest.length), rest[i] ∉ ends e0 := by
        intro i hi hmem
        rw [he0', Sym2.mem_iff] at hmem
        rcases hmem with h1 | h2
        · exact hu_not_mem _ (List.mem_cons_of_mem v0 (List.getElem_mem hi)) h1
        · exact hv0_not_mem (by rw [← h2]; exact List.getElem_mem hi)
      have hflast1 : Free ends c1 (rest[m']'(by omega)) γ := by
        intro e hve hce
        by_cases h0 : e = e0
        · rw [h0] at hve; exact he0_not_at m' (by omega) hve
        · by_cases h1 : e = e1
          · rw [h1, hc1_1] at hce; simp at hce
          · rw [hc1_o e h0 h1] at hce; exact hflast' e hve hce
      have hfan1 : IsFan ends c1 u rest := by
        refine ⟨(List.nodup_cons.mp hnd).2, fun v hv => hadj v (List.mem_cons_of_mem v0 hv),
          fun _ => ⟨e1, he1', hc1_1⟩, ?_⟩
        intro i hi
        obtain ⟨ei, bi, hei, hcei, hfbi⟩ := hstep (i + 1) (by simp only [List.length_cons]; omega)
        have hei' : ends ei = s(u, rest[i + 1]) := by simpa using hei
        have hfbi' : Free ends c rest[i] bi := by simpa using hfbi
        have hei0 : ei ≠ e0 := by
          intro h; rw [h, hce0] at hcei; simp at hcei
        have hei1 : ei ≠ e1 := by
          intro h
          have hpair : s(u, rest[i + 1]) = s(u, rest[0]'(by omega)) := by
            rw [← hei', ← he1', h]
          rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨h2, _⟩
          · have := ((List.nodup_cons.mp hnd).2.getElem_inj_iff).mp h2
            omega
          · exact hu_not_mem _ (List.mem_cons_of_mem v0 (List.getElem_mem (by omega : 0 < rest.length))) h2.symm
        refine ⟨ei, bi, hei', by rw [hc1_o ei hei0 hei1]; exact hcei, ?_⟩
        intro e hve hce
        by_cases h0 : e = e0
        · rw [h0] at hve; exact he0_not_at i (by omega) hve
        · by_cases h1 : e = e1
          · rw [h1, hc1_1] at hce; simp at hce
          · rw [hc1_o e h0 h1] at hce; exact hfbi' e hve hce
      obtain ⟨c', hprop', hdom'⟩ := ih rest hlen_rest (by omega) c1 u e1 γ hprop1 hfan1
        he1' hc1_1 hfu1 (by simpa using hflast1)
      refine ⟨c', hprop', fun e => ?_⟩
      rw [hdom']
      by_cases h0 : e = e0
      · rw [h0, hc1_0]; simp
      · by_cases h1 : e = e1
        · rw [h1, hc1_1]; simp [hce1, he10]
        · rw [hc1_o e h0 h1]; simp [h0, h1]

lemma extend_one (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hsimple : ∀ e f : E, e ≠ f → ends e ≠ ends f)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card + 1 ≤ k)
    (c : E → Option (Fin k)) (hprop : Proper ends c) (e0 : E) (hce0 : c e0 = none) :
    ∃ c' : E → Option (Fin k), Proper ends c' ∧
      (∀ e, c' e = none ↔ c e = none ∧ e ≠ e0) := by
  classical
  obtain ⟨u, v0, he0⟩ := sym2_exists_eq (ends e0)
  have hbound : ∀ L : List V, IsFan ends c u L → L.length ≤ Fintype.card V :=
    fun L hL => List.Nodup.length_le_card hL.1
  let P : ℕ → Prop := fun m =>
    ∃ L : List V, L.length = m ∧ IsFan ends c u L ∧ L.head? = some v0
  have hP1 : P 1 := by
    show ∃ L : List V, L.length = 1 ∧ IsFan ends c u L ∧ L.head? = some v0
    refine ⟨[v0], rfl, ⟨by simp, ?_, ?_, ?_⟩, rfl⟩
    · intro v hv
      rw [List.mem_singleton] at hv
      rw [hv]
      exact ⟨e0, he0⟩
    · intro _
      exact ⟨e0, he0, hce0⟩
    · intro i hi
      simp at hi
  have hcard : 1 ≤ Fintype.card V := by
    haveI : Nonempty V := ⟨u⟩
    exact Fintype.card_pos
  have hPm : P (Nat.findGreatest P (Fintype.card V)) := Nat.findGreatest_spec hcard hP1
  have hmax : ∀ m', Nat.findGreatest P (Fintype.card V) < m' → m' ≤ Fintype.card V → ¬ P m' :=
    fun m' h1 h2 => Nat.findGreatest_is_greatest h1 h2
  have hPm' : ∃ L : List V, L.length = Nat.findGreatest P (Fintype.card V) ∧
      IsFan ends c u L ∧ L.head? = some v0 := hPm
  obtain ⟨L, hlen, hfan, hhead⟩ := hPm'
  have hLpos : 0 < L.length := by
    cases L with
    | nil => simp at hhead
    | cons _ _ => simp
  have hL0 : L[0]'hLpos = v0 := by
    cases L with
    | nil => simp at hhead
    | cons x xs => simpa using hhead
  have he0' : ends e0 = s(u, L[0]'hLpos) := by rw [hL0, he0]
  obtain ⟨α, hα⟩ := exists_free ends hdeg c u
  obtain ⟨β, hβ⟩ := exists_free ends hdeg c (L[L.length - 1]'(by omega))
  by_cases huβ : Free ends c u β
  · exact shift_fan ends hloop L.length L rfl hLpos c u e0 β hprop hfan he0' hce0 huβ hβ
  have hαβ : α ≠ β := fun h => huβ (h ▸ hα)
  have hexβ : ∃ eβ, u ∈ ends eβ ∧ c eβ = some β := by
    by_contra hno
    apply huβ
    intro e hue hce
    exact hno ⟨e, hue, hce⟩
  obtain ⟨eβ, hu_eβ, hceβ⟩ := hexβ
  obtain ⟨w, heβ⟩ : ∃ w, ends eβ = s(u, w) := by
    obtain ⟨x1, x2, hx⟩ := sym2_exists_eq (ends eβ)
    have hmem := hu_eβ
    rw [hx, Sym2.mem_iff] at hmem
    rcases hmem with h | h
    · exact ⟨x2, by rw [hx, h]⟩
    · exact ⟨x1, by rw [hx, h, Sym2.eq_swap]⟩
  have hw_mem : w ∈ L := by
    by_contra hw_not
    obtain ⟨hnd, hadj, h0, hstep⟩ := hfan
    have hfan_ext : IsFan ends c u (L ++ [w]) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.nodup_append_comm]
        exact List.nodup_cons.mpr ⟨hw_not, hnd⟩
      · intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · exact hadj v hv
        · rw [List.mem_singleton] at hv
          rw [hv]
          exact ⟨eβ, heβ⟩
      · intro _
        obtain ⟨e, he, hce⟩ := h0 hLpos
        refine ⟨e, ?_, hce⟩
        rw [List.getElem_append_left hLpos]
        exact he
      · intro i hi
        have hi' : i < L.length := by
          simp only [List.length_append, List.length_singleton] at hi
          omega
        by_cases hil : i + 1 < L.length
        · obtain ⟨ei, ai, hei, hcei, hfai⟩ := hstep i hil
          refine ⟨ei, ai, ?_, hcei, ?_⟩
          · rw [List.getElem_append_left hil]
            exact hei
          · rw [List.getElem_append_left hi']
            exact hfai
        · refine ⟨eβ, β, ?_, hceβ, ?_⟩
          · rw [List.getElem_append_right (as := L) (bs := [w]) (i := i + 1) (by omega),
              List.getElem_singleton (a := w) (i := i + 1 - L.length) (by omega)]
            exact heβ
          · rw [List.getElem_append_left hi',
              getElem_congr_idx (l := L) (i := i) (j := L.length - 1) hi' (by omega) (by omega)]
            exact hβ
    have hle_card : (L ++ [w]).length ≤ Fintype.card V := hbound _ hfan_ext
    have hhead_ext : (L ++ [w]).head? = some v0 := by
      rw [List.head?_append, hhead]
      rfl
    simp only [List.length_append, List.length_singleton] at hle_card
    have hPext : ∃ L' : List V, L'.length = L.length + 1 ∧ IsFan ends c u L' ∧
        L'.head? = some v0 := ⟨L ++ [w], by simp, hfan_ext, hhead_ext⟩
    exact hmax (L.length + 1) (by omega) hle_card hPext
  obtain ⟨j, hj, hLj⟩ := List.getElem_of_mem hw_mem
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · exfalso
      have hw0 : w = v0 := by
        rw [← hLj, ← hL0]
        exact getElem_congr_idx hj hLpos h
      have : eβ = e0 := by
        by_contra hne
        exact hsimple eβ e0 hne (by rw [heβ, he0, hw0])
      rw [this, hce0] at hceβ
      simp at hceβ
    · exact h
  have hjm : j < L.length - 1 := by
    by_contra hge
    have hwm : w = L[L.length - 1]'(by omega) := by
      rw [← hLj]
      exact getElem_congr_idx hj (by omega) (by omega)
    exact hβ eβ (by rw [heβ, ← hwm]; simp) hceβ
  have hvjm1_free : Free ends c (L[j - 1]'(by omega)) β := by
    obtain ⟨ej, aj, hej, hcej, hfaj⟩ := hfan.2.2.2 (j - 1) (by omega)
    have hej' : ends ej = s(u, w) := by
      rw [hej, ← hLj, getElem_congr_idx (l := L) (i := j - 1 + 1) (j := j) (by omega) hj
        (by omega)]
    have hejeβ : ej = eβ := by
      by_contra hne
      exact hsimple ej eβ hne (hej'.trans heβ.symm)
    rw [hejeβ, hceβ] at hcej
    have haj : aj = β := (Option.some.inj hcej).symm
    rw [haj] at hfaj
    exact hfaj
  have hv_ne : L[j - 1]'(by omega) ≠ L[L.length - 1]'(by omega) := by
    intro h
    have := (hfan.1.getElem_inj_iff).mp h
    omega
  have hprop' : Proper ends (swapComp ends c α β u) := swapComp_proper ends hprop hαβ u
  have hce0' : swapComp ends c α β u e0 = none := (swapComp_eq_none_iff ends).mpr hce0
  have hfu' : Free ends (swapComp ends c α β u) u β :=
    (swapComp_free_in ends hαβ Relation.ReflTransGen.refl).1 hα
  have hstep_other : ∀ i (hi : i + 1 < L.length), i + 1 ≠ j →
      ∃ e a, ends e = s(u, L[i + 1]) ∧ swapComp ends c α β u e = some a ∧
        Free ends (swapComp ends c α β u) L[i] a := by
    intro i hi hnej
    obtain ⟨ei, ai, hei, hcei, hfai⟩ := hfan.2.2.2 i hi
    have haiα : ai ≠ α := fun h => hα ei (by rw [hei]; simp) (by rw [← h]; exact hcei)
    have haiβ : ai ≠ β := by
      intro h
      rw [h] at hcei
      have heieβ : ei = eβ := by
        by_contra hne
        exact hprop ei eβ hne ⟨u, by rw [hei]; simp, by rw [heβ]; simp⟩ β hcei hceβ
      have hei2 := hei
      rw [heieβ, heβ] at hei2
      rcases Sym2.eq_iff.mp hei2 with ⟨_, hw'⟩ | ⟨_, hwu⟩
      · rw [← hLj] at hw'
        exact hnej ((hfan.1.getElem_inj_iff).mp hw').symm
      · exact hloop eβ (by rw [heβ, hwu]; simp)
    refine ⟨ei, ai, hei, ?_, swapComp_free_other ends haiα haiβ hfai⟩
    rw [swapComp_other_color ends (by rw [hcei]; exact fun h => haiα (Option.some.inj h))
      (by rw [hcei]; exact fun h => haiβ (Option.some.inj h))]
    exact hcei
  by_cases hr1 : Relation.ReflTransGen (ABAdj ends c α β) u (L[j - 1]'(by omega))
  · have hr2 : ¬ Relation.ReflTransGen (ABAdj ends c α β) u (L[L.length - 1]'(by omega)) :=
      fun h => kempe_disjoint_endpoints ends hloop hprop hv_ne hα hvjm1_free hβ hr1 h
    have hfm' : Free ends (swapComp ends c α β u) (L[L.length - 1]'(by omega)) β :=
      swapComp_free_out ends hr2 β hβ
    have hfan' : IsFan ends (swapComp ends c α β u) u L := by
      refine ⟨hfan.1, hfan.2.1, fun _ => ⟨e0, he0', hce0'⟩, fun i hi => ?_⟩
      by_cases hij : i + 1 = j
      · refine ⟨eβ, α, ?_, ?_, ?_⟩
        · rw [heβ, ← hLj, getElem_congr_idx (l := L) (i := j) (j := i + 1) hj hi hij.symm]
        · exact swapComp_reach_β ends hαβ hu_eβ Relation.ReflTransGen.refl hceβ
        · have hfreeα := (swapComp_free_in ends hαβ hr1).2 hvjm1_free
          rw [getElem_congr_idx (l := L) (i := i) (j := j - 1) (by omega) (by omega) (by omega)]
          exact hfreeα
      · exact hstep_other i hi hij
    obtain ⟨c'', hprop'', hdom''⟩ :=
      shift_fan ends hloop L.length L rfl hLpos _ u e0 β hprop' hfan' he0' hce0' hfu' hfm'
    exact ⟨c'', hprop'', fun e => by rw [hdom'', swapComp_eq_none_iff ends]⟩
  · have hfjm1' : Free ends (swapComp ends c α β u) (L[j - 1]'(by omega)) β :=
      swapComp_free_out ends hr1 β hvjm1_free
    have hlen' : (L.take j).length = j := List.length_take_of_le (by omega)
    have hfan' : IsFan ends (swapComp ends c α β u) u (L.take j) := by
      refine ⟨hfan.1.sublist (List.take_sublist _ _),
        fun v hv => hfan.2.1 v (List.mem_of_mem_take hv), fun _ => ⟨e0, ?_, hce0'⟩, ?_⟩
      · rw [List.getElem_take]
        exact he0'
      · intro i hi
        have hil : i + 1 < L.length := by omega
        have hnej : i + 1 ≠ j := by omega
        obtain ⟨ei, ai, hei, hcei, hfai⟩ := hstep_other i hil hnej
        refine ⟨ei, ai, ?_, hcei, ?_⟩
        · rw [List.getElem_take]
          exact hei
        · rw [List.getElem_take]
          exact hfai
    have hflast' : Free ends (swapComp ends c α β u) ((L.take j)[j - 1]'(by omega)) β := by
      rw [List.getElem_take]
      exact hfjm1'
    have he0_take : ends e0 = s(u, (L.take j)[0]'(by omega)) := by
      rw [List.getElem_take]
      exact he0'
    obtain ⟨c'', hprop'', hdom''⟩ :=
      shift_fan ends hloop j (L.take j) hlen' hj0 _ u e0 β hprop' hfan' he0_take hce0' hfu'
        hflast'
    exact ⟨c'', hprop'', fun e => by rw [hdom'', swapComp_eq_none_iff ends]⟩

lemma vizing_all (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hsimple : ∀ e f : E, e ≠ f → ends e ≠ ends f)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card + 1 ≤ k) :
    ∀ (n : ℕ) (c : E → Option (Fin k)), Proper ends c →
      (Finset.univ.filter fun e => c e = none).card = n →
      ∃ c' : E → Fin k, ∀ e f, e ≠ f → (∃ v, v ∈ ends e ∧ v ∈ ends f) → c' e ≠ c' f := by
  classical
  intro n
  induction n with
  | zero =>
    intro c hprop hcard
    have hall : ∀ e : E, (c e).isSome := by
      intro e
      cases hce : c e with
      | none =>
        have : e ∈ Finset.univ.filter (fun e => c e = none) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ e, hce⟩
        have hpos : 0 < (Finset.univ.filter fun e => c e = none).card :=
          Finset.card_pos.mpr ⟨e, this⟩
        omega
      | some _ => rfl
    refine ⟨fun e => (c e).get (hall e), fun e f hef hadj hEq => ?_⟩
    have he : c e = some ((c e).get (hall e)) := (Option.some_get (hall e)).symm
    have hf : c f = some ((c e).get (hall e)) := by
      have h2 : (c e).get (hall e) = (c f).get (hall f) := hEq
      rw [h2]
      exact (Option.some_get (hall f)).symm
    exact hprop e f hef hadj _ he hf
  | succ m ih =>
    intro c hprop hcard
    have hne : (Finset.univ.filter fun e => c e = none).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne with ⟨e0, he0_mem⟩
    have hce0 : c e0 = none := (Finset.mem_filter.mp he0_mem).2
    obtain ⟨c', hprop', hdom'⟩ := extend_one ends hloop hsimple hdeg c hprop e0 hce0
    have hset : (Finset.univ.filter fun e => c' e = none) =
        (Finset.univ.filter fun e => c e = none).erase e0 := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hdom']
      exact and_comm
    have hcard' : (Finset.univ.filter fun e => c' e = none).card = m := by
      rw [hset, Finset.card_erase_of_mem he0_mem, hcard, Nat.add_sub_cancel]
    exact ih c' hprop' hcard'

end Graph

end VizingProof

theorem OMA.solution : OMA.R_opg_seymours_r_graph_conjecture_R1_H2_R1.H1 := by
  intro V E _ _ _ ends hloop k _ hdeg _ _ hsimple
  classical
  exact VizingProof.vizing_all ends hloop hsimple hdeg _
    (fun _ => none)
    (fun _ _ _ _ _ h => by simp at h)
    rfl
