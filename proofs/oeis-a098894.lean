import OMAStatements.S_oeis_a098894

namespace OMA.S_oeis_a098894
private abbrev s := substitute
private abbrev T := [true, true]
private def w (n : ℕ) := (s^[n]) [true]

private theorem s_cons (b : Bool) (u : List Bool) :
    s (b :: u) = (if b then [true,true,false] else [true]) ++ s u := rfl

private theorem s_app (u v : List Bool) : s (u ++ v) = s u ++ s v :=
  List.flatMap_append

private theorem s_pref {u v : List Bool} (h : u <+: v) : s u <+: s v :=
  h.flatMap _

private theorem s_len (u : List Bool) : u.length ≤ (s u).length := by
  induction u with
  | nil => decide
  | cons b u ih =>
    cases b <;> simp [s_cons] <;> omega

private theorem w_succ (n : ℕ) : w (n+1) = s (w n) := by
  exact Function.iterate_succ_apply' _ _ _

private theorem w_pref (n : ℕ) : w n <+: w (n+1) := by
  induction n with
  | zero => exact ⟨[true,false], rfl⟩
  | succ n ih => simpa only [w_succ] using s_pref ih

private theorem w_head (n : ℕ) : ∃ u, w n = true :: u := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    rw [w_succ, hu]
    exact ⟨_, rfl⟩

private theorem w_len (n : ℕ) : n+1 ≤ (w n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨u,hu⟩ := w_head n
    have h := s_len u
    rw [hu] at ih
    rw [w_succ, hu, s_cons]
    simp at *
    omega

/-- Truncation commutes with iteration because substitution never shortens a word. -/
private theorem approx (k n : ℕ) : prefixApprox k n = (w n).take k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixApprox, ih, w_succ]
    by_cases h : (w n).length ≤ k
    · rw [List.take_of_length_le h]
    · have hp := s_pref (List.take_prefix k (w n))
      have hl := s_len ((w n).take k)
      rw [List.length_take, min_eq_left (by omega)] at hl
      obtain ⟨v,hv⟩ := hp
      rw [← hv, List.take_append_of_le_length hl]

private theorem w_mono {m n : ℕ} (h : m ≤ n) : w m <+: w n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => exact ih.trans (w_pref n)

private theorem fixed_iff (u : List Bool) :
    u = fixedPointPrefix u.length ↔ ∃ n, u <+: w n := by
  rw [fixedPointPrefix, approx]
  constructor
  · intro h
    exact ⟨u.length, by nth_rw 1 [h]; exact List.take_prefix _ _⟩
  · rintro ⟨n,hn⟩
    have hmax := w_mono (m := u.length) (le_max_left u.length n)
    have hu := hn.trans (w_mono (le_max_right u.length n))
    obtain ⟨v,hv⟩ := hu
    obtain ⟨z,hz⟩ := hmax
    have hl := w_len u.length
    calc
      u = (w (max u.length n)).take u.length := by rw [← hv]; simp
      _ = _ := by rw [← hz, List.take_append_of_le_length (by omega)]

private def P (u : List Bool) : Prop := u ≠ [] ∧ u.reverse = u ∧ ∃ n, u <+: w n

private def F (u : List Bool) := s u ++ T

/-- Appending two ones makes substitution commute with reversal. -/
private theorem F_rev (u : List Bool) : (F u).reverse = F u.reverse := by
  induction u with
  | nil => decide
  | cons b u ih =>
    have hr : T ++ (s u).reverse = s u.reverse ++ T := by
      simpa [F, List.reverse_append] using ih
    cases b <;>
      simp [F, s_cons, s_app, List.reverse_append, hr, show s [] = [] from rfl]

/-- The last letter determines the last substitution block. -/
private theorem s_inj (u v : List Bool) (h : s u = s v) : u = v := by
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    have hl := s_len v
    rw [← h] at hl
    simpa [substitute] using hl
  | append_singleton u b ih =>
    induction v using List.reverseRecOn with
    | nil =>
      have hl := s_len (u ++ [b])
      rw [h] at hl
      simp [substitute] at hl
    | append_singleton v c _ =>
      rw [s_app, s_app] at h
      cases b <;> cases c
      · congr 1
        apply ih
        exact List.append_cancel_right h
      · have hh := congrArg (fun l : List Bool => l.reverse.head?) h
        simp [s_cons, List.reverse_append, substitute] at hh
      · have hh := congrArg (fun l : List Bool => l.reverse.head?) h
        simp [s_cons, List.reverse_append, substitute] at hh
      · congr 1
        apply ih
        exact List.append_cancel_right h

private theorem two_pref (u : List Bool) (h : 2 ≤ u.length) : T <+: s u := by
  match u with
  | b :: c :: v => cases b <;> cases c <;> simp [s_cons]
  | [] => simp at h
  | [_] => simp at h

private theorem F_good {u : List Bool} (hu : P u) : P (F u) := by
  obtain ⟨_, hr, n, hn⟩ := hu
  refine ⟨by simp [F], by rw [F_rev, hr], ?_⟩
  let m := max n (u.length+2)
  obtain ⟨v,hv⟩ := hn.trans (w_mono (le_max_left n (u.length+2)))
  have hm := w_len m
  have hl : u.length+2 ≤ m := le_max_right _ _
  have hvlen : 2 ≤ v.length := by rw [← hv, List.length_append] at hm; omega
  refine ⟨m+1, ?_⟩
  rw [w_succ, ← hv, s_app, F, List.prefix_append_right_inj]
  exact two_pref v hvlen

/-- A prefix ending at a zero cuts the image at a substitution block boundary. -/
private theorem cut (v u : List Bool) (h : u ++ [false] <+: s v) :
    ∃ p, p <+: v ∧ s p = u ++ [false] := by
  induction v generalizing u with
  | nil =>
    have := h.length_le
    simp [s, substitute] at this
  | cons b v ih =>
    cases b
    · change u ++ [false] <+: true :: s v at h
      cases u with
      | nil => simp at h
      | cons d u =>
        change d :: (u ++ [false]) <+: true :: s v at h
        have hd := (List.cons_prefix_cons.mp h).1
        have ht := (List.cons_prefix_cons.mp h).2
        subst d
        obtain ⟨p,hp,he⟩ := ih u ht
        exact ⟨false :: p, List.cons_prefix_cons.mpr ⟨rfl,hp⟩, by rw [s_cons, he]; rfl⟩
    · change u ++ [false] <+: true :: true :: false :: s v at h
      rcases u with _ | ⟨d, _ | ⟨e, _ | ⟨f,u⟩⟩⟩
      · simp at h
      · simp at h
      · simp at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨[true], List.cons_prefix_cons.mpr ⟨rfl,List.nil_prefix⟩, rfl⟩
      · simp at h
        obtain ⟨rfl,rfl,rfl,h⟩ := h
        obtain ⟨p,hp,he⟩ := ih u h
        exact ⟨true :: p, List.cons_prefix_cons.mpr ⟨rfl,hp⟩, by rw [s_cons, he]; rfl⟩

/-- Every longer palindrome begins with 110 and hence ends with 011. -/
private theorem classify {u : List Bool} (hu : P u) :
    u = [true] ∨ u = T ∨ ∃ p, P p ∧ u = F p := by
  obtain ⟨hne,hr,n,hn⟩ := hu
  have hp : u <+: [true,true,false] ∨ ∃ v, u = true :: true :: false :: v := by
    have hw : [true,true,false] <+: w (n+1) := w_mono (by omega : 1 ≤ n+1)
    exact (List.prefix_or_prefix_of_prefix (hn.trans (w_pref n)) hw).imp id
      (fun ⟨v,hv⟩ => ⟨v,hv.symm⟩)
  rcases hp with hp | ⟨v,hv⟩
  · rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,u⟩⟩⟩⟩
    · contradiction
    · simp at hp
      simp [hp]
    · simp at hp
      simp [hp.1,hp.2]
    · simp at hp
      simp [hp.1,hp.2.1,hp.2.2] at hr
    · simp at hp
  · have he : u = (v.reverse ++ [false]) ++ T := by
      rw [← hr, hv]
      simp [List.reverse_cons, List.append_assoc]
    have hk := hn.trans (w_pref n)
    rw [w_succ, he] at hk
    obtain ⟨p,hp,hs⟩ := cut (w n) (v.reverse)
      ((List.prefix_append _ T).trans hk)
    have hf : u = F p := by rw [he, F, hs]
    refine Or.inr (Or.inr ⟨p, ⟨?_, ?_, n, hp⟩, hf⟩)
    · rintro rfl
      simp [s, substitute] at hs
    · rw [hf, F_rev] at hr
      exact s_inj _ _ (List.append_cancel_right hr)


private def q : ℕ → List Bool
  | 0 => [true]
  | 1 => T
  | n+2 => F (q n)

private theorem q_good : ∀ n, P (q n)
  | 0 => ⟨by decide, by decide, 0, List.prefix_rfl⟩
  | 1 => ⟨by decide, by decide, 1, ⟨[false], rfl⟩⟩
  | n+2 => F_good (q_good n)

private theorem F_len (u : List Bool) : u.length + 2 ≤ (F u).length := by
  have h := s_len u
  simp [F]
  omega

private theorem q_all (u : List Bool) (hu : P u) : ∃ n, q n = u := by
  rcases classify hu with h | h | ⟨p,hp,h⟩
  · exact ⟨0,h.symm⟩
  · exact ⟨1,h.symm⟩
  · have hf := F_len p
    have hl : p.length < u.length := by rw [h]; omega
    obtain ⟨n,hn⟩ := q_all p hp
    exact ⟨n+2, by rw [q, hn, ← h]⟩
termination_by u.length

private theorem F_prefix {u v : List Bool} (h : u <+: v) : F u <+: F v := by
  obtain ⟨z,rfl⟩ := h
  simp only [F, s_app, List.append_assoc, List.prefix_append_right_inj]
  rcases z with _ | ⟨b, _ | ⟨c,z⟩⟩
  · exact List.prefix_rfl
  · cases b <;> simp [s_cons, substitute]
  · exact (two_pref (b :: c :: z) (by simp)).trans (List.prefix_append _ _)

private theorem q_step (n : ℕ) :
    q n <+: q (n+1) ∧ (q n).length < (q (n+1)).length := by
  match n with
  | 0 => exact ⟨⟨[true], rfl⟩, by decide⟩
  | 1 => exact ⟨⟨[false,true,true], rfl⟩, by decide⟩
  | n+2 =>
    obtain ⟨h,hl⟩ := q_step n
    change F (q n) <+: F (q (n+1)) ∧ (F (q n)).length < (F (q (n+1))).length
    refine ⟨F_prefix h, ?_⟩
    obtain ⟨z,hz⟩ := h
    have hsz := s_len z
    rw [← hz, List.length_append] at hl
    rw [← hz, F, F, s_app]
    simp
    omega

private abbrev L (n : ℕ) := (q n).length

private theorem L_mono : StrictMono L :=
  strictMono_nat_of_lt_succ fun n => (q_step n).2

private theorem length_iff (k : ℕ) : palindromicLength k ↔ k ∈ Set.range L := by
  unfold palindromicLength
  have hf : (fixedPointPrefix k).length = k := by
    rw [fixedPointPrefix, approx, List.length_take, min_eq_left]
    have := w_len k
    omega
  constructor
  · rintro ⟨hk,hr⟩
    have hp : P (fixedPointPrefix k) := by
      refine ⟨?_,hr, ?_⟩
      · intro h
        rw [h] at hf
        simp at hf
        omega
      · exact (fixed_iff _).mp (by rw [hf])
    obtain ⟨n,hn⟩ := q_all _ hp
    exact ⟨n, by rw [show L n = (q n).length by rfl, hn, hf]⟩
  · rintro ⟨n,rfl⟩
    obtain ⟨hne,hr,hp⟩ := q_good n
    have he := (fixed_iff _).mpr hp
    refine ⟨List.length_pos_iff.mpr hne, ?_⟩
    exact he ▸ hr

private theorem nth_L (n : ℕ) : Nat.nth palindromicLength n = L n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [Nat.nth_eq_sInf]
    apply IsLeast.csInf_eq
    constructor
    · refine ⟨(length_iff _).mpr ⟨n,rfl⟩, ?_⟩
      intro k hk
      rw [ih k hk]
      exact L_mono hk
    · rintro x ⟨hx,h⟩
      obtain ⟨j,rfl⟩ := (length_iff _).mp hx
      apply L_mono.monotone
      by_contra! hj
      have hh := h j hj
      rw [ih j hj] at hh
      exact (lt_irrefl _) hh

/-- Two substitutions give a length identity on each letter and hence on every word. -/
private theorem s_sq_len (u : List Bool) :
    (s (s u)).length = 2 * (s u).length + u.length := by
  induction u with
  | nil => decide
  | cons b u ih =>
    have hs : s (b :: u) = s [b] ++ s u := by
      simpa only [List.singleton_append] using s_app [b] u
    rw [hs, s_app, List.length_append, List.length_append, ih]
    cases b
    · change 3 + (2 * (s u).length + u.length) = 2 * (1 + (s u).length) + (u.length + 1)
      omega
    · change 7 + (2 * (s u).length + u.length) = 2 * (3 + (s u).length) + (u.length + 1)
      omega

private theorem L_rec (n : ℕ) : L (n+4) = 2 * L (n+2) + L n + 4 := by
  change (F (F (q n))).length = 2 * (F (q n)).length + (q n).length + 4
  unfold F
  rw [s_app]
  simp only [List.length_append, s_sq_len]
  change (2 * (s (q n)).length + (q n).length) + 6 + 2 =
    2 * ((s (q n)).length + 2) + (q n).length + 4
  omega

private abbrev D (n : ℕ) := L (n+1) - L n

private theorem D_rec (n : ℕ) : D (n+4) = 2 * D (n+2) + D n := by
  have h := L_rec n
  have h' := L_rec (n+1)
  have h0 := (q_step n).2
  have h2 := (q_step (n+2)).2
  change L n < L (n+1) at h0
  change L (n+2) < L (n+3) at h2
  change L (n+5) - L (n+4) = 2 * (L (n+3) - L (n+2)) + (L (n+1) - L n)
  change L (n+5) = 2 * L (n+3) + L (n+1) + 4 at h'
  omega

private theorem D_eq : ∀ n, D n = a152113 (n+2)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | n+4 => by
    rw [D_rec, D_eq n, D_eq (n+2)]
    rfl

private theorem sum_L (n : ℕ) : L n = ∑ j ∈ Finset.Icc 1 (n+1), a152113 j := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hd := D_eq n
    have hs := (q_step n).2
    change L (n+1) - L n = a152113 (n+2) at hd
    change L n < L (n+1) at hs
    have he : L (n+1) = L n + a152113 (n+2) := by omega
    rw [he, ih]
    exact (Finset.sum_Icc_succ_top (by omega) _).symm

end OMA.S_oeis_a098894

open OMA.S_oeis_a098894 in
theorem OMA.solution : type_of% @OMA.S_oeis_a098894.main := by
  intro n hn
  rw [a098894, nth_L, sum_L, Nat.sub_add_cancel hn]
