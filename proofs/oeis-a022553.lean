import OMAStatements.S_oeis_a022553

-- Problem: A022553: Number of binary Lyndon words containing n letters of each type; periodic binary sequences of period 2n with n zeros and n ones in
-- Upstream: formal-conjectures statements/oeis-a022553.lean:0 (declaration OMA.S_oeis_a022553.main)
-- Credit: @alexwcraig (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Proof outline (the classical necklace count):
-- 1. A word is Lyndon iff it is nonempty and strictly below each nontrivial rotation.
-- 2. Each balanced word is uniquely u^k with u primitive, |u| the least rotation period.
-- 3. Each primitive word is uniquely a rotation of exactly one Lyndon word.
-- Hence C(2n,n) = sum over e dividing n of 2e * a(e); Moebius inversion gives the target.

open OMA.S_oeis_a022553

namespace A22553

theorem lexLess_iff : ∀ x y : List Bool, lexLess x y ↔ x < y
  | [], [] => by simp [lexLess]
  | [], _ :: _ => by simp [lexLess, List.nil_lt_cons]
  | _ :: _, [] => by simp [lexLess]
  | a :: xs, b :: ys => by
      have ih := lexLess_iff xs ys
      cases a <;> cases b <;> simp [lexLess, List.cons_lt_cons_iff, ih]

theorem app_lt_app (p a b : List Bool) : p ++ a < p ++ b ↔ a < b := by
  induction p with
  | nil => simp
  | cons c p ih => simp [List.cons_lt_cons_iff, ih]

theorem lt_append_right {x y : List Bool} (hl : y.length ≤ x.length) (h : x < y)
    (z : List Bool) : x < y ++ z := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact absurd h (lt_irrefl _)
    | cons b y => simp at hl
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      rw [List.cons_append, List.cons_lt_cons_iff]
      rw [List.cons_lt_cons_iff] at h
      rcases h with h | ⟨rfl, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, ih (by simpa using hl) h⟩

theorem eqlen {p t : List Bool} (a b : List Bool) (h : p.length = t.length) :
    p ++ a < t ++ b ↔ p < t ∨ (p = t ∧ a < b) := by
  induction p generalizing t with
  | nil =>
    cases t with
    | nil => simp
    | cons => simp at h
  | cons c p ih =>
    cases t with
    | nil => simp at h
    | cons d t =>
      simp only [List.cons_append, List.cons_lt_cons_iff, List.cons.injEq]
      rw [ih (by simpa using h)]
      tauto

theorem lt_or_prefix {x y : List Bool} (h : x < y) : x <+: y ∨ ∀ z, x ++ z < y := by
  induction x generalizing y with
  | nil => exact Or.inl (List.nil_prefix)
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      rw [List.cons_lt_cons_iff] at h
      rcases h with h | ⟨rfl, h⟩
      · right; intro z; rw [List.cons_append, List.cons_lt_cons_iff]; exact Or.inl h
      · rcases ih h with h' | h'
        · left; exact (List.prefix_cons_inj a).2 h'
        · right; intro z; rw [List.cons_append, List.cons_lt_cons_iff]; exact Or.inr ⟨rfl, h' z⟩

def RotMin (w : List Bool) : Prop := w ≠ [] ∧ ∀ r, 0 < r → r < w.length → w < w.rotate r

theorem lyndon_iff (w : List Bool) : isLyndonWord w ↔ RotMin w := by
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun r hr hrl => ?_⟩
    have h1 := (lexLess_iff _ _).1 (h ⟨r, hrl⟩ hr)
    rw [List.rotate_eq_drop_append_take hrl.le]
    exact lt_append_right (by simp) h1 _
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun i hi => ?_⟩
    rw [lexLess_iff]
    have hw : w.take i.val ++ w.drop i.val = w := List.take_append_drop _ _
    have hsl : (w.drop i.val).length = w.length - i.val := List.length_drop
    have hpl : (w.take i.val).length = i.val := by simp [i.2.le]
    have hrot : w.rotate i.val = w.drop i.val ++ w.take i.val :=
      List.rotate_eq_drop_append_take i.2.le
    have hlt := h i.val hi i.2
    generalize w.drop i.val = s at hw hsl hrot
    generalize w.take i.val = p at hw hpl hrot
    rcases lt_trichotomy w s with h1 | h1 | h1
    · exact h1
    · exfalso; have := congrArg List.length h1; have := i.2; omega
    · exfalso
      rcases lt_or_prefix h1 with ⟨t, ht⟩ | h2
      · have htl : t.length = i.val := by
          have := congrArg List.length ht; simp at this; have := i.2; omega
        have e1 : t < p := by
          have h3 := hlt; rw [hrot] at h3; rw [← ht] at h3; exact (app_lt_app _ _ _).1 h3
        have hs0 : 0 < s.length := by have := i.2; omega
        have hsw : s.length < w.length := by omega
        have hlt2 := h s.length hs0 hsw
        have hrot2 : w.rotate s.length = t ++ s := by
          rw [← ht]; exact List.rotate_append_length_eq s t
        rw [hrot2, ← hw] at hlt2
        rcases (eqlen s s (by omega : p.length = t.length)).1 hlt2 with h3 | ⟨_, h3⟩
        · exact lt_asymm e1 h3
        · exact lt_irrefl _ h3
      · have h3 := h2 p
        rw [← hrot] at h3
        exact lt_asymm hlt h3

def Prim (u : List Bool) : Prop := ∀ s, 0 < s → s < u.length → u.rotate s ≠ u

theorem RotMin.prim {w : List Bool} (h : RotMin w) : Prim w := by
  intro r hr hrl e
  have := h.2 r hr hrl
  rw [e] at this
  exact lt_irrefl _ this

theorem prim_rotate {u : List Bool} (hu : Prim u) (r : ℕ) : Prim (u.rotate r) := by
  intro s hs hsl e
  rw [List.length_rotate] at hsl
  apply hu s hs hsl
  rw [List.rotate_rotate, add_comm, ← List.rotate_rotate] at e
  exact List.rotate_eq_rotate.1 e

theorem exists_rep {u : List Bool} (hne : u ≠ []) (hu : Prim u) :
    ∃ m r, RotMin m ∧ r < u.length ∧ m.length = u.length ∧ u = m.rotate r := by
  have hL : 0 < u.length := List.length_pos_iff.2 hne
  have hS : ((Finset.range u.length).image (fun s => u.rotate s)).Nonempty :=
    ⟨u, Finset.mem_image.2 ⟨0, by simp [hL], by simp⟩⟩
  obtain ⟨s0, hs0, hm⟩ := Finset.mem_image.1 (Finset.min'_mem _ hS)
  generalize hmdef : Finset.min' _ hS = m at hm
  have hs0' : s0 < u.length := Finset.mem_range.1 hs0
  have hmlen : m.length = u.length := by rw [← hm]; simp
  refine ⟨m, (u.length - s0) % u.length, ⟨?_, ?_⟩, Nat.mod_lt _ hL, hmlen, ?_⟩
  · intro h; rw [h] at hmlen; simp at hmlen; omega
  · intro r hr hrl
    have hmem : m.rotate r ∈ (Finset.range u.length).image (fun s => u.rotate s) :=
      Finset.mem_image.2 ⟨(s0 + r) % u.length, Finset.mem_range.2 (Nat.mod_lt _ hL), by
        rw [List.rotate_mod, ← hm, List.rotate_rotate]⟩
    have hle : m ≤ m.rotate r := by rw [← hmdef]; exact Finset.min'_le _ _ (hmdef ▸ hmem)
    have hne' : m.rotate r ≠ m := by
      have hp := prim_rotate hu s0
      rw [hm] at hp
      exact hp r hr hrl
    exact lt_of_le_of_ne hle (Ne.symm hne')
  · have h1 : (u.length - s0) % u.length = (u.length - s0) % m.length := by rw [hmlen]
    rw [h1, List.rotate_mod, ← hm, List.rotate_rotate, Nat.add_sub_cancel' hs0'.le,
      List.rotate_length]

theorem rep_unique {m m' : List Bool} {r r' : ℕ} (hm : RotMin m) (hm' : RotMin m')
    (hl : m.length = m'.length) (hr : r < m.length) (hr' : r' < m.length)
    (e : m.rotate r = m'.rotate r') : m = m' ∧ r = r' := by
  have key : ∀ (a b : List Bool) (ra rb : ℕ), RotMin a → RotMin b → a.length = b.length →
      rb ≤ ra → ra < a.length → a.rotate ra = b.rotate rb → a = b ∧ ra = rb := by
    intro a b ra rb ha hb hl hle hra e
    have hb' : b = a.rotate (ra - rb) := by
      have : a.rotate ra = (a.rotate (ra - rb)).rotate rb := by
        rw [List.rotate_rotate, Nat.sub_add_cancel hle]
      rw [this] at e; exact (List.rotate_eq_rotate.1 e).symm
    by_cases h0 : ra - rb = 0
    · rw [h0, List.rotate_zero] at hb'; exact ⟨hb'.symm, by omega⟩
    · exfalso
      have h1 : a < b := by rw [hb']; exact ha.2 _ (by omega) (by omega)
      have h2 : b < a := by
        have : a = b.rotate (a.length - (ra - rb)) := by
          rw [hb', List.rotate_rotate, Nat.add_sub_cancel' (by omega), List.rotate_length]
        rw [this]
        exact hb.2 _ (by omega) (by omega)
      exact lt_asymm h1 h2
  rcases le_total r' r with h | h
  · exact key m m' r r' hm hm' hl h hr e
  · obtain ⟨h1, h2⟩ := key m' m r' r hm' hm hl.symm h (by omega) e.symm
    exact ⟨h1.symm, h2.symm⟩


def pw (u : List Bool) (k : ℕ) : List Bool := (List.replicate k u).flatten

theorem pw_succ (u : List Bool) (k : ℕ) : pw u (k+1) = u ++ pw u k := by
  simp [pw, List.replicate_succ]

theorem pw_length (u : List Bool) (k : ℕ) : (pw u k).length = k * u.length := by
  induction k with
  | zero => simp [pw]
  | succ k ih => rw [pw_succ, List.length_append, ih]; ring

theorem pw_count (u : List Bool) (k : ℕ) : (pw u k).count true = k * u.count true := by
  induction k with
  | zero => simp [pw]
  | succ k ih => rw [pw_succ, List.count_append, ih]; ring

theorem pw_get (u : List Bool) : ∀ k i, i < k * u.length → (pw u k)[i]? = u[i % u.length]?
  | 0, i, h => by simp at h
  | k+1, i, h => by
    rw [pw_succ]
    by_cases hi : i < u.length
    · rw [List.getElem?_append_left hi, Nat.mod_eq_of_lt hi]
    · push Not at hi
      rw [Nat.add_mul, one_mul] at h
      rw [List.getElem?_append_right hi, pw_get u k (i - u.length) (by omega),
        ← Nat.mod_eq_sub_mod hi]

theorem take_pw (u : List Bool) {k : ℕ} (hk : 0 < k) : (pw u k).take u.length = u := by
  cases k with
  | zero => omega
  | succ k => rw [pw_succ]; simp

theorem stab_add {w : List Bool} {a b : ℕ} (ha : w.rotate a = w) (hb : w.rotate b = w) :
    w.rotate (a+b) = w := by rw [← List.rotate_rotate, ha, hb]

theorem stab_sub {w : List Bool} {a b : ℕ} (ha : w.rotate a = w) (hab : w.rotate (a+b) = w) :
    w.rotate b = w := by rw [← List.rotate_rotate, ha] at hab; exact hab

theorem stab_mul {w : List Bool} {a : ℕ} (ha : w.rotate a = w) : ∀ q, w.rotate (a*q) = w
  | 0 => by simp
  | q+1 => by rw [Nat.mul_succ]; exact stab_add (stab_mul ha q) ha

noncomputable def per (w : List Bool) : ℕ := sInf {r | 0 < r ∧ w.rotate r = w}

theorem per_spec {w : List Bool} (hne : w ≠ []) : 0 < per w ∧ w.rotate (per w) = w :=
  Nat.sInf_mem (s := {r | 0 < r ∧ w.rotate r = w})
    ⟨w.length, List.length_pos_iff.2 hne, List.rotate_length w⟩

theorem per_min {w : List Bool} {r : ℕ} (h0 : 0 < r) (hr : w.rotate r = w) : per w ≤ r :=
  Nat.sInf_le ⟨h0, hr⟩

theorem per_dvd {w : List Bool} (hne : w ≠ []) : per w ∣ w.length := by
  obtain ⟨hp, hs⟩ := per_spec hne
  have h1 := stab_mul hs (w.length / per w)
  have h2 : w.rotate (per w * (w.length / per w) + w.length % per w) = w := by
    rw [Nat.div_add_mod]; exact List.rotate_length w
  have h3 := stab_sub h1 h2
  by_contra hnd
  have hm : 0 < w.length % per w := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
  have := per_min hm h3
  have := Nat.mod_lt w.length hp
  omega

theorem rot_get {w : List Bool} {r i : ℕ} (hi : i < w.length) :
    (w.rotate r)[i]? = w[(i + r) % w.length]? := List.getElem?_rotate hi

theorem periodic_get {w : List Bool} {d : ℕ} (hd : 0 < d) (hr : w.rotate d = w) :
    ∀ i, i < w.length → w[i]? = w[i % d]? := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases hid : i < d
    · rw [Nat.mod_eq_of_lt hid]
    · push Not at hid
      have h1 : w[i - d]? = w[(i - d) % d]? := ih (i - d) (by omega) (by omega)
      have h2 : (w.rotate d)[i - d]? = w[(i - d + d) % w.length]? := rot_get (by omega)
      rw [hr, Nat.sub_add_cancel hid, Nat.mod_eq_of_lt hi] at h2
      rw [← h2, h1, ← Nat.mod_eq_sub_mod hid]

theorem eq_pw {w : List Bool} (hne : w ≠ []) {d : ℕ} (hd : 0 < d) (hr : w.rotate d = w)
    (hdvd : d ∣ w.length) : w = pw (w.take d) (w.length / d) := by
  have hdl : d ≤ w.length := Nat.le_of_dvd (List.length_pos_iff.2 hne) hdvd
  have htl : (w.take d).length = d := by simp [hdl]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < w.length
  · rw [pw_get _ _ _ (by rw [htl, Nat.div_mul_cancel hdvd]; exact hi), htl,
      periodic_get hd hr i hi, List.getElem?_take_of_lt (Nat.mod_lt _ hd)]
  · push Not at hi
    rw [List.getElem?_eq_none hi, List.getElem?_eq_none
      (by rw [pw_length, htl, Nat.div_mul_cancel hdvd]; exact hi)]

theorem take_prim {w : List Bool} (hne : w ≠ []) : Prim (w.take (per w)) := by
  obtain ⟨hp, hr⟩ := per_spec hne
  have hdvd := per_dvd hne
  have hlen := List.length_pos_iff.2 hne
  have hdl : per w ≤ w.length := Nat.le_of_dvd hlen hdvd
  have htl : (w.take (per w)).length = per w := by simp [hdl]
  intro s hs hsl e
  rw [htl] at hsl
  have : w.rotate s = w := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < w.length
    · rw [rot_get hi, periodic_get hp hr ((i + s) % w.length) (Nat.mod_lt _ hlen),
        Nat.mod_mod_of_dvd _ hdvd, periodic_get hp hr i hi]
      have h1 : (w.take (per w))[(i % per w + s) % per w]? = w[(i % per w + s) % per w]? :=
        List.getElem?_take_of_lt (Nat.mod_lt _ hp)
      have h2 : (w.take (per w))[i % per w]? = w[i % per w]? :=
        List.getElem?_take_of_lt (Nat.mod_lt _ hp)
      have h3 := rot_get (w := w.take (per w)) (r := s) (i := i % per w)
        (by rw [htl]; exact Nat.mod_lt _ hp)
      rw [e, htl] at h3
      rw [Nat.mod_add_mod] at h3 h1
      rw [← h1, ← h3, h2]
    · push Not at hi
      rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none hi]
  have := per_min hs this
  omega

theorem per_pw {u : List Bool} (hu : Prim u) (hne : u ≠ []) {k : ℕ} (hk : 0 < k) :
    per (pw u k) = u.length := by
  have hL := List.length_pos_iff.2 hne
  have hkL : 0 < k * u.length := Nat.mul_pos hk hL
  have hlen : (pw u k).length = k * u.length := pw_length u k
  have hdvd : u.length ∣ k * u.length := dvd_mul_left _ _
  have key : ∀ s, (pw u k).rotate s = pw u k → ∀ j, j < u.length →
      u[(j + s) % u.length]? = u[j]? := by
    intro s hs j hj
    have hjk : j < k * u.length := lt_of_lt_of_le hj (Nat.le_mul_of_pos_left _ hk)
    have h1 := rot_get (w := pw u k) (r := s) (i := j) (by rw [hlen]; exact hjk)
    rw [hs, hlen, pw_get u k j hjk, pw_get u k ((j + s) % (k * u.length)) (Nat.mod_lt _ hkL),
      Nat.mod_mod_of_dvd _ hdvd, Nat.mod_eq_of_lt hj] at h1
    exact h1.symm
  have hrot : (pw u k).rotate u.length = pw u k := by
    apply List.ext_getElem?; intro i
    by_cases hi : i < (pw u k).length
    · have hi' : i < k * u.length := by rwa [hlen] at hi
      rw [rot_get hi, hlen, pw_get u k ((i + u.length) % (k * u.length)) (Nat.mod_lt _ hkL),
        Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right, pw_get u k i hi']
    · push Not at hi
      rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none hi]
  apply le_antisymm (per_min hL hrot)
  by_contra hlt; push Not at hlt
  have hne' : pw u k ≠ [] := by
    intro h
    have h0 : (pw u k).length = 0 := by rw [h]; rfl
    rw [hlen] at h0
    exact hkL.ne' h0
  obtain ⟨hp, hr⟩ := per_spec hne'
  apply hu (per (pw u k)) hp hlt
  apply List.ext_getElem?; intro j
  by_cases hj : j < u.length
  · rw [rot_get hj]; exact key _ hr j hj
  · push Not at hj
    rw [List.getElem?_eq_none (by simpa using hj), List.getElem?_eq_none hj]

theorem count_rotate (l : List Bool) (r : ℕ) : (l.rotate r).count true = l.count true :=
  (List.rotate_perm l r).count_eq true

theorem decomp {w : List Bool} {n : ℕ} (hn : 0 < n) (hl : w.length = 2 * n)
    (hc : w.count true = n) :
    ∃ u q, Prim u ∧ u ≠ [] ∧ w = pw u q ∧ q * u.count true = n ∧
      u.length = 2 * u.count true ∧ per w = u.length ∧ 0 < q := by
  have hne : w ≠ [] := by intro h; rw [h] at hl; simp at hl; omega
  obtain ⟨hp, hr⟩ := per_spec hne
  have hdvd := per_dvd hne
  have hlen := List.length_pos_iff.2 hne
  have hdl := Nat.le_of_dvd hlen hdvd
  have hw := eq_pw hne hp hr hdvd
  have htl : (w.take (per w)).length = per w := by simp [hdl]
  have hq : 0 < w.length / per w := Nat.div_pos hdl hp
  have hqc : w.length / per w * (w.take (per w)).count true = n := by
    rw [← pw_count, ← hw, hc]
  have hqd : w.length / per w * per w = w.length := Nat.div_mul_cancel hdvd
  refine ⟨w.take (per w), w.length / per w, take_prim hne, ?_, hw, hqc, ?_, htl.symm, hq⟩
  · intro h; rw [h] at htl; simp at htl; omega
  · rw [htl]
    apply Nat.eq_of_mul_eq_mul_left hq
    have h5 : w.length = 2 * (w.length / per w * (w.take (per w)).count true) := by
      rw [hqc, hl]
    calc w.length / per w * per w = w.length := hqd
      _ = 2 * (w.length / per w * (w.take (per w)).count true) := h5
      _ = w.length / per w * (2 * (w.take (per w)).count true) := by ring


open Classical in
noncomputable def W (m : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin m → Bool)).image List.ofFn

theorem mem_W {m : ℕ} {l : List Bool} : l ∈ W m ↔ l.length = m := by
  constructor
  · intro hl; obtain ⟨f, _, rfl⟩ := Finset.mem_image.1 hl; simp
  · rintro rfl; exact Finset.mem_image.2 ⟨fun i => l[i], Finset.mem_univ _, List.ofFn_getElem⟩

theorem filt_len (l : List Bool) : (l.filter (fun b => b)).length = l.count true := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [List.filter_cons, List.count_cons, ih]

open Classical in
noncomputable def Lyn (e : ℕ) : Finset (List Bool) :=
  (W (2 * e)).filter (fun l => l.count true = e ∧ isLyndonWord l)

open Classical in
noncomputable def Bal (n : ℕ) : Finset (List Bool) :=
  (W (2 * n)).filter (fun l => l.count true = n)

theorem wordcount_eq (n : ℕ) : a022553WordCount n = (Lyn n).card := by
  classical
  unfold a022553WordCount Lyn W
  rw [Finset.filter_image, Finset.card_image_of_injective _ List.ofFn_injective]
  simp only [filt_len]

theorem count_ofFn : ∀ (m : ℕ) (f : Fin m → Bool),
    (List.ofFn f).count true = (Finset.univ.filter (fun i => f i = true)).card
  | 0, f => by simp
  | m+1, f => by
    rw [List.ofFn_succ, List.count_cons, count_ofFn m, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_succ]
    rcases Bool.eq_false_or_eq_true (f 0) with h | h <;> simp [h, add_comm]

theorem card_bal (n : ℕ) : (Bal n).card = (2 * n).choose n := by
  classical
  unfold Bal W
  rw [Finset.filter_image, Finset.card_image_of_injective _ List.ofFn_injective]
  simp only [count_ofFn]
  rw [show (2 * n).choose n = (Finset.powersetCard n (Finset.univ : Finset (Fin (2 * n)))).card
    by simp]
  apply Finset.card_nbij' (fun f => Finset.univ.filter (fun i => f i = true))
    (fun s i => decide (i ∈ s))
  · intro f hf; simpa [Finset.mem_powersetCard] using hf
  · intro s hs; simpa [Finset.mem_powersetCard] using hs
  · intro f _; funext i; simp
  · intro s _; ext i; simp

theorem fiber (n e : ℕ) (hn : 0 < n) (he : e ∣ n) :
    ((Bal n).filter (fun w => per w / 2 = e)).card = 2 * e * (Lyn e).card := by
  have he0 : 0 < e := Nat.pos_of_dvd_of_pos he hn
  obtain ⟨q, hq⟩ := he
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hq; omega
    · exact h
  rw [show 2 * e * (Lyn e).card = ((Lyn e) ×ˢ Finset.range (2 * e)).card by
    rw [Finset.card_product, Finset.card_range, mul_comm]]
  symm
  apply Finset.card_bij (fun p _ => pw (p.1.rotate p.2) q)
  · rintro ⟨l, r⟩ hp
    simp only [Finset.mem_product, Lyn, Bal, Finset.mem_filter, mem_W, Finset.mem_range] at hp ⊢
    obtain ⟨⟨hl, hc, hly⟩, hr⟩ := hp
    have hrm := (lyndon_iff l).1 hly
    have hne : l.rotate r ≠ [] := by
      intro h; have := congrArg List.length h; simp [hl] at this; omega
    have hprim := prim_rotate hrm.prim r
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [pw_length, List.length_rotate, hl, hq]; ring
    · rw [pw_count, count_rotate, hc, hq]; ring
    · rw [per_pw hprim hne hq0, List.length_rotate, hl]; omega
  · rintro ⟨l, r⟩ hp ⟨l', r'⟩ hp' heq
    simp only [Finset.mem_product, Lyn, Finset.mem_filter, mem_W, Finset.mem_range] at hp hp'
    obtain ⟨⟨hl, hc, hly⟩, hr⟩ := hp
    obtain ⟨⟨hl', hc', hly'⟩, hr'⟩ := hp'
    have a1 : (pw (l.rotate r) q).take (2 * e) = l.rotate r := by
      have := take_pw (l.rotate r) hq0; rwa [List.length_rotate, hl] at this
    have a2 : (pw (l'.rotate r') q).take (2 * e) = l'.rotate r' := by
      have := take_pw (l'.rotate r') hq0; rwa [List.length_rotate, hl'] at this
    have h1 : l.rotate r = l'.rotate r' := by
      rw [← a1, ← a2]; exact congrArg (fun x => x.take (2 * e)) heq
    obtain ⟨h2, h3⟩ := rep_unique ((lyndon_iff l).1 hly) ((lyndon_iff l').1 hly')
      (by rw [hl, hl']) (by omega) (by omega) h1
    rw [h2, h3]
  · intro w hw
    simp only [Bal, Finset.mem_filter, mem_W] at hw
    obtain ⟨⟨hl, hc⟩, hpe⟩ := hw
    obtain ⟨u, k, hu, hune, hwu, hkc, hul, hper, hk⟩ := decomp hn hl hc
    have hce : u.count true = e := by omega
    have hk' : k = q := by
      apply Nat.eq_of_mul_eq_mul_left he0
      rw [← hq, ← hkc, hce, mul_comm]
    obtain ⟨m, r, hm, hr, hml, hum⟩ := exists_rep hune hu
    refine ⟨(m, r), ?_, ?_⟩
    · simp only [Finset.mem_product, Lyn, Finset.mem_filter, mem_W, Finset.mem_range]
      refine ⟨⟨?_, ?_, (lyndon_iff m).2 hm⟩, ?_⟩
      · rw [hml, hul, hce]
      · rw [← count_rotate m r, ← hum, hce]
      · rw [hul, hce] at hr; exact hr
    · simp only
      rw [← hum, ← hk', ← hwu]

theorem bal_sum (n : ℕ) (hn : 0 < n) :
    (Bal n).card = ∑ e ∈ n.divisors, 2 * e * (Lyn e).card := by
  have H : ∀ w ∈ Bal n, (fun w => per w / 2) w ∈ n.divisors := by
    intro w hw
    simp only [Bal, Finset.mem_filter, mem_W] at hw
    obtain ⟨u, k, hu, hune, hwu, hkc, hul, hper, hk⟩ := decomp hn hw.1 hw.2
    rw [Nat.mem_divisors]
    refine ⟨⟨k, ?_⟩, hn.ne'⟩
    simp only
    rw [hper, hul, Nat.mul_div_cancel_left _ (by norm_num), ← hkc, mul_comm]
  rw [Finset.card_eq_sum_card_fiberwise H]
  refine Finset.sum_congr rfl (fun e he => ?_)
  exact fiber n e hn (Nat.dvd_of_mem_divisors he)

theorem final : a022553 0 = 1 ∧
      ∀ n : ℕ, 0 < n →
        ((2 * n : ℕ) : ℚ) * (a022553 n : ℚ) = a022553MobiusSum n := by
  refine ⟨by simp [a022553], ?_⟩
  have hA : ∀ n, 0 < n → a022553 n = (Lyn n).card := by
    intro n hn; rw [a022553, if_neg hn.ne', wordcount_eq]
  have hsum : ∀ n > 0, ∑ i ∈ n.divisors, ((2 * i : ℕ) : ℚ) * (a022553 i : ℚ) =
      (((2 * n).choose n : ℕ) : ℚ) := by
    intro n hn
    rw [← card_bal n, bal_sum n hn]
    push_cast
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hA i (Nat.pos_of_mem_divisors hi)]
  have hm := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun i => ((2 * i : ℕ) : ℚ) * (a022553 i : ℚ))
    (g := fun n => (((2 * n).choose n : ℕ) : ℚ))).1 hsum
  intro n hn
  have h2 := hm n hn
  have h3 : ∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℚ) *
      (((2 * x.2).choose x.2 : ℕ) : ℚ) = a022553MobiusSum n := by
    rw [Nat.sum_divisorsAntidiagonal' (fun a b => ((ArithmeticFunction.moebius a : ℤ) : ℚ) *
      (((2 * b).choose b : ℕ) : ℚ))]
    rfl
  exact h2.symm.trans h3


end A22553

theorem OMA.solution : type_of% @OMA.S_oeis_a022553.main := A22553.final
