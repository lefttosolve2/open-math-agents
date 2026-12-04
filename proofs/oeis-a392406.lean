import OMAStatements.S_oeis_a392406
namespace Runs
open OMA.S_oeis_a392406

def scan (s : Option (ℤ × ℤ × List ℤ)) (x : ℤ) : Option (ℤ × ℤ × List ℤ) :=
  match s with
  | none => some (x,1,[])
  | some (y,k,l) => if x = y then some (x,k+1,l) else some (x,1,k::l)

def out (s : Option (ℤ × ℤ × List ℤ)) : List ℤ :=
  match s with
  | none => []
  | some (_,k,l) => k::l

def E (l : List ℤ) := out (l.reverse.foldl scan none)

theorem fold_reverse_head (a : ℤ) (l : List ℤ) :
    (a::l).reverse.foldl scan none = some (a, (E (a::l)).headD 0, (E (a::l)).tail) := by
  simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases h : l.reverse.foldl scan none with
  | none => simp [scan, E, List.reverse_cons, h, out]
  | some s =>
    obtain ⟨x,k,p⟩ := s
    by_cases hax : a = x <;> simp [scan, E, List.reverse_cons, h, out, hax]

@[simp] theorem E_nil : E [] = [] := rfl
@[simp] theorem E_single (a : ℤ) : E [a] = [1] := rfl

theorem E_same (a : ℤ) (l : List ℤ) : E (a::a::l) = ((E (a::l)).headD 0 + 1) :: (E (a::l)).tail := by
  simp only [E, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] at ⊢
  have h := fold_reverse_head a l
  rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
  rw [h]
  simp [scan, out]

theorem ed {a b : ℤ} (hab : a ≠ b) (l : List ℤ) : E (a::b::l) = 1 :: E (b::l) := by
  simp only [E, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] at ⊢
  have h := fold_reverse_head b l
  rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
  rw [h]
  simp [scan, out, hab]

theorem ei {a r : ℤ} {l t : List ℤ} (h : E (a::l) = r::t) : E (a::a::l) = (r+1)::t := by
  rw [E_same,h]
  rfl

theorem E_ne {l : List ℤ} (hl : l ≠ []) : E l ≠ [] := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons a l => unfold E; rw [fold_reverse_head]; simp [out]

theorem E_cons (a : ℤ) (l : List ℤ) : ∃ r t, E (a::l) = r::t :=
  List.exists_cons_of_ne_nil (E_ne (by simp))

theorem E_pos (a : ℤ) (l : List ℤ) : 0 < (E (a::l)).headD 0 := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    by_cases h : a=b
    · subst b
      rw [E_same]
      simp only [List.headD_cons]
      have := ih a
      omega
    · simp [ed h]

theorem scan_loop (xs : List ℤ) (a : ℤ) (g : List ℤ) (gs : List (List ℤ)) :
    out (xs.foldl scan (some (a, (g.length : ℤ)+1, gs.map (fun x => (x.length : ℤ))))) =
      ((List.splitBy.loop (fun x y : ℤ => x == y) xs a g gs).map (fun x => (x.length : ℤ))).reverse := by
  induction xs generalizing a g gs with
  | nil => simp [out, List.splitBy.loop, List.map_reverse]
  | cons b xs ih =>
    by_cases h : b = a
    · subst b
      simpa [scan, List.splitBy.loop, Nat.cast_add, add_assoc] using ih a (a::g) gs
    · have h' : (a == b) = false := by simpa using Ne.symm h
      simpa [scan, List.splitBy.loop, h, h', Nat.cast_add] using ih b [] ((a::g).reverse::gs)

theorem E_run (l : List ℤ) : E l = (runLengths l.reverse).reverse := by
  cases h : l.reverse with
  | nil => simp [E, h, runLengths, out]
  | cons a xs => simpa [E, h, scan, runLengths, List.splitBy] using scan_loop xs a [] []

theorem E_len (l : List ℤ) : (E l).length ≤ l.length ∧
    ((E l).length = l.length → E l = List.replicate l.length 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      by_cases h : a = b
      · subst b
        rw [E_same]
        have hh := E_ne (l := a::l) (by simp)
        simp only [List.length_cons, List.length_tail] at *
        have hp : 0 < (E (a::l)).length := List.length_pos_iff.mpr hh
        omega
      · rw [ed h]
        simp only [List.length_cons, Nat.add_le_add_iff_right, Nat.add_right_cancel_iff]
        exact ⟨ih.1, fun h => by rw [ih.2 h]; rfl⟩

theorem E_rep (k : ℕ) (a : ℤ) : E (List.replicate (k+1) a) = [((k+1 : ℕ) : ℤ)] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, E_same, ← List.replicate_succ, ih]
    simp

theorem rep_swap (n : ℕ) (a : ℤ) (l : List ℤ) :
    List.replicate n a ++ a::l = a::(List.replicate n a ++ l) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

theorem rep_shift (n : ℕ) (a : ℤ) (l : List ℤ) :
    List.replicate n a ++ a::l = List.replicate (n+1) a ++ l := by
  rw [rep_swap, List.replicate_succ, List.cons_append]

theorem E_grow {a r : ℤ} {l t : List ℤ} (h : E (a::l) = r::t) (n : ℕ) :
    E (List.replicate n a ++ a::l) = (r+n)::t := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [rep_swap] at ih
    rw [List.replicate_succ,List.cons_append,rep_swap]
    simpa [Nat.cast_succ, add_assoc] using ei ih

theorem iter_E (n : ℕ) (l : List ℤ) : (E^[n]) l = ((runLengths^[n]) l.reverse).reverse := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, E_run, List.reverse_reverse]

theorem hits (l : List ℤ) (h : l ≠ []) : ∃ n, ((E^[n]) l).length = 1 := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    have hp : 0 < l.length := List.length_pos_iff.mpr h
    by_cases h1 : l.length = 1
    · exact ⟨0, h1⟩
    by_cases hlt : (E l).length < l.length
    · obtain ⟨k,hk⟩ := ih (E l) hlt (E_ne h)
      exact ⟨k+1, by rwa [Function.iterate_succ_apply]⟩
    · have hrep := (E_len l).2 (by have := (E_len l).1; omega)
      obtain ⟨m,hm⟩ : ∃ m, l.length = m+1 := ⟨l.length-1, by omega⟩
      refine ⟨2, ?_⟩
      change (E (E l)).length = 1
      rw [hrep, hm, E_rep]
      rfl

noncomputable abbrev R (l : List ℤ) := runsResistance l.reverse

theorem R_inf (l : List ℤ) : R l = sInf {n : ℕ | ((E^[n]) l).length = 1} := by
  unfold R runsResistance
  congr 1
  ext n
  simp [iter_E]

theorem R_hit {l : List ℤ} (h : l ≠ []) : ((E^[R l]) l).length = 1 := by
  rw [R_inf]
  exact Nat.sInf_mem (hits l h)

theorem R_le {l : List ℤ} {k : ℕ} (h : ((E^[k]) l).length = 1) : R l ≤ k := by
  rw [R_inf]
  exact Nat.sInf_le h

theorem rs {l : List ℤ} (h : 1 < l.length) : R l = R (E l) + 1 := by
  have hn : l ≠ [] := by rintro rfl; simp at h
  have hp : R l ≠ 0 := by intro he; have hh := R_hit hn; rw [he] at hh; simp at hh; omega
  have h1 : R l ≤ R (E l) + 1 := R_le (by rw [Function.iterate_succ_apply]; exact R_hit (E_ne hn))
  obtain ⟨k,hk⟩ : ∃ k, R l = k+1 := ⟨R l-1, by omega⟩
  have hh := R_hit hn
  rw [hk, Function.iterate_succ_apply] at hh
  have h2 := R_le hh
  omega

theorem eswap {a b : ℤ} {t : List ℤ} (ha : a ≠ t.headD 0) (hb : b ≠ t.headD 0) : E (a::t) = E (b::t) := by
  cases t with
  | nil => simp
  | cons c t => exact (ed ha _).trans (ed hb _).symm

theorem rh {a b : ℤ} {t : List ℤ} (ha : a ≠ t.headD 0) (hb : b ≠ t.headD 0) : R (a::t) = R (b::t) := by
  cases t with
  | nil =>
    have h1 : R [a] ≤ 0 := R_le (k := 0) rfl
    have h2 : R [b] ≤ 0 := R_le (k := 0) rfl
    omega
  | cons c t => rw [rs (by simp : 1 < (a::c::t).length), rs (by simp : 1 < (b::c::t).length), eswap ha hb]

theorem rfront {a b : ℤ} {t : List ℤ} (ha : a ≠ t.headD 0) (hb : b ≠ t.headD 0)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) : R (1::a::t) = R (1::b::t) := by
  rw [rs (by simp : 1 < (1::a::t).length), rs (by simp : 1 < (1::b::t).length), ed ha1.symm, ed hb1.symm, eswap ha hb]

theorem cap {a r : ℤ} {l t : List ℤ} (hl : 1 < (a::l).length)
    (he : E (a::l) = r::t) (hn : R (a::a::l) ≠ R (a::l)) :
    t.headD 0 = r ∨ t.headD 0 = r+1 := by
  by_contra! h
  apply hn
  rw [rs (by simp : 1 < (a::a::l).length), rs hl, ei he, he, rh (Ne.symm h.2) (Ne.symm h.1)]

structure QRule (l : List ℤ) (m : Bool) (b : ℤ) : Prop where
  pos : 0 < b
  rise : ∀ r : ℤ, 1 ≤ r → r < b → R ((r+1)::l) ≠ R (r::l)
  top : m = true → R ((b+1)::l) = R (b::l)

structure QSys where
  good : List ℤ → Bool → Prop
  len : ∀ {l m}, good l m → 1 < l.length
  diff : ∀ {l m}, good l m → R (1::l) ≠ R l
  next : ∀ {l m}, good l m → ∃ b, QRule l m b ∧ good (b::l) (!m)

theorem q_range {l : List ℤ} {m : Bool} {b : ℤ} (h : QRule l m b) :
    (b = 1 ∨ b = 2 ∨ b = 3) ∧ (1 < b → l.headD 0 = 1 ∨ l.headD 0 = 2) ∧
    (b = 3 → l.headD 0 = 2) ∧ (b = 2 → l.headD 0 = 2 → m = false) := by
  have hc (r : ℤ) (hr : 1 ≤ r) (hrb : r < b) : l.headD 0 = r ∨ l.headD 0 = r+1 := by
    by_contra! hn
    exact h.rise r hr hrb (rh (Ne.symm hn.2) (Ne.symm hn.1))
  have h1 := hc 1 (by omega)
  have h2 := hc 2 (by omega)
  have h3 := hc 3 (by omega)
  have hb := h.pos
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro hbe hl
  cases m with
  | false => rfl
  | true =>
    subst b
    have hh := h.top rfl
    have he : R (3::l) = R (1::l) := rh (by omega) (by omega)
    have hn := h.rise 1 (by omega) (by omega)
    exfalso
    exact hn (hh.symm.trans he)

theorem q_one_cap (S : QSys) {l t : List ℤ} {r : ℤ} {m : Bool}
    (h : S.good (1::l) m) (he : E (1::l) = r::t) : t.headD 0 = r ∨ t.headD 0 = r+1 :=
  cap (S.len h) he (S.diff h)

theorem q_dist_cap (S : QSys) {a r : ℤ} {l t u : List ℤ} {m : Bool}
    (h : S.good (a::l) m) (ha : a ≠ 1) (he : E (a::l) = 1::t)
    (ht : 1 < (1::t).length) (het : E (1::t) = r::u) : u.headD 0 = r ∨ u.headD 0 = r+1 := by
  apply cap ht het
  have hd := S.diff h
  rw [rs (by simp : 1 < (1::a::l).length), rs (S.len h), ed (Ne.symm ha), he] at hd
  omega

set_option maxHeartbeats 1000000 in
theorem q_fresh (S : QSys) {a b c : ℤ} {l t : List ℤ} {m : Bool}
    (hab : b ≠ a) (he : E (a::l) = 1::t)
    (h : S.good (b::a::l) m) (hr : QRule (b::a::l) m c)
    (hn : S.good (c::b::a::l) (!m)) : c ≠ b := by
  intro hcb
  subst c
  have hE : E (b::a::l) = 1::1::t := by rw [ed hab, he]
  have hEE : E (b::b::a::l) = 2::1::t := ei hE
  have hc := q_range hr
  simp only [List.headD_cons] at hc
  rcases hc.1 with hb | hb | hb
  · subst b
    have hh := q_one_cap S hn hEE
    norm_num at hh
  · subst b
    obtain rfl : m = false := hc.2.2.2 rfl rfl
    have heq : R (2::2::2::a::l) = R (2::2::a::l) := by
      rw [rs (by simp : 1 < (2::2::2::a::l).length), rs (S.len hn), ei hEE, hEE]
      congr 1
      exact rh (by simp) (by simp)
    obtain ⟨d, hd, hnd⟩ := S.next hn
    have hdR := q_range hd
    simp only [List.headD_cons, Bool.not_false] at hdR
    have hde : d = 3 := by
      rcases hdR.1 with h1 | h2 | h3
      · subst d
        exact False.elim (S.diff hn ((hd.top rfl).symm.trans heq))
      · subst d
        have := hdR.2.2.2 (by simp) (by simp)
        contradiction
      · exact h3
    subst d
    obtain ⟨f, hf, hnf⟩ := S.next hnd
    have hfR := q_range hf
    simp only [List.headD_cons] at hfR
    have hfe : f = 1 := by omega
    subst f
    obtain ⟨g, hg, hng⟩ := S.next hnf
    have hE3 : E (3::2::2::a::l) = 1::2::1::t := by rw [ed (by norm_num : (3:ℤ) ≠ 2), hEE]
    have hE4 : E (1::3::2::2::a::l) = 1::1::2::1::t := by rw [ed (by norm_num : (1:ℤ) ≠ 3), hE3]
    have hgR := q_range hg
    simp only [List.headD_cons] at hgR
    have hge : g = 2 := by
      rcases hgR.1 with h1 | h2 | h3
      · subst g
        have hh := q_one_cap S hng (ei hE4)
        norm_num at hh
      · exact h2
      · have := hgR.2.2.1 h3
        omega
    subst g
    have hE5 : E (2::1::3::2::2::a::l) = 1::1::1::2::1::t := by rw [ed (by norm_num : (2:ℤ) ≠ 1), hE4]
    have hl : E (1::2::1::t) = 1::1::E (1::t) := by
      rw [ed (by norm_num : (1:ℤ) ≠ 2), ed (by norm_num : (2:ℤ) ≠ 1)]
    have he' : E (1::1::1::2::1::t) = 3::1::E (1::t) := by
      have h' := ei (ei hl)
      norm_num at h' ⊢
      exact h'
    have hh := q_dist_cap S hng (by norm_num) hE5 (by simp) he'
    norm_num at hh
  · subst b
    have := hc.2.2.1 rfl
    omega

theorem grow_many {P : List ℤ → Prop} {a : ℤ} {v : List ℤ} (hv : P v)
    (step : ∀ u, P u → ∃ n : ℕ, 0 < n ∧ P (List.replicate n a ++ u)) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ P (List.replicate n a ++ v) := by
  induction N with
  | zero => exact ⟨0, le_rfl, hv⟩
  | succ N ih =>
    obtain ⟨n,hn,hp⟩ := ih
    obtain ⟨m,hm,hs⟩ := step _ hp
    refine ⟨m+n, by omega, ?_⟩
    rwa [List.replicate_add, List.append_assoc]

theorem grow_bad {P : List ℤ → Prop} {a : ℤ} {v : List ℤ} (hv : P (a::v))
    (step : ∀ u, P u → ∃ n : ℕ, 0 < n ∧ P (List.replicate n a ++ u))
    (bound : ∀ {u k t}, P u → E u = k::t → 2 < k → t.headD 0 + 1 < k → False) : False := by
  obtain ⟨r,t,he⟩ := E_cons a v
  obtain ⟨N,hN⟩ := exists_nat_gt (max 2 (t.headD 0+1)-r)
  obtain ⟨n,hn,hp⟩ := grow_many hv step N
  have hm : max 2 (t.headD 0+1) < r + (n:ℤ) := by omega
  exact bound hp (E_grow he n) (lt_of_le_of_lt (le_max_left ..) hm) (lt_of_le_of_lt (le_max_right ..) hm)

def Ones (S : QSys) (u : List ℤ) : Prop :=
  ∃ a b l t m, b ≠ a ∧ b ≠ 1 ∧ E (a::l) = 1::t ∧ S.good (b::a::l) m ∧ E (b::a::l) = u

theorem ones_more (S : QSys) (u : List ℤ) (h : Ones S u) :
    ∃ n : ℕ, 0 < n ∧ Ones S (List.replicate n 1 ++ u) := by
  obtain ⟨a,b,l,t,m,hab,hb,he,hq,rfl⟩ := h
  have hu : E (b::a::l) = 1::1::t := by rw [ed hab,he]
  obtain ⟨c,hc,hqc⟩ := S.next hq
  have hcb := q_fresh S hab he hq hc hqc
  have huc := ed hcb (a::l)
  by_cases hc1 : c = 1
  · obtain ⟨d,hd,hqd⟩ := S.next hqc
    have hdc := q_fresh S hcb hu hqc hd hqd
    refine ⟨2, by omega, c,d,b::a::l,1::1::t,!!m,hdc,by omega,by rw [huc,hu],hqd,?_⟩
    rw [ed hdc, huc]
    rfl
  · exact ⟨1, by omega, b,c,a::l,1::t,!m,hcb,hc1,hu,hqc,huc⟩

theorem no_ones (S : QSys) {u : List ℤ} (h : Ones S u) : False := by
  obtain ⟨a,b,l,t,m,hab,hb,he,hq,rfl⟩ := h
  have hu : E (b::a::l) = 1::1::t := by rw [ed hab,he]
  apply grow_bad (P := Ones S) (a := 1) (v := 1::t) (by exact ⟨a,b,l,t,m,hab,hb,he,hq,hu⟩) (ones_more S)
  rintro u k z ⟨a',b',l',t',m',hab',hb',he',hq',rfl⟩ hk h1 h2
  have hu' : E (b'::a'::l') = 1::1::t' := by rw [ed hab',he']
  rw [hu'] at hk
  have hc := q_dist_cap S hq' hb' hu' (by simp) hk
  omega

theorem no_short (S : QSys) {a b : ℤ} {l t : List ℤ} {m : Bool}
    (hab : b ≠ a) (he : E (a::l) = 1::t) (hq : S.good (b::a::l) m) : False := by
  by_cases hb : b = 1
  · obtain ⟨c,hc,hqc⟩ := S.next hq
    have hcb := q_fresh S hab he hq hc hqc
    have hu : E (b::a::l) = 1::1::t := by rw [ed hab,he]
    exact no_ones S (u := E (c::b::a::l)) ⟨b,c,a::l,1::t,!m,hcb,by omega,hu,hqc,rfl⟩
  · exact no_ones S (u := E (b::a::l)) ⟨a,b,l,t,m,hab,hb,he,hq,rfl⟩

theorem no_three (S : QSys) {a : ℤ} {l : List ℤ} {m : Bool}
    (h : S.good (a::l) m) (h1 : S.good (a::a::l) (!m)) (h2 : S.good (a::a::a::l) (!!m))
    (hr1 : QRule (a::l) m a) (hr2 : QRule (a::a::l) (!m) a) : False := by
  have ha := q_range hr1
  have hb := q_range hr2
  simp only [List.headD_cons] at ha hb
  rcases ha.1 with h' | h' | h'
  · subst a
    obtain ⟨r,t,he⟩ := E_cons 1 l
    have hh0 := q_one_cap S h he
    have hh1 := q_one_cap S h1 (ei he)
    have hh2 := q_one_cap S h2 (ei (ei he))
    omega
  · subst a
    have hm := ha.2.2.2 rfl rfl
    have hnm := hb.2.2.2 rfl rfl
    simp [hm] at hnm
  · subst a
    have hh := ha.2.2.1 rfl
    omega

theorem q_double (S : QSys) {a b : ℤ} {l : List ℤ} {m : Bool}
    (h : S.good (a::b::l) m) (hab : a ≠ b) :
    (a = 1 ∨ a = 2) ∧ S.good (a::a::b::l) (!m) ∧
      ∃ c, c ≠ a ∧ S.good (c::a::a::b::l) (!!m) := by
  obtain ⟨c,hc,hn⟩ := S.next h
  have he := ed hab l
  by_cases hca : c = a
  · subst c
    have hh := q_range hc
    simp only [List.headD_cons] at hh
    refine ⟨by omega, hn, ?_⟩
    obtain ⟨d,hd,hnd⟩ := S.next hn
    refine ⟨d, ?_,hnd⟩
    rintro rfl
    exact no_three S h hn hnd hc hd
  · exact (no_short S hca he hn).elim

theorem q_leave (S : QSys) {l t : List ℤ} {m : Bool}
    (h : S.good (1::1::2::2::l) m) (he : E (2::2::l) = 2::t) :
    QRule (1::1::2::2::l) m 2 ∧ S.good (2::1::1::2::2::l) (!m) := by
  obtain ⟨b,hb,hg⟩ := S.next h
  have hbR := q_range hb
  simp only [List.headD_cons] at hbR
  have hu : E (1::2::2::l) = 1::2::t := by rw [ed (by norm_num : (1:ℤ) ≠ 2),he]
  have hb2 : b=2 := by
    rcases hbR.1 with hb1 | hb2 | hb3
    · subst b
      have hh := q_one_cap S hg (ei (ei hu))
      norm_num at hh
    · exact hb2
    · have := hbR.2.2.1 hb3
      omega
  subst b
  exact ⟨hb,hg⟩

def Twos (S : QSys) (u : List ℤ) : Prop :=
  ∃ l t m, S.good (1::1::2::2::l) m ∧ E (2::2::l) = 2::t ∧ E (1::1::2::2::l) = u

theorem twos_more (S : QSys) (u : List ℤ) (h : Twos S u) :
    ∃ n : ℕ, 0 < n ∧ Twos S (List.replicate n 2 ++ u) := by
  obtain ⟨l,t,m,h,he,rfl⟩ := h
  obtain ⟨_, hn⟩ := q_leave S h he
  obtain ⟨_, _, c, hc, hnc⟩ := q_double S hn (by norm_num)
  obtain ⟨hcr,hdd,_⟩ := q_double S hnc hc
  have hce : c = 1 := by omega
  subst c
  have he2 : E (2::2::1::1::2::2::l) = 2::E (1::1::2::2::l) :=
    ei (ed (by norm_num : (2:ℤ) ≠ 1) _)
  refine ⟨2, by omega, 1::1::2::2::l, E (1::1::2::2::l), _, hdd,he2,?_⟩
  exact ei (by rw [ed (by norm_num : (1:ℤ) ≠ 2), he2])

theorem no_twos (S : QSys) {u : List ℤ} (h : Twos S u) : False := by
  obtain ⟨l,t,m,h,he,rfl⟩ := h
  have hU : E (1::1::2::2::l) = 2::2::t := ei (by rw [ed (by norm_num : (1:ℤ) ≠ 2),he])
  apply grow_bad (P := Twos S) (a := 2) (v := 2::t) (by exact ⟨l,t,m,h,he,hU⟩) (twos_more S)
  rintro u k z ⟨l',t',m',hq,he',rfl⟩ hk hk1 hk2
  obtain ⟨hr,_⟩ := q_leave S hq he'
  have hU' : E (1::1::2::2::l') = 2::2::t' := ei (by rw [ed (by norm_num : (1:ℤ) ≠ 2),he'])
  obtain ⟨j,v,hj⟩ := E_cons 2 t'
  have hj' := ei hj
  rw [hU',hj'] at hk
  obtain ⟨hk',rfl⟩ := List.cons.inj hk
  subst k
  have ha : E (2::1::1::2::2::l') = 1::2::2::t' := by rw [ed (by norm_num : (2:ℤ) ≠ 1),hU']
  have hb : E (1::1::1::2::2::l') = 3::2::t' := ei hU'
  apply hr.rise 1 (by norm_num) (by norm_num)
  change R (2::1::1::2::2::l') = R (1::1::1::2::2::l')
  rw [rs (by simp : 1 < (2::1::1::2::2::l').length), rs (by simp : 1 < (1::1::1::2::2::l').length), ha,hb]
  rw [rs (by simp : 1 < (1::2::2::t').length), rs (by simp : 1 < (3::2::t').length)]
  rw [ed (by norm_num : (1:ℤ) ≠ 2), ed (by norm_num : (3:ℤ) ≠ 2), hj',hj]
  have hlast := rfront (a := j+1) (b := j) (t := v) (by omega) (by omega) (by omega) (by omega)
  simp only [hlast]

theorem q_from_two (S : QSys) {b : ℤ} {l : List ℤ} {m : Bool}
    (h : S.good (2::b::l) m) (hb : (2:ℤ) ≠ b) : False := by
  obtain ⟨_,_,c,hc,hn⟩ := q_double S h hb
  obtain ⟨hr,hd,_⟩ := q_double S hn hc
  have he : c=1 := by omega
  subst c
  exact no_twos S (u := E (1::1::2::2::b::l))
    ⟨b::l,E (b::l),_,hd,ei (ed hb l),rfl⟩

theorem q_from_fresh (S : QSys) {a b : ℤ} {l : List ℤ} {m : Bool}
    (h : S.good (a::b::l) m) (hab : a ≠ b) : False := by
  obtain ⟨hr,_,c,hc,hqc⟩ := q_double S h hab
  rcases hr with rfl | rfl
  · obtain ⟨hr',_,_⟩ := q_double S hqc hc
    have hce : c=2 := by omega
    subst c
    exact q_from_two S hqc hc
  · exact q_from_two S h hab

theorem q_absurd (S : QSys) {l : List ℤ} {m : Bool} (h : S.good l m) : False := by
  obtain ⟨a,_,ha⟩ := S.next h
  obtain ⟨b,hb,hqb⟩ := S.next ha
  by_cases hba : b = a
  · subst b
    obtain ⟨c,hc,hqc⟩ := S.next hqb
    by_cases hca : c=a
    · subst c
      exact no_three S ha hqb hqc hb hc
    · exact q_from_fresh S hqc hca
  · exact q_from_fresh S hqb hba

structure G (l : List ℤ) (b : ℤ) : Prop where
  pos : 0 < b
  change : R (b::l) ≠ R l
  least : ∀ j : ℤ, 0 < j → j < b → R (j::l) = R l

theorem g_shape {a b : ℤ} {l : List ℤ} (h : G (a::l) b) :
    b = 1 ∨ (a = 1 ∧ b = 2) ∨ b = a := by
  have hp := h.pos
  by_cases hb : b=1
  · exact Or.inl hb
  by_cases hba : b=a
  · exact Or.inr (Or.inr hba)
  by_cases ha : a=1
  · right; left; refine ⟨ha, ?_⟩
    by_contra hne
    exact h.change ((rh (t := a::l) hba (by simp [ha])).trans (h.least 2 (by omega) (by omega)))
  · exact (h.change ((rh (t := a::l) hba (by simpa using Ne.symm ha)).trans (h.least 1 (by omega) (by omega)))).elim

theorem g_binary {a b : ℤ} {l : List ℤ} (h : G (a::l) b) (hab : a=1 ∨ a=2 ∨ b≠a) : b=1 ∨ b=2 := by
  have := g_shape h
  omega

theorem switch_run {K : List ℤ → Prop} {T : List ℤ → ℤ → Prop}
    (next : ∀ l, K l → ∃ b, T l b ∧ K (b::l)) (a : ℤ) (l : List ℤ) (h : K l)
    (fin : ∃ n : ℕ, ¬ T (List.replicate n a ++ l) a) :
    ∃ n : ℕ, ∃ b : ℤ, b ≠ a ∧ T (List.replicate n a ++ l) b ∧
      K (b::(List.replicate n a ++ l)) ∧ ∀ j : ℕ, j < n → T (List.replicate j a ++ l) a := by
  obtain ⟨n,hn⟩ := fin
  induction n generalizing l with
  | zero =>
    obtain ⟨b,hb,hk⟩ := next l h
    refine ⟨0,b,?_,hb,hk,by omega⟩
    rintro rfl
    exact hn hb
  | succ n ih =>
    obtain ⟨b,hb,hk⟩ := next l h
    by_cases hba : b=a
    · subst b
      obtain ⟨k,b,hba,ht,hk',hr⟩ := ih (a::l) hk (by simpa only [rep_shift] using hn)
      refine ⟨k+1,b,hba,by simpa only [rep_shift] using ht,by simpa only [rep_shift] using hk',?_⟩
      intro j hj
      cases j with
      | zero => exact hb
      | succ j => simpa only [rep_shift] using hr j (by omega)
    · exact ⟨0,b,hba,hb,hk,by omega⟩

structure PSys where
  good : List ℤ → Prop
  len : ∀ {l}, good l → 1 < l.length
  next : ∀ {l}, good l → ∃ b, G l b ∧ good (b::l)

theorem p_switch (S : PSys) {a : ℤ} {l : List ℤ} (h : S.good (a::l)) :
    ∃ n : ℕ, ∃ b : ℤ, b ≠ a ∧ G (List.replicate n a ++ a::l) b ∧
      S.good (b::(List.replicate n a ++ a::l)) ∧ ∀ j : ℕ, j < n → G (List.replicate j a ++ a::l) a := by
  apply switch_run (fun _ => S.next) a (a::l) h
  obtain ⟨r,t,he⟩ := E_cons a l
  obtain ⟨n,hn⟩ := exists_nat_gt (t.headD 0-r)
  refine ⟨n, ?_⟩
  have ht := E_grow he n
  rw [rep_swap] at ht ⊢
  intro hg
  have hlen := S.len h
  have hl' : 1 < (a::(List.replicate n a ++ l)).length := by simp at hlen ⊢; omega
  have hc := cap hl' ht hg.change
  omega

def QGood (S : PSys) (q : List ℤ) (m : Bool) : Prop :=
  ∃ a b l, S.good (b::a::l) ∧ G (a::l) b ∧ (b=1 ∨ b=2) ∧ b≠a ∧
    1<(a::l).length ∧ 1<q.length ∧ E (a::l)=q ∧ m=(b==1)

theorem enc_fresh {a b : ℤ} {l : List ℤ} (hab : b ≠ a) (n : ℕ) :
    E (List.replicate n b ++ b::a::l) = (1+(n:ℤ))::E (a::l) := E_grow (ed hab l) n

theorem enc_fresh_more {a b : ℤ} {l : List ℤ} (hab : b ≠ a) (n : ℕ) :
    E (b::(List.replicate n b ++ b::a::l)) = (1+(n:ℤ)+1)::E (a::l) := by
  simpa [List.replicate_succ, Nat.cast_succ, add_assoc] using enc_fresh (l := l) hab (n+1)

theorem len_fresh (a b : ℤ) (l : List ℤ) (n : ℕ) : 1 < (List.replicate n b ++ b::a::l).length := by
  simp
  omega

theorem qgood_next (S : PSys) {q : List ℤ} {m : Bool} (h : QGood S q m) :
    ∃ d, QRule q m d ∧ QGood S (d::q) (!m) := by
  obtain ⟨a,b,l,hp,hg,hb,hab,hl,hq,rfl,rfl⟩ := h
  obtain ⟨n,c,hcb,hgc,hpn,hpast⟩ := p_switch S hp
  refine ⟨1+(n:ℤ), ⟨by omega, ?_, ?_⟩, ?_⟩
  · intro r hr hrn
    let k := (r-1).toNat
    have hk : (k:ℤ)=r-1 := Int.toNat_of_nonneg (by omega)
    have he := (hpast k (by omega)).change
    rw [rs (by simp : 1 < (b::(List.replicate k b ++ b::a::l)).length), rs (len_fresh a b l k),
      enc_fresh_more hab, enc_fresh hab] at he
    have hk' : (1:ℤ)+(k:ℤ)=r := by omega
    rw [hk'] at he
    omega
  · intro hm
    have hb1 : b=1 := by simpa using hm
    have hc2 : c=2 := by
      have h' : G (b::(List.replicate n b ++ a::l)) c := by rwa [rep_swap] at hgc
      have := g_binary h' (Or.inr (Or.inr hcb))
      omega
    have he := hgc.least b (by omega) (by omega)
    rw [rs (by simp : 1 < (b::(List.replicate n b ++ b::a::l)).length), rs (len_fresh a b l n),
      enc_fresh_more hab, enc_fresh hab] at he
    exact Nat.add_right_cancel he
  · have henc := enc_fresh (l := l) hab n
    rw [rep_swap] at hgc hpn henc
    have hc := g_binary hgc (Or.inr (Or.inr hcb))
    refine ⟨b,c,List.replicate n b ++ a::l,hpn,hgc,hc,hcb,by simp,hq.trans_le (by simp),henc,?_⟩
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp_all

def p_to_q (S : PSys) : QSys where
  good := QGood S
  len := by rintro l m ⟨a,b,t,_,_,_,_,_,h,_,_⟩; exact h
  diff := by
    rintro q m ⟨a,b,l,hp,hg,hb,hab,hl,hq,rfl,rfl⟩
    have hc := hg.change
    rw [rs (by simp : 1 < (b::a::l).length), rs hl, ed hab] at hc
    omega
  next := qgood_next S

theorem p_absurd (S : PSys) {a : ℤ} {l : List ℤ} (h : S.good (a::l)) : False := by
  obtain ⟨n,b,hba,_,hn,_⟩ := p_switch S h
  rw [rep_swap] at hn
  let u := List.replicate n a ++ l
  change S.good (b::a::u) at hn
  obtain ⟨k,c,hcb,hgc,hpn,_⟩ := p_switch S hn
  have he := enc_fresh (l := u) hba k
  rw [rep_swap] at hgc hpn he
  have hc := g_binary hgc (Or.inr (Or.inr hcb))
  obtain ⟨r,t,ht⟩ := E_cons a u
  apply q_absurd (p_to_q S) (l := (1+(k:ℤ))::E (a::u)) (m := c==1)
  exact ⟨b,c,List.replicate k b ++ a::u,hpn,hgc,hc,hcb,by simp,by simp [ht],he,rfl⟩

noncomputable def V (l : List ℤ) : List ℤ := (R l : ℤ)::l

def Halt (l : List ℤ) : Prop := 1<l.length ∧ l.head? = some (R l : ℤ) ∧
  ((E l).length = 1 ∨ ∃ a b t, a < b ∧ E l = b::a::t)

def Bad (l : List ℤ) : Prop := ∀ n : ℕ, ¬ Halt ((V^[n]) l)

theorem bad_succ {l : List ℤ} (h : Bad l) : Bad (V l) := by
  intro n
  simpa only [Function.iterate_succ_apply] using h (n+1)

def OEdge (l : List ℤ) (b : ℤ) : Prop := b=(R l:ℤ) ∧ ¬ Halt l

theorem o_switch {a : ℤ} {l : List ℤ} (h : Bad (a::l)) (hl : 1 < (a::l).length) :
    ∃ n : ℕ, ∃ b : ℤ, b ≠ a ∧ OEdge (List.replicate n a ++ a::l) b ∧
      Bad (b::(List.replicate n a ++ a::l)) ∧ ∀ j : ℕ, j < n → OEdge (List.replicate j a ++ a::l) a := by
  apply switch_run (K := Bad) (T := OEdge) (fun l h => ⟨(R l:ℤ),⟨rfl,h 0⟩,bad_succ h⟩) a (a::l) h
  obtain ⟨r,t,he⟩ := E_cons a l
  obtain ⟨n,hn⟩ := exists_nat_gt (t.headD 0-r)
  refine ⟨n,?_⟩
  rintro ⟨ha,hh⟩
  apply hh
  refine ⟨?_,?_,?_⟩
  · simp at hl ⊢; omega
  · rw [rep_swap] at ha ⊢
    exact congrArg some ha
  · rw [E_grow he n]
    cases t with
    | nil => exact Or.inl rfl
    | cons b t => exact Or.inr ⟨b,r+(n:ℤ),t,by simp at hn; omega,rfl⟩

def Pending (p : List ℤ) : Prop :=
  ∃ a b l, Bad (b::a::l) ∧ b ≠ a ∧ b=(R (a::l):ℤ) ∧ 1<(a::l).length ∧ E (a::l)=p

theorem pending_step {p : List ℤ} (h : Pending p) : ∃ d, G p d ∧ Pending (d::p) := by
  obtain ⟨a,b,l,hb,hab,he,hl,rfl⟩ := h
  obtain ⟨n,c,hcb,hc,hp,hpast⟩ := o_switch hb (by simp)
  have hu := enc_fresh (l := l) hab n
  have he0 : b = ((R (E (a::l)) + 1 : ℕ) : ℤ) := by rwa [rs hl] at he
  have hcn := hc.1
  rw [rs (len_fresh a b l n),hu] at hcn
  refine ⟨1+(n:ℤ),⟨by omega, ?_, ?_⟩, ?_⟩
  · omega
  · intro j hj hjn
    let k := (j-1).toNat
    have hk : (k:ℤ)=j-1 := Int.toNat_of_nonneg (by omega)
    have hk' : (1:ℤ)+(k:ℤ)=j := by omega
    have hbk := (hpast k (by omega)).1
    rw [rs (len_fresh a b l k), enc_fresh hab,hk'] at hbk
    omega
  · have hce := hc.1
    rw [rep_swap] at hce hp hu
    exact ⟨b,c,List.replicate n b ++ a::l, hp,hcb,hce,by simp,hu⟩

def orig_system : PSys where
  good := fun p => Pending p ∧ 1<p.length
  len := fun h => h.2
  next := by
    intro p h
    obtain ⟨d,hd,hn⟩ := pending_step h.1
    exact ⟨d,hd,hn,by simp; have := h.2; omega⟩

theorem no_bad {a : ℤ} {l : List ℤ} (h : Bad (a::l)) (hl : 1<(a::l).length) : False := by
  obtain ⟨n,b,hba,hob,hn,_⟩ := o_switch h hl
  have hbe := hob.1
  rw [rep_swap] at hn hbe
  let u := List.replicate n a ++ l
  have hpend : Pending (E (a::u)) := ⟨a,b,u,hn,hba,hbe,by simp [u] at hl ⊢; omega,rfl⟩
  obtain ⟨d,_,hd⟩ := pending_step hpend
  obtain ⟨r,t,he⟩ := E_cons a u
  apply p_absurd orig_system (a := d) (l := E (a::u))
  exact ⟨hd,by simp [he]⟩

theorem iter_V (n : ℕ) (l : List ℤ) : (V^[n]) l.reverse = ((extend^[n]) l).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    simp [V,R,extend]

theorem iter_V_len (n : ℕ) (l : List ℤ) : ((V^[n]) l).length = n+l.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply']; simp [V,ih]; omega

end Runs

open Runs OMA.S_oeis_a392406

theorem OMA.solution : type_of% @OMA.S_oeis_a392406.main := by
  intro seed hs
  by_contra hn
  have hbad : Bad seed.reverse := by
    intro n hh
    apply hn
    refine ⟨seed.length+n, by omega, ?_, ?_⟩
    · have hlen := hh.1
      rw [iter_V_len, List.length_reverse] at hlen
      omega
    · rw [Nat.add_sub_cancel_left]
      rw [iter_V] at hh
      refine ⟨?_, ?_⟩
      · simpa [R] using hh.2.1
      · have he := E_run (((extend^[n]) seed).reverse)
        rw [List.reverse_reverse] at he
        rcases hh.2.2 with h1 | ⟨a,b,t,hab,ht⟩
        · exact Or.inl (by simpa only [he,List.length_reverse] using h1)
        · right
          refine ⟨a,b,hab,t.reverse,?_⟩
          have hrev := congrArg List.reverse ht
          simpa [he,List.reverse_cons,List.append_assoc] using hrev.symm
  have hnext := bad_succ hbad
  apply no_bad hnext
  have hp : 0 < seed.length := List.length_pos_iff.mpr hs
  simp
  omega
