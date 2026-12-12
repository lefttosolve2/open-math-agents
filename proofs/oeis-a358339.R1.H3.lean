import OMAReductions.R_oeis_a358339_R1

-- Credit: @chaselario
/-!
White moves first. Choose the sides to enlarge by looking at the rook
AFTER the winning move, so every black response still has a mating reply.
To preserve the exact distance we also need a converse result: no faster
mate can appear. A mating move from a legal position must be a rook
move to a corner of the rectangle spanned by the rook and Black. It thus
uses no new square, and any such mate descends to the old board.

The two-ply preservation and orbit lemmas below are adapted from
@chaselario's oeis-a358339.R1.H2. The mating geometry is generalized
here to arbitrary boards; no other proof file is imported.
-/

open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1

namespace ThreeKR

abbrev Sq := ℤ × ℤ

def tr (d x : Sq) : Sq := (x.1 + d.1, x.2 + d.2)

lemma tr_eq (d x y : Sq) : tr d x = tr d y ↔ x = y := by
  simp [tr, Prod.ext_iff]

lemma adj (d x y : Sq) : KAdj (tr d x) (tr d y) ↔ KAdj x y := by
  simp only [KAdj, ne_eq, tr_eq]
  simp [tr]

lemma slide (d q s : Sq) (f g : Sq → Prop) (h : ∀ x, g (tr d x) ↔ f x) :
    Slide g (tr d q) (tr d s) ↔ Slide f q s := by
  have step (v : Sq) (k : ℕ) :
      ((tr d q).1 + k * v.1, (tr d q).2 + k * v.2) =
        tr d (q.1 + k * v.1, q.2 + k * v.2) := by
    simp [tr, add_right_comm]
  simp only [Slide, step, tr_eq, h]

lemma attack (d w r b : Sq) :
    Attacked (tr d w) (tr d r) (tr d b) ↔ Attacked w r b :=
  slide d r b (fun s => s = w) (fun s => s = tr d w) (fun s => tr_eq d s w)

/-- At DTM two, Black moves first and every possible move has a mating
reply. Conversely these two conditions already exclude a shorter mate. -/
def Reply (n : ℕ) (w r t : Sq) : Prop :=
  ∃ u v, WMove n w r t u v ∧ MateIn n 0 ⟨u,v,t,false⟩

lemma two (n : ℕ) (p : Pos) : HasDTM n 2 p ↔
    Legal n p ∧ p.wtm = false ∧ (∃ t, BMove n p.wk p.wr p.bk t) ∧
    ∀ t, BMove n p.wk p.wr p.bk t → t ≠ p.wr ∧ Reply n p.wk p.wr t := by
  constructor
  · rintro ⟨leg,hm,least⟩
    change MateIn n 2 p at hm
    rw [MateIn] at hm
    split at hm
    · obtain ⟨u,v,mv,h⟩ := hm
      simp only [MateIn, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨t,ht,-⟩ := h.1
      have bad := (h.2 t ht).2
      simp at bad
    · obtain ⟨t,ht,-⟩ := hm.1
      refine ⟨leg, by simp_all only [Bool.not_eq_true], ⟨t,ht⟩, fun x hx => ?_⟩
      have hh := hm.2 x hx
      exact ⟨hh.1, by simpa only [MateIn, if_true, Reply] using hh.2⟩
  · rintro ⟨leg,side,⟨t,ht⟩,reply⟩
    refine ⟨leg,?_,?_⟩
    · change MateIn n 2 p
      rw [MateIn, side, if_neg (by decide)]
      refine ⟨⟨t,ht,(reply t ht).1⟩,fun x hx => ⟨(reply x hx).1,?_⟩⟩
      simpa only [MateIn, if_true, Reply] using (reply x hx).2
    · intro k hk
      change MateIn n k p at hk
      by_contra! lt
      interval_cases k
      · rw [MateIn] at hk
        exact hk.2.2 ⟨t,ht⟩
      · rw [MateIn, side, if_neg (by decide)] at hk
        have bad := (hk.2 t ht).2
        simp [MateIn] at bad

/-- A checkmating rook on the board is on the same edge as Black at distance at least two and the white king cuts off the parallel row or file. -/
lemma geometry {n : ℕ} (hn : 3 ≤ n) {w r b : Sq} (h : HasDTM n 0 ⟨w,r,b,false⟩) :
    (r.2 = b.2 ∧ 2 ≤ |r.1-b.1| ∧ 2 ≤ |w.2-b.2| ∧ |w.1-b.1| ≤ 1) ∨
    (r.1 = b.1 ∧ 2 ≤ |r.2-b.2| ∧ 2 ≤ |w.1-b.1| ∧ |w.2-b.2| ≤ 1) := by
  rcases mate_on_edge h with ⟨e,e0|e2⟩ | ⟨e,e0|e2⟩
  · have a := bottom_shape hn h (e.trans e0) e0
    simp only at e e0 a
    left; exact ⟨e,a.2.2.1,by rw [e0,a.1]; decide,a.2.1⟩
  · have h' := (hasDTM_zero_mapPos n 2 _).mp h
    simp only [mapPos, d4_two] at h'
    simp only at e e2
    have a := bottom_shape hn h' (by dsimp; omega) (by dsimp; omega)
    simp only at a
    left; exact ⟨e,a.2.2.1,by rw [le_abs]; omega,a.2.1⟩
  · have h' := (hasDTM_zero_mapPos n 4 _).mp h
    simp only [mapPos, d4_four] at h'
    simp only at e e0
    have a := bottom_shape hn h' (e.trans e0) e0
    simp only at a
    right; exact ⟨e,a.2.2.1,by rw [e0,a.1]; decide,a.2.1⟩
  · have h' := (hasDTM_zero_mapPos n 6 _).mp h
    simp only [mapPos, d4_six] at h'
    simp only at e e2
    have a := bottom_shape hn h' (by dsimp; omega) (by dsimp; omega)
    simp only at a
    right; exact ⟨e,a.2.2.1,by rw [le_abs]; omega,a.2.1⟩

lemma skew3 {w r t : Sq} (hw : OnBoard 3 w) (hr : OnBoard 3 r) (ht : OnBoard 3 t)
    (_hwt : w ≠ t) (hfar : ¬ KAdj t w) (hne : t ≠ r) (ha : ¬ Attacked w r t) :
    r.1 ≠ t.1 ∧ r.2 ≠ t.2 := by
  simp only [OnBoard, KAdj, abs_le, ne_eq, Prod.ext_iff, attacked_iff] at *
  push Not at ha
  constructor
  · intro e
    rcases lt_or_gt_of_ne (show r.2 ≠ t.2 by omega) with h|h
    · obtain ⟨z,hl,hu,eq⟩ := ha.2.2.1 e h
      clear ha; omega
    · obtain ⟨z,hl,hu,eq⟩ := ha.2.2.2 e h
      clear ha; omega
  · intro e
    rcases lt_or_gt_of_ne (show r.1 ≠ t.1 by omega) with h|h
    · obtain ⟨z,hl,hu,eq⟩ := ha.1 e h
      clear ha; omega
    · obtain ⟨z,hl,hu,eq⟩ := ha.2.1 e h
      clear ha; omega

/-- If Black initially lies on the central file of a 3 by 3 board,
any move allowing a mating reply goes to the file opposite the rook.
The same holds for the central rank. -/
lemma opposite {p : Pos} {t : Sq}
    (leg : Legal 3 p) (mv : BMove 3 p.wk p.wr p.bk t)
    (ne : t ≠ p.wr) (win : Reply 3 p.wk p.wr t) :
    (p.bk.1 = 1 → (p.wr.1 = 0 ∧ t.1 = 2) ∨ (p.wr.1 = 2 ∧ t.1 = 0)) ∧
    (p.bk.2 = 1 → (p.wr.2 = 0 ∧ t.2 = 2) ∨ (p.wr.2 = 2 ∧ t.2 = 0)) := by
  obtain ⟨hw,hr,hb,_,hrb,hwb,hfar,_⟩ := leg
  obtain ⟨ht,hstep,htw,htfar,ha⟩ := mv
  obtain ⟨sx,sy⟩ := skew3 hw hr ht htw.symm htfar ne (ha.resolve_left ne)
  obtain ⟨u,v,hmove,hmate⟩ := win
  have info : Legal 3 ⟨u,v,t,false⟩ ∧
      (v = p.wr ∨ (u = p.wk ∧ (v.1 = p.wr.1 ∨ v.2 = p.wr.2))) := by
    rcases hmove with ⟨rfl,hu,_,hur,hut,huft⟩ | ⟨rfl,hv,hvw,hvt,sl⟩
    · exact ⟨legal_btm hu hr ht hur ne.symm hut huft,Or.inl rfl⟩
    · have htw' : ¬ KAdj p.wk t := fun h => htfar
        ⟨htw, by rw [abs_sub_comm]; exact h.2.1, by rw [abs_sub_comm]; exact h.2.2⟩
      have line : Attacked p.wk p.wr v := by
        obtain ⟨d,hd,k,hk,eq,clearance⟩ := sl
        exact ⟨d,hd,k,hk,eq,fun j hj hjk h => clearance j hj hjk (Or.inl h)⟩
      exact ⟨legal_btm hw hv ht hvw.symm hvt htw.symm htw',
        Or.inr ⟨rfl,(attacked_aligned line).imp Eq.symm Eq.symm⟩⟩
  have shape := geometry (by decide) ((hasDTM_zero_iff _ _).mpr ⟨info.1,hmate⟩)
  have on : OnBoard 3 u := info.1.1
  have on' : OnBoard 3 v := info.1.2.1
  have line := info.2
  clear info hmate ha
  simp only [OnBoard, KAdj, Prod.ext_iff, ne_eq, abs_le, le_abs] at *
  constructor <;> intro h <;> omega

/-- Add the new edges away from Black; break ties towards the rook. -/
def offset (n : ℕ) (x r : ℤ) : ℤ :=
  if 2*x+1 < n ∨ (2*x+1 = n ∧ r > x) then 0 else 1

def delta (n : ℕ) (b r : Sq) : Sq :=
  (offset n b.1 r.1, offset n b.2 r.2)

def enlarge (n : ℕ) (p : Pos) : Pos :=
  let d := delta n p.bk p.wr
  ⟨tr d p.wk, tr d p.wr, tr d p.bk, p.wtm⟩

lemma inside {n : ℕ} (b r : Sq) {x : Sq} (h : OnBoard n x) :
    OnBoard (n+1) (tr (delta n b r) x) := by
  simp only [OnBoard, tr, delta, offset] at *
  split_ifs <;> omega

lemma along {n : ℕ} (hn : 3 ≤ n) {b r t x : ℤ}
    (step : |b-t| ≤ 1) (near : |t-x| ≤ 1)
    (small : n = 3 → b = 1 → (r = 0 ∧ t = 2) ∨ (r = 2 ∧ t = 0))
    (h : 0 ≤ x + offset n b r ∧ x + offset n b r < (↑n : ℤ)+1) :
    0 ≤ x ∧ x < n := by
  rw [abs_le] at step near
  by_cases s : n = 3 ∧ b = 1
  · have := small s.1 s.2
    unfold offset at h
    split_ifs at h <;> omega
  · unfold offset at h
    split_ifs at h <;> omega

lemma retrieve {n : ℕ} (hn : 3 ≤ n) {p : Pos} {x : Sq}
    (h : BMove (n+1) (enlarge n p).wk (enlarge n p).wr
      (enlarge n p).bk (tr (delta n p.bk p.wr) x)) :
    BMove n p.wk p.wr p.bk x := by
  simp only [BMove, enlarge, adj, tr_eq, ne_eq, attack] at h
  refine ⟨?_, h.2⟩
  have on := h.1
  have close := h.2.1
  simp only [OnBoard, KAdj, abs_le, tr, delta, offset] at on close ⊢
  split_ifs at on <;> omega

lemma keep_reply {n : ℕ} (hn : 3 ≤ n) {p : Pos} {t : Sq}
    (leg : Legal n p) (mv : BMove n p.wk p.wr p.bk t)
    (ne : t ≠ p.wr) (win : Reply n p.wk p.wr t) :
    Reply (n+1) (enlarge n p).wk (enlarge n p).wr (tr (delta n p.bk p.wr) t) := by
  have small : n = 3 →
      (p.bk.1 = 1 → (p.wr.1 = 0 ∧ t.1 = 2) ∨ (p.wr.1 = 2 ∧ t.1 = 0)) ∧
      (p.bk.2 = 1 → (p.wr.2 = 0 ∧ t.2 = 2) ∨ (p.wr.2 = 2 ∧ t.2 = 0)) := by
    rintro rfl
    exact opposite leg mv ne win
  let d := delta n p.bk p.wr
  obtain ⟨w,r,wm,mt⟩ := win
  refine ⟨tr d w,tr d r,?_,?_⟩
  · change WMove (n+1) (tr d p.wk) (tr d p.wr) (tr d t) (tr d w) (tr d r)
    simp only [WMove, tr_eq, ne_eq, adj]
    rcases wm with ⟨e,on,a,c,f,b⟩ | ⟨e,on,c,f,s⟩
    · exact Or.inl ⟨e,inside _ _ on,a,c,f,b⟩
    · refine Or.inr ⟨e,inside _ _ on,c,f,?_⟩
      exact (slide d p.wr r (fun x => x = p.wk ∨ x = t)
        (fun x => x = tr d p.wk ∨ x = tr d t)
        (fun x => by simp only [tr_eq])).mpr s
  · rw [MateIn] at mt ⊢
    refine ⟨mt.1,(attack d w r t).mpr mt.2.1,?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨x, rfl⟩ : ∃ x, y = tr d x := ⟨(y.1 - d.1, y.2 - d.2), by simp [tr]⟩
    change BMove (n+1) (tr d w) (tr d r) (tr d t) (tr d x) at hy
    simp only [BMove, adj, ne_eq, tr_eq, attack] at hy
    apply mt.2.2
    refine ⟨x,?_,hy.2⟩
    have on := hy.1
    simp only [OnBoard, tr, d, delta, Nat.cast_add, Nat.cast_one] at on
    exact ⟨(along hn mv.2.1.2.1 hy.2.1.2.1 (fun e => (small e).1) ⟨on.1,on.2.1⟩).1,
      (along hn mv.2.1.2.1 hy.2.1.2.1 (fun e => (small e).1) ⟨on.1,on.2.1⟩).2,
      along hn mv.2.1.2.2 hy.2.1.2.2 (fun e => (small e).2) on.2.2⟩

lemma retain_two {n : ℕ} (hn : 3 ≤ n) {p : Pos} (h : HasDTM n 2 p) :
    HasDTM (n+1) 2 (enlarge n p) := by
  obtain ⟨leg,side,⟨t,mt⟩,all⟩ := (two n p).mp h
  let d := delta n p.bk p.wr
  rw [two]
  refine ⟨?_,side,⟨tr d t,?_⟩,?_⟩
  · simp only [Legal, enlarge, ne_eq, tr_eq, adj, attack]
    exact ⟨inside _ _ leg.1,inside _ _ leg.2.1,inside _ _ leg.2.2.1,leg.2.2.2⟩
  · change BMove (n+1) (tr d p.wk) (tr d p.wr) (tr d p.bk) (tr d t)
    simp only [BMove, adj, ne_eq, tr_eq, attack]
    exact ⟨inside _ _ mt.1,mt.2⟩
  · intro y hy
    obtain ⟨x, rfl⟩ : ∃ x, y = tr d x := ⟨(y.1 - d.1, y.2 - d.2), by simp [tr]⟩
    have old := retrieve hn hy
    obtain ⟨ne,win⟩ := all x old
    exact ⟨fun h => ne ((tr_eq d x p.wr).mp h),keep_reply hn leg old ne win⟩

/-- The offset can be read off from the enlarged king coordinate. -/
lemma recover {n : ℕ} {b c r s x y : ℤ}
    (hb : b + offset n b r = c + offset n c s)
    (hx : x + offset n b r = y + offset n c s) : x = y := by
  unfold offset at *
  split_ifs at * <;> omega

lemma recover_flip {n : ℕ} {b c r s x y : ℤ}
    (hb : (n : ℤ) - (b + offset n b r) = c + offset n c s)
    (hx : (n : ℤ) - (x + offset n b r) = y + offset n c s) :
    (n : ℤ) - 1 - x = y := by
  unfold offset at *
  split_ifs at * <;> omega

lemma recover_point {n : ℕ} (i : Fin 8) {b c r s x y : Sq}
    (hb : d4Apply (n+1) i (tr (delta n b r) b) = tr (delta n c s) c)
    (hx : d4Apply (n+1) i (tr (delta n b r) x) = tr (delta n c s) y) :
    d4Apply n i x = y := by
  apply Prod.ext
  all_goals
    fin_cases i <;>
      simp [d4Apply, tr, delta, Prod.ext_iff] at hb hx ⊢ <;>
      first
      | exact recover hb.1 hx.1
      | exact recover hb.2 hx.2
      | exact recover_flip hb.1 hx.1
      | exact recover_flip hb.2 hx.2

lemma after_move {n : ℕ} {p : Pos} {u v : Sq} (h : Legal n p)
    (mv : WMove n p.wk p.wr p.bk u v) : Legal n ⟨u,v,p.bk,false⟩ := by
  obtain ⟨hw,hr,hb,_,hrb,hwb,hfar,_⟩ := h
  rcases mv with ⟨rfl,hu,_,hur,hub,huf⟩ | ⟨rfl,hv,hvw,hvb,_⟩
  · exact legal_btm hu hr hb hur hrb hub huf
  · exact legal_btm hw hv hb hvw.symm hvb hwb hfar

/-- If the rook is aligned with Black before White moves, White's king
must also be on that line: otherwise the starting position is illegal. -/
lemma blocked {w r b : Sq} (ne : r ≠ b) (ha : ¬ Attacked w r b) :
    (r.2 = b.2 → w.2 = b.2) ∧ (r.1 = b.1 → w.1 = b.1) := by
  simp only [ne_eq, Prod.ext_iff] at ne
  constructor
  · intro e
    by_contra h
    rcases lt_or_gt_of_ne (show r.1 ≠ b.1 by omega) with hlt|hlt
    · exact ha (attacked_row_right e hlt fun _ _ _ eq => h (by rw [eq]; exact e))
    · exact ha (attacked_row_left e hlt fun _ _ _ eq => h (by rw [eq]; exact e))
  · intro e
    by_contra h
    rcases lt_or_gt_of_ne (show r.2 ≠ b.2 by omega) with hlt|hlt
    · exact ha (attacked_col_up e hlt fun _ _ _ eq => h (by rw [eq]; exact e))
    · exact ha (attacked_col_down e hlt fun _ _ _ eq => h (by rw [eq]; exact e))

/-- The two possible landing squares of a rook delivering immediate mate.
A king move cannot uncover mate: the king would have to leave the checking
line by at least two squares in a single move. -/
lemma immediate {n : ℕ} (hn : 3 ≤ n) {p : Pos} {u v : Sq} (h : Legal n p)
    (side : p.wtm = true) (mv : WMove n p.wk p.wr p.bk u v)
    (mt : MateIn n 0 ⟨u,v,p.bk,false⟩) :
    u = p.wk ∧
      ((v = (p.wr.1,p.bk.2) ∧ |p.wk.1-p.bk.1| ≤ 1) ∨
       (v = (p.bk.1,p.wr.2) ∧ |p.wk.2-p.bk.2| ≤ 1)) := by
  have G := geometry hn ((hasDTM_zero_iff _ _).mpr ⟨after_move h mv,mt⟩)
  have D := blocked h.2.2.2.2.1 (h.2.2.2.2.2.2.2 side)
  rcases mv with ⟨rfl,_,a,_,_,_⟩ | ⟨rfl,_,_,_,sl⟩
  · simp only [KAdj, abs_le, le_abs] at a G
    exfalso; omega
  · have line : Attacked p.wk p.wr v := by
      obtain ⟨d,hd,k,hk,eq,clearance⟩ := sl
      exact ⟨d,hd,k,hk,eq,fun j hj hjk h => clearance j hj hjk (Or.inl h)⟩
    have align := attacked_aligned line
    refine ⟨rfl,?_⟩
    simp only [Prod.ext_iff, abs_le, le_abs] at G ⊢
    omega

def liftBy (n : ℕ) (p : Pos) (r : Sq) : Pos :=
  let d := delta n p.bk r
  ⟨tr d p.wk, tr d p.wr, tr d p.bk, p.wtm⟩

lemma lift_legal {n : ℕ} {p : Pos} (h : Legal n p) (r : Sq) :
    Legal (n+1) (liftBy n p r) := by
  simp only [Legal, liftBy, ne_eq, tr_eq, adj, attack]
  exact ⟨inside _ _ h.1,inside _ _ h.2.1,inside _ _ h.2.2.1,h.2.2.2⟩

/-- A faster mate in the larger board would also work in the old one. -/
lemma descend {n : ℕ} (hn : 3 ≤ n) {p : Pos} (leg : Legal n p)
    (side : p.wtm = true) (r : Sq)
    (fast : Reply (n+1) (liftBy n p r).wk (liftBy n p r).wr (liftBy n p r).bk) :
    Reply n p.wk p.wr p.bk := by
  let d := delta n p.bk r
  obtain ⟨u,v,mv,mt⟩ := fast
  obtain ⟨hu,hv⟩ := immediate (by omega) (lift_legal leg r) side mv mt
  obtain ⟨x,hx,hv'⟩ : ∃ x, OnBoard n x ∧ v = tr d x := by
    obtain ⟨hw,hr,hb,_⟩ := leg
    rcases hv with ⟨e,_⟩ | ⟨e,_⟩
    · exact ⟨(p.wr.1,p.bk.2),⟨hr.1,hr.2.1,hb.2.2⟩,e⟩
    · exact ⟨(p.bk.1,p.wr.2),⟨hb.1,hb.2.1,hr.2.2⟩,e⟩
  subst u v
  refine ⟨p.wk,x,?_,?_⟩
  · change WMove (n+1) (tr d p.wk) (tr d p.wr) (tr d p.bk) (tr d p.wk) (tr d x) at mv
    simp only [WMove, ne_eq, tr_eq, adj] at mv
    rcases mv with ⟨_,_,a,_⟩ | ⟨_,_,a,b,s⟩
    · exact (a.1 rfl).elim
    · right
      refine ⟨rfl,hx,a,b,?_⟩
      exact (slide d p.wr x (fun z => z = p.wk ∨ z = p.bk)
        (fun z => z = tr d p.wk ∨ z = tr d p.bk)
        (fun z => by simp only [tr_eq])).mp s
  · rw [MateIn] at mt ⊢
    refine ⟨mt.1,(attack d p.wk x p.bk).mp mt.2.1,?_⟩
    rintro ⟨z,mz⟩
    apply mt.2.2
    refine ⟨tr d z,?_⟩
    change BMove (n+1) (tr d p.wk) (tr d x) (tr d p.bk) (tr d z)
    simp only [BMove, adj, ne_eq, tr_eq, attack]
    exact ⟨inside _ _ mz.1,mz.2⟩

lemma parity {n : ℕ} {w r b : Sq} :
    ¬ MateIn n 2 ⟨w,r,b,true⟩ := by
  intro hm
  rw [MateIn,if_pos rfl] at hm
  obtain ⟨u,v,_,h⟩ := hm
  rw [MateIn,if_neg (by simp)] at h
  obtain ⟨t,ht,-⟩ := h.1
  have bad := (h.2 t ht).2
  simp [MateIn] at bad

lemma three (n : ℕ) (p : Pos) : HasDTM n 3 p ↔
    Legal n p ∧ p.wtm = true ∧ ¬ Reply n p.wk p.wr p.bk ∧
    ∃ u v, WMove n p.wk p.wr p.bk u v ∧ HasDTM n 2 ⟨u,v,p.bk,false⟩ := by
  constructor
  · rintro ⟨leg,hm,least⟩
    change MateIn n 3 p at hm
    rw [MateIn] at hm
    split at hm
    · rename_i side
      obtain ⟨u,v,mv,m2⟩ := hm
      refine ⟨leg,side,?_,u,v,mv,?_⟩
      · intro fast
        have impossible : 3 ≤ 1 := least (by
          change MateIn n 1 p
          rw [MateIn, if_pos side]
          exact fast)
        omega
      · rw [two]
        rw [MateIn, if_neg (by simp)] at m2
        obtain ⟨t,ht,_⟩ := m2.1
        refine ⟨after_move leg mv,rfl,⟨t,ht⟩,?_⟩
        intro x hx
        have hh := m2.2 x hx
        exact ⟨hh.1,by simpa only [MateIn, if_true, Reply] using hh.2⟩
    · obtain ⟨t,ht,_⟩ := hm.1
      exact (parity (hm.2 t ht).2).elim
  · rintro ⟨leg,side,slow,u,v,mv,hm⟩
    refine ⟨leg,?_,?_⟩
    · change MateIn n 3 p
      rw [MateIn, if_pos side]
      exact ⟨u,v,mv,hm.2.1⟩
    · intro k hk
      change MateIn n k p at hk
      by_contra! lt
      interval_cases k
      · simp [MateIn,side] at hk
      · rw [MateIn,if_pos side] at hk
        exact slow hk
      · apply parity (w := p.wk) (r := p.wr) (b := p.bk) (n := n)
        rw [MateIn,if_pos rfl]
        rw [MateIn,if_pos side] at hk
        exact hk

/-- Pick the translation from the position after White's first move,
not necessarily from the original location of the rook. -/
lemma retain {n : ℕ} (hn : 3 ≤ n) {p : Pos} (h : HasDTM n 3 p) :
    ∃ r, HasDTM (n+1) 3 (liftBy n p r) := by
  obtain ⟨leg,side,slow,u,v,mv,hm⟩ := (three n p).mp h
  let d := delta n p.bk v
  refine ⟨v,(three _ _).mpr ⟨lift_legal leg v,side,
    fun fast => slow (descend hn leg side v fast),tr d u,tr d v,?_,retain_two hn hm⟩⟩
  change WMove (n+1) (tr d p.wk) (tr d p.wr) (tr d p.bk) (tr d u) (tr d v)
  simp only [WMove, tr_eq, ne_eq, adj]
  rcases mv with ⟨e,on,a,c,f,b⟩ | ⟨e,on,c,f,s⟩
  · exact Or.inl ⟨e,inside _ _ on,a,c,f,b⟩
  · refine Or.inr ⟨e,inside _ _ on,c,f,?_⟩
    exact (slide d p.wr v (fun x => x = p.wk ∨ x = p.bk)
      (fun x => x = tr d p.wk ∨ x = tr d p.bk)
      (fun x => by simp only [tr_eq])).mpr s

lemma reflect_orbit {n : ℕ} {p q : Pos} {r s : Sq}
    (e : orbit (n+1) (liftBy n p r) = orbit (n+1) (liftBy n q s)) :
    orbit n p = orbit n q := by
  have h : liftBy n q s ∈ orbit (n+1) (liftBy n p r) := by
    rw [e]
    exact equivPos_refl _ _
  obtain ⟨i, hi⟩ := h
  have hbk := congrArg Pos.bk hi
  have orig : mapPos n i p = q := by
    exact pos_ext (recover_point i hbk (congrArg Pos.wk hi))
      (recover_point i hbk (congrArg Pos.wr hi)) (recover_point i hbk hbk)
      (by have hw := congrArg Pos.wtm hi; exact hw)
  rw [← orig, orbit_mapPos]

/-- Black is forced to step along the bottom edge, into a one-move mate.
The rook and Black start a full board width apart. -/
def extra (n : ℕ) : Pos := ⟨(1,2),(n,1),(0,0),false⟩

lemma extra_two (n : ℕ) (hn : 3 ≤ n) : HasDTM (n+1) 2 (extra n) := by
  rw [two]
  refine ⟨?_,rfl,⟨(1,0),?_⟩,?_⟩
  · apply legal_btm <;> simp [OnBoard, KAdj, Prod.ext_iff] <;> omega
  · refine ⟨?_,?_,?_,?_,Or.inr (not_attacked_skew ?_ ?_)⟩ <;>
      simp [OnBoard, extra, KAdj] <;> omega
  · rintro ⟨x,y⟩ ⟨hon,had,_,hfar,_⟩
    simp only [OnBoard, KAdj, extra, abs_le, ne_eq, Prod.mk.injEq] at hon had hfar
    obtain rfl : x = 1 := by omega
    obtain rfl : y = 0 := by omega
    refine ⟨by simp [extra],(1,2),(n,0),?_,?_⟩
    · right
      refine ⟨rfl,?_,?_,?_,?_⟩
      · simp [OnBoard]
      · simp [extra]
      · simp; omega
      · simpa [extra] using slide_south
          (fun s => s = (1,2) ∨ s = (1,0)) (q := ((n:ℤ),1)) (k := 1)
          (by decide) (by intros; omega)
    · exact (straight_bottom_hasDTM (n+1) (by omega) 1 n
        (by omega) (by omega) (by omega) (by omega)
        (by rw [le_abs]; omega)).2.1

/-- The white king starts too far from Black for an immediate mate.
Moving it one square gives the forced reply above. -/
def extra3 (n : ℕ) : Pos := ⟨(2,2),(n,1),(0,0),true⟩

lemma extra_three (n : ℕ) (hn : 3 ≤ n) : HasDTM (n+1) 3 (extra3 n) := by
  have h : Legal (n+1) (extra3 n) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,fun _ => not_attacked_skew ?_ ?_⟩ <;>
      simp [OnBoard, extra3, KAdj] <;> omega
  rw [three]
  refine ⟨h,rfl,?_,(1,2),(n,1),Or.inl ?_,extra_two n hn⟩
  · rintro ⟨u,v,mv,mt⟩
    have forced := (immediate (by omega) h rfl mv mt).2
    simp [extra3] at forced
  · simp [OnBoard, extra3, KAdj]; omega

lemma missed {n : ℕ} {p : Pos} {r : Sq} (hp : Legal n p) :
    orbit (n+1) (extra3 n) ≠ orbit (n+1) (liftBy n p r) := by
  intro eq
  have h : liftBy n p r ∈ orbit (n+1) (extra3 n) := by
    rw [eq]
    exact equivPos_refl _ _
  obtain ⟨i, hi⟩ := h
  have hr := congrArg Pos.wr hi
  have hb := congrArg Pos.bk hi
  have orr := hp.2.1
  have ob := hp.2.2.1
  unfold OnBoard at orr ob
  fin_cases i <;>
    simp [liftBy, extra3, mapPos, d4Apply, tr, Prod.ext_iff] at hr hb <;> omega

def wins (n : ℕ) := {o : Set Pos | ∃ p, HasDTM n 3 p ∧ o = orbit n p}

lemma finite_wins (n : ℕ) : (wins n).Finite := by
  have fin : {p : Pos | HasDTM n 3 p}.Finite := by
    refine Set.Finite.of_injOn (f := fun p : Pos => (p.wk,p.wr,p.bk,p.wtm))
      (t := {s | OnBoard n s} ×ˢ {s | OnBoard n s} ×ˢ {s | OnBoard n s} ×ˢ
        (Set.univ : Set Bool)) ?_ ?_
      ((board_finite n).prod ((board_finite n).prod ((board_finite n).prod Set.finite_univ)))
    · intro p hp
      exact ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,Set.mem_univ _⟩
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact pos_ext h.1 h.2.1 h.2.2.1 h.2.2.2
  apply (fin.image (orbit n)).subset
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,hp,rfl⟩

end ThreeKR

open ThreeKR

theorem OMA.solution : OMA.R_oeis_a358339_R1.H3 := by
  intro n hn _
  classical
  have reps : ∀ o ∈ wins n, ∃ p, HasDTM n 3 p ∧ o = orbit n p := fun _ ho => ho
  let _ : Nonempty Pos := ⟨extra3 n⟩
  choose! rep hrep heq using reps
  have lifts := fun o ho => retain hn (hrep o ho)
  choose! marker hmarker using lifts
  let f := fun o => orbit (n+1) (liftBy n (rep o) (marker o))
  have inj : Set.InjOn f (wins n) := by
    intro o ho o' ho' e
    exact (heq o ho).trans ((reflect_orbit e).trans (heq o' ho').symm)
  have strict : f '' wins n ⊂ wins (n+1) := by
    constructor
    · rintro _ ⟨o,ho,rfl⟩
      exact ⟨_,hmarker o ho,rfl⟩
    · intro cover
      obtain ⟨o,ho,e⟩ := cover (show orbit (n+1) (extra3 n) ∈ wins (n+1) from
        ⟨_,extra_three n hn,rfl⟩)
      exact missed (hrep o ho).1 e.symm
  change (wins n).ncard < (wins (n+1)).ncard
  rw [← inj.ncard_image]
  exact Set.ncard_lt_ncard strict (finite_wins _)
