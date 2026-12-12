import OMAReductions.R_oeis_a343419_R3_H2_R1
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/266134
-- A343419. Signs on antidiagonals. The following is a lemma for R3.H2.
namespace MixedGaps343419

def Closed (A B : ℕ → Prop) : Prop :=
  ∀ i k l h, A (i+k) → B (l+k) → A (l+h) → i ≤ l → h ≤ k → A (i+h)

def Forces (q : ℕ) (A : ℕ → Prop) (X Y : ℕ → ℕ) : Prop :=
  ∀ i j, i ≤ q → j ≤ q → A (i+j) → X i < Y j

def Ready (q j v : ℕ) (A : ℕ → Prop) (X Y : ℕ → ℕ) : Prop :=
  ∀ i, i ≤ q → j < i → X i < v → ∃ k ≤ q, A (i+k) ∧ Y k ≤ v

variable {q : ℕ} {A B : ℕ → Prop} {X Y : ℕ → ℕ}

lemma spacing (xy : Forces q A X Y) (yx : Forces q B Y X)
    {p b r : ℕ} (hp : A p) (hb : B b) (hr : A r) (pb : b < p) (br : r < b)
    (bq : b ≤ q) : r+2 ≤ p-b := by
  by_contra! bad
  obtain ⟨i,hi,mx⟩ := Finset.exists_max_image (Finset.range (p-r)) X
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  rw [Finset.mem_range] at hi
  by_cases h : p-b ≤ i
  · have u := xy i (p-i) (by omega) (by omega) (by rwa [show i+(p-i)=p by omega])
    have v := yx (p-i) (i-(p-b)) (by omega) (by omega)
      (by rwa [show p-i+(i-(p-b))=b by omega])
    exact (not_lt_of_ge (mx (i-(p-b)) (Finset.mem_range.mpr (by omega)))) (u.trans v)
  · have u := xy i (r-i) (by omega) (by omega) (by rwa [show i+(r-i)=r by omega])
    have v := yx (r-i) (i+b-r) (by omega) (by omega)
      (by rwa [show r-i+(i+b-r)=b by omega])
    exact (not_lt_of_ge (mx (i+b-r) (Finset.mem_range.mpr (by omega)))) (u.trans v)

-- Direct proof of the decreasing two-edge prefix. Pick least neighbor
-- indices and use induction on q-i in place of a shortest path argument.
lemma decrease (ca : Closed A B) (cb : Closed B A) (xy : Forces q A X Y)
    (yx : Forces q B Y X) {j : ℕ} (_hj : j ≤ q)
    (ay : Ready q j (Y j) A X Y) (byy : Ready q j (Y j) B Y X)
    (inj : ∀ k ≤ q, Y k = Y j → k = j) (apart : ∀ i ≤ q, X i ≠ Y j)
    {i : ℕ} (iq : i ≤ q) (ij : j < i) (iv : X i < Y j) :
    ∃ k ≤ q, A (i+k) ∧ Y k ≤ Y j ∧
      (k ≤ j ∨ ∃ l < i, B (k+l) ∧ X l ≤ Y j) := by
  classical
  have aux (z i : ℕ) (hi : q-i ≤ z) (iq : i ≤ q) (ij : j < i) (iv : X i < Y j) :
      ∃ k ≤ q, A (i+k) ∧ Y k ≤ Y j ∧
        (k ≤ j ∨ ∃ l < i, B (k+l) ∧ X l ≤ Y j) := by
    induction z using Nat.strong_induction_on generalizing i with
    | h z ih =>
      have u := ay i iq ij iv
      let k := Nat.find u
      obtain ⟨kq,ak,kj⟩ : k ≤ q ∧ A (i+k) ∧ Y k ≤ Y j := Nat.find_spec u
      refine ⟨k,kq,ak,kj,?_⟩
      by_cases low : k ≤ j
      · exact .inl low
      right
      have v := byy k kq (by omega) (lt_of_le_of_ne kj (fun eq => low (inj k kq eq).le))
      let l := Nat.find v
      obtain ⟨lq,bl,lj⟩ : l ≤ q ∧ B (k+l) ∧ X l ≤ Y j := Nat.find_spec v
      by_cases sm : l < i
      · exact ⟨l,sm,bl,lj⟩
      have il : i < l := lt_of_le_of_ne (le_of_not_gt sm) (by
        intro eq
        exact lt_asymm (xy i k iq kq ak) (eq.symm ▸ yx k l kq lq bl))
      obtain ⟨h,hq,ah,hjv,tail⟩ := ih (q-l) (by omega) l le_rfl lq (by omega) (lt_of_le_of_ne lj (apart l lq))
      have hk : h < k := by
        rcases tail with small | ⟨w,wl,bw,wv⟩
        · omega
        by_contra! big
        have kw := cb k l h w bl (by rwa [Nat.add_comm h]) bw big wl.le
        exact not_lt_of_ge (Nat.find_min' v ⟨by omega,kw,wv⟩) wl
      have ih' := ca i k l h ak (by rwa [Nat.add_comm l]) ah il.le hk.le
      exact False.elim (not_lt_of_ge (Nat.find_min' u ⟨hq,ih',hjv⟩) hk)
  exact aux (q-i) i le_rfl iq ij iv


theorem mixed_witness (ca : Closed A B) (cb : Closed B A)
    (xy : Forces q A X Y) (yx : Forces q B Y X)
    (asym : ∀ a b, A a → B b → a ≠ b)
    (lim : ∀ a b, A a → B b → b < a → b ≤ q)
    (sel : ∀ j ≤ q, Ready q j (Y j) A X Y ∧ Ready q j (Y j) B Y X)
    (inj : ∀ i ≤ q, ∀ j ≤ q, Y i = Y j → i = j) (apart : ∀ i ≤ q, ∀ j ≤ q, X i ≠ Y j)
    {t : ℕ} (tp : 0 < t) (tq : t ≤ q) (miss : ¬ A t) :
    ∃ i ≤ q, ∃ j ≤ q, i+j=t ∧ Y j < X i := by
  classical
  by_cases win : Y 0 < X t
  · exact ⟨t,tq,0,by omega,by omega,win⟩
  have iv := lt_of_le_of_ne (le_of_not_gt win) (apart t tq 0 (by omega))
  obtain ⟨ax,bx⟩ := sel 0 (by omega)
  obtain ⟨k,kq,aa,_,tail⟩ := decrease ca cb xy yx (j:=0) (by omega)
    ax bx (fun i hi h => inj i hi _ (by omega) h) (fun i hi => apart i hi _ (by omega)) tq tp iv
  have tk : t < t+k := by
    by_contra! bad
    exact miss (by rwa [show t=t+k by omega])
  obtain ⟨l,lt',bb,_⟩ := tail.resolve_left (by omega)
  have ex : ∃ p, t < p ∧ A p := ⟨t+k,tk,aa⟩
  let p := Nat.find ex
  obtain ⟨pt,ap⟩ : t < p ∧ A p := Nat.find_spec ex
  have pk : p ≤ t+k := Nat.find_min' ex ⟨tk,aa⟩
  have bp : k+l < p := by
    have ne := asym p (k+l) ap bb
    by_contra! bad
    have g := spacing xy yx aa bb ap (by omega) (by omega) (lim _ _ aa bb (by omega))
    omega
  let U := (Finset.range p).filter B
  have mem : k+l ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr bp,bb⟩
  obtain ⟨b,hb,mx⟩ := Finset.exists_max_image U id ⟨_,mem⟩
  have kl : k+l ≤ b := mx _ mem
  obtain ⟨bsmall,bt⟩ := Finset.mem_filter.mp hb
  rw [Finset.mem_range] at bsmall
  have bq := lim p b ap bt bsmall
  obtain ⟨j,hj,mn⟩ := Finset.exists_min_image (Finset.range (b+1)) Y
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  rw [Finset.mem_range] at hj
  have jq : j ≤ q := by omega
  have jd : j < p-b := by
    by_contra! bad
    have h1 := yx (j-(p-b)) (p-j) (by omega) (by omega)
      (by rwa [show j-(p-b)+(p-j)=b by omega])
    have h2 := xy (p-j) j (by omega) jq (by rwa [show p-j+j=p by omega])
    exact (not_lt_of_ge (mn _ (Finset.mem_range.mpr (by omega)))) (h1.trans h2)
  let i := t-j
  have ij : i+j=t := by dsimp [i]; omega
  have iq : i ≤ q := by omega
  refine ⟨i,iq,j,jq,ij,?_⟩
  by_cases ib : i ≤ b
  · have h := yx (b-i) i (by omega) iq (by rwa [show b-i+i=b by omega])
    exact lt_of_le_of_lt (mn _ (Finset.mem_range.mpr (by omega))) h
  by_contra! lost
  obtain ⟨ay,bb'⟩ := sel j jq
  obtain ⟨h,hq,ah,hv,tail'⟩ := decrease ca cb xy yx jq ay bb'
    (fun i hi e => inj i hi j jq e) (fun a ha => apart a ha j jq) iq (by omega)
    (lt_of_le_of_ne lost (apart i iq j jq))
  have bh : b < h := by
    by_contra! bad
    have e := inj h hq j jq (le_antisymm hv (mn h (Finset.mem_range.mpr (by omega))))
    exact miss (by rwa [← ij,← e])
  obtain ⟨w,wi,bw,_⟩ := tail'.resolve_left (by omega)
  have pw : p < h+w := by
    have ne := asym _ _ ap bw
    by_contra! bad
    have z : h+w ≤ b := mx _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),bw⟩)
    omega
  have g := spacing xy yx ah bw ap (by omega) pw (lim _ _ ah bw (by omega))
  omega


abbrev V := Bool × ℕ
def edge (A B : ℕ → Prop) (v w : V) : Prop :=
  v.1 ≠ w.1 ∧ (if v.1 then A else B) (v.2+w.2)
def Cut (E : V → V → Prop) : Prop :=
  ∀ u v w x, E u v → E v w → E w x → u.2 ≤ w.2 → x.2 ≤ v.2 → E u x

lemma edge_cut (ca : Closed A B) (cb : Closed B A) : Cut (edge A B) := by
  rintro ⟨c,i⟩ ⟨d,j⟩ ⟨e,k⟩ ⟨f,l⟩
  cases c <;> cases d <;> cases e <;> cases f <;> simp [edge]
  · intro h g a i1 i2
    exact cb _ _ _ _ h (by rwa [Nat.add_comm k]) a i1 i2
  · intro h g a i1 i2
    exact ca _ _ _ _ h (by rwa [Nat.add_comm k]) a i1 i2

variable {E : V → V → Prop}

def Sink (E : V → V → Prop) (S : Finset V) (v : V) := ∀ w ∈ S, ¬ E v w

lemma has_sink (cut : Cut E) (anti : ∀ u v w, E u v → E v w → u.2 ≠ w.2)
    (S : Finset V) (ne : S.Nonempty) : ∃ v ∈ S, Sink E S v := by
  classical
  by_contra! empty
  have next (u : V) (hu : u ∈ S) :
      ∃ v ∈ S, E u v ∧ ∀ z ∈ S, E u z → v.2 ≤ z.2 := by
    have ex : ¬ ∀ v ∈ S, ¬ E u v := empty u hu
    push Not at ex
    obtain ⟨v,hv⟩ := ex
    obtain ⟨w,hw,mn⟩ := Finset.exists_min_image (S.filter (E u)) Prod.snd
      ⟨v,Finset.mem_filter.mpr hv⟩
    exact ⟨w,(Finset.mem_filter.mp hw).1,(Finset.mem_filter.mp hw).2,
      fun z hz he => mn z (Finset.mem_filter.mpr ⟨hz,he⟩)⟩
  choose! f mem arc least using next
  let R (u : V) := u.2 < (f (f u)).2
  have ex : (S.filter R).Nonempty := by
    obtain ⟨v,hv,mn⟩ := Finset.exists_min_image S Prod.snd ne
    exact ⟨v,Finset.mem_filter.mpr ⟨hv,lt_of_le_of_ne (mn _ (mem _ (mem _ hv)))
      (anti _ _ _ (arc v hv) (arc _ (mem _ hv)))⟩⟩
  have advance (u : V) (hu : u ∈ S) (r : R u) : R (f u) := by
    by_contra g
    have hv := mem _ hu
    have hw := mem _ hv
    have down : (f (f (f u))).2 ≤ (f u).2 := le_of_not_gt g
    have skipEdge := cut _ _ _ _ (arc _ hu) (arc _ hv) (arc _ hw) (LT.lt.le r) down
    exact anti _ _ _ (arc _ hv) (arc _ hw) (le_antisymm (least _ hu _ (mem _ hw) skipEdge) down)
  obtain ⟨v,hv,mx⟩ := Finset.exists_max_image (S.filter R) Prod.snd ex
  obtain ⟨inS,r⟩ := Finset.mem_filter.mp hv
  exact (not_lt_of_ge (mx _ (Finset.mem_filter.mpr
    ⟨mem _ (mem _ inS),advance _ (mem _ inS) (advance _ inS r)⟩))) r


structure Ranked (E : V → V → Prop) (S : Finset V) (r : V → ℕ) : Prop where
  bound : ∀ u ∈ S, r u < S.card
  inj : ∀ u ∈ S, ∀ v ∈ S, r u = r v → u = v
  mono : ∀ u ∈ S, ∀ v ∈ S, E u v → r u < r v
  pending : ∀ u ∈ S, ∀ v ∈ S, v.2 < u.2 → r u < r v → ∃ w ∈ S, E u w ∧ r w ≤ r v

lemma rank_exists (cut : Cut E) (anti : ∀ u v w, E u v → E v w → u.2 ≠ w.2)
    (S : Finset V) : ∃ r, Ranked E S r := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · subst S
      exact ⟨fun _ => 0,by constructor <;> simp⟩
    obtain ⟨a,ha,hsa⟩ := has_sink cut anti S ne
    obtain ⟨z,hz,mx⟩ := Finset.exists_max_image (S.filter (Sink E S)) Prod.snd
      ⟨a,Finset.mem_filter.mpr ⟨ha,hsa⟩⟩
    obtain ⟨hzs,sz⟩ := Finset.mem_filter.mp hz
    let T := S.erase z
    obtain ⟨r,h⟩ := ih T (Finset.erase_ssubset hzs)
    let f (u : V) := if u = z then T.card else r u
    have top : f z = T.card := if_pos rfl
    have keep {u : V} (hu : u ∈ T) : f u = r u := if_neg (Finset.mem_erase.mp hu).1
    have lower {u : V} (hu : u ∈ T) : f u < f z := by
      rw [keep hu,top]
      exact h.bound _ hu
    have cases' (u : V) (hu : u ∈ S) : u = z ∨ u ∈ T :=
      or_iff_not_imp_left.mpr (fun hn => Finset.mem_erase.mpr ⟨hn,hu⟩)
    have le (u : V) (hu : u ∈ S) : f u ≤ f z :=
      (cases' u hu).elim (fun e => le_of_eq (congrArg f e)) fun ht => (lower ht).le
    refine ⟨f,?_,?_,?_,?_⟩
    · intro u hu
      refine lt_of_le_of_lt (le u hu) ?_
      rw [top]
      exact Finset.card_lt_card (Finset.erase_ssubset hzs)
    · intro u hu v hv eq
      rcases cases' u hu with rfl|u'
      · rcases cases' v hv with rfl|v'
        · rfl
        · exact ((lower v').ne eq.symm).elim
      rcases cases' v hv with rfl|v'
      · exact ((lower u').ne eq).elim
      rw [keep u',keep v'] at eq
      exact h.inj _ u' _ v' eq
    · intro u hu v hv edge'
      rcases cases' u hu with rfl|u'
      · exact (sz v hv edge').elim
      rcases cases' v hv with rfl|v'
      · exact lower u'
      rw [keep u',keep v']
      exact h.mono _ u' _ v' edge'
    · intro u hu v hv big lt
      rcases cases' u hu with rfl|u'
      · exact (not_lt_of_ge (le v hv) lt).elim
      rcases cases' v hv with rfl|v'
      · have ns : ¬ Sink E S u := fun hs =>
          (not_lt_of_ge (mx u (Finset.mem_filter.mpr ⟨hu,hs⟩))) big
        unfold Sink at ns
        push Not at ns
        obtain ⟨w,hw,arc⟩ := ns
        exact ⟨w,hw,arc,le w hw⟩
      rw [keep u',keep v'] at lt
      obtain ⟨w,hw,arc,rw'⟩ := h.pending _ u' _ v' big lt
      refine ⟨w,(Finset.mem_erase.mp hw).2,arc,?_⟩
      rw [keep hw,keep v']
      exact rw'


def universe343 (q : ℕ) : Finset V := Finset.univ ×ˢ Finset.range (q+1)

lemma mem_u {i : ℕ} {c : Bool} :
    (c,i) ∈ universe343 q ↔ i ≤ q := by simp [universe343]

lemma rank_direction {c : Bool} {C D : ℕ → Prop} {r : V → ℕ}
    (hr : Ranked (edge A B) (universe343 q) r)
    (pc : (if c then A else B) = C) (pd : (if !c then A else B) = D)
    (ca : Closed C D) (cb : Closed D C)
    (asym : ∀ a b, C a → D b → a ≠ b)
    (lim : ∀ a b, C a → D b → b < a → b ≤ q)
    {t : ℕ} (tp : 0 < t) (tq : t ≤ q) (miss : ¬ C t) :
    ∃ i ≤ q, ∃ j ≤ q, i+j=t ∧ r (!c,j) < r (c,i) := by
  let X (i : ℕ) := r (c,i)
  let Y (i : ℕ) := r (!c,i)
  have ab (d : Bool) : d ≠ !d := by cases d <;> decide
  have force (d : Bool) : Forces q (if d then A else B) (fun i => r (d,i))
      (fun i => r (!d,i)) := by
    exact fun i j hi hj a => hr.mono _ (mem_u.mpr hi) _ (mem_u.mpr hj) ⟨ab d,a⟩
  have xy : Forces q C X Y := by rw [← pc];exact force _
  have yx : Forces q D Y X := by
    rw [← pd]
    simpa only [Bool.not_not] using force (!c)
  have ready (d : Bool) (j : ℕ) (hj : j ≤ q) :
      Ready q j (Y j) (if d then A else B) (fun i => r (d,i)) (fun i => r (!d,i)) := by
    intro i hi ji lt
    obtain ⟨⟨z,k⟩,hk,hvk,w⟩ := hr.pending (d,i) (mem_u.mpr hi) (!c,j) (mem_u.mpr hj) ji lt
    have dz : d ≠ z := hvk.1
    have ez : z = !d := by
      revert dz
      cases d <;> cases z <;> decide
    subst z
    exact ⟨k,mem_u.mp hk,hvk.2,w⟩
  have select (j : ℕ) (hj : j ≤ q) : Ready q j (Y j) C X Y ∧ Ready q j (Y j) D Y X := by
    rw [← pc,← pd]
    exact ⟨ready c j hj,by simpa only [Bool.not_not] using ready (!c) j hj⟩
  refine mixed_witness ca cb xy yx asym lim select ?_ ?_ tp tq miss
  · intro i hi j hj eq
    exact congrArg Prod.snd (hr.inj (!c,i) (mem_u.mpr hi) (!c,j) (mem_u.mpr hj) eq)
  · intro i hi j hj eq
    exact ab c (congrArg Prod.fst (hr.inj (c,i) (mem_u.mpr hi) (!c,j) (mem_u.mpr hj) eq))

theorem simultaneously (q : ℕ) (ca : Closed A B) (cb : Closed B A)
    (asym : ∀ a b, A a → B b → a ≠ b)
    (lim : (∀ a, A a → a ≤ q) ∨ (∀ b, B b → b ≤ q))
    (zero : A 0 ∨ B 0) :
    ∃ r : V → ℕ, Ranked (edge A B) (universe343 q) r ∧
    ∀ t ≤ q, ¬ A t → ¬ B t →
       (∃ i ≤ q, ∃ j ≤ q, i+j=t ∧ r (false,j) < r (true,i)) ∧
       (∃ i ≤ q, ∃ j ≤ q, i+j=t ∧ r (true,i) < r (false,j)) := by
  have anti : ∀ u v w, edge A B u v → edge A B v w → u.2 ≠ w.2 := by
    rintro ⟨c,i⟩ ⟨d,j⟩ ⟨e,k⟩
    cases c <;> cases d <;> cases e <;> simp [edge]
    · intro h g eq
      exact asym _ _ g h (by omega)
    · intro h g eq
      exact asym _ _ h g (by omega)
  obtain ⟨r,hr⟩ := rank_exists (edge_cut ca cb) anti (universe343 q)
  refine ⟨r,hr,?_⟩
  intro t tq ha hb
  have pos : 0 < t := by
    by_contra! h
    have e : t=0 := by omega
    subst t
    exact zero.elim ha hb
  constructor
  · refine rank_direction (c:=true) hr rfl rfl ca cb asym ?_ pos tq ha
    intro a b aa bb ba
    exact lim.elim (fun l => ba.le.trans (l a aa)) (fun l => l b bb)
  · obtain ⟨j,hj,i,hi,e,rk⟩ := rank_direction (c:=false) hr rfl rfl cb ca
      (fun a b aa bb => (asym b a bb aa).symm)
      (fun a b aa bb ba => lim.elim (fun l => l b bb) (fun l => ba.le.trans (l a aa))) pos tq hb
    exact ⟨i,hi,j,hj,by omega,rk⟩


end MixedGaps343419

open MixedGaps343419

theorem OMA.solution : OMA.R_oeis_a343419_R3_H2_R1.H1 := by
  intro q A B ca cb dis lim z
  obtain ⟨r,hr,mix⟩ := simultaneously q ca cb dis (.inr lim) z
  refine ⟨r,?_,?_,?_,mix⟩
  · rintro ⟨c,i⟩ ⟨d,j⟩ hi hj e
    exact hr.inj _ (mem_u.mpr hi) _ (mem_u.mpr hj) e
  · exact fun i j hi hj a =>
      hr.mono (true,i) (mem_u.mpr hi) (false,j) (mem_u.mpr hj) ⟨by simp,a⟩
  · intro i j hi hj b
    refine hr.mono (false,j) (mem_u.mpr hj) (true,i) (mem_u.mpr hi) ⟨by simp,?_⟩
    change B (j+i)
    rwa [Nat.add_comm]
