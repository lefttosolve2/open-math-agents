import OMAStatements.S_mo_455291

/-!
# Infinite play and capture cycles in Savage Go

Once both colors are present, an infinite legal play on one finite board forces
a capture cycle. The number of board configurations and turn allowances is
finite. A closed segment without captures would preserve both stone counts, so
every move along it would pass. Two successive passes contradict H1.

H1 is the no-consecutive-short-turns claim discussed by the game designer in
https://mathoverflow.net/questions/455291. H2 asks for a single infinite play.
-/

namespace OMA.R_mo_455291_R1

open OMA.S_mo_455291

/-- A short turn with an enemy on the board is followed by a full turn
whenever play continues. -/
def H1 : Prop := ∀ {w h : ℕ} {s : Position w h} {m n : Stones w h},
    Disjoint s.black s.white → (enemy s).Nonempty → plays s m →
    m.card < s.allowance → plays (afterMove s m) n →
    n.card = (afterMove s m).allowance

/-- Some fixed finite board supports an infinite nonterminal play from a
reachable position, with an enemy stone present on every turn. -/
def H2 : Prop := ∃ w h : ℕ, 0 < w ∧ 0 < h ∧
    ∃ (s : ℕ → Position w h) (m : ℕ → Stones w h),
      Relation.ReflTransGen step (start w h) (s 0) ∧
      (∀ i, (enemy (s i)).Nonempty) ∧
      ∀ i, plays (s i) (m i) ∧ afterMove (s i) (m i) = s (i+1)

private theorem reachable_disjoint {w h : ℕ} {s : Position w h}
    (path : Relation.ReflTransGen step (start w h) s) : Disjoint s.black s.white := by
  induction path with
  | refl => simp [start]
  | @tail a b _ move ih =>
    obtain ⟨m, hm, rfl⟩ := move
    apply Finset.disjoint_left.mpr
    intro x
    have prev : x ∈ a.black → x ∈ a.white → False := fun hb hw => Finset.disjoint_left.mp ih hb hw
    have fresh : x ∈ m → x ∉ a.black ∧ x ∉ a.white := by
      intro hx
      simpa [free, not_or] using hm.1.1 hx
    cases side : a.blackToMove <;> simp [afterMove, side] <;> tauto

private theorem increase {w h : ℕ} {s : Position w h} {m : Stones w h}
    (hm : plays s m) (hc : captured s m = ∅) :
    (afterMove s m).black.card + (afterMove s m).white.card =
      s.black.card + s.white.card + m.card := by
  have db : Disjoint s.black m := Finset.disjoint_left.mpr fun {_} hb hx => by
    have := hm.1.1 hx
    simp [free,hb] at this
  have dw : Disjoint s.white m := Finset.disjoint_left.mpr fun {_} hw hx => by
    have := hm.1.1 hx
    simp [free,hw] at this
  cases side : s.blackToMove <;>
    simp [afterMove,side,hc,Finset.card_union_of_disjoint db,Finset.card_union_of_disjoint dw] <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_455291.main := by
  classical
  intro full ⟨w,h,hw,hh,s,m,initial,alive,moves⟩
  have path (a b : ℕ) (le : a ≤ b) : Relation.ReflTransGen step (s a) (s b) := by
    induction b,le using Nat.le_induction with
    | base => exact .refl
    | succ b _ ih => exact ih.tail ⟨m b,(moves b).1,(moves b).2⟩
  have quota (k : ℕ) : (s (k+1)).allowance = (captured (s k) (m k)).card + 1 := by
    rw [← (moves k).2]
    cases side : (s k).blackToMove <;> simp [afterMove,side]
  have bound (k : ℕ) : (s (k+1)).allowance < w*h+2 := by
    have card := Finset.card_le_univ (captured (s k) (m k))
    simp [Point] at card
    rw [quota]; omega
  let State := Stones w h × Stones w h × Bool × Fin (w*h+2)
  let key (k : ℕ) : State := ((s (2*k+1)).black, (s (2*k+1)).white,
    (s (2*k+1)).blackToMove, ⟨_,bound (2*k)⟩)
  let decode (t : State) : Position w h := ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.val⟩
  obtain ⟨a,b,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite key
  have same : s (2*a+1) = s (2*b+1) := congrArg decode eq
  have segment : ∃ i j, 0 < i ∧ i+2 ≤ j ∧ s i = s j := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨_,_,by omega,by omega,same⟩
    · exact ⟨_,_,by omega,by omega,same.symm⟩
  obtain ⟨i,j,ipos,gap,repeatState⟩ := segment
  have cap : ∃ t, i ≤ t ∧ t < j ∧ (captured (s t) (m t)).Nonempty := by
    by_contra none
    let occ (k : ℕ) := (s k).black.card + (s k).white.card
    have delta (t : ℕ) (lo : i ≤ t) (hi : t < j) : occ (t+1) = occ t + (m t).card := by
      have empty : captured (s t) (m t) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp fun c => none ⟨t,lo,hi,c⟩
      simpa [occ, (moves t).2] using increase (moves t).1 empty
    have mono (p q : ℕ) (lo : i ≤ p) (pq : p ≤ q) (hi : q ≤ j) : occ p ≤ occ q := by
      induction q,pq using Nat.le_induction with
      | base => exact le_rfl
      | succ q hq ih =>
        have := delta q (by omega) (by omega)
        have := ih (by omega)
        omega
    have eqOcc : occ i = occ j := by simp [occ,repeatState]
    have d0 := delta i le_rfl (by omega)
    have d1 := delta (i+1) (by omega) (by omega)
    change occ (i+2) = occ (i+1) + (m (i+1)).card at d1
    have lim := mono (i+2) j (by omega) gap le_rfl
    have zero0 : (m i).card = 0 := by omega
    have zero1 : (m (i+1)).card = 0 := by omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ipos)
    have ds := reachable_disjoint (initial.trans (path 0 (k+1) (by omega)))
    have short : (m (k+1)).card < (s (k+1)).allowance := by rw [zero0,quota]; omega
    have next := full ds (alive _) (moves (k+1)).1 short
      (n := m (k+1+1)) (by rw [(moves _).2]; exact (moves _).1)
    rw [(moves _).2,quota] at next
    exact Nat.succ_ne_zero _ (next.symm.trans zero1)
  obtain ⟨t,lo,hi,cap⟩ := cap
  refine ⟨w,h,hw,hh,s t,initial.trans (path _ _ (by omega)),m t,(moves t).1,cap,?_⟩
  rw [(moves t).2]
  exact (path (t+1) j (by omega)).trans (repeatState ▸ path i t lo)

end OMA.R_mo_455291_R1
