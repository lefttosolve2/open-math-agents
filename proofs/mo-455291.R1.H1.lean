import OMAReductions.R_mo_455291_R1

/-!
# A short turn in Savage Go is followed by a full turn

The refill construction and its three local liberty observations are due to
@grp06 (Left to Solve desk, 2026-12-02, https://lefttosolve.com/p/mo-455291).
After a player fails to fill the quota, the opponent can restore all captured
stones and occupy one remaining vacancy. This proof checks simultaneous
captures, the liberties of each restored group and the final quota.
-/

namespace OMA.S_mo_455291

private def spread {w h : ℕ} (stones s : Stones w h) :=
  s ∪ stones.filter (fun q => ∃ r ∈ s, adjacent r q)

private theorem spread_mono {w h : ℕ} (stones : Stones w h) :
    Monotone (spread stones) := by
  intro a b hab x hx
  rcases Finset.mem_union.mp hx with old | added
  · exact Finset.mem_union_left _ (hab old)
  · obtain ⟨hs, r, hr, edge⟩ := Finset.mem_filter.mp added
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, r, hab hr, edge⟩)

private theorem self_mem {w h : ℕ} (F : Stones w h) (p : Point w h) (k : ℕ) :
    p ∈ (spread F)^[k] {p} := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.mem_union_left _ ih

private def taxi {w h : ℕ} (p q : Point w h) := p.1.val.dist q.1.val + p.2.val.dist q.2.val

private theorem toward {w h : ℕ} {p q : Point w h} (hne : p ≠ q) :
    ∃ r, adjacent p r ∧ taxi r q < taxi p q := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := p
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := q
  by_cases h : i < a
  · exact ⟨(⟨i+1, by omega⟩, ⟨j,hj⟩), by simp [adjacent, taxi, Nat.dist]; omega⟩
  by_cases h' : a < i
  · exact ⟨(⟨i-1, by omega⟩, ⟨j,hj⟩), by simp [adjacent, taxi, Nat.dist]; omega⟩
  have eq : i = a := by omega
  subst a
  by_cases h : j < b
  · exact ⟨(⟨i,hi⟩, ⟨j+1, by omega⟩), by simp [adjacent, taxi, Nat.dist]; omega⟩
  have ne : j ≠ b := by rintro rfl; exact hne rfl
  exact ⟨(⟨i,hi⟩, ⟨j-1, by omega⟩), by simp [adjacent, taxi, Nat.dist]; omega⟩

private theorem escape {w h : ℕ} (F : Stones w h) (q : Point w h) (hq : q ∉ F)
    (k : ℕ) (p : Point w h) (hp : p ∈ F) (dist : taxi p q ≤ k) :
    ∃ x ∈ (spread F)^[k] {p}, ∃ y ∉ F, adjacent x y := by
  induction k generalizing p with
  | zero =>
    have ne : p ≠ q := by rintro rfl; contradiction
    obtain ⟨r, _, closer⟩ := toward ne
    omega
  | succ k ih =>
    have ne : p ≠ q := by rintro rfl; contradiction
    obtain ⟨r, hr, closer⟩ := toward ne
    by_cases mem : r ∈ F
    · obtain ⟨x, hx, y, hy, hxy⟩ := ih r mem (by omega)
      refine ⟨x, ?_, y, hy, hxy⟩
      rw [Function.iterate_succ_apply]
      apply (spread_mono F).iterate k _ hx
      apply Finset.singleton_subset_iff.mpr
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,p,by simp,hr⟩)
    · exact ⟨p, self_mem F p _, r, mem, hr⟩

private theorem taxi_le_area {w h : ℕ} (p q : Point w h) : taxi p q ≤ w * h := by
  have hp := p.1.isLt
  have hp' := p.2.isLt
  have hq := q.1.isLt
  have hq' := q.2.isLt
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show w ≠ 0 by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  simp [taxi, Nat.dist, Nat.succ_mul, Nat.mul_succ]
  omega

/-- Each friendly component next to the complementary set has a liberty there. -/
theorem bounded_complement {w h : ℕ} (E : Stones w h) (hne : E.Nonempty) :
    bounded Eᶜ E = ∅ := by
  classical
  obtain ⟨q, hq⟩ := hne
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hp, no⟩ := Finset.mem_filter.mp hp
  obtain ⟨x, hx, y, hy, hxy⟩ := escape Eᶜ q (by simpa using hq) _ p hp (taxi_le_area p q)
  exact no ⟨x, hx, y, by simpa using hy, hxy⟩

private theorem full_capture {w h : ℕ} (s : Position w h) :
    captured s (free s) = enemy s := by
  simp [captured, bounded]

/-- If the quota covers all vacant points, the only placement of maximum
legal size fills the board and captures the entire enemy. -/
theorem quota_lt_vacancies {w h : ℕ} (s : Position w h) (m : Stones w h)
    (disj : Disjoint s.black s.white) (enemyAlive : (enemy s).Nonempty)
    (hm : plays s m) : s.allowance < (free s).card := by
  by_contra! enough
  have fill : own s ∪ free s = (enemy s)ᶜ := by
    ext x
    have dx : x ∈ s.black → x ∈ s.white → False := fun hb hw => Finset.disjoint_left.mp disj hb hw
    cases hs : s.blackToMove <;> simp [own, enemy, free, hs] <;> tauto
  have legal : legalPlacement s (free s) := by
    refine ⟨Finset.Subset.rfl, enough, ?_⟩
    simp [full_capture, fill, bounded_complement _ enemyAlive]
  have eq : m = free s := Finset.eq_of_subset_of_card_le hm.1.1 (hm.2.1 _ legal)
  subst m
  have cont := hm.2.2
  simp [full_capture, enemyAlive.ne_empty] at cont

private theorem enemy_after {w h : ℕ} (s : Position w h) (m : Stones w h) :
    enemy (afterMove s m) = own s ∪ m := by
  cases side : s.blackToMove <;> simp [afterMove, enemy, own, side]

private theorem after_disjoint {w h : ℕ} {s : Position w h} {m : Stones w h}
    (ds : Disjoint s.black s.white) (hm : m ⊆ free s) :
    Disjoint (afterMove s m).black (afterMove s m).white := by
  apply Finset.disjoint_left.mpr
  intro x
  have prev : x ∈ s.black → x ∈ s.white → False := fun hb hw => Finset.disjoint_left.mp ds hb hw
  have fresh : x ∈ m → x ∉ s.black ∧ x ∉ s.white := by
    intro hx
    simpa [free, not_or] using hm hx
  cases side : s.blackToMove <;> simp [afterMove, side] <;> tauto

/-- A move followed by another nonterminal turn must leave two points vacant
even before any captured stones are removed, provided the mover retains a stone. -/
theorem two_untouched {w h : ℕ} {s : Position w h} {m k : Stones w h}
    (ds : Disjoint s.black s.white) (hm : plays s m)
    (remains : (enemy (afterMove s m)).Nonempty) (hk : plays (afterMove s m) k) :
    2 ≤ ((free s) \ m).card := by
  have hn := quota_lt_vacancies _ _ (after_disjoint ds hm.1.1) remains hk
  have quota : (afterMove s m).allowance = (captured s m).card + 1 := by
    cases side : s.blackToMove <;> simp [afterMove, side]
  have empty : free (afterMove s m) ⊆ (free s \ m) ∪ captured s m := by
    intro x
    cases side : s.blackToMove <;> simp [afterMove, free, side] <;> tauto
  have card := (Finset.card_le_card empty).trans (Finset.card_union_le _ _)
  omega

private theorem mover_alive_of_capture {w h : ℕ} {s : Position w h} {m : Stones w h}
    (hm : plays s m) (cap : (captured s m).Nonempty) : (own s ∪ m).Nonempty := by
  by_contra hempty
  obtain ⟨ha, hm0⟩ := Finset.union_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hempty)
  subst m
  have holes : free s = (enemy s)ᶜ := by
    ext x
    cases side : s.blackToMove <;> simp [own, side] at ha <;> simp [free, enemy, side, ha]
  by_cases hn : (enemy s)ᶜ.Nonempty
  · have hc := bounded_complement (enemy s)ᶜ hn
    simp only [compl_compl] at hc
    simp [captured, holes, hc] at cap
  · have noholes := Finset.not_nonempty_iff_eq_empty.mp hn
    have allgone : captured s ∅ = enemy s := by simp [captured, holes, noholes, bounded]
    rcases hm.2.2 with hc | survivors
    · exact cap.ne_empty hc
    · simp [allgone] at survivors

private theorem disjoint_of_reachable {w h : ℕ} {s : Position w h}
    (path : Relation.ReflTransGen step (start w h) s) : Disjoint s.black s.white := by
  induction path with
  | refl => simp [start]
  | tail _ turn ih =>
    obtain ⟨m, hm, rfl⟩ := turn
    exact after_disjoint ih hm.1.1

/-- On any capture edge of a reachable cycle, two vacant points remain
untouched by the move even before any enemy stones are removed. -/
theorem capture_cycle_two_untouched {w h : ℕ} {s : Position w h} {m : Stones w h}
    (reach : Relation.ReflTransGen step (start w h) s) (hm : plays s m)
    (cap : (captured s m).Nonempty) (back : Relation.ReflTransGen step (afterMove s m) s) :
    2 ≤ ((free s) \ m).card := by
  rcases back.cases_head with eq | ⟨_, ⟨k, hk, _⟩, _⟩
  · have same := congrArg Position.blackToMove eq
    cases side : s.blackToMove <;> simp [afterMove, side] at same
  · exact two_untouched (disjoint_of_reachable reach) hm
      (by rw [enemy_after]; exact mover_alive_of_capture hm cap) hk

private theorem group_closed {w h : ℕ} {A : Stones w h} {p q r : Point w h}
    (hq : q ∈ groupAt A p) (hr : r ∈ A) (adj : adjacent q r) : r ∈ groupAt A p := by
  let S := fun k : ℕ => (spread A)^[k] {p}
  have succ (k : ℕ) : S (k+1) = spread A (S k) := Function.iterate_succ_apply' _ _ _
  have inc (k : ℕ) : S k ⊆ S (k+1) := by
    rw [succ]; exact Finset.subset_union_left
  have growth (k : ℕ) (ne : S (k+1) ≠ S k) : k+2 ≤ (S (k+1)).card := by
    have strict := Finset.card_lt_card (ssubset_of_subset_of_ne (inc k) (Ne.symm ne))
    induction k with
    | zero =>
      have one : (S 0).card = 1 := by simp [S]
      omega
    | succ k ih =>
      have prev : S (k+1) ≠ S k := by
        intro eq
        apply ne
        exact (succ _).trans ((congrArg (spread A) eq).trans (succ _).symm)
      have st := Finset.card_lt_card (ssubset_of_subset_of_ne (inc k) (Ne.symm prev))
      have lower := ih prev st
      omega
  have stable : S (w*h+1) = S (w*h) := by
    by_contra ne
    have lower := growth _ ne
    have upper := Finset.card_le_univ (S (w*h+1))
    simp [Point] at upper
    omega
  change r ∈ S (w*h)
  rw [← stable, succ]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,q,hq,adj⟩)

private theorem group_mono {w h : ℕ} {A B : Stones w h} (sub : A ⊆ B) (p : Point w h) :
    groupAt A p ⊆ groupAt B p := by
  have incl (k : ℕ) : (spread A)^[k] {p} ⊆ (spread B)^[k] {p} := by
    induction k with
    | zero => exact Finset.Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro x hx
      rcases Finset.mem_union.mp hx with old | added
      · exact Finset.mem_union_left _ (ih old)
      · obtain ⟨ha, y, hy, edge⟩ := Finset.mem_filter.mp added
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨sub ha,y,ih hy,edge⟩)
  exact incl _

private theorem liberties {w h : ℕ} (A E : Stones w h) :
    bounded A E = ∅ ↔ ∀ p ∈ A, ∃ x ∈ groupAt A p, ∃ y ∈ E, adjacent x y := by
  classical
  simp [bounded, Finset.filter_eq_empty_iff]

private theorem group_subset {w h : ℕ} {A : Stones w h} {p q : Point w h}
    (hq : q ∈ groupAt A p) : groupAt A q ⊆ groupAt A p := by
  have step (n : ℕ) : (spread A)^[n] {q} ⊆ groupAt A p := by
    induction n with
    | zero => exact Finset.singleton_subset_iff.mpr hq
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro x hx
      rcases Finset.mem_union.mp hx with old | added
      · exact ih old
      · obtain ⟨mem, y, hy, edge⟩ := Finset.mem_filter.mp added
        exact group_closed (ih hy) mem edge
  exact step _

private theorem captured_insert_mono {w h : ℕ} (s : Position w h) (m : Stones w h) (u : Point w h) :
    captured s m ⊆ captured s (insert u m) := by
    intro x hx
    obtain ⟨enemyStone, none⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨enemyStone, ?_⟩
    rintro ⟨y, hy, z, hz, yz⟩
    exact none ⟨y, hy, z, Finset.sdiff_subset_sdiff (by rfl) (Finset.subset_insert ..) hz, yz⟩
/-- Adding one stone to an underfilled maximum placement always kills the
friendly component containing the new stone, even after all extra captures. -/
theorem extra_stone_bounded {w h : ℕ} {s : Position w h} {m : Stones w h}
    (play : plays s m) (short : m.card < s.allowance) {u : Point w h} (hu : u ∈ free s \ m) :
    u ∈ bounded (own s ∪ insert u m) ((free s \ insert u m) ∪ captured s (insert u m)) := by
  classical
  let m' := insert u m
  let A := own s ∪ m
  let B := own s ∪ m'
  have sub : A ⊆ B := Finset.union_subset_union_right (Finset.subset_insert ..)
  have uB : u ∈ B := Finset.mem_union_right _ (Finset.mem_insert_self ..)
  have card : m'.card = m.card + 1 := Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hu).2
  apply Finset.mem_filter.mpr
  refine ⟨uB, ?_⟩
  rintro ⟨witness, reachable, v, vacant, liberty⟩
  have legal : legalPlacement s m' := by
    refine ⟨Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hu).1, play.1.1⟩, by omega, ?_⟩
    apply (liberties B _).mpr
    intro p hp
    by_cases equals : p = u
    · subst p
      exact ⟨witness, reachable, v, vacant, liberty⟩
    have pA : p ∈ A := by simpa [A, B, m', Finset.union_insert, equals] using hp
    obtain ⟨x, hx, y, hy, xy⟩ := (liberties A _).mp play.1.2.2 p pA
    have xB := group_mono sub p hx
    by_cases ey : y = u
    · subst y
      exact ⟨witness, group_subset (group_closed xB uB xy) reachable, v, vacant, liberty⟩
    · refine ⟨x, xB, y, ?_, xy⟩
      rcases Finset.mem_union.mp hy with old | gone
      · apply Finset.mem_union_left
        obtain ⟨freeY, freshY⟩ := Finset.mem_sdiff.mp old
        exact Finset.mem_sdiff.mpr ⟨freeY, by simp [m', ey, freshY]⟩
      · exact Finset.mem_union_right _ (captured_insert_mono s m u gone)
  have maxSize := play.2.1 m' legal
  omega

/-- Vacancies left by an underfilled turn are pairwise nonadjacent. -/
theorem short_holes_independent {w h : ℕ} {s : Position w h} {m : Stones w h}
    (play : plays s m) (short : m.card < s.allowance) {u v : Point w h}
    (hu : u ∈ free s \ m) (hv : v ∈ free s \ m) : ¬ adjacent u v := by
  intro uv
  have ne : v ≠ u := by rintro rfl; simp [adjacent] at uv
  have vfree : v ∈ free s \ insert u m :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, by simp [ne, (Finset.mem_sdiff.mp hv).2]⟩
  exact (Finset.mem_filter.mp (extra_stone_bounded play short hu)).2
    ⟨u, self_mem _ u _, v, Finset.mem_union_left _ vfree, uv⟩

private theorem adjacent_symm {w h : ℕ} {p q : Point w h} (h : adjacent p q) : adjacent q p := by
  simpa [adjacent, Nat.dist_comm] using h

private theorem group_mem {w h : ℕ} {A : Stones w h} {p q : Point w h}
    (hp : p ∈ A) (hq : q ∈ groupAt A p) : q ∈ A := by
  have all (k : ℕ) : (spread A)^[k] {p} ⊆ A := by
    induction k with
    | zero => exact Finset.singleton_subset_iff.mpr hp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Finset.union_subset ih (Finset.filter_subset ..)
  exact all _ hq

/-- Every surviving enemy group after an underfilled turn has two distinct
liberties among the points that were left empty before removals. -/
theorem surviving_two_liberties {w h : ℕ} {s : Position w h} {m : Stones w h}
    (play : plays s m) (short : m.card < s.allowance) {p : Point w h}
    (survive : p ∈ enemy s \ captured s m) :
    ∃ u ∈ free s \ m, ∃ v ∈ free s \ m, u ≠ v ∧
      (∃ x ∈ groupAt (enemy s) p, adjacent x u) ∧
      (∃ y ∈ groupAt (enemy s) p, adjacent y v) := by
  classical
  obtain ⟨ep, alive⟩ := Finset.mem_sdiff.mp survive
  have lib : ∃ x ∈ groupAt (enemy s) p, ∃ u ∈ free s \ m, adjacent x u := by
    by_contra none
    exact alive (Finset.mem_filter.mpr ⟨ep,none⟩)
  obtain ⟨x, hx, u, hu, xu⟩ := lib
  refine ⟨u, hu, ?_⟩
  by_contra none
  have xEnemy := group_mem ep hx
  have capturedX : x ∈ captured s (insert u m) := by
    apply Finset.mem_filter.mpr
    refine ⟨xEnemy, ?_⟩
    rintro ⟨y, hy, v, hv, yv⟩
    obtain ⟨vf, vn⟩ := Finset.mem_sdiff.mp hv
    have dif : v ≠ u := fun eq => vn (eq ▸ Finset.mem_insert_self ..)
    have vm : v ∉ m := fun mem => vn (Finset.mem_insert_of_mem mem)
    exact none ⟨v, Finset.mem_sdiff.mpr ⟨vf, vm⟩, Ne.symm dif, ⟨x,hx,xu⟩, y,group_subset hx hy,yv⟩
  exact (Finset.mem_filter.mp (extra_stone_bounded play short hu)).2
    ⟨u, self_mem _ u _, x, Finset.mem_union_right _ capturedX, adjacent_symm xu⟩

private theorem group_back {w h : ℕ} {A : Stones w h} {p q : Point w h}
    (hp : p ∈ A) (hq : q ∈ groupAt A p) : p ∈ groupAt A q := by
  have all (k : ℕ) : ∀ q ∈ (spread A)^[k] {p}, q ∈ A ∧ p ∈ groupAt A q := by
    induction k with
    | zero => simpa using (show p ∈ A ∧ p ∈ groupAt A p from ⟨hp, self_mem A p _⟩)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro x hx
      rcases Finset.mem_union.mp hx with old | added
      · exact ih _ old
      · obtain ⟨xA, y, hy, yx⟩ := Finset.mem_filter.mp added
        obtain ⟨yA,py⟩ := ih y hy
        exact ⟨xA, group_subset (group_closed (self_mem A x _) yA (adjacent_symm yx)) py⟩
  exact (all _ _ hq).2

/-- A friendly group next to an untouched vacancy on a short turn has
that point as its only liberty, even after the captures are removed. -/
theorem short_unique_liberty {w h : ℕ} {s : Position w h} {m : Stones w h}
    (play : plays s m) (short : m.card < s.allowance) {u x y v : Point w h}
    (hu : u ∈ free s \ m) (hx : x ∈ own s ∪ m) (xu : adjacent x u)
    (hy : y ∈ groupAt (own s ∪ m) x) (hv : v ∈ (free s \ m) ∪ captured s m)
    (yv : adjacent y v) : v = u := by
  by_contra ne
  let B := own s ∪ insert u m
  have sub : own s ∪ m ⊆ B := Finset.union_subset_union_right (Finset.subset_insert ..)
  have xB : x ∈ groupAt B u := group_closed (self_mem B u _) (sub hx) (adjacent_symm xu)
  have vfree : v ∈ (free s \ insert u m) ∪ captured s (insert u m) := by
    rcases Finset.mem_union.mp hv with vac | cap
    · obtain ⟨vf,vm⟩ := Finset.mem_sdiff.mp vac
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨vf, by simp [ne, vm]⟩)
    · exact Finset.mem_union_right _ (captured_insert_mono s m u cap)
  exact (Finset.mem_filter.mp (extra_stone_bounded play short hu)).2
    ⟨y, group_subset xB (group_mono sub x hy), v, vfree, yv⟩

private theorem restored_alive {w h : ℕ} {s : Position w h} {m : Stones w h}
    (play : plays s m) (short : m.card < s.allowance) (alive : (enemy s).Nonempty)
    {u : Point w h} (hu : u ∈ free s \ m) :
    let H := free s \ m
    let A := own s ∪ m
    let E := enemy s
    bounded (insert u E) (H.erase u ∪ bounded A (H.erase u)) = ∅ := by
  classical
  let H := free s \ m
  let A := own s ∪ m
  let E := enemy s
  let C := captured s m
  let B := insert u E
  let L := H.erase u ∪ bounded A (H.erase u)
  change bounded B L = ∅
  have sep {t : Point w h} (tH : t ∈ H) : t ∉ E := by
    have tF := (Finset.mem_sdiff.mp tH).1
    cases side : s.blackToMove <;> simp [free] at tF <;> simp [E, enemy, side] <;> tauto
  have cover (x : Point w h) : x ∈ A ∨ x ∈ E ∨ x ∈ H := by
    cases side : s.blackToMove <;> simp [A,E,H,own,enemy,free,side] <;> tauto
  have enemyLib (p : Point w h) (ep : p ∈ E) : ∃ x ∈ groupAt B p, ∃ v ∈ L, adjacent x v := by
    by_cases pc : p ∈ C
    · obtain ⟨r,hr,x,xout,rx⟩ := escape E u (sep hu) _ p ep (taxi_le_area p u)
      have no := (Finset.mem_filter.mp pc).2
      have xA : x ∈ A := ((cover x).resolve_right (fun alt => alt.elim xout
        (fun h => no ⟨r,hr,x,h,rx⟩)))
      have rC : r ∈ C := by
        apply Finset.mem_filter.mpr
        refine ⟨group_mem ep hr, ?_⟩
        rintro ⟨y,hy,t,ht,yt⟩
        exact no ⟨y,group_subset hr hy,t,ht,yt⟩
      have xGone : x ∈ bounded A (H.erase u) := by
        apply Finset.mem_filter.mpr
        refine ⟨xA, ?_⟩
        rintro ⟨y,hy,t,ht,yt⟩
        have tH := Finset.mem_of_mem_erase ht
        have eq := short_unique_liberty play short tH (group_mem xA hy) yt (group_back xA hy)
          (Finset.mem_union_right _ rC) (adjacent_symm rx)
        exact sep tH (eq ▸ group_mem ep hr)
      exact ⟨r,group_mono (Finset.subset_insert ..) p hr,x,Finset.mem_union_right _ xGone,rx⟩
    · obtain ⟨a,ha,b,hb,ab,⟨x,hx,xa⟩,y,hy,yb⟩ :=
        surviving_two_liberties play short (Finset.mem_sdiff.mpr ⟨ep,pc⟩)
      by_cases au : a = u
      · exact ⟨y,group_mono (Finset.subset_insert ..) p hy,b,
          Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by grind,hb⟩),yb⟩
      · exact ⟨x,group_mono (Finset.subset_insert ..) p hx,a,
          Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨au,ha⟩),xa⟩
  apply (liberties B L).mpr
  intro p hp
  rcases Finset.mem_insert.mp hp with eq | ep
  · subst p
    obtain ⟨q,hq⟩ := alive
    obtain ⟨v,uv,_⟩ := toward (show u ≠ q by rintro rfl; exact sep hu hq)
    rcases cover v with vA | vE | vH
    · have vGone : v ∈ bounded A (H.erase u) := by
        apply Finset.mem_filter.mpr
        refine ⟨vA, ?_⟩
        rintro ⟨y,hy,t,ht,yt⟩
        exact (Finset.mem_erase.mp ht).1 (short_unique_liberty play short hu vA
          (adjacent_symm uv) hy (Finset.mem_union_left _ (Finset.mem_of_mem_erase ht)) yt)
      exact ⟨u,self_mem B u _,v,Finset.mem_union_right _ vGone,uv⟩
    · obtain ⟨x,hx,t,ht,xt⟩ := enemyLib v vE
      have inGroup : v ∈ groupAt B u := group_closed (self_mem B u _)
        (Finset.mem_insert_of_mem vE) uv
      exact ⟨x,group_subset inGroup hx,t,ht,xt⟩
    · exact (short_holes_independent play short hu vH uv).elim
  · exact enemyLib p ep

/-- After a short turn, restore all captured enemy stones and play once in
an untouched vacancy. The resulting placement is legal and uses the full quota.
A winning placement also counts when maximizing the number of placements. -/
theorem full_placement_after_short {w h : ℕ} {s : Position w h} {m : Stones w h}
    (ds : Disjoint s.black s.white) (alive : (enemy s).Nonempty)
    (play : plays s m) (short : m.card < s.allowance) :
    ∃ M, legalPlacement (afterMove s m) M ∧ M.card = (afterMove s m).allowance := by
  classical
  let E := enemy s
  let A := own s ∪ m
  let H := free s \ m
  let C := captured s m
  let t := afterMove s m
  have cE : C ⊆ E := Finset.filter_subset ..
  have sep {x : Point w h} (hH : x ∈ H) : x ∉ E := by
    have fx := (Finset.mem_sdiff.mp hH).1
    cases side : s.blackToMove <;> simp [free] at fx <;> simp [E,enemy,side] <;> tauto
  have bigger := quota_lt_vacancies s m ds alive play
  have sm : m.card < (free s).card := by omega
  obtain ⟨u,hu⟩ := Finset.sdiff_nonempty_of_card_lt_card sm
  let M := insert u C
  have vacant : free t = H ∪ C := by
    ext x
    have prev : x ∈ s.black → x ∈ s.white → False :=
      fun hb hw => Finset.disjoint_left.mp ds hb hw
    have mc : x ∈ m → x ∈ free s := fun hx => play.1.1 hx
    have cc : x ∈ C → x ∈ E := fun hx => cE hx
    cases side : s.blackToMove <;>
      simp [t,H,C,E,enemy,afterMove,free,side] at mc cc ⊢ <;> tauto
  have before : free t \ M = H.erase u := by
    ext x
    have dis : x ∈ H → x ∈ C → False := fun hx hc => sep hx (cE hc)
    simp [vacant,M]; tauto
  have ownT : own t = E \ C := by
    cases side : s.blackToMove <;> simp [own,t,afterMove,E,enemy,side,C]
  have together : own t ∪ M = insert u E := by
    ext x
    have cx : x ∈ C → x ∈ E := fun hx => cE hx
    simp [ownT,M]; tauto
  have gone : captured t M = bounded A (H.erase u) := by
    rw [captured, before, enemy_after]
  have size : M.card = t.allowance := by
    have sent : t.allowance = C.card + 1 := by
      cases side : s.blackToMove <;> simp [t,afterMove,C,side]
    rw [sent]
    exact Finset.card_insert_of_notMem (fun huC => sep hu (cE huC))
  refine ⟨M, ⟨?_,size.le,?_⟩,size⟩
  · rw [vacant]
    exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ hu, Finset.subset_union_right⟩
  · rw [together, before, gone]
    exact restored_alive play short alive hu

/-- With an enemy on board, two successive nonterminal turns cannot both
fall short of their placement quotas. -/
theorem no_consecutive_short {w h : ℕ} {s : Position w h} {m n : Stones w h}
    (ds : Disjoint s.black s.white) (alive : (enemy s).Nonempty)
    (hm : plays s m) (short : m.card < s.allowance) (hn : plays (afterMove s m) n) :
    n.card = (afterMove s m).allowance := by
  obtain ⟨M, hM, eq⟩ := full_placement_after_short ds alive hm short
  exact le_antisymm hn.1.2.1 (eq ▸ hn.2.1 M hM)

end OMA.S_mo_455291

theorem OMA.solution : OMA.R_mo_455291_R1.H1 :=
  fun ds alive hm short hn => OMA.S_mo_455291.no_consecutive_short ds alive hm short hn
