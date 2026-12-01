import OMAStatements.S_oeis_a289587

namespace Mesh321
open OMA.S_oeis_a289587 Finset PowerSeries

structure Shape (n : ℕ) where
  cap : Fin n → Fin n
  mono : Monotone cap
  above : ∀ i, i ≤ cap i

theorem shape_ext {n} {a b : Shape n} (h : a.cap = b.cap) : a = b := by cases a; cases b; congr

def rise {n} (s : Shape n) (i : Fin n) := ∀ j < i, s.cap j < s.cap i

theorem preimage_rise {n} (s : Shape n) (i : Fin n) : ∃ j ≤ i, rise s j ∧ s.cap j = s.cap i := by
  let ix := (univ : Finset (Fin n)).filter fun k => s.cap k = s.cap i
  have im : i ∈ ix := by simp [ix]
  let j := ix.min' ⟨i, im⟩
  have je : s.cap j = s.cap i := (mem_filter.mp (min'_mem ix ⟨i, im⟩)).2
  exact ⟨j, min'_le _ _ im, fun k hk => lt_of_le_of_ne (s.mono hk.le) fun eq =>
    hk.not_ge (min'_le ix k (mem_filter.mpr ⟨mem_univ k, eq.trans je⟩)), je⟩

theorem rise_inj {n} (s : Shape n) {i j} (a : rise s i) (b : rise s j) (e : s.cap i = s.cap j) : i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact ((b _ lt).ne e).elim
  · exact eq
  · exact ((a _ gt).ne e.symm).elim

theorem initial_bound {n} (p : Equiv.Perm (Fin n)) (i v : Fin n) (h : ∀ j ≤ i, p j ≤ v) : i ≤ v := by
  let g (z : Fin (i.1 + 1)) : Fin (v.1 + 1) :=
    ⟨(p ⟨z.1, by omega⟩).1, Nat.lt_succ_of_le (h ⟨z.1, by omega⟩ (Nat.le_of_lt_succ z.2))⟩
  have hc := Fintype.card_le_of_injective g fun a b e => by
    have eq : p ⟨a.1, by omega⟩ = p ⟨b.1, by omega⟩ := Fin.ext (congrArg (fun t : Fin (v.1 + 1) => t.1) e)
    exact Fin.ext (congrArg (fun t : Fin n => t.1) (p.injective eq))
  simp only [Fintype.card_fin] at hc; exact Nat.le_of_succ_le_succ hc

def envelope {n} (p : Equiv.Perm (Fin n)) (i : Fin n) : Fin n :=
  ⟨(Iic i).sup fun j => (p j).1, by
    obtain ⟨j, _, eq⟩ := (Iic i).exists_mem_eq_sup ⟨i, mem_Iic.mpr le_rfl⟩ fun j => (p j).1
    rw [eq]; exact (p j).2⟩

theorem envelops {n} (p : Equiv.Perm (Fin n)) {i j} (h : i ≤ j) : p i ≤ envelope p j :=
  le_sup (f := fun k => (p k).1) (mem_Iic.mpr h)

theorem attained {n} (p : Equiv.Perm (Fin n)) (i : Fin n) : ∃ j ≤ i, envelope p i = p j := by
  obtain ⟨j, h, eq⟩ := (Iic i).exists_mem_eq_sup ⟨i, mem_Iic.mpr le_rfl⟩ fun j => (p j).1
  exact ⟨j, mem_Iic.mp h, Fin.ext eq⟩

def shapeOf {n} (p : Equiv.Perm (Fin n)) : Shape n where
  cap := envelope p
  mono _ _ h := sup_mono (f := fun k => (p k).1) (Iic_subset_Iic.mpr h)
  above i := initial_bound p i _ fun _ h => envelops p h

theorem at_rise {n} (p : Equiv.Perm (Fin n)) {i} (h : rise (shapeOf p) i) : p i = (shapeOf p).cap i := by
  obtain ⟨k, hk, e⟩ := attained p i
  rcases hk.lt_or_eq with hl | rfl
  · exact absurd (by change envelope p i ≤ envelope p k; rw [e]; exact envelops p le_rfl) (h k hl).not_ge
  · exact e.symm

theorem record_eq {n} (p : Equiv.Perm (Fin n)) {i} : rise (shapeOf p) i ↔ ∀ j < i, p j < p i :=
  ⟨fun hr j hj => (envelops p le_rfl).trans_lt ((at_rise p hr).symm ▸ hr j hj),
   fun hr j hj => by
     obtain ⟨k, hk, eq⟩ := attained p j
     change envelope p j < envelope p i
     rw [eq]
     exact (hr k (hk.trans_lt hj)).trans_le (envelops p le_rfl)⟩

theorem av_nonrec {n} (p : Equiv.Perm (Fin n)) : avoids321 p ↔
    ∀ i j, ¬rise (shapeOf p) i → ¬rise (shapeOf p) j → i < j → p i < p j :=
  ⟨fun av i j hi _ ij => by
    by_contra hs
    have ji := lt_of_le_of_ne (le_of_not_gt hs) fun e => ij.ne (p.injective e.symm)
    rw [record_eq] at hi; push Not at hi; obtain ⟨k, ki, ik⟩ := hi
    exact av ⟨k, i, j, ki, ij, ji, lt_of_le_of_ne ik fun e => ki.ne (p.injective e.symm)⟩,
   fun h ⟨i, j, k, ij, jk, kj, ji⟩ => kj.not_gt (h j k
    (fun r => ji.not_gt ((record_eq p).1 r i ij)) (fun r => kj.not_gt ((record_eq p).1 r j jk)) jk)⟩

structure Match {n} (s : Shape n) (p : Equiv.Perm (Fin n)) : Prop where
  top : ∀ i, rise s i → p i = s.cap i
  below : ∀ i, p i ≤ s.cap i
  bot : ∀ i j, ¬rise s i → ¬rise s j → i < j → p i < p j

theorem match_shapeOf {n} {p : Equiv.Perm (Fin n)} (h : avoids321 p) : Match (shapeOf p) p :=
  ⟨fun _ => at_rise p, fun _ => envelops p le_rfl, (av_nonrec p).1 h⟩

theorem match_cap {n} {p : Equiv.Perm (Fin n)} {s : Shape n} (h : Match s p) : shapeOf p = s :=
  shape_ext <| funext fun i => by
    obtain ⟨k, hk, e⟩ := attained p i; obtain ⟨j, hj, rj, cap⟩ := preimage_rise s i
    exact le_antisymm (by change envelope p i ≤ s.cap i; rw [e]; exact (h.below k).trans (s.mono hk))
      (by rw [← cap, ← h.top j rj]; exact envelops p hj)

theorem match_exists {n} (s : Shape n) : ∃ p, Match s p := by
  classical
  let used (y : Fin n) := ∃ j, s.cap j = y
  let recMap (i : {i // rise s i}) : {y // used y} := ⟨s.cap i.1, i.1, rfl⟩
  let re := Equiv.ofBijective recMap
    ⟨fun a b e => Subtype.ext (rise_inj s a.2 b.2 (congrArg Subtype.val e)),
     fun ⟨_, i, hi⟩ => let ⟨j, _, h, e⟩ := preimage_rise s i; ⟨⟨j, h⟩, Subtype.ext (e.trans hi)⟩⟩
  have hc : Fintype.card {i // ¬rise s i} = Fintype.card {y // ¬used y} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_congr re]
  let be : {i // ¬rise s i} ≃o {y // ¬used y} :=
    (Fintype.orderIsoFinOfCardEq _ hc).symm.trans (Fintype.orderIsoFinOfCardEq _ rfl)
  let p := Equiv.subtypeCongr re be.toEquiv
  have top (i : Fin n) (hi : rise s i) : p i = s.cap i := by
    simp [p, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos hi, re]; rfl
  have bot (i j : Fin n) (hi : ¬rise s i) (hj : ¬rise s j) (ij : i < j) : p i < p j := by
    simpa [p, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg, hi, hj] using
      be.strictMono (show (⟨i, hi⟩ : {i // ¬rise s i}) < ⟨j, hj⟩ from ij)
  refine ⟨p, top, fun i => ?_, bot⟩
  by_contra! gt
  have ni : ¬rise s i := fun hi => gt.ne (top i hi).symm
  have pos : 0 < i.1 := by by_contra! hz; exact ni fun j hj => by change j.1 < i.1 at hj; omega
  let v : Fin n := ⟨i.1 - 1, by omega⟩
  have limited (y : Fin n) (hy : y ≤ s.cap i) : p.symm y ≤ v := by
    have pre := p.apply_symm_apply y
    by_contra! hv
    have large : i ≤ p.symm y := by change i.1 ≤ (p.symm y).1; change i.1 - 1 < (p.symm y).1 at hv; omega
    rcases large.lt_or_eq with lt | eq
    · by_cases r : rise s (p.symm y)
      · have hh := top _ r; rw [pre] at hh; exact (r i lt).not_ge (hh ▸ hy)
      · have hh := bot _ _ ni r lt; rw [pre] at hh; exact (gt.trans hh).not_ge hy
    · have yy := congrArg p eq; rw [pre] at yy; exact gt.not_ge (yy ▸ hy)
  have h := (s.above i).trans (initial_bound p.symm (s.cap i) v limited)
  change i.1 ≤ i.1 - 1 at h; omega

theorem match_unique {n} {s : Shape n} {p q : Equiv.Perm (Fin n)} (hp : Match s p) (hq : Match s q) : p = q := by
  classical
  by_contra ne
  let ds := (univ : Finset (Fin n)).filter fun i => p i ≠ q i
  have non : ds.Nonempty := filter_nonempty_iff.2 (by contrapose! ne; exact Equiv.ext fun i => ne i (mem_univ i))
  let i := ds.min' non
  have neq : p i ≠ q i := (mem_filter.mp (min'_mem ds non)).2
  have agree (k : Fin n) (lt : k < i) : p k = q k := by
    by_contra e; exact lt.not_ge (min'_le ds k (mem_filter.mpr ⟨mem_univ _, e⟩))
  have ni : ¬rise s i := fun hi => neq ((hp.top _ hi).trans (hq.top _ hi).symm)
  have noLt (a b : Equiv.Perm (Fin n)) (ha : Match s a) (hb : Match s b) (ag : ∀ k < i, a k = b k) : ¬a i < b i := by
    intro ab; let k := b.symm (a i); have ek : b k = a i := b.apply_symm_apply _
    rcases lt_trichotomy k i with lt | eq | gt
    · exact lt.ne (a.injective ((ag k lt).trans ek))
    · exact ab.ne (eq ▸ ek.symm)
    · by_cases r : rise s k
      · exact ((ha.below i).trans_lt (r i gt)).ne (ek.symm.trans (hb.top _ r))
      · exact ab.not_gt (ek ▸ hb.bot i k ni r gt)
  exact neq (le_antisymm (le_of_not_gt (noLt q p hq hp fun k hk => (agree k hk).symm))
    (le_of_not_gt (noLt p q hp hq agree)))

noncomputable def shapeEquiv (n : ℕ) : {p : Equiv.Perm (Fin n) // avoids321 p} ≃ Shape n :=
  Equiv.ofBijective (fun p => shapeOf p.1)
    ⟨fun p q eq => Subtype.ext (match_unique (by change shapeOf p.1 = shapeOf q.1 at eq; rw [← eq]; exact match_shapeOf p.2) (match_shapeOf q.2)),
     fun s => let ⟨p, h⟩ := match_exists s; let e := match_cap h; ⟨⟨p, (av_nonrec p).2 (e ▸ h.bot)⟩, e⟩⟩

def recAt {n} (p : Equiv.Perm (Fin n)) (i : Fin n) := ∀ z < i, p z < p i
def pivot {n} (p : Equiv.Perm (Fin n)) (i : Fin n) := recAt p i ∧ ∀ z > i, p i < p z
def blockAt {n} (p : Equiv.Perm (Fin n)) (i j : Fin n) := recAt p i ∧ ∀ z, (i < z ∧ z < j) ↔ (p i < p z ∧ p z < p j)
def bondP {n} (p : Equiv.Perm (Fin n)) := ∃ i j, j.1 = i.1 + 1 ∧ (p j).1 = (p i).1 + 1 ∧ recAt p i

theorem cell_lt {n} (a b z : Fin n) : cell a b z < 3 := by unfold cell; split_ifs <;> decide
theorem cell0 {n} (a b z : Fin n) : cell a b z = 0 ↔ z < a := by by_cases h : z < a <;> by_cases k : z < b <;> simp [cell, h, k]
theorem cell1 {n} (a b z : Fin n) (nz : z ≠ a) : cell a b z = 1 ↔ a < z ∧ z < b := by
  by_cases h : z < a <;> by_cases k : z < b <;> simp [cell, h, k] <;> omega

theorem mask174 {x y : ℕ} (hx : x < 3) (hy : y < 3) :
    (174 : ℕ).testBit (3 * x + y) = false ↔ (x = 0 → y = 0) ∧ (x = 1 ↔ y = 1) := by
  interval_cases x <;> interval_cases y <;> decide

theorem block_spec {n} (p : Equiv.Perm (Fin n)) (i j : Fin n) (ij : i < j) (_pv : p i < p j) :
    (∀ z, z ≠ i → z ≠ j → (174 : ℕ).testBit (3 * cell i j z + cell (p i) (p j) (p z)) = false) ↔ blockAt p i j := by
  have pt (z : Fin n) (zi : z ≠ i) :
      (174 : ℕ).testBit (3 * cell i j z + cell (p i) (p j) (p z)) = false ↔
        (z < i → p z < p i) ∧ ((i < z ∧ z < j) ↔ (p i < p z ∧ p z < p j)) := by
    rw [mask174 (cell_lt ..) (cell_lt ..), cell0, cell0, cell1 _ _ _ zi, cell1 _ _ _ (p.injective.ne zi)]
  refine ⟨fun mesh => ⟨fun z hz => ((pt z hz.ne).1 (mesh z hz.ne (hz.trans ij).ne)).1 hz, fun z => ?_⟩,
    fun ⟨r, m⟩ z zi _ => (pt z zi).2 ⟨r z, m z⟩⟩
  by_cases zi : z = i; · simp [zi]
  by_cases zj : z = j; · simp [zj]
  exact ((pt z zi).1 (mesh z zi zj)).2

theorem mesh_local {n} (p : Equiv.Perm (Fin n)) (av : avoids321 p) :
    occurs 174 p ↔ bondP p ∨ ∃ i j, i < j ∧ pivot p i ∧ pivot p j := by
  constructor
  · rintro ⟨i, j, ij, ab, mesh⟩
    obtain ⟨rec, mid⟩ := (block_spec p i j ij ab).1 mesh
    by_cases low : ∃ k, j < k ∧ p k < p i
    · left
      obtain ⟨k, jk, low⟩ := low
      let q : Fin n := ⟨i.1 + 1, by omega⟩
      let y : Fin n := ⟨(p i).1 + 1, by omega⟩
      let s := p.symm y; have ys : p s = y := p.apply_symm_apply _
      have hb : y ≤ p j := Nat.succ_le_of_lt ab
      have ins : i < s ∧ s ≤ j := by
        rcases hb.lt_or_eq with l | e
        · have w := (mid s).2 (by rw [ys]; exact ⟨Nat.lt_succ_self _, l⟩); exact ⟨w.1, w.2.le⟩
        · simpa only [p.injective (ys.trans e)] using show i < j ∧ j ≤ j from ⟨ij, le_rfl⟩
      have iq : i < q := Nat.lt_succ_self _
      have qj : q ≤ j := Nat.succ_le_of_lt ij
      have qs : q ≤ s := Nat.succ_le_of_lt ins.1
      have hq : p i < p q := qj.lt_or_eq.elim (fun h => ((mid q).1 ⟨iq, h⟩).1) fun h => h ▸ ab
      have eq : p q = y := by
        rcases qs.lt_or_eq with lt | heq
        · by_contra en
          have yl : y < p q := lt_of_le_of_ne (Nat.succ_le_of_lt hq) fun e => en e.symm
          exact av ⟨q, s, k, lt, ins.2.trans_lt jk, ys ▸ low.trans (Nat.lt_succ_self _), ys ▸ yl⟩
        · exact (congrArg p heq).trans ys
      exact ⟨i, q, rfl, congrArg Fin.val eq, rec⟩
    · right; push Not at low
      have sj (z : Fin n) (hz : j < z) : p j < p z := by
        have az : p i < p z := lt_of_le_of_ne (low z hz) (p.injective.ne (ij.trans hz).ne)
        exact (lt_or_gt_of_ne (p.injective.ne hz.ne')).resolve_left fun lt => (((mid z).2 ⟨az, lt⟩).2.asymm hz).elim
      refine ⟨i, j, ij, ⟨rec, fun z iz => ?_⟩, ⟨fun z zj => ?_, sj⟩⟩
      · rcases lt_trichotomy z j with h | rfl | h
        · exact ((mid z).1 ⟨iz, h⟩).1
        · exact ab
        · exact ab.trans (sj z h)
      · rcases lt_trichotomy z i with h | rfl | h
        · exact (rec z h).trans ab
        · exact ab
        · exact ((mid z).1 ⟨h, zj⟩).2
  · rintro (⟨i, j, ip, vp, rec⟩ | ⟨i, j, ij, pi, pj⟩)
    · have ij : i < j := by omega
      have v : p i < p j := by omega
      exact ⟨i, j, ij, v, (block_spec p i j ij v).2 ⟨rec, fun z => ⟨fun ⟨_, _⟩ => by omega, fun ⟨_, _⟩ => by omega⟩⟩⟩
    · have v := pi.2 j ij
      refine ⟨i, j, ij, v, (block_spec p i j ij v).2 ⟨pi.1, fun z => ⟨fun ⟨a, b⟩ => ⟨pi.2 z a, pj.1 z b⟩, fun ⟨a, b⟩ => ⟨?_, ?_⟩⟩⟩⟩
      · rcases lt_trichotomy z i with lt | rfl | lt
        · exact (a.asymm (pi.1 z lt)).elim
        · exact a.false.elim
        · exact lt
      · rcases lt_trichotomy z j with lt | rfl | lt
        · exact lt
        · exact b.false.elim
        · exact (b.asymm (pj.2 z lt)).elim

def rc {n} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := Fin.revPerm.trans (p.trans Fin.revPerm)
theorem rc_apply {n} (p : Equiv.Perm (Fin n)) (i : Fin n) : rc p i = (p i.rev).rev := rfl
theorem rc_twice {n} (p : Equiv.Perm (Fin n)) : rc (rc p) = p := by ext i; simp [rc_apply]

theorem rc_av {n} {p : Equiv.Perm (Fin n)} (h : avoids321 p) : avoids321 (rc p) := fun ⟨i, j, k, ij, jk, ab, bc⟩ => by
  simp only [rc_apply, Fin.rev_lt_rev] at ab bc
  exact h ⟨k.rev, j.rev, i.rev, Fin.rev_lt_rev.mpr jk, Fin.rev_lt_rev.mpr ij, bc, ab⟩

theorem mirror_cell {n} (a b z : Fin n) (ab : a < b) (za : z ≠ a) (zb : z ≠ b) :
    cell b.rev a.rev z.rev = 2 - cell a b z := by simp only [cell, Fin.rev_lt_rev]; split_ifs <;> omega

theorem rc_imp {m1 m2 : ℕ} (hm : ∀ x y : Fin 3, m2.testBit (3 * (2 - x.1) + (2 - y.1)) = m1.testBit (3 * x.1 + y.1))
    {n} (p : Equiv.Perm (Fin n)) : occurs m1 p → occurs m2 (rc p) := by
  rintro ⟨i, j, ij, pv, m⟩
  refine ⟨j.rev, i.rev, Fin.rev_lt_rev.mpr ij, by simpa [rc_apply] using pv, fun z zi zj => ?_⟩
  have h1 : z.rev ≠ i := fun e => zj (by simpa using congrArg Fin.rev e)
  have h2 : z.rev ≠ j := fun e => zi (by simpa using congrArg Fin.rev e)
  have hp := hm ⟨_, cell_lt i j z.rev⟩ ⟨_, cell_lt (p i) (p j) (p z.rev)⟩
  simpa only [rc_apply, Fin.rev_rev, ← mirror_cell i j z.rev ij h1 h2,
    ← mirror_cell (p i) (p j) (p z.rev) pv (p.injective.ne h1) (p.injective.ne h2)] using hp.trans (m _ h1 h2)

theorem rc_occurs {n} (p : Equiv.Perm (Fin n)) : occurs 174 p ↔ occurs 234 (rc p) :=
  ⟨rc_imp (by decide) p, fun h => by simpa only [rc_twice] using rc_imp (m1 := 234) (m2 := 174) (by decide) (rc p) h⟩

theorem same_mask (n : ℕ) : a 174 n = a 234 n :=
  Nat.card_congr ⟨fun p => ⟨rc p.1, rc_av p.2.1, fun h => p.2.2 ((rc_occurs _).2 h)⟩,
    fun q => ⟨rc q.1, rc_av q.2.1, fun h => q.2.2 (by simpa only [rc_twice] using (rc_occurs _).1 h)⟩,
    fun _ => Subtype.ext (rc_twice _), fun _ => Subtype.ext (rc_twice _)⟩

inductive Forest | nil | node (inside outside : Forest) deriving DecidableEq

def sz : Forest → ℕ | .nil => 0 | .node u v => sz u + 1 + sz v

def profile : Forest → ℕ → ℕ
  | .nil, i => i
  | .node u v, i => if i < sz u then profile u i + 1 else if i = sz u then i else sz u + 1 + profile v (i - (sz u + 1))

theorem prof_ge (t : Forest) (i : ℕ) : i ≤ profile t i := by
  induction t generalizing i with
  | nil => rfl
  | node u v hu hv =>
    simp only [profile]; split_ifs <;> [have := hu i; skip; have := hv (i - (sz u + 1))] <;> omega

theorem prof_lt (t : Forest) {i : ℕ} (hi : i < sz t) : profile t i < sz t := by
  induction t generalizing i with
  | nil => simp [sz] at hi
  | node u v hu hv =>
    simp only [sz] at hi ⊢; simp only [profile]; split_ifs with h e
    · have := hu h; omega
    · omega
    · have := hv (show i - (sz u + 1) < sz v by omega); omega

theorem prof_mono (t : Forest) : Monotone (profile t) := by
  induction t with
  | nil => exact fun _ _ h => h
  | node u v hu hv =>
    intro i j hij; simp only [profile]; split_ifs with hi hei hj hej <;>
      first | exact Nat.succ_le_succ (hu hij) | omega |
        (have := prof_lt u (i := i) (by omega); omega) |
        (have := hv (show i - (sz u + 1) ≤ j - (sz u + 1) by omega); omega)

def trees (n : ℕ) := {t : Forest // sz t = n}

def forestShape {n} (t : trees n) : Shape n where
  cap i := ⟨profile t.1 i.1, by have := t.2; have := i.2; have := prof_lt t.1 (i := i.1) (by omega); omega⟩
  mono _ _ h := prof_mono _ h
  above i := prof_ge _ i.1

theorem prof_injective (u v : Forest) (hs : sz u = sz v) (he : ∀ i < sz u, profile u i = profile v i) : u = v := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | node a b => simp [sz] at hs; omega
  | node a b ha hb =>
    cases v with
    | nil => simp [sz] at hs
    | node c d =>
      have ac : sz a = sz c := by
        rcases lt_trichotomy (sz a) (sz c) with lt | eq | gt
        · have h := he (sz a) (by simp [sz]; omega); simp [profile, lt] at h; have := prof_ge c (sz a); omega
        · exact eq
        · have h := he (sz c) (by simp [sz]; omega); simp [profile, gt] at h; have := prof_ge a (sz c); omega
      rw [ha c ac fun i hi => by simpa [profile, hi, ← ac] using he i (by simp [sz]; omega),
        hb d (by simp [sz] at hs; omega) fun i hi => by
          simpa [profile, ← ac, show ¬sz a + 1 + i < sz a by omega, show sz a + 1 + i ≠ sz a by omega] using
            he (sz a + 1 + i) (by simp [sz]; omega)]

theorem prof_exists (n : ℕ) (f : ℕ → ℕ) (mono : Monotone f) (lower : ∀ i, i ≤ f i) (bound : ∀ i < n, f i < n) :
    ∃ t : Forest, sz t = n ∧ ∀ i < n, profile t i = f i := by
  induction n using Nat.strong_induction_on generalizing f with | h n ih =>
  rcases n with _ | N
  · exact ⟨.nil, rfl, by simp⟩
  have hN : f N = N := by have := lower N; have := bound N (by omega); omega
  have fix : ∃ i, f i = i := ⟨N, hN⟩
  let k := Nat.find fix
  have kk : f k = k := Nat.find_spec fix
  have kn : k ≤ N := Nat.find_min' fix hN
  have strict (i : ℕ) (hi : i < k) : i < f i := by have := Nat.find_min fix hi; have := lower i; omega
  let inside (i : ℕ) := if i < k then f i - 1 else i
  obtain ⟨a, ha, va⟩ := ih k (by omega) inside
    (fun i j ij => by dsimp [inside]; split_ifs with hi hj <;>
      first | omega | (have := mono ij; omega) | (have := mono (show i ≤ k by omega); omega))
    (fun i => by
      dsimp [inside]
      split_ifs with hi
      · have := strict i hi; omega
      · omega)
    (fun i hi => by simp [inside, hi]; have := mono hi.le; omega)
  obtain ⟨b, hb, vb⟩ := ih (N - k) (by omega) (fun i => f (k + 1 + i) - (k + 1))
    (fun i j ij => by dsimp; have := mono (show k + 1 + i ≤ k + 1 + j by omega); omega)
    (fun i => by have := lower (k + 1 + i); omega)
    (fun i hi => by have := bound (k + 1 + i) (by omega); omega)
  refine ⟨.node a b, by simp [sz, ha, hb]; omega, fun i hi => ?_⟩
  simp only [profile, ha]; split_ifs with less eq
  · have h := va i less; have := strict i less; simp [inside, less] at h; omega
  · simpa [eq] using kk.symm
  · have h := vb (i - (k + 1)) (by omega)
    rw [show k + 1 + (i - (k + 1)) = i by omega] at h; have := lower i; omega

noncomputable def forestEquiv (n : ℕ) : trees n ≃ Shape n :=
  Equiv.ofBijective forestShape
    ⟨fun a b e => Subtype.ext <| prof_injective _ _ (a.2.trans b.2.symm) fun i hi =>
      congrArg (fun t : Shape n => (t.cap ⟨i, a.2 ▸ hi⟩).1) e,
     fun s => by
      let f (i : ℕ) := if hi : i < n then (s.cap ⟨i, hi⟩).1 else i
      obtain ⟨t, sz_t, eq⟩ := prof_exists n f
        (fun i j h => by dsimp [f]; split_ifs with hi hj <;> first | omega | exact s.mono h)
        (fun i => by
          dsimp [f]
          split_ifs with hi
          · exact s.above ⟨i, hi⟩
          · omega)
        (fun i hi => by simp [f, hi])
      exact ⟨⟨t, sz_t⟩, shape_ext <| funext fun i => Fin.ext (by dsimp [forestShape]; simpa [f, i.2] using eq i.1 i.2)⟩⟩

def shapeBond {n} (s : Shape n) := ∃ i j, j.1 = i.1 + 1 ∧ (s.cap j).1 = (s.cap i).1 + 1 ∧ rise s i
def shapePivot {n} (s : Shape n) (i : Fin n) := rise s i ∧ s.cap i = i

theorem bond_shape {n} (p : Equiv.Perm (Fin n)) : bondP p ↔ shapeBond (shapeOf p) := by
  constructor
  · rintro ⟨i, j, ij, pv, r⟩
    have ri := (record_eq p).2 r
    have rj : rise (shapeOf p) j := (record_eq p).2 fun k h => by
      have vv : p i < p j := by omega
      exact (show k ≤ i by omega).lt_or_eq.elim (fun lt => (r k lt).trans vv) fun e => e ▸ vv
    exact ⟨i, j, ij, by simpa only [← at_rise p ri, ← at_rise p rj] using pv, ri⟩
  · rintro ⟨i, j, ij, pv, ri⟩
    have rj : rise (shapeOf p) j := fun k h =>
      ((shapeOf p).mono (show k ≤ i by omega)).trans_lt (show (shapeOf p).cap i < (shapeOf p).cap j by omega)
    exact ⟨i, j, ij, by simpa only [at_rise p ri, at_rise p rj] using pv, (record_eq p).1 ri⟩

theorem pivot_shape {n} (p : Equiv.Perm (Fin n)) (i : Fin n) : pivot p i ↔ shapePivot (shapeOf p) i := by
  constructor
  · rintro ⟨rec, last⟩
    have r := (record_eq p).2 rec
    refine ⟨r, ?_⟩; rw [← at_rise p r]
    exact le_antisymm
      (initial_bound p.symm (p i) i fun y hy => by
        by_contra! bad; exact (p.apply_symm_apply y ▸ last _ bad).not_ge hy)
      (initial_bound p i (p i) fun j h => h.lt_or_eq.elim (fun k => (rec _ k).le) fun k => k ▸ le_rfl)
  · rintro ⟨r, e⟩
    have pi := (at_rise p r).trans e
    have hs : (Iic i).image p = Iic i := eq_of_subset_of_card_le
      (image_subset_iff.2 fun j hj => mem_Iic.2 ((envelops p (mem_Iic.1 hj)).trans_eq e))
      (by rw [card_image_of_injective _ p.injective])
    refine ⟨(record_eq p).1 r, fun z iz => ?_⟩
    by_contra! bad
    have hz : p z ∈ (Iic i).image p := hs.symm ▸ mem_Iic.2 (pi ▸ bad)
    obtain ⟨x, hx, hxz⟩ := mem_image.1 hz
    exact iz.not_ge (p.injective hxz ▸ mem_Iic.1 hx)

def hasBond (t : Forest) := ∃ i, i + 1 < sz t ∧ profile t (i + 1) = profile t i + 1 ∧ ∀ j < i, profile t j < profile t i
def atGround (t : Forest) (i : ℕ) := i < sz t ∧ profile t i = i ∧ ∀ j < i, profile t j < profile t i
def twoGround (t : Forest) := ∃ i j, i < j ∧ atGround t i ∧ atGround t j

theorem bond_forest {n} (t : trees n) : shapeBond (forestShape t) ↔ hasBond t.1 := by
  have st := t.2
  exact ⟨fun ⟨i, j, hi, hp, r⟩ => ⟨i.1, by omega, by change profile t.1 j.1 = profile t.1 i.1 + 1 at hp; simpa [hi] using hp,
      fun k hk => r ⟨k, by omega⟩ hk⟩,
    fun ⟨i, hi, hp, r⟩ => ⟨⟨i, by omega⟩, ⟨i + 1, by omega⟩, rfl, hp, fun j hj => r j.1 hj⟩⟩

theorem pivot_forest {n} (t : trees n) (i : Fin n) : shapePivot (forestShape t) i ↔ atGround t.1 i.1 := by
  have st := t.2
  exact ⟨fun ⟨r, h⟩ => ⟨by omega, congrArg Fin.val h, fun j hj => r ⟨j, by omega⟩ hj⟩,
    fun ⟨_, eq, r⟩ => ⟨fun j hj => r j.1 hj, Fin.ext eq⟩⟩

theorem class_count (n : ℕ) : a 174 n = Nat.card {t : trees n // ¬hasBond t.1 ∧ ¬twoGround t.1} := by
  let e := (shapeEquiv n).trans (forestEquiv n).symm
  let group : {p : Equiv.Perm (Fin n) // avoids321 p ∧ ¬occurs 174 p} ≃
      {v : {p : Equiv.Perm (Fin n) // avoids321 p} // ¬occurs 174 v.1} :=
    ⟨fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩, fun q => ⟨q.1.1, q.1.2, q.2⟩, fun _ => rfl, fun _ => rfl⟩
  apply Nat.card_congr (group.trans (e.subtypeEquiv fun p => ?_))
  have eq : forestShape (e p) = shapeOf p.1 := (forestEquiv n).apply_symm_apply ((shapeEquiv n) p)
  have b : bondP p.1 ↔ hasBond (e p).1 := (bond_shape _).trans (eq ▸ bond_forest (e p))
  have m (i : Fin n) : pivot p.1 i ↔ atGround (e p).1 i.1 := (pivot_shape _ _).trans (eq ▸ pivot_forest (e p) i)
  rw [mesh_local p.1 p.2, not_or, b]
  exact ⟨fun ⟨h, k⟩ => ⟨h, fun ⟨i, j, ij, pi, pj⟩ => by
      have := (e p).2; exact k ⟨⟨i, by have := pi.1; omega⟩, ⟨j, by have := pj.1; omega⟩, ij, (m _).2 pi, (m _).2 pj⟩⟩,
    fun ⟨h, k⟩ => ⟨h, fun ⟨i, j, ij, pi, pj⟩ => k ⟨i.1, j.1, ij, (m _).1 pi, (m _).1 pj⟩⟩⟩

def rising (t : Forest) (i : ℕ) := ∀ j < i, profile t j < profile t i

theorem leftP (a b : Forest) (i : ℕ) (h : i < sz a) : profile (.node a b) i = profile a i + 1 := by simp [profile, h]
theorem centerP (a b : Forest) : profile (.node a b) (sz a) = sz a := by simp [profile]
theorem rightP (a b : Forest) (i : ℕ) : profile (.node a b) (sz a + 1 + i) = sz a + 1 + profile b i := by
  simp [profile, show ¬sz a + 1 + i < sz a by omega, show sz a + 1 + i ≠ sz a by omega]
theorem sz0 (t : Forest) : sz t = 0 ↔ t = .nil := by cases t <;> simp [sz]

theorem rising_left (a b : Forest) (i : ℕ) (hi : i < sz a) : rising (.node a b) i ↔ rising a i :=
  ⟨fun h j hj => by simpa only [leftP _ _ i hi, leftP _ _ j (hj.trans hi), Nat.add_lt_add_iff_right] using h j hj,
   fun h j hj => by rw [leftP _ _ i hi, leftP _ _ j (hj.trans hi)]; exact Nat.succ_lt_succ (h j hj)⟩

theorem rising_center (a b : Forest) : rising (.node a b) (sz a) ↔ a = .nil :=
  ⟨fun h => (sz0 a).1 <| by
      by_contra! pos; have last : sz a - 1 < sz a := by omega
      have k := h _ last; rw [leftP _ _ _ last, centerP] at k; have := prof_ge a (sz a - 1); omega,
   fun e => by subst e; exact fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem rising_right (a b : Forest) (i : ℕ) : rising (.node a b) (sz a + 1 + i) ↔ rising b i := by
  refine ⟨fun h j hj => by simpa only [rightP, Nat.add_lt_add_iff_left] using h (sz a + 1 + j) (by omega), fun h j hj => ?_⟩
  rw [rightP]
  rcases lt_trichotomy j (sz a) with l | rfl | g
  · rw [leftP _ _ _ l]; have := prof_lt a l; omega
  · rw [centerP]; omega
  · rw [show j = sz a + 1 + (j - (sz a + 1)) by omega, rightP]
    have := h (j - (sz a + 1)) (by omega); omega

def startsLeaf (t : Forest) := ∃ v, t = .node .nil v

theorem leafAtZero (t : Forest) : startsLeaf t ↔ 0 < sz t ∧ profile t 0 = 0 := by
  cases t with
  | nil => simp [startsLeaf, sz]
  | node a b =>
    cases a with
    | nil => simp [startsLeaf, sz, profile]
    | node a c => rw [leftP _ _ _ (by simp [sz] : 0 < sz (.node a c))]; simp [startsLeaf]

theorem node_bond (a b : Forest) : hasBond (.node a b) ↔ hasBond a ∨ hasBond b ∨ (a = .nil ∧ startsLeaf b) := by
  constructor
  · rintro ⟨i, ih, eq, r⟩
    change i + 1 < sz a + 1 + sz b at ih; change rising (.node a b) i at r
    by_cases h : i + 1 < sz a
    · rw [leftP _ _ _ h, leftP _ _ i (by omega)] at eq
      exact Or.inl ⟨i, h, by omega, (rising_left _ _ _ (by omega)).1 r⟩
    by_cases e : i + 1 = sz a
    · rw [e, centerP, leftP _ _ i (by omega)] at eq; have := prof_ge a i; omega
    by_cases c : i = sz a
    · subst i; refine Or.inr (Or.inr ⟨(rising_center _ _).1 r, (leafAtZero b).2 ⟨by omega, ?_⟩⟩)
      have v := rightP a b 0; rw [Nat.add_zero] at v; rw [v, centerP] at eq; omega
    · let k := i - (sz a + 1); have ek : i = sz a + 1 + k := by dsimp [k]; omega
      rw [ek] at r; rw [ek, show sz a + 1 + k + 1 = sz a + 1 + (k + 1) by omega, rightP, rightP] at eq
      exact Or.inr (Or.inl ⟨k, by omega, by omega, (rising_right _ _ _).1 r⟩)
  · rintro (⟨i, ih, eq, r⟩ | ⟨i, ih, eq, r⟩ | ⟨rfl, v, rfl⟩)
    · exact ⟨i, by simp [sz]; omega, by rw [leftP _ _ _ ih, leftP _ _ i (by omega), eq], (rising_left _ _ _ (by omega)).2 r⟩
    · refine ⟨sz a + 1 + i, by simp [sz]; omega, ?_, (rising_right _ _ _).2 r⟩
      rw [show sz a + 1 + i + 1 = sz a + 1 + (i + 1) by omega, rightP, rightP, eq]; omega
    · exact ⟨0, by simp [sz], by simp [profile, sz], by simp⟩

def hasTop (t : Forest) := ∃ i, atGround t i

theorem node_ground (a b : Forest) (i : ℕ) :
    atGround (.node a b) i ↔ (a = .nil ∧ i = 0) ∨ ∃ j, i = sz a + 1 + j ∧ atGround b j := by
  constructor
  · rintro ⟨hi, eq, r⟩
    change rising (.node a b) i at r; change i < sz a + 1 + sz b at hi
    rcases lt_trichotomy i (sz a) with l | rfl | g
    · rw [leftP _ _ _ l] at eq; have := prof_ge a i; omega
    · have h := (rising_center _ _).1 r; exact Or.inl ⟨h, by simp [h, sz]⟩
    · let j := i - (sz a + 1); have ej : i = sz a + 1 + j := by dsimp [j]; omega
      rw [ej, rightP] at eq; rw [ej] at r
      exact Or.inr ⟨j, ej, by omega, by omega, (rising_right _ _ _).1 r⟩
  · rintro (⟨rfl, rfl⟩ | ⟨j, rfl, hj, eq, r⟩)
    · exact ⟨by simp [sz], by simp [sz, profile], by simp⟩
    · exact ⟨by simp [sz]; omega, by rw [rightP, eq], (rising_right _ _ _).2 r⟩

theorem node_top (a b : Forest) : hasTop (.node a b) ↔ a = .nil ∨ hasTop b :=
  ⟨fun ⟨_, h⟩ => ((node_ground _ _ _).1 h).elim (fun ⟨e, _⟩ => Or.inl e) fun ⟨j, _, z⟩ => Or.inr ⟨j, z⟩,
   fun h => h.elim (fun e => ⟨0, (node_ground _ _ _).2 (Or.inl ⟨e, rfl⟩)⟩)
    fun ⟨j, z⟩ => ⟨_, (node_ground _ _ _).2 (Or.inr ⟨j, rfl, z⟩)⟩⟩

theorem node_two (a b : Forest) : twoGround (.node a b) ↔ twoGround b ∨ (a = .nil ∧ hasTop b) := by
  constructor
  · rintro ⟨i, j, ij, h, k⟩
    rcases (node_ground _ _ _).1 h with ⟨e, x⟩ | ⟨u, x, hu⟩ <;>
      rcases (node_ground _ _ _).1 k with ⟨f, y⟩ | ⟨v, y, hv⟩
    · omega
    · exact Or.inr ⟨e, v, hv⟩
    · omega
    · exact Or.inl ⟨u, v, by omega, hu, hv⟩
  · rintro (⟨u, v, _, hu, hv⟩ | ⟨e, v, hv⟩)
    · exact ⟨_, _, by omega, (node_ground _ _ _).2 (Or.inr ⟨u, rfl, hu⟩), (node_ground _ _ _).2 (Or.inr ⟨v, rfl, hv⟩)⟩
    · exact ⟨0, _, by omega, (node_ground _ _ _).2 (Or.inl ⟨e, rfl⟩), (node_ground _ _ _).2 (Or.inr ⟨v, rfl, hv⟩)⟩

def fam (P : Forest → Prop) (n : ℕ) := {t : Forest // sz t = n ∧ P t}
instance famFinite (P : Forest → Prop) (n : ℕ) : Finite (fam P n) := by
  let e := ((shapeEquiv n).trans (forestEquiv n).symm).symm
  exact Finite.of_injective (fun t : fam P n => e ⟨t.1, t.2.1⟩) fun _ _ h =>
    Subtype.ext (congrArg (fun w : trees n => w.1) (e.injective h))

noncomputable def seq (P : Forest → Prop) : PowerSeries ℚ := mk fun n => (Nat.card (fam P n) : ℚ)
def onlyNil (t : Forest) := t = .nil
def compose (P Q : Forest → Prop) : Forest → Prop | .nil => False | .node a b => P a ∧ Q b

theorem seq_nil : seq onlyNil = 1 := by
  ext n; rcases n with _ | n
  · have h : Unique (fam onlyNil 0) := ⟨⟨⟨.nil, rfl, rfl⟩⟩, fun t => Subtype.ext t.2.2⟩
    let := h; simp [seq]
  · have h : IsEmpty (fam onlyNil (n + 1)) := ⟨fun t => by have e := t.2.1; rw [show t.1 = .nil from t.2.2] at e; simp [sz] at e⟩
    let := h; simp [seq]

theorem seq_or (P Q : Forest → Prop) (dis : ∀ t, P t → Q t → False) :
    seq (fun t => P t ∨ Q t) = seq P + seq Q := by
  classical
  ext n
  let e : fam (fun t => P t ∨ Q t) n ≃ fam P n ⊕ fam Q n :=
    ⟨fun t => if h : P t.1 then .inl ⟨t.1, t.2.1, h⟩ else .inr ⟨t.1, t.2.1, t.2.2.resolve_left h⟩,
     fun | .inl t => ⟨t.1, t.2.1, Or.inl t.2.2⟩ | .inr t => ⟨t.1, t.2.1, Or.inr t.2.2⟩,
     fun ⟨t, _⟩ => by by_cases h : P t <;> simp [h] <;> rfl,
     fun | .inl ⟨t, _, k⟩ => by simp [k] | .inr ⟨t, _, k⟩ => by simp [show ¬P t from fun p => dis _ p k]⟩
  simpa [seq, Nat.card_sum] using congrArg (Nat.cast : ℕ → ℚ) (Nat.card_congr e)

noncomputable def pairEquiv (P Q : Forest → Prop) (n : ℕ) :
    (Σ i : Fin (n + 1), fam P i.1 × fam Q (n - i.1)) ≃ fam (compose P Q) (n + 1) :=
  Equiv.ofBijective
    (fun s => ⟨.node s.2.1.1 s.2.2.1, by simp only [sz, s.2.1.2.1, s.2.2.2.1]; have := s.1.2; omega, s.2.1.2.2, s.2.2.2.2⟩)
    ⟨fun ⟨i, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩⟩ ⟨j, ⟨⟨w, hw⟩, ⟨z, hz⟩⟩⟩ h => by
      obtain ⟨rfl, rfl⟩ := Forest.node.inj (congrArg Subtype.val h)
      obtain rfl : i = j := Fin.ext (hu.1.symm.trans hw.1); rfl,
     fun ⟨t, h, k⟩ => by
      cases t with
      | nil => exact k.elim
      | node u v =>
        change sz u + 1 + sz v = n + 1 at h
        exact ⟨⟨⟨sz u, by omega⟩, ⟨u, rfl, k.1⟩, ⟨v, show sz v = n - sz u by omega, k.2⟩⟩, rfl⟩⟩

theorem seq_node (P Q : Forest → Prop) : seq (compose P Q) = X * (seq P * seq Q) := by
  ext n; rcases n with _ | n
  · have h : IsEmpty (fam (compose P Q) 0) := ⟨fun t => by have z := (sz0 t.1).1 t.2.1; have h := t.2.2; rw [z] at h; exact h⟩
    let := h; simp [seq]
  · have count := Nat.card_congr (pairEquiv P Q n).symm
    rw [Nat.card_sigma] at count; simp only [Nat.card_prod] at count
    rw [Fin.sum_univ_eq_sum_range fun i => Nat.card (fam P i) * Nat.card (fam Q (n - i))] at count
    rw [coeff_succ_X_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simpa [seq] using congrArg (Nat.cast : ℕ → ℚ) count

def good (t : Forest) := ¬hasBond t
def nonemptyGood (t : Forest) := good t ∧ t ≠ .nil
def beginning (t : Forest) := good t ∧ ¬startsLeaf t
def noLeaves (t : Forest) := good t ∧ ¬hasTop t
def target (t : Forest) := good t ∧ ¬twoGround t

theorem nil_good : good .nil := fun ⟨_, h, _⟩ => Nat.not_lt_zero _ h
theorem nil_top : ¬hasTop .nil := fun ⟨_, h, _⟩ => Nat.not_lt_zero _ h
theorem top_of_leaf {t : Forest} : startsLeaf t → hasTop t := fun ⟨_, e⟩ => e ▸ (node_top _ _).2 (Or.inl rfl)
theorem top_of_two {t : Forest} : twoGround t → hasTop t := fun ⟨i, _, _, h, _⟩ => ⟨i, h⟩

theorem grammar_V : beginning = fun t => onlyNil t ∨ compose nonemptyGood good t := by
  funext t; apply propext; cases t with
  | nil => simp [beginning, onlyNil, compose, nil_good, startsLeaf]
  | node u v => simp [beginning, good, onlyNil, compose, nonemptyGood, node_bond, startsLeaf]; tauto

theorem grammar_F : good = fun t => beginning t ∨ compose onlyNil beginning t := by
  funext t; apply propext; cases t with
  | nil => simp [beginning, compose, nil_good, startsLeaf]
  | node u v =>
    have hn : ¬hasBond .nil := nil_good
    by_cases hu : u = .nil <;> simp_all [beginning, good, node_bond, compose, startsLeaf, onlyNil]

theorem grammar_W : noLeaves = fun t => onlyNil t ∨ compose nonemptyGood noLeaves t := by
  funext t; apply propext; cases t with
  | nil => simp [noLeaves, nil_good, nil_top, onlyNil, compose]
  | node u v => simp [noLeaves, good, onlyNil, compose, nonemptyGood, node_bond, node_top]; tauto

theorem grammar_A : target = fun t => (onlyNil t ∨ compose nonemptyGood target t) ∨ compose onlyNil noLeaves t := by
  funext t; apply propext; cases t with
  | nil => simp [target, nil_good, show ¬twoGround .nil from fun k => nil_top (top_of_two k), onlyNil, compose]
  | node u v =>
    simp [target, good, onlyNil, compose, nonemptyGood, noLeaves, node_bond, node_two]
    have a := @top_of_leaf v; have b := @top_of_two v; have hn : ¬hasBond .nil := nil_good
    by_cases hu : u = .nil
    · subst u; simp_all; tauto
    · simp [hu]; tauto

theorem nilDis (P Q : Forest → Prop) (t : Forest) : onlyNil t → compose P Q t → False := by rintro rfl h; exact h

theorem seq_equations :
    let F := seq good; let V := seq beginning; let N := seq nonemptyGood; let W := seq noLeaves; let A := seq target
    F = (1 + X) * V ∧ V = 1 + X * (N * F) ∧ W = 1 + X * (N * W) ∧ A = 1 + X * (N * A) + X * W ∧ F = N + 1 := by
  dsimp only
  have eqV := congrArg seq grammar_V; rw [seq_or _ _ (nilDis _ _), seq_nil, seq_node] at eqV
  have eqW := congrArg seq grammar_W; rw [seq_or _ _ (nilDis _ _), seq_nil, seq_node] at eqW
  have eqF := congrArg seq grammar_F
  rw [seq_or _ _ (by
      rintro (_ | ⟨u, v⟩) h k
      · exact k
      · exact h.2 ⟨v, by rw [show u = .nil from k.1]⟩),
    seq_node, seq_nil, one_mul] at eqF
  have eqA := congrArg seq grammar_A
  rw [seq_or _ _ (by
      rintro t (h | h) k
      · exact nilDis _ _ _ h k
      · cases t with
        | nil => exact h
        | node u v => exact h.1.2 k.1),
    seq_or _ _ (nilDis _ _), seq_nil, seq_node, seq_node, seq_nil, one_mul] at eqA
  have eqN := congrArg seq (show good = fun t => nonemptyGood t ∨ onlyNil t by
    funext t; apply propext; by_cases h : t = .nil <;> simp [nonemptyGood, onlyNil, h, nil_good])
  rw [seq_or _ _ (fun _ h k => h.2 k), seq_nil] at eqN
  exact ⟨by rw [add_mul, one_mul]; exact eqF, eqV, eqW, eqA, eqN⟩

theorem target_seq (n : ℕ) : a 174 n = Nat.card (fam target n) := by
  rw [class_count]
  exact Nat.card_congr ⟨fun t => ⟨t.1.1, t.1.2, t.2⟩, fun t => ⟨⟨t.1, t.2.1⟩, t.2.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem formal_elim (x F V N W A : PowerSeries ℚ)
    (fv : F = (1 + x) * V) (vg : V = 1 + x * (N * F)) (wg : W = 1 + x * (N * W))
    (ag : A = 1 + x * (N * A) + x * W) (ng : F = N + 1) :
    let S := 1 + x + x ^ 2 - 2 * x * (1 + x) * F
    S ^ 2 = x ^ 4 - 2 * x ^ 3 - 5 * x ^ 2 - 2 * x + 1 ∧
    8 * x * (1 + x) ^ 2 * A = x ^ 4 + 4 * x ^ 3 + 11 * x ^ 2 + 10 * x + 3 - (x ^ 2 + 5 * x + 3) * S := by
  dsimp only
  have q : x * (1 + x) * F ^ 2 - (1 + x + x ^ 2) * F + (1 + x) = 0 := by
    linear_combination -fv - (1 + x) * vg + x * (1 + x) * F * ng
  refine ⟨by linear_combination 4 * x * (1 + x) * q, ?_⟩
  let E := 1 + x - x * F
  let H := x ^ 4 + 4 * x ^ 3 + 11 * x ^ 2 + 10 * x + 3 - (x ^ 2 + 5 * x + 3) * (1 + x + x ^ 2 - 2 * x * (1 + x) * F)
  have ew : E * W = 1 := by dsimp [E]; linear_combination wg - x * W * ng
  have ea : E * A = 1 + x * W := by dsimp [E]; linear_combination ag - x * A * ng
  have e2 : E ^ 2 * A = E + x := by linear_combination E * ea + x * ew
  have g : 8 * x * (1 + x) ^ 2 * (E + x) = H * E ^ 2 := by
    dsimp [E, H]; linear_combination (-2 * x * (F * x ^ 3 + 5 * F * x ^ 2 + 3 * F * x - x ^ 3 - 8 * x ^ 2 - 10 * x - 3)) * q
  have h : 8 * x * (1 + x) ^ 2 * A * E ^ 2 = H * E ^ 2 := by linear_combination 8 * x * (1 + x) ^ 2 * e2 + g
  have unit : E ^ 2 * W ^ 2 = 1 := by rw [← mul_pow, ew, one_pow]
  calc 8 * x * (1 + x) ^ 2 * A = 8 * x * (1 + x) ^ 2 * A * (E ^ 2 * W ^ 2) := by rw [unit, mul_one]
    _ = H * (E ^ 2 * W ^ 2) := by rw [← mul_assoc, h, mul_assoc]
    _ = H := by rw [unit, mul_one]

end Mesh321

open Mesh321 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a289587.main := by
  obtain ⟨fv, vg, wg, ag, ng⟩ := seq_equations
  obtain ⟨sq, res⟩ := formal_elim X _ _ _ _ _ fv vg wg ag ng
  refine ⟨_, by rw [coeff_zero_eq_constantCoeff_apply]; simp, sq, fun m hm => ?_⟩
  have e (n : ℕ) : OMA.S_oeis_a289587.a m n = OMA.S_oeis_a289587.a 174 n := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> [rfl; exact (same_mask n).symm]
  simpa only [seq, ← target_seq, ← e] using res
