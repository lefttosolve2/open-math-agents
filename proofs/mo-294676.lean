import OMAStatements.S_mo_294676

open Set TopologicalSpace Cardinal Ordinal
open OMA.S_mo_294676

namespace OMA.C294
universe u v

abbrev Bits := ℕ → Bool
abbrev Cond := OrderDual (Finset (ℕ × Bool) × Finset (Bits × Bits))
abbrev PC := ULift.{u} Cond

def agr (k : ℕ) (x y : Bits) : Prop := ∀ i < k, x i = y i

def pref (k : ℕ) (x : Bits) : Fin k → Bool := fun i => x i

def Split (n : ℕ) (x y : Bits) : Prop := agr n x y ∧ x n ≠ y n

abbrev base (p : PC) : Finset (ℕ × Bool) := (OrderDual.ofDual p.down).1
abbrev lab (p : PC) : Finset (Bits × Bits) := (OrderDual.ofDual p.down).2
abbrev mk (b : Finset (ℕ × Bool)) (l : Finset (Bits × Bits)) : PC := ⟨OrderDual.toDual (b,l)⟩

def Funct (B : Set (ℕ × Bool)) : Prop := ∀ n s t, (n,s) ∈ B → (n,t) ∈ B → s = t

def Follows (r : Bits) (B : Set (ℕ × Bool)) : Prop := ∀ n s, (n,s) ∈ B → r n = s

lemma follows_funct (r : Bits) (B : Set (ℕ × Bool)) (h : Follows r B) : Funct B :=
  fun n s t hs ht => (h n s hs).symm.trans (h n t ht)

lemma extendBase (B : Set (ℕ × Bool)) (h : Funct B) : ∃ r, Follows r B := by
  classical
  refine ⟨fun n => if (n,true) ∈ B then true else false,fun n s hs => ?_⟩
  change (if (n,true) ∈ B then true else false) = s
  split_ifs with ht
  · exact h n true s ht hs
  · cases s
    · rfl
    · exact (ht hs).elim

def row (r : Bits) (j : ℕ) : Bits := fun i => r (Nat.pair j i)

def Cut (r y : Bits) (n j : ℕ) : Prop := j < n ∧ ∀ i ≤ j, ∃ k < n, row r i k ≠ y k

def Hit (r y : Bits) (n : ℕ) : Prop := ∃ j, Cut r y (n+1) j ∧ ¬ Cut r y n j

lemma cut_mono {r y : Bits} {n m j : ℕ} (h : n ≤ m) (hc : Cut r y n j) : Cut r y m j :=
  ⟨hc.1.trans_le h,fun i hi => let ⟨k,hk,hne⟩ := hc.2 i hi; ⟨k,hk.trans_le h,hne⟩⟩

lemma row_eventual {r y : Bits} (h : y ∈ Set.range (row r)) :
    ∃ N, ∀ n ≥ N, ¬ Hit r y n := by
  classical
  obtain ⟨i,hi⟩ := h
  let t : ℕ → ℕ := fun j => if h : ∃ n, Cut r y n j then h.choose else 0
  let N := (Finset.range i).sup t
  refine ⟨N,fun n hn ⟨j,hj,hnot⟩ => ?_⟩
  have hji : j < i := by
    by_contra! hle
    obtain ⟨k,_,hk⟩ := hj.2 i hle
    exact hk (congrFun hi k)
  have he : ∃ m, Cut r y m j := ⟨n+1,hj⟩
  have hjN : t j ≤ N := Finset.le_sup (Finset.mem_range.mpr hji)
  have ht : Cut r y (t j) j := by
    dsimp [t]; rw [dif_pos he]; exact he.choose_spec
  exact hnot (cut_mono (hjN.trans hn) ht)

lemma row_infinitely (r y : Bits) (h : y ∉ Set.range (row r)) :
    ∀ N, ∃ n ≥ N, Hit r y n := by
  classical
  have hne (i : ℕ) : ∃ k, row r i k ≠ y k := by
    by_contra! hh
    exact h ⟨i,funext hh⟩
  choose k hk using hne
  intro N
  by_contra! hn
  have hs (m : ℕ) : Cut r y (N+m) N → Cut r y N N := by
    induction m with
    | zero => exact id
    | succ m ih =>
      intro hc
      apply ih
      by_contra hh
      exact hn (N+m) (by omega) ⟨N,hc,hh⟩
  let M := (Finset.range (N+1)).sup k
  have hc : Cut r y (N+M+1) N := by
    refine ⟨by omega,fun i hi => ⟨k i, ?_,hk i⟩⟩
    have hh : k i ≤ M := Finset.le_sup (Finset.mem_range.mpr (by omega))
    omega
  exact (Nat.lt_irrefl N) (hs (M+1) (by simpa [Nat.add_assoc] using hc)).1

def need (n : ℕ) : ℕ := (n+1)^2

lemma pair_lt_need {n i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) : Nat.pair i k < need n :=
  (Nat.pair_lt_max_add_one_sq i k).trans_le (Nat.pow_le_pow_left (Nat.succ_le_succ (max_le hi hk)) 2)

lemma hit_congr {r s y : Bits} {n : ℕ} (he : agr (need n) r s) : Hit r y n ↔ Hit s y n := by
  have hcut (m : ℕ) (hm : m ≤ n+1) (j : ℕ) : Cut r y m j ↔ Cut s y m j := by
    constructor <;> intro hc
    · refine ⟨hc.1,fun i hi => ?_⟩
      obtain ⟨k,hk,hne⟩ := hc.2 i hi
      have hh : Nat.pair i k < need n := pair_lt_need (by have := hc.1; omega) (by omega)
      refine ⟨k,hk,?_⟩
      change s (Nat.pair i k) ≠ y k
      rw [← he _ hh]
      exact hne
    · refine ⟨hc.1,fun i hi => ?_⟩
      obtain ⟨k,hk,hne⟩ := hc.2 i hi
      have hh : Nat.pair i k < need n := pair_lt_need (by have := hc.1; omega) (by omega)
      refine ⟨k,hk,?_⟩
      change r (Nat.pair i k) ≠ y k
      rw [he _ hh]
      exact hne
  simp only [Hit, hcut (n+1) (le_refl _), hcut n (Nat.le_succ _)]

lemma hit_closed (y : Bits) (n : ℕ) : IsClosed {r : Bits | ¬ Hit r y n} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro r hr
  have hh : Hit r y n := by simpa using hr
  apply Filter.mem_of_superset
    ((PiNat.isOpen_cylinder (fun _ => Bool) r (need n)).mem_nhds (PiNat.mem_cylinder_iff.mpr fun _ _ => rfl))
  intro s hs
  simpa using (hit_congr (y := y) (n := n) (PiNat.mem_cylinder_iff.mp hs)).mpr hh

lemma rows_cover (Y : Set Bits) (hY : Y.Countable) (B : Finset (ℕ × Bool))
    (h : ∃ s, Follows s ↑B) : ∃ r, Follows r ↑B ∧ Y ⊆ Set.range (row r) := by
  classical
  obtain ⟨s,hs⟩ := h
  let T := insert (fun _ : ℕ => false) Y
  have : Countable T := hY.insert _
  have : Nonempty T := ⟨⟨_,Set.mem_insert _ _⟩⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat T
  let K := B.sup Prod.fst + 1
  let r : Bits := fun i => if (Nat.unpair i).1 < K then s i else (f ((Nat.unpair i).1-K)).val (Nat.unpair i).2
  refine ⟨r,fun n b hn => ?_,fun y hy => ?_⟩
  · have he : n ≤ B.sup Prod.fst := Finset.le_sup (f := Prod.fst) (b := (n,b)) hn
    have hl : (Nat.unpair n).1 < K := (Nat.unpair_left_le n).trans_lt (Nat.lt_succ_of_le he)
    simpa [r,hl] using hs n b hn
  · obtain ⟨j,hj⟩ := hf ⟨y,Set.mem_insert_of_mem _ hy⟩
    refine ⟨K+j,funext fun i => ?_⟩
    have he : ¬ K+j < K := by omega
    simp [row,r,he,hj]

def Stage (Y : Set Bits) : Set PC := {p | Funct (base p) ∧
  (∀ a ∈ lab p, a.1 ∈ Y) ∧
  ∀ y z w n, (y,z) ∈ lab p → (y,w) ∈ lab p → Split n z w →
    ∀ r, Follows r (base p) → ¬ Hit r y n}

lemma stage_mono {Y Z : Set Bits} (h : Y ⊆ Z) : Stage.{u} Y ⊆ Stage Z :=
  fun _ hp => ⟨hp.1,fun a ha => h (hp.2.1 a ha),hp.2.2⟩

lemma isMax_iff {α : Type*} {R : α → α → Prop}
    (hr : ∀ a, R a a) (hs : ∀ ⦃a b⦄, R a b → R b a) (s : Set α) :
    IsMaxAntichain R s ↔ IsAntichain R s ∧ ∀ b, ∃ a ∈ s, R b a := by
  classical
  constructor
  · intro h
    refine ⟨h.1, fun b => ?_⟩
    by_contra! hn
    have hb : b ∉ s := fun hbs => hn b hbs (hr b)
    have hh : IsAntichain R (insert b s) := by
      intro x hx y hy hxy hR
      rcases Set.mem_insert_iff.mp hx with he|hx
      · subst x
        rcases Set.mem_insert_iff.mp hy with he|hy
        · exact hxy he.symm
        · exact hn y hy hR
      · rcases Set.mem_insert_iff.mp hy with he|hy
        · subst y
          exact hn x hx (hs hR)
        · exact h.1 hx hy hxy hR
    apply hb
    rw [h.2 hh (Set.subset_insert _ _)]
    exact Set.mem_insert _ _
  · rintro ⟨ha,hd⟩
    refine ⟨ha,fun t ht hst => Set.Subset.antisymm hst ?_⟩
    intro b hb
    obtain ⟨a,has,hba⟩ := hd b
    exact (ht.eq hb (hst has) hba) ▸ has

lemma stage_complete {Y Z : Set Bits} (hYZ : Y ⊆ Z) :
    IsCompleteSubposet (Stage.{u} Y) (Stage Z) := by
  classical
  let inc := stage_mono.{u} hYZ
  let cut : PC.{u} → PC.{u} := fun p => mk (base p) ((lab p).filter fun a => a.1 ∈ Y)
  have cutmem (p : PC.{u}) (hp : p ∈ Stage Z) : cut p ∈ Stage Y := by
    refine ⟨hp.1,fun a ha => (Finset.mem_filter.mp ha).2, ?_⟩
    intro y z w n hz hw hn
    exact hp.2.2 y z w n (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hw).1 hn
  have cutle (p : PC.{u}) (hp : p ∈ Stage Y) {r : PC.{u}} (hr : r ≤ p) : cut r ≤ p := by
    exact ⟨hr.1,fun a ha => Finset.mem_filter.mpr ⟨hr.2 ha,hp.2.1 _ ha⟩⟩
  have back (p q : Stage.{u} Y) (hc : CompatibleIn (Stage Z) p.val q.val) :
      CompatibleIn (Stage Y) p.val q.val := by
    obtain ⟨r,hr,hp,hq⟩ := hc
    exact ⟨cut r,cutmem r hr,cutle p p.2 hp,cutle q q.2 hq⟩
  have liftCompat (p : Stage.{u} Z) (q : Stage.{u} Y)
      (hc : CompatibleIn (Stage Y) (cut p.val) q.val) : CompatibleIn (Stage Z) p.val q.val := by
    obtain ⟨r,hr,hp,hq⟩ := hc
    let t : PC.{u} := mk (base r) (lab r ∪ lab p.val)
    refine ⟨t, ?_, ⟨hp.1,Finset.subset_union_right⟩,
      ⟨hq.1,hq.2.trans Finset.subset_union_left⟩⟩
    refine ⟨hr.1, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with ha|ha
      · exact hYZ (hr.2.1 a ha)
      · exact p.2.2.1 a ha
    · intro y z w n hz hw hn s hs
      by_cases hy : y ∈ Y
      · have aux (b : Bits) (hb : (y,b) ∈ lab t) : (y,b) ∈ lab r := by
          rcases Finset.mem_union.mp hb with hh|hh
          · exact hh
          · exact hp.2 (Finset.mem_filter.mpr ⟨hh,hy⟩)
        exact hr.2.2 y z w n (aux z hz) (aux w hw) hn s hs
      · have aux (b : Bits) (hb : (y,b) ∈ lab t) : (y,b) ∈ lab p.val := by
          rcases Finset.mem_union.mp hb with hh|hh
          · exact (hy (hr.2.1 _ hh)).elim
          · exact hh
        exact p.2.2.2 y z w n (aux z hz) (aux w hw) hn s (fun i b hb => hs i b (hp.1 hb))
  have maxSpec (W : Set Bits) (A : Set (Stage.{u} W)) :=
    isMax_iff (R := fun p q : Stage.{u} W => CompatibleIn (Stage W) p.val q.val)
      (fun p => ⟨p.val,p.property,le_rfl,le_rfl⟩)
      (by
        intro a b h
        obtain ⟨r,hr,hp,hq⟩ := h
        exact ⟨r,hr,hq,hp⟩) A
  refine ⟨inc,fun p q h hh => h (back p q hh), ?_⟩
  intro A hA
  have ha := (maxSpec Y A).mp hA
  apply (maxSpec Z _).mpr
  constructor
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hne hh
    exact ha.1 hp hq (fun he => hne (congrArg (Set.inclusion inc) he)) (back p q hh)
  · intro p
    obtain ⟨q,hq,hc⟩ := ha.2 ⟨cut p.val,cutmem p.val p.property⟩
    exact ⟨Set.inclusion inc q,⟨q,hq,rfl⟩,liftCompat p q hc⟩

lemma finite_bound {ι : Type*} (s : Finset ι) (f : ι → ℕ) : ∃ k : ℕ, ∀ i ∈ s, f i < k :=
  ⟨s.sup f + 1,fun _ hi => Nat.lt_succ_of_le (Finset.le_sup hi)⟩

lemma bound_split {ι : Type*} (s : Finset ι) (f : ι → Bits) :
    ∃ k, ∀ a ∈ s, ∀ b ∈ s, ∀ n, Split n (f a) (f b) → n < k := by
  classical
  let d : ι × ι → ℕ := fun ab => if h : ∃ i, f ab.1 i ≠ f ab.2 i then h.choose else 0
  obtain ⟨k,hk⟩ := finite_bound (s ×ˢ s) d
  refine ⟨k,fun a ha b hb n hn => ?_⟩
  have he : ∃ i, f a i ≠ f b i := ⟨n,hn.2⟩
  have hle : n ≤ he.choose := Nat.le_of_not_gt fun h => he.choose_spec (hn.1 _ h)
  have hd := hk (a,b) (Finset.mem_product.mpr ⟨ha,hb⟩)
  simp [d,he] at hd
  exact hle.trans_lt hd

lemma pref_congr {k : ℕ} {a b : Bits} (h : pref k a = pref k b) : agr k a b :=
  fun i hi => congrFun h ⟨i,hi⟩

lemma pref_injOn {s : Finset Bits} : ∃ k, Set.InjOn (pref k) ↑s := by
  classical
  obtain ⟨k,hk⟩ := bound_split s id
  refine ⟨k,fun a ha b hb h => ?_⟩
  by_contra! hn
  have he : ∃ i, a i ≠ b i := by
    by_contra! h'
    exact hn (funext h')
  have hs : Split (Nat.find he) a b :=
    ⟨fun n hn => not_not.mp (Nat.find_min he hn), Nat.find_spec he⟩
  exact hs.2 (pref_congr h _ (hk a ha b hb _ hs))

abbrev Base := {B : Finset (ℕ × Bool) // Funct (↑B)}
abbrev Param := Base × (Σ k : ℕ, Σ m : ℕ, (Fin m → Bool) → Set (Fin k → Bool))

lemma centered_of_countable (Y : Set Bits) (hY : Y.Countable) :
    IsSigmaCentered (Stage.{u} Y) := by
  classical
  choose r hr ht using fun b : Base => rows_cover Y hY b.val (extendBase _ b.2)
  have htail (b : Base) (y : Bits) (hy : y ∈ Y) := row_eventual (ht b hy)
  let T (b : Base) (k m : ℕ) (d : (Fin m → Bool) → Set (Fin k → Bool)) : Set PC.{u} :=
    {p | p ∈ Stage Y ∧ Follows (r b) (base p) ∧
      ∀ y z, (y,z) ∈ lab p → pref k z ∈ d (pref m y) ∧
        (∀ n ≥ k, ¬ Hit (r b) y n) ∧
        ∀ n : Fin k, Hit (r b) y n → ∀ a ∈ d (pref m y), ∀ c ∈ d (pref m y),
          (∀ i : Fin k, i < n → a i = c i) → a n = c n}
  let D : Param → Set PC.{u} := fun ⟨b,k,m,d⟩ => T b k m d
  have : Nonempty Param := ⟨⟨⟨∅,by intro n s t hs; exact (Finset.notMem_empty _ hs).elim⟩,0,0,fun _ => ∅⟩⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat Param
  refine ⟨fun n => D (f n), ?_, ?_⟩
  · apply Subset.antisymm
    · intro p hp
      obtain ⟨n, hn⟩ := mem_iUnion.mp hp
      exact hn.1
    · intro p hp
      let b : Base := ⟨base p,hp.1⟩
      choose K hK using fun a : {a // a ∈ lab p} => htail b a.val.1 (hp.2.1 _ a.2)
      obtain ⟨k,hk⟩ := finite_bound (lab p).attach K
      obtain ⟨m,hm⟩ := pref_injOn (s := (lab p).image Prod.fst)
      let d (a : Fin m → Bool) : Set (Fin k → Bool) :=
        {c | ∃ t ∈ lab p, pref m t.1 = a ∧ pref k t.2 = c}
      obtain ⟨j,hj⟩ := hf ⟨b,k,m,d⟩
      apply mem_iUnion.mpr
      refine ⟨j,?_⟩
      rw [hj]
      change p ∈ T b k m d
      refine ⟨hp,hr b,fun y z hz => ⟨⟨(y,z),hz,rfl,rfl⟩, ?_, ?_⟩⟩
      · intro n hn
        exact hK ⟨(y,z),hz⟩ n ((hk _ (Finset.mem_attach _ _)).le.trans hn)
      · intro n hn a ha c hc hpre
        obtain ⟨x,hx,hxy,rfl⟩ := ha
        obtain ⟨w,hw,hwy,rfl⟩ := hc
        have hy : y ∈ (lab p).image Prod.fst := Finset.mem_image.mpr ⟨(y,z),hz,rfl⟩
        have ex := hm (Finset.mem_image.mpr ⟨x,hx,rfl⟩) hy hxy
        have ew := hm (Finset.mem_image.mpr ⟨w,hw,rfl⟩) hy hwy
        by_contra hne
        have hs : Split n x.2 w.2 := ⟨fun i hi => hpre ⟨i,hi.trans n.2⟩ hi,hne⟩
        have hx' : (y,x.2) ∈ lab p := by rwa [← ex]
        have hw' : (y,w.2) ∈ lab p := by rwa [← ew]
        exact hp.2.2 y x.2 w.2 n hx' hw' hs (r b) (hr b) hn
  · intro j F hF hFC
    rcases hfj : f j with ⟨b,k,m,d⟩
    have hc (p : PC.{u}) (hp : p ∈ F) : p ∈ T b k m d := by
      have hh := hFC hp
      change p ∈ D (f j) at hh
      rwa [hfj] at hh
    let L := hF.toFinset.biUnion lab
    let B₀ := hF.toFinset.biUnion base
    obtain ⟨N,hN⟩ := bound_split L Prod.snd
    let B := B₀ ∪ ((Finset.range ((Finset.range N).sup need)).image fun i => (i,r b i))
    have follows : Follows (r b) ↑B := by
      intro n s hs
      rcases Finset.mem_union.mp hs with hs|hs
      · obtain ⟨p,hp,hq⟩ := Finset.mem_biUnion.mp hs
        exact (hc p (hF.mem_toFinset.mp hp)).2.1 n s hq
      · obtain ⟨i,_,he⟩ := Finset.mem_image.mp hs
        cases he
        rfl
    refine ⟨mk B L, ⟨⟨follows_funct _ _ follows, ?_, ?_⟩, ?_⟩⟩
    · intro a ha
      obtain ⟨p,hp,ha⟩ := Finset.mem_biUnion.mp ha
      exact (hc p (hF.mem_toFinset.mp hp)).1.2.1 a ha
    · intro y z w n hz hw hs s hsbase hh
      have hn := hN (y,z) hz (y,w) hw n hs
      have he : agr (need n) s (r b) := by
        intro i hi
        apply hsbase i
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr ?_,rfl⟩
        exact hi.trans_le (Finset.le_sup (Finset.mem_range.mpr hn))
      have hit := (hit_congr he).mp hh
      obtain ⟨p,hp,hpz⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨q,hq,hqw⟩ := Finset.mem_biUnion.mp hw
      have cz := (hc p (hF.mem_toFinset.mp hp)).2.2 y z hpz
      have cw := (hc q (hF.mem_toFinset.mp hq)).2.2 y w hqw
      by_cases hnk : n < k
      · exact hs.2 (cz.2.2 ⟨n,hnk⟩ hit _ cz.1 _ cw.1 fun i hi => hs.1 i hi)
      · exact cz.2.1 n (Nat.le_of_not_gt hnk) hit
    · intro p hp
      have hf := hF.mem_toFinset.mpr hp
      exact ⟨fun a ha => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,hf,ha⟩),
        fun a ha => Finset.mem_biUnion.mpr ⟨p,hf,ha⟩⟩

lemma nowhere_of_hole (A : Set Bits)
    (h : ∀ k (x : Bits), ∃ l ≥ k, ∃ z : Bits, agr k z x ∧ ∀ y : Bits, agr l y z → y ∉ A) :
    IsNowhereDense A := by
  rw [isNowhereDense_iff_disjoint]
  refine Set.disjoint_left.mpr fun x hx hi => ?_
  obtain ⟨U, ⟨w,k,rfl⟩, hxU, hU⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hi isOpen_interior
  obtain ⟨l, -, z, hz, hzA⟩ := h k x
  have hzU := PiNat.mem_cylinder_iff.mpr fun i hi => (hz i hi).trans (PiNat.mem_cylinder_iff.mp hxU i hi)
  have hzc : z ∈ closure A := interior_subset (hU hzU)
  obtain ⟨y, hy, hyA⟩ := mem_closure_iff.mp hzc _ (PiNat.isOpen_cylinder _ _ _) (PiNat.mem_cylinder_iff.mpr fun _ _ => rfl)
  exact hzA y (PiNat.mem_cylinder_iff.mp hy) hyA

lemma common_code (Y : Set Bits) (C : Set PC.{u})
    (hC : ∀ F : Set PC.{u}, F.Finite → F ⊆ C → (Stage Y ∩ lowerBounds F).Nonempty) :
    ∃ r : Bits, ∀ p ∈ C, ∀ q ∈ C, ∀ y z w n,
      (y,z) ∈ lab p → (y,w) ∈ lab q → Split n z w → ¬ Hit r y n := by
  classical
  let I := C × C × Bits × Bits × Bits × ℕ
  let D : I → Set Bits := fun ⟨p,q,y,z,w,n⟩ =>
    if (y,z) ∈ lab p.val ∧ (y,w) ∈ lab q.val ∧ Split n z w then {r | ¬ Hit r y n} else univ
  have hclosed (i : I) : IsClosed (D i) := by
    rcases i with ⟨p,q,y,z,w,n⟩
    dsimp [D]
    split_ifs
    · exact hit_closed y n
    · exact isClosed_univ
  have hfin (s : Finset I) : (⋂ i ∈ s, D i).Nonempty := by
    let F : Finset PC.{u} := (s.image fun i => i.1.val) ∪ (s.image fun i => i.2.1.val)
    have hf : (↑F : Set PC.{u}) ⊆ C := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp|hp
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
        exact i.1.2
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
        exact i.2.1.2
    obtain ⟨p,hp,hpF⟩ := hC _ F.finite_toSet hf
    obtain ⟨r,hr⟩ := extendBase _ hp.1
    refine ⟨r,mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_⟩
    rcases i with ⟨a,b,y,z,w,n⟩
    dsimp [D]
    split_ifs with hh
    · have ha : a.val ∈ F := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hi,rfl⟩)
      have hb : b.val ∈ F := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hi,rfl⟩)
      exact hp.2.2 y z w n ((hpF ha).2 hh.1) ((hpF hb).2 hh.2.1) hh.2.2 r hr
    · trivial
  obtain ⟨r,hr⟩ := CompactSpace.iInter_nonempty hclosed hfin
  refine ⟨r,fun p hp q hq y z w n hz hw hs => ?_⟩
  have hh := mem_iInter.mp hr (⟨⟨p,hp⟩,⟨q,hq⟩,y,z,w,n⟩ : I)
  simpa [D,hz,hw,hs] using hh

lemma not_centered (Y : Set Bits) (hu : ¬ Y.Countable) :
    ¬ IsSigmaCentered (Stage.{u} Y) := by
  classical
  rintro ⟨C,hC,hcent⟩
  choose r hr using fun j => common_code Y (C j) (hcent j)
  have hsmall : (⋃ j, Set.range (row (r j))).Countable :=
    Set.countable_iUnion fun _ => Set.countable_range _
  obtain ⟨y,hy,hybad⟩ : ∃ y ∈ Y, y ∉ ⋃ j, Set.range (row (r j)) := by
    by_contra! h
    exact hu (hsmall.mono h)
  let A (j : ℕ) : Set Bits := {z | mk (∅ : Finset (ℕ × Bool)) {(y,z)} ∈ C j}
  have hall : (⋃ j, A j) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    have hh : mk ∅ {(y,z)} ∈ Stage Y := by
      refine ⟨?_, ?_, ?_⟩
      · intro n s t h
        exact (Finset.notMem_empty _ h).elim
      · intro a ha
        have e : a = (y,z) := Finset.mem_singleton.mp ha
        simpa [e] using hy
      · intro a b c n hab hac hs
        have e : b = c := (congrArg Prod.snd ((Finset.mem_singleton.mp hab).trans (Finset.mem_singleton.mp hac).symm))
        exact (hs.2 (congrFun e n)).elim
    rw [← hC] at hh
    obtain ⟨j,hj⟩ := mem_iUnion.mp hh
    exact mem_iUnion.mpr ⟨j,hj⟩
  have hn (j : ℕ) : IsNowhereDense (A j) := by
    apply nowhere_of_hole
    intro k x
    obtain ⟨n,hn,hh⟩ := row_infinitely (r j) y (fun h => hybad (mem_iUnion.mpr ⟨j,h⟩)) k
    by_cases he : ∃ z ∈ A j, agr n z x
    · obtain ⟨z,hz,hzx⟩ := he
      let w := Function.update z n (!(z n))
      have hwo : ∀ i < n, w i = z i := by
        intro i hi
        simp [w,Function.update_of_ne (ne_of_lt hi)]
      refine ⟨n+1,by omega,w,fun i hi => (hwo i (hi.trans_le hn)).trans (hzx i (hi.trans_le hn)), ?_⟩
      intro b hb hbA
      have hs : Split n z b := by
        refine ⟨fun i hi => ((hb i (by omega)).trans (hwo i hi)).symm, ?_⟩
        rw [hb n (by omega)]
        simp [w]
      exact hr j _ hz _ hbA y z b n (Finset.mem_singleton_self _) (Finset.mem_singleton_self _) hs hh
    · exact ⟨n,hn,x,fun _ _ => rfl,fun z hz hza => he ⟨z,hza,hz⟩⟩
  apply not_isMeagre_of_isOpen isOpen_univ (Set.univ_nonempty : (Set.univ : Set Bits).Nonempty)
  rw [← hall]
  exact isMeagre_iUnion fun j => (hn j).isMeagre

lemma bits_card : Cardinal.mk Bits = continuum := by
  simp [Bits]

lemma index_embedding : Nonempty (Set.Iio (omega.{v} 1) ↪ Bits) := by
  have hh : Nonempty ((omega.{v} 1).ToType ↪ Bits) := by
    rw [← Cardinal.lift_mk_le, Cardinal.mk_toType, Ordinal.card_omega, bits_card]
    simpa using (Cardinal.aleph_one_le_continuum : aleph 1 ≤ continuum.{v})
  obtain ⟨e⟩ := hh
  exact ⟨Ordinal.ToType.mk.toEquiv.toEmbedding.trans e⟩

lemma index_count (a : Set.Iio (omega.{v} 1)) : Countable (Set.Iio a.val) := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal]
  have hi : a.val.card < aleph 1 := by
    rw [← Ordinal.card_omega]
    exact (Ordinal.isInitial_omega _).card_lt_card.mpr a.2
  have hs : Order.succ (aleph0 : Cardinal.{v}) = aleph 1 := by
    rw [← Cardinal.aleph_zero, Cardinal.succ_aleph, zero_add]
  have hh : a.val.card ≤ aleph0 := Order.lt_succ_iff.mp (hs ▸ hi)
  simpa using (Cardinal.lift_le.mpr hh : Cardinal.lift.{v+1,v} a.val.card ≤ Cardinal.lift.{v+1,v} aleph0)

lemma index_uncount : ¬ Countable (Set.Iio (omega.{v} 1)) := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal, Ordinal.card_omega]
  simp

def below {δ : Ordinal} (e : Set.Iio δ → Bits) (a : Set.Iio δ) : Set Bits := e '' Set.Iio a

lemma below_count (e : Set.Iio (omega.{v} 1) → Bits) (a : Set.Iio (omega.{v} 1)) :
    (below e a).Countable := by
  have := index_count a
  have hc : (Set.Iio a).Countable := by
    apply Function.Injective.countable (f := fun b : Set.Iio a => (⟨b.val.val,b.2⟩ : Set.Iio a.val))
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun b : Set.Iio a.val => b.val) h
  exact hc.image e

lemma stage_union {δ : Ordinal} (e : Set.Iio δ → Bits)
    (a : Set.Iio δ) (ha : Order.IsSuccLimit a.val) :
    Stage.{u} (below e a) = ⋃ b : {b : Set.Iio δ // b < a}, Stage (below e b.val) := by
  classical
  ext p
  constructor
  · intro hp
    have hh (z : {z // z ∈ lab p}) : ∃ i : Set.Iio δ, i < a ∧ e i = z.val.1 := hp.2.1 _ z.2
    choose i hia hie using hh
    let b₀ : Ordinal := (lab p).attach.sup fun z => (i z).val
    have hb₀ : b₀ < a.val := by
      exact (Finset.sup_lt_iff ha.bot_lt).mpr fun j _ => hia j
    let b : Set.Iio δ := ⟨Order.succ b₀, (ha.succ_lt hb₀).trans a.2⟩
    refine mem_iUnion.mpr ⟨⟨b,ha.succ_lt hb₀⟩,hp.1,(fun z hz => ?_),hp.2.2⟩
    have he : (i ⟨z,hz⟩).val ≤ b₀ :=
      Finset.le_sup (f := fun t => (i t).val) (Finset.mem_attach _ ⟨z,hz⟩)
    exact ⟨i ⟨z,hz⟩,Order.lt_succ_of_le he,hie _⟩
  · intro hp
    obtain ⟨b,hb⟩ := mem_iUnion.mp hp
    exact stage_mono (Set.image_mono (Set.Iio_subset_Iio b.2.le)) hb

lemma stage_all {δ : Ordinal} (e : Set.Iio δ → Bits)
    (ha : Order.IsSuccLimit δ) :
    Stage.{u} (Set.range e) = ⋃ b : Set.Iio δ, Stage (below e b) := by
  classical
  ext p
  constructor
  · intro hp
    have hh (z : {z // z ∈ lab p}) : ∃ i : Set.Iio δ, e i = z.val.1 := hp.2.1 _ z.2
    choose i hie using hh
    let b₀ : Ordinal := (lab p).attach.sup fun z => (i z).val
    have hb₀ : b₀ < δ := by
      exact (Finset.sup_lt_iff ha.bot_lt).mpr fun j _ => (i j).2
    let b : Set.Iio δ := ⟨Order.succ b₀, ha.succ_lt hb₀⟩
    refine mem_iUnion.mpr ⟨b,hp.1,(fun z hz => ?_),hp.2.2⟩
    have he : (i ⟨z,hz⟩).val ≤ b₀ :=
      Finset.le_sup (f := fun t => (i t).val) (Finset.mem_attach _ ⟨z,hz⟩)
    exact ⟨i ⟨z,hz⟩,Order.lt_succ_of_le he,hie _⟩
  · intro hp
    obtain ⟨b,hb⟩ := mem_iUnion.mp hp
    exact stage_mono (Set.image_subset_range _ _) hb

lemma counter : ¬ UnionIsSigmaCenteredAt (X := PC.{u}) (omega.{v} 1) := by
  intro h
  obtain ⟨e⟩ := index_embedding.{v}
  have hu : ¬ (Set.range e).Countable := by
    intro hh
    have : Countable (Set.range e) := hh
    exact index_uncount.{v} (Function.Injective.countable
      (f := fun a => (⟨e a,⟨a,rfl⟩⟩ : Set.range e)) (fun _ _ he => e.injective (congrArg Subtype.val he)))
  have hS := h (fun a => Stage.{u} (below e a))
    (fun a => centered_of_countable _ (below_count e a))
    (fun a b hab => stage_complete (Set.image_mono (Set.Iio_subset_Iio hab.le)))
    (fun a ha => stage_union e a ha)
  rw [← stage_all e (Cardinal.isSuccLimit_omega 1)] at hS
  exact not_centered _ hu hS

end OMA.C294

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294676.main) := by
  intro h
  exact OMA.C294.counter (@h OMA.C294.PC inferInstance).2