import OMAStatements.S_mo_168099

-- Monotone embedding of a complete binary tree in a hypercube.
-- Credit: @dywsy21
-- The reserved-coordinate construction is based on @mahdip72's notes and
-- the written argument in PR #260662. The two terminal choices, estimates,
-- finite tree witnesses and kernel verification below implement a variant.
-- uses note #2396278
-- uses note #2397058

-- Write q for the dimension minus the depth. For fixed q we need only one
-- tree at the greatest admissible depth. Descending to a child frees at least
-- one coordinate. The leaf-count ratio decreases by Pascal's identity.

namespace TreeBounds

open Finset OMA.S_mo_168099

lemma drop_level {d n : ℕ} (h : AdmitsMonotoneEmbedding (d+1) (n+1)) :
    AdmitsMonotoneEmbedding d n := by
  obtain ⟨f, hm⟩ := h
  let g : TreeVertex d → Finset (Fin (n+1)) := fun u =>
    f ⟨false :: u.1, by simpa using u.2⟩
  have hinc : ∀ u : TreeVertex d, ∀ b, ∀ hu : u.1.length < d,
      g u ⊂ g ⟨u.1 ++ [b], by simp; omega⟩ := by
    intro u b hu
    exact hm ⟨false :: u.1, by simpa using u.2⟩ b (by simpa using hu)
  have hx : (g ⟨[], by simp⟩).Nonempty := by
    have hi := hm ⟨[], by simp⟩ false (by simp)
    exact card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (card_lt_card hi))
  obtain ⟨x,hx⟩ := hx
  have mem : ∀ u : TreeVertex d, x ∈ g u := by
    rintro ⟨u,hu⟩
    induction u using List.reverseRecOn with
    | nil => exact hx
    | append_singleton w b ih =>
      have hw : w.length < d := by simpa using hu
      exact (hinc ⟨w,hw.le⟩ b hw).1 (ih hw.le)
  let G : TreeVertex d → Finset (Fin n) := fun u => univ.filter fun i => x.succAbove i ∈ g u
  have mG (u : TreeVertex d) (i : Fin n) : i ∈ G u ↔ x.succAbove i ∈ g u := by simp [G]
  have refl (u v : TreeVertex d) (hh : G u ⊆ G v) : g u ⊆ g v := by
    intro y hy
    by_cases he : y = x
    · exact he.symm ▸ mem v
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq he
    exact (mG v i).mp (hh ((mG u i).mpr hy))
  have inj : Function.Injective G := by
    intro u v h
    have he : g u = g v := Subset.antisymm (refl u v h.le) (refl v u h.ge)
    exact Subtype.ext (List.cons.inj (congrArg Subtype.val (f.injective he))).2
  refine ⟨⟨G,inj⟩, ?_⟩
  intro u b hu
  have hh := hinc u b hu
  exact ⟨fun {i} hi => (mG _ i).mpr (hh.1 ((mG u i).mp hi)), fun h => hh.2 (refl _ _ h)⟩

lemma subtree {d D q : ℕ} (hd : d ≤ D) (h : AdmitsMonotoneEmbedding D (D+q)) :
    AdmitsMonotoneEmbedding d (d+q) := by
  induction D, hd using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    rw [Nat.succ_add] at h
    exact ih (drop_level h)

def tail (d n : ℕ) : ℕ := ∑ i ∈ Icc d n, n.choose i

lemma tail_step (n d : ℕ) : tail (d+1) (n+1) = tail d n + tail (d+1) n := by
  unfold tail
  have he : Icc (d+1) (n+1) = (Icc d n).image (· + 1) := by
    ext i
    simp only [mem_Icc, mem_image]
    constructor
    · intro h
      exact ⟨i-1,by omega,by omega⟩
    · rintro ⟨k,hk,rfl⟩
      omega
  rw [he, sum_image (by intro i _ j _ h; exact Nat.succ.inj h)]
  simp only [Nat.choose_succ_succ', sum_add_distrib]
  congr 1
  rw [← sum_image (f := fun i => n.choose i) (by intro i _ j _ h; exact Nat.succ.inj h : Set.InjOn (·+1) (↑(Icc d n) : Set ℕ)), ← he]
  by_cases hd : d ≤ n
  · have he' : Icc (d+1) (n+1) = insert (n+1) (Icc (d+1) n) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [he', sum_insert (by simp), Nat.choose_succ_self, zero_add]
  · rw [Icc_eq_empty_of_lt (by omega : n+1 < d+1), Icc_eq_empty_of_lt (by omega : n < d+1)]

lemma tail_le (n d : ℕ) : tail (d+1) (n+1) ≤ 2 * tail d n := by
  rw [tail_step, two_mul]
  exact Nat.add_le_add_left (sum_le_sum_of_subset (Icc_subset_Icc (by omega) le_rfl)) _

lemma leaf_bound (q D d : ℕ) (hq : 1 ≤ q)
    (h : SatisfiesLeafCount d (d+q-1)) (hf : tail (D+1) (D+q) < 2^(D+1)) :
    d ≤ D := by
  by_contra! he
  have hfail : ∀ i, D+1 ≤ i → tail i (i+q-1) < 2^i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => simpa only [show D+1+q-1 = D+q by omega] using hf
    | succ i _ ih =>
      rw [show i.succ+q-1 = i+q-1+1 by omega, pow_succ]
      exact (tail_le _ _).trans_lt (by omega)
  exact (hfail d he).not_ge h

def segment (n d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, c => c + segment n (d+1) k (c * (n-d) / (d+1))

lemma segment_eq (n d k : ℕ) : segment n d k (n.choose d) =
    ∑ j ∈ range k, n.choose (d+j) := by
  induction k generalizing d with
  | zero => simp [segment]
  | succ k ih =>
    rw [segment, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega), ih, sum_range_succ']
    simp only [Nat.add_zero, add_comm (n.choose d), Nat.add_right_comm d 1, Nat.add_assoc]

lemma segment_tail (n d : ℕ) (h : d ≤ n) : segment n d (n-d+1) (n.choose d) = tail d n := by
  rw [segment_eq, tail]
  have he : Icc d n = (range (n-d+1)).image (fun i => d+i) := by
    ext i
    simp only [mem_Icc, mem_image, mem_range]
    constructor
    · intro hi
      exact ⟨i-d, by omega, by omega⟩
    · rintro ⟨j,hj,rfl⟩
      omega
  rw [he, sum_image (by intro i _ j _ hh; exact Nat.add_left_cancel hh)]

def pass (q D : ℕ) : Bool :=
  decide (segment (D+q) (D+1) q ((D+q).factorial / ((D+1).factorial * (q-1).factorial)) < 2^(D+1))

lemma of_pass (q D d : ℕ) (hq : 1 ≤ q) (hh : pass q D)
    (h : SatisfiesLeafCount d (d+q-1)) : d ≤ D := by
  apply leaf_bound q D d hq h
  unfold pass at hh
  have he := segment_tail (D+q) (D+1) (by omega)
  rw [Nat.choose_eq_factorial_div_factorial (by omega), show D+q-(D+1) = q-1 by omega,
    Nat.sub_add_cancel hq] at he
  rw [← he]
  exact of_decide_eq_true hh

lemma least (d : ℕ) : ∃ n, IsLeast {m | SatisfiesLeafCount d m} n := by
  classical
  have hx : ∃ n, SatisfiesLeafCount d n := by
    let k := d+2^d
    refine ⟨k+1, ?_⟩
    have hh : k ∈ Icc d (k+1) := mem_Icc.mpr ⟨Nat.le_add_right _ _, Nat.le_succ _⟩
    exact le_trans (by rw [Nat.choose_succ_self_right]; dsimp [k]; omega)
      (single_le_sum (f := fun i => (k+1).choose i) (fun _ _ => Nat.zero_le _) hh)
  exact ⟨Nat.find hx,Nat.find_spec hx,fun _ h => Nat.find_min' hx h⟩

lemma enough (h : ∀ d q : ℕ, 1 ≤ q → SatisfiesLeafCount d (d+q-1) →
    AdmitsMonotoneEmbedding d (d+q)) : ∀ d : ℕ, ∃ n : ℕ,
    IsLeast {m | SatisfiesLeafCount d m} n ∧ AdmitsMonotoneEmbedding d (n+1) := by
  intro d
  obtain ⟨n,hn⟩ := least d
  have hh : SatisfiesLeafCount d n := hn.1
  have hd : d ≤ n := by
    by_contra! he
    rw [SatisfiesLeafCount, Icc_eq_empty_of_lt he, sum_empty] at hh
    exact (by positivity : 0 < (2:ℕ)^d).not_ge hh
  refine ⟨n,hn,?_⟩
  have he := h d (n+1-d) (by omega) (by rwa [show d+(n+1-d)-1 = n by omega])
  rwa [show d+(n+1-d) = n+1 by omega] at he

end TreeBounds

-- Construct an ordinary tree in the complement of a forbidden family.
-- A reserved call first builds one branch while keeping a coordinate x
-- available. It then attaches the other branch through x, forbidding every
-- label of the completed branch. The test functions bound the total charge
-- of a tree for any nonnegative cost that depends only on cardinality.

namespace Spine

open Finset OMA.S_mo_168099

abbrev Test := ℕ → ℚ
def Pos (t : Test) := ∀ k, 0 ≤ t k
def sh (t : Test) : Test := fun k => t (k+1)
def mulRank (t : Test) : Test := fun k => k * t k

variable {α : Type} {q d r : ℕ}
abbrev Fam (α : Type) := Finset (Finset α)

variable {s : Finset α} {A B L R : Fam α} {x y : α}

structure Tree (s : Finset α) (r : ℕ) (A : Fam α) : Prop where
  fits : ∀ U ∈ A, U ⊆ s
  labels : ∃ f : List Bool → Finset α, (∀ u, u.length ≤ r → f u ∈ A) ∧
    (∀ u v, u.length ≤ r → v.length ≤ r → f u = f v → u = v) ∧
    (∀ u b, u.length < r → f u ⊂ f (u ++ [b]))

lemma Tree.single (U : Finset α) (hu : U ⊆ s) : Tree s 0 {U} := by
  refine ⟨by simpa, fun _ => U, by simp, ?_, by simp⟩
  intro u v h1 h2 _
  exact (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h1)).trans
    (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h2)).symm

def byRank (w : Test) (U : Finset α) := w U.card

def total (B : Fam α) (t : Finset α → ℚ) : ℚ := ∑ U ∈ B, t U

lemma total_mem {t : Finset α → ℚ} {U : Finset α}
    (ht : ∀ T, 0 ≤ t T) (h : U ∈ B) : t U ≤ total B t :=
  single_le_sum (f := t) (fun T _ => ht T) h

lemma Pos.rank {t : Test} (hp : Pos t) (U : Finset α) : 0 ≤ byRank t U := hp _

lemma jump_nonempty {J : ℕ} {U : Finset α} (h : U.card ∈ Icc 1 J) : U ≠ ∅ :=
  nonempty_iff_ne_empty.mp (card_pos.mp (mem_Icc.mp h).1)

variable [DecidableEq α]

def fork (L R : Fam α) := insert (∅ : Finset α) (L ∪ R)

lemma Tree.forked (hl : Tree s r L) (hr : Tree s r R)
    (hl0 : ∅ ∉ L) (hr0 : ∅ ∉ R) (hdis : Disjoint L R) :
    Tree s (r+1) (fork L R) := by
  obtain ⟨f, hf, fi, fm⟩ := hl.labels
  obtain ⟨g, hg, gi, gm⟩ := hr.labels
  let h : List Bool → Finset α := fun
    | [] => ∅
    | false :: u => f u
    | true :: u => g u
  have f0 (u : List Bool) (hu : u.length ≤ r) : f u ≠ ∅ :=
    fun e => hl0 (e ▸ hf u hu)
  have g0 (u : List Bool) (hu : u.length ≤ r) : g u ≠ ∅ :=
    fun e => hr0 (e ▸ hg u hu)
  have fg (u v : List Bool) (hu : u.length ≤ r) (hv : v.length ≤ r) : f u ≠ g v :=
    fun e => disjoint_left.mp hdis (hf u hu) (e.symm ▸ hg v hv)
  refine ⟨?_, h, ?_, ?_, ?_⟩
  · intro U hU
    simp only [fork, mem_insert, mem_union] at hU
    rcases hU with rfl | hU | hU
    · exact empty_subset _
    · exact hl.fits _ hU
    · exact hr.fits _ hU
  · rintro (_ | ⟨b,u⟩) hu
    · exact mem_insert_self _ _
    have hu' : u.length ≤ r := by simpa using hu
    cases b
    · exact mem_insert_of_mem (mem_union_left _ (hf u hu'))
    · exact mem_insert_of_mem (mem_union_right _ (hg u hu'))
  · rintro (_ | ⟨b,u⟩) (_ | ⟨c,v⟩) hu hv he
    · rfl
    · have hv' : v.length ≤ r := by simpa using hv
      cases c
      · exact (f0 v hv' he.symm).elim
      · exact (g0 v hv' he.symm).elim
    · have hu' : u.length ≤ r := by simpa using hu
      cases b
      · exact (f0 u hu' he).elim
      · exact (g0 u hu' he).elim
    · have hu' : u.length ≤ r := by simpa using hu
      have hv' : v.length ≤ r := by simpa using hv
      cases b <;> cases c
      · exact congrArg (List.cons false) (fi u v hu' hv' he)
      · exact (fg u v hu' hv' he).elim
      · exact (fg v u hv' hu' he.symm).elim
      · exact congrArg (List.cons true) (gi u v hu' hv' he)
  · rintro (_ | ⟨b,u⟩) c hu
    · cases c
      · exact Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _, (f0 [] (Nat.zero_le _)).symm⟩
      · exact Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _, (g0 [] (Nat.zero_le _)).symm⟩
    · have hu' : u.length < r := by simpa using hu
      cases b
      · exact fm u c hu'
      · exact gm u c hu'

def up (x : α) (A : Fam α) : Fam α := A.image (insert x)


lemma up_mem {U : Finset α} (h : U ∈ up x A) : x ∈ U := by
  obtain ⟨V, _, rfl⟩ := mem_image.mp h
  exact mem_insert_self _ _

lemma up_ne : ∅ ∉ up x A := fun h => notMem_empty x (up_mem h)

lemma Tree.absent (ha : Tree (s.erase x) r A) {U : Finset α} (h : U ∈ A) : x ∉ U :=
  fun hx => notMem_erase _ _ (ha.fits _ h hx)

lemma Tree.up_inj (ha : Tree (s.erase x) r A) :
    Set.InjOn (insert x : Finset α → Finset α) ↑A := by
  intro U hU V hV e
  have hh := congrArg (fun T : Finset α => T.erase x) e
  simpa only [erase_insert (ha.absent hU), erase_insert (ha.absent hV)] using hh

lemma Tree.upped (ha : Tree (s.erase x) r A) (hx : x ∈ s) :
    Tree s r (up x A) := by
  obtain ⟨f,hf,fi,fm⟩ := ha.labels
  refine ⟨?_, fun u => insert x (f u), ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨V, hv, rfl⟩ := mem_image.mp hU
    exact insert_subset hx ((ha.fits _ hv).trans (erase_subset _ _))
  · intro u hu
    exact mem_image_of_mem _ (hf u hu)
  · intro u v hu hv he
    exact fi u v hu hv (ha.up_inj (hf u hu) (hf v hv) he)
  · intro u b hu
    have h := Finset.ssubset_iff_subset_ne.mp (fm u b hu)
    exact Finset.ssubset_iff_subset_ne.mpr ⟨insert_subset_insert _ h.1,
      fun e => h.2 (ha.up_inj (hf u hu.le) (hf _ (by simpa using hu)) e)⟩

lemma Tree.embed {n : ℕ} {F : Fam (Fin n)} (h : Tree univ r F) :
    AdmitsMonotoneEmbedding r n := by
  obtain ⟨f,_,fi,fm⟩ := h.labels
  exact ⟨⟨fun u => f u.val, fun u v e => Subtype.ext (fi _ _ u.property v.property e)⟩,
      fun u b hu => fm _ b hu⟩

def subFam (x : α) (B : Fam α) : Fam α :=
  (B.filter (x ∈ ·)).image (fun U => U.erase x)

def byHit (x : α) (w : Test) (U : Finset α) := if x ∈ U then w U.card else 0

def charge (x : α) (w v : Test) (U : Finset α) :=
  if x ∈ U then w (U.card - 1) else v U.card

def probe (x : α) (t : Finset α → ℚ) (U : Finset α) :=
  if x ∈ U then t (U.erase x) else 0

lemma total_project (x : α) (B : Fam α) (t : Finset α → ℚ) :
    total (subFam x B) t = total B (probe x t) := by
  unfold total subFam probe
  rw [sum_image, sum_filter]
  intro U hU V hV e
  have h1 := (mem_filter.mp hU).2
  have h2 := (mem_filter.mp hV).2
  simpa only [insert_erase h1, insert_erase h2] using
    congrArg (insert x : Finset α → Finset α) e

lemma total_subFam (x : α) (B : Fam α) (w : Test) :
    total (subFam x B) (byRank w) = total B (charge x w 0) := by
  rw [total_project]
  apply sum_congr rfl
  intro U _
  by_cases hx : x ∈ U <;> simp [probe, byRank, charge, hx, card_erase_of_mem]

lemma subFam_avoid (ha : Tree (s.erase x) r A) (h : Disjoint A (subFam x B)) : Disjoint (up x A) B := by
  rw [disjoint_left] at h ⊢
  intro U hU hB
  obtain ⟨V,hV,hVU⟩ := mem_image.mp hU
  exact h hV (mem_image.mpr ⟨U, mem_filter.mpr ⟨hB, up_mem hU⟩, by
    rw [← hVU, erase_insert (ha.absent hV)]⟩)

lemma total_add (B L : Fam α) (t : Finset α → ℚ) (ht : ∀ U, 0 ≤ t U) :
    total (B ∪ L) t ≤ total B t + total L t := by
  unfold total
  exact le_trans (le_add_of_nonneg_right (sum_nonneg (s := B ∩ L)
    (f := t) (fun i _ => ht i))) sum_union_inter.le

lemma total_fork (hl0 : ∅ ∉ L) (hr0 : ∅ ∉ R) (hdis : Disjoint L R)
    (t : Finset α → ℚ) :
    total (fork L R) t = t ∅ + total L t + total R t := by
  unfold total fork
  rw [sum_insert (by simp [hl0,hr0]), sum_union hdis, add_assoc]

lemma total_up (ha : Tree (s.erase x) r A) (t : Test) :
    total (up x A) (byRank t) = total A (byRank (sh t)) := by
  unfold total up
  rw [sum_image ha.up_inj]
  exact sum_congr rfl fun U hU => by
    simp only [byRank, sh, card_insert_of_notMem (ha.absent hU)]

lemma total_up_hit (ha : Tree (s.erase x) r A) (t : Test) :
    total (up x A) (byHit x t) = total A (byRank (sh t)) := by
  rw [← total_up ha t]
  exact sum_congr rfl fun U hU => if_pos (up_mem hU)

lemma total_up_other (ha : Tree (s.erase y) r A) (hxy : x ≠ y) (t : Test) :
    total (up y A) (byHit x t) = total A (byHit x (sh t)) := by
  unfold total up
  rw [sum_image ha.up_inj]
  exact sum_congr rfl fun U hU => by
    simp [byHit, sh, hxy, card_insert_of_notMem (ha.absent hU)]

lemma Pos.shift {t : Test} (hp : Pos t) : Pos (sh t) := fun k => hp (k+1)

lemma Pos.times {t : Test} (hp : Pos t) : Pos (mulRank t) :=
  fun k => mul_nonneg (Nat.cast_nonneg _) (hp k)

lemma Pos.ch {w v : Test} (hp : Pos w) (hv : Pos v) (x : α) (U : Finset α) :
    0 ≤ charge x w v U := by
  unfold charge
  split
  · exact hp _
  · exact hv _

lemma Pos.zero : Pos 0 := fun _ => le_rfl

lemma sum_contrib {s S : Finset α} {f : α → ℚ} {b : ℚ} (hb : 0 ≤ b)
    (h : ∀ y ∈ s, f y ≤ if y ∈ S then b else 0) :
    ∑ y ∈ s, f y ≤ (S.card : ℚ) * b := by
  apply (sum_le_sum h).trans
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
    (fun _ he => (mem_filter.mp he).2))) hb

lemma sum_one {w : Test} (hp : Pos w) (s U : Finset α) :
    ∑ y ∈ s, charge y w 0 U ≤ U.card * w (U.card-1) :=
  sum_contrib (hp _) fun _ _ => le_rfl

lemma sum_others {w : Test} (hp : Pos w) (ha : Tree (s.erase x) r A) :
    ∑ y ∈ s.erase x, total (up x A) (charge y w 0) ≤ total A (byRank (mulRank w)) := by
  unfold total up
  rw [sum_comm, sum_image ha.up_inj]
  apply sum_le_sum
  intro U hU
  apply sum_contrib (hp _)
  intro y hy
  have hne := (mem_erase.mp hy).1
  simp [charge, hne, card_insert_of_notMem (ha.absent hU)]

def Ordinary (α : Type) [DecidableEq α] (q r : ℕ) (w : Test) (c : Test → ℚ) : Prop :=
  ∀ (s : Finset α), s.card = q + r → ∀ (B : Fam α), total B (byRank w) < w 0 →
    ∃ A, Tree s r A ∧ Disjoint A B ∧ ∀ t, Pos t → total A (byRank t) ≤ c t

def Reserved (α : Type) [DecidableEq α] (q r : ℕ) (w v : Test) (a : ℚ)
    (dd ee : Test → ℚ) : Prop :=
  ∀ (s : Finset α), s.card = q + r → ∀ x ∈ s, ∀ (B : Fam α),
    total B (charge x w v) < a →
    ∃ A, Tree s r A ∧ Disjoint A B ∧ ∀ t, Pos t →
      total A (byHit x t) ≤ dd t ∧ total A (byRank t) ≤ ee t

-- A reserved call at height one may use a nonempty root, which
-- decouples the threshold from the cost assigned to the empty set.
def threshold (v : ℕ → Test) (a : ℚ) (r : ℕ) : ℚ :=
  if r = 1 then a else v r 0

-- Weights are per forbidden label. C measures all labels of an ordinary
-- tree. D and E measure, respectively, labels containing the reserved
-- coordinate and all labels of a reserved tree.
-- W gives the ordinary test, V the extra test for sets missing the
-- reserved coordinate. The entry at zero is the threshold. C bounds all
-- labels of an ordinary tree. D and E bound respectively the labels meeting
-- the reserved coordinate and all labels of the reserved tree.
structure Routes {ι : Type} (q d : ℕ) (W : ℕ → Test) (V : ι → ℕ → Test)
    (on : ℕ → Bool) (request : ℕ → ι) (a : ι → ℚ)
    (C : ℕ → Test → ℚ) (D E : ι → ℕ → Test → ℚ) : Prop where
  hq : 1 ≤ q
  wp : ∀ r, r ≤ d → Pos (W r)
  vp : ∀ z r, r ≤ d → Pos (V z r)
  top : 0 < W d 0
  head : ∀ r, r < d →
    ((q + r : ℕ) + 1 : ℚ) * W (r+1) 0 + C r (mulRank (W r)) ≤
      (q + r : ℕ) * W r 0 + (if on (r+1) then V (request (r+1)) (r+1) 0 else 0)
  step : ∀ r, r < d → ∀ k : ℕ,
    ((k : ℚ) + 1) * W r k + (if on (r+1) then V (request (r+1)) (r+1) (k+1) else 0) ≤
      ((q + r : ℕ) + 1 : ℚ) * W (r+1) (k+1)
  start : ∀ z, 1 ≤ d → ∀ (α : Type) [DecidableEq α],
      Reserved α q 1 (W 0) (V z 1) (a z) (D z 1) (E z 1)
  request1 : on 1 = true → V (request 1) 1 0 ≤ a (request 1)
  decrease : ∀ z r, 1 ≤ r → r < d → V z (r+1) 0 ≤ threshold (V z) (a z) r
  along : ∀ z r, 1 ≤ r → r < d → ∀ k : ℕ,
    ((k : ℚ) + 1) * V z r k ≤ (q + r : ℕ) * V z (r+1) (k+1)
  join : ∀ z r, 1 ≤ r → r < d → 0 < V z (r+1) 0 →
    V z (r+1) 0 + D z r (W r) ≤ W r 0
  base : ∀ t, Pos t → t 0 ≤ C 0 t
  pair : ∀ r, r < d → ∀ t, Pos t →
    t 0 + C r (sh t) + C r (sh t) ≤ C (r+1) t
  nextD : ∀ z r, 1 ≤ r → r < d → ∀ t, Pos t →
    D z r (sh t) + C r (sh t) ≤ D z (r+1) t
  nextE : ∀ z r, 1 ≤ r → r < d → ∀ t, Pos t →
    t 0 + E z r (sh t) + C r (sh t) ≤ E z (r+1) t
  allow : ∀ r, r < d → on (r+1) = true → ∀ t, Pos t →
    E (request (r+1)) (r+1) t ≤ C (r+1) t

variable {ι : Type} {W : ℕ → Test} {V : ι → ℕ → Test} {on : ℕ → Bool}
    {request : ℕ → ι} {a : ι → ℚ} {C : ℕ → Test → ℚ} {D E : ι → ℕ → Test → ℚ}

lemma Routes.step' (h : Routes q d W V on request a C D E) (hr : r < d) (m : ℕ) :
    (m : ℚ) * W r (m-1) ≤ (q + (r+1) : ℕ) * W (r+1) m := by
  cases m with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (h.wp _ hr _)
  | succ k =>
    have hp : 0 ≤ (if on (r+1) then V (request (r+1)) (r+1) (k+1) else 0) := by
      split
      · exact h.vp (request (r+1)) _ hr _
      · exact le_rfl
    simpa only [Nat.add_assoc, Nat.cast_succ, Nat.add_sub_cancel, Nat.succ_eq_add_one,
      Nat.cast_add, Nat.cast_one, add_assoc] using
      (le_add_of_nonneg_right hp).trans (h.step r hr k)

lemma Routes.along' (h : Routes q d W V on request a C D E) (z : ι) (hr1 : 1 ≤ r) (hr : r < d) (m : ℕ) :
    (m : ℚ) * V z r (m-1) ≤ (q + r : ℕ) * V z (r+1) m := by
  cases m with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (h.vp z _ hr _)
  | succ k => simpa only [Nat.cast_succ, Nat.succ_sub_one] using h.along z r hr1 hr k

-- Average over possible first steps other than the reserved coordinate.
lemma Routes.mean_res (h : Routes q d W V on request a C D E) (z : ι) (hr1 : 1 ≤ r) (hr : r < d)
    (s U : Finset α) (x : α) :
    ∑ y ∈ s.erase x, probe y (charge x (W (r-1)) (V z r)) U ≤
      (q + r : ℕ) * charge x (W r) (V z (r+1)) U := by
  by_cases hx : x ∈ U
  · have hh := h.step' (r := r-1) (by omega) (U.erase x).card
    rw [Nat.sub_add_cancel hr1] at hh
    refine le_trans ?_ (hh.trans (by rw [card_erase_of_mem hx, charge, if_pos hx]))
    apply sum_contrib (h.wp _ (by omega) _)
    intro y hy
    have hxy := (mem_erase.mp hy).1.symm
    by_cases hyU : y ∈ U
    · simp [probe, charge, hyU, hx, hxy, hxy.symm, card_erase_of_mem]
    · simp [probe, hyU]
  · rw [charge, if_neg hx]
    refine le_trans ?_ (h.along' z hr1 hr U.card)
    apply sum_contrib (h.vp z _ hr.le _)
    intro y hy
    by_cases hyU : y ∈ U
    · simp [probe, charge, hyU, hx, card_erase_of_mem]
    · simp [probe, hyU]

lemma Routes.choose_res (h : Routes q d W V on request a C D E) (z : ι) (hr1 : 1 ≤ r) (hr : r < d)
    (hx : x ∈ s) (hs : s.card = q + (r+1))
    (hB : total B (charge x (W r) (V z (r+1))) < V z (r+1) 0) :
    ∃ y ∈ s.erase x, total (subFam y B) (charge x (W (r-1)) (V z r)) < threshold (V z) (a z) r := by
  apply exists_lt_of_sum_lt (g := fun _ => threshold (V z) (a z) r)
  have hqr : 0 < (q + r : ℕ) := by omega
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hx, hs, ← Nat.add_assoc, Nat.add_sub_cancel]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (hB.trans_le (h.decrease z r hr1 hr))
    (Nat.cast_pos.mpr hqr))
  simp only [total_project]
  unfold total
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun U _ => h.mean_res z hr1 hr s U x

lemma Routes.nonneg (h : Routes q d W V on request a C D E) (hr : r ≤ d)
    {t : Test} (ht : Pos t) : 0 ≤ C r t := by
  induction r generalizing t with
  | zero => exact (ht 0).trans (h.base t ht)
  | succ r ih =>
    have h0 := ih (by omega) ht.shift
    exact (add_nonneg (add_nonneg (ht 0) h0) h0).trans (h.pair r hr t ht)

lemma Routes.sum_one_ex (h : Routes q d W V on request a C D E) (hr : r < d) (hx : x ∈ s)
    {U : Finset α} (hU : U ≠ ∅) :
    (∑ y ∈ s.erase x, charge y (W r) 0 U) +
      (if on (r+1) then charge x (W r) (V (request (r+1)) (r+1)) U else 0) ≤
      ((q + r : ℕ) + 1 : ℚ) * W (r+1) U.card := by
  have hsum := sum_one (h.wp r hr.le) s U
  rw [← sum_erase_add s _ hx] at hsum
  have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hU)
  have hs := h.step r hr (U.card-1)
  rw [Nat.sub_add_cancel hpos, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos] at hs
  refine le_trans ?_ hs
  have haux : (if on (r+1) then charge x (W r) (V (request (r+1)) (r+1)) U else 0) ≤
      charge x (W r) 0 U + (if on (r+1) then V (request (r+1)) (r+1) U.card else 0) := by
    split
    · by_cases hxu : x ∈ U
      · simp only [charge, if_pos hxu]
        exact le_add_of_nonneg_right (h.vp (request (r+1)) _ hr _)
      · simp [charge, hxu]
    · simpa using (h.wp r hr.le).ch Pos.zero x U
  exact (add_le_add_right haux _).trans (by
    rw [← add_assoc]
    exact add_le_add_left hsum _)

lemma Routes.sum_ex (h : Routes q d W V on request a C D E) (hr : r < d)
    (hx : x ∈ s) (hB : total B (byRank (W (r+1))) < W (r+1) 0)
    (hno : on (r+1) = true → V (request (r+1)) (r+1) 0 ≤ total B (charge x (W r) (V (request (r+1)) (r+1)))) :
    (∑ y ∈ s.erase x, total B (charge y (W r) 0)) + C r (mulRank (W r)) <
      (q + r : ℕ) * W r 0 := by
  have hroot : ∅ ∉ B := fun hb => hB.not_ge (total_mem (h.wp _ hr).rank hb)
  have haux := sum_le_sum (s := B) fun U hU =>
    h.sum_one_ex hr hx (U := U) (fun e => hroot (e ▸ hU))
  rw [sum_add_distrib, sum_comm, ← mul_sum] at haux
  have hlt := mul_lt_mul_of_pos_left hB (show 0 < ((q + r : ℕ) + 1 : ℚ) by positivity)
  have hhead := h.head r hr
  unfold total at *
  unfold byRank at *
  by_cases ho : on (r+1) = true
  · specialize hno ho
    simp only [if_pos ho] at haux hhead
    linarith only [haux, hlt, hhead, hno]
  · simp only [if_neg ho, sum_const_zero, add_zero] at haux hhead
    linarith only [haux, hlt, hhead]

lemma Routes.choose_ord (_h : Routes q d W V on request a C D E) (_hr : r < d) (hx : x ∈ s)
    (hs : s.card = q + (r+1))
    (hcost : (∑ y ∈ s.erase x, total B (charge y (W r) 0)) < (q + r : ℕ) * W r 0) :
    ∃ y ∈ s.erase x, total (subFam y B) (byRank (W r)) < W r 0 := by
  apply exists_lt_of_sum_lt (g := fun _ => W r 0)
  simp only [total_subFam, sum_const, nsmul_eq_mul, card_erase_of_mem hx,
    hs, ← Nat.add_assoc, Nat.add_sub_cancel]
  exact hcost

lemma Routes.choose_snd (h : Routes q d W V on request a C D E) (hr : r < d) (hx : x ∈ s)
    (hs : s.card = q + (r+1)) (ha : Tree (s.erase x) r A)
    (hcost : (∑ y ∈ s.erase x, total B (charge y (W r) 0)) + C r (mulRank (W r)) <
      (q + r : ℕ) * W r 0)
    (hc : total A (byRank (mulRank (W r))) ≤ C r (mulRank (W r))) :
    ∃ y ∈ s.erase x, total (subFam y (B ∪ up x A)) (byRank (W r)) < W r 0 := by
  apply h.choose_ord hr hx hs
  refine lt_of_le_of_lt ?_ hcost
  have hsum := sum_le_sum (s := s.erase x) fun y _ => total_add B (up x A)
    (charge y (W r) 0) ((h.wp r hr.le).ch Pos.zero y)
  rw [sum_add_distrib] at hsum
  exact hsum.trans (add_le_add_right ((sum_others (h.wp r hr.le) ha).trans hc) _)

lemma fork_avoid (h0 : ∅ ∉ B) (hl : Disjoint L B) (hr : Disjoint R (B ∪ L)) :
    Disjoint (fork L R) B ∧ Disjoint L R := by
  rw [disjoint_left] at hl hr ⊢
  constructor
  · intro U hU hB
    simp only [fork, mem_insert, mem_union] at hU
    rcases hU with rfl | hU | hU
    · exact h0 hB
    · exact hl hU hB
    · exact hr hU (mem_union_left _ hB)
  · exact disjoint_left.mpr fun _ hL hR => hr hR (mem_union_right _ hL)

lemma Routes.ordinary_zero (h : Routes q d W V on request a C D E) :
    Ordinary α q 0 (W 0) (C 0) := by
  intro s _ B hB
  have h0 : ∅ ∉ B := fun hb => hB.not_ge (total_mem (h.wp 0 (Nat.zero_le _)).rank hb)
  refine ⟨{∅}, Tree.single ∅ (empty_subset _), by simpa, ?_⟩
  intro t ht
  simpa [total, byRank] using h.base t ht

lemma erase_card (hx : x ∈ s) (hs : s.card = q + (r+1)) : (s.erase x).card = q + r := by
  rw [card_erase_of_mem hx, hs, ← Nat.add_assoc, Nat.add_sub_cancel]

-- If no reservation works, every first choice leaves sufficient total
-- budget on the other coordinates, even after forbidding its branch.
lemma Routes.ordinary_succ (h : Routes q d W V on request a C D E) (hr : r < d)
    (ih : Ordinary α q r (W r) (C r))
    (res : on (r+1) = true →
      Reserved α q (r+1) (W r) (V (request (r+1)) (r+1)) (V (request (r+1)) (r+1) 0) (D (request (r+1)) (r+1)) (E (request (r+1)) (r+1))) :
    Ordinary α q (r+1) (W (r+1)) (C (r+1)) := by
  intro s hs B hB
  by_cases good : ∃ x ∈ s, on (r+1) = true ∧ total B (charge x (W r) (V (request (r+1)) (r+1))) < V (request (r+1)) (r+1) 0
  · obtain ⟨x,hx,ho,hcheap⟩ := good
    obtain ⟨A,ha,hd,hc⟩ := res ho s hs x hx B hcheap
    exact ⟨A,ha,hd,fun t ht => (hc t ht).2.trans (h.allow r hr ho t ht)⟩
  have hsum (x : α) (hx : x ∈ s) := h.sum_ex hr hx hB
    (fun ho => le_of_not_gt fun hcost => good ⟨x,hx,ho,hcost⟩)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < s.card by omega)
  have hlt := lt_of_le_of_lt (le_add_of_nonneg_right
    (h.nonneg hr.le (h.wp r hr.le).times)) (hsum z hz)
  obtain ⟨x,hx',hcx⟩ := h.choose_ord hr hz hs hlt
  have hx := (mem_erase.mp hx').2
  obtain ⟨A,ha,hd,hc⟩ := ih _ (erase_card hx hs) _ hcx
  obtain ⟨y,hy',hcy⟩ := h.choose_snd hr hx hs ha (hsum x hx) (hc _ (h.wp r hr.le).times)
  have hy := (mem_erase.mp hy').2
  obtain ⟨F,hf,hfd,hfc⟩ := ih _ (erase_card hy hs) _ hcy
  have hroot : ∅ ∉ B := fun hb => hB.not_ge (total_mem (h.wp _ hr).rank hb)
  obtain ⟨havoid,hdis⟩ := fork_avoid hroot (subFam_avoid ha hd) (subFam_avoid hf hfd)
  refine ⟨_, (ha.upped hx).forked (hf.upped hy) up_ne up_ne hdis, havoid, ?_⟩
  intro t ht
  rw [total_fork up_ne up_ne hdis, total_up ha, total_up hf]
  exact (add_le_add (add_le_add_right (hc _ ht.shift) _) (hfc _ ht.shift)).trans
    (h.pair r hr t ht)

lemma Routes.join_cost (h : Routes q d W V on request a C D E) (z : ι) (hr1 : 1 ≤ r) (hr : r < d)
    (hxy : x ≠ y) (ha : Tree (s.erase y) r A)
    (hB : total B (charge x (W r) (V z (r+1))) < V z (r+1) 0)
    (hd : total A (byHit x (W r)) ≤ D z r (W r)) :
    total (subFam x (B ∪ up y A)) (byRank (W r)) < W r 0 := by
  have hp := (h.wp r hr.le).ch (h.vp z (r+1) hr) x
  have hv := lt_of_le_of_lt (sum_nonneg (s := B) (f := charge x (W r) (V z (r+1)))
    (fun U _ => hp U)) hB
  rw [total_subFam]
  refine lt_of_le_of_lt (total_add _ _ _ ((h.wp _ hr.le).ch Pos.zero x)) ?_
  refine lt_of_lt_of_le (add_lt_add_of_lt_of_le (lt_of_le_of_lt ?_ hB) ?_) (h.join z r hr1 hr hv)
  · apply sum_le_sum
    intro U _
    unfold charge
    split
    · exact le_rfl
    · exact h.vp z _ hr _
  · refine le_trans ?_ hd
    unfold total up
    rw [sum_image ha.up_inj]
    exact sum_congr rfl (fun U hU => by
      simp [charge, byHit, hxy, card_insert_of_notMem (ha.absent hU)]) |>.le

-- Recurse first through y while reserving x. Then attach the x branch
-- subject to all the original prohibitions and the labels just used.
lemma Routes.reserved_succ (h : Routes q d W V on request a C D E) (z : ι) (hr1 : 1 ≤ r) (hr : r < d)
    (ih : Ordinary α q r (W r) (C r))
    (res : Reserved α q r (W (r-1)) (V z r) (threshold (V z) (a z) r) (D z r) (E z r)) :
    Reserved α q (r+1) (W r) (V z (r+1)) (V z (r+1) 0) (D z (r+1)) (E z (r+1)) := by
  intro s hs x hx B hB
  obtain ⟨y,hy',hcy⟩ := h.choose_res z hr1 hr hx hs hB
  obtain ⟨hyx,hy⟩ := mem_erase.mp hy'
  have hxy := hyx.symm
  obtain ⟨A,ha,hd,hc⟩ := res _ (erase_card hy hs) x (mem_erase.mpr ⟨hxy,hx⟩) _ hcy
  have hcx := h.join_cost z hr1 hr hxy ha hB (hc _ (h.wp _ hr.le)).1
  obtain ⟨F,hf,hfd,hfc⟩ := ih _ (erase_card hx hs) _ hcx
  have hroot : ∅ ∉ B := by
    intro hb
    have hh := total_mem ((h.wp _ hr.le).ch (h.vp z _ hr) x) hb
    exact hB.not_ge (by simpa [charge] using hh)
  obtain ⟨havoid,hdis⟩ := fork_avoid hroot (subFam_avoid ha hd) (subFam_avoid hf hfd)
  refine ⟨_, (ha.upped hy).forked (hf.upped hx) up_ne up_ne hdis, havoid, ?_⟩
  intro t ht
  obtain ⟨hcD,hcE⟩ := hc _ ht.shift
  have hcF := hfc _ ht.shift
  constructor
  · rw [total_fork up_ne up_ne hdis, total_up_other ha hxy, total_up_hit hf,
      show byHit x t ∅ = 0 by simp [byHit], zero_add]
    exact (add_le_add hcD hcF).trans (h.nextD z r hr1 hr t ht)
  · rw [total_fork up_ne up_ne hdis, total_up ha, total_up hf]
    exact (add_le_add (add_le_add_right hcE _) hcF).trans (h.nextE z r hr1 hr t ht)


section Jump
variable {w v : Test} {J : ℕ} {a : ℚ} {dd ee : Test → ℚ}

lemma select_jump (hw : Pos w) (hs : s.card = q)
    (hB : total B (byRank w) < ∑ j ∈ Icc 1 J, (q.choose j : ℚ) * w j) :
    ∃ U, U ⊆ s ∧ U.card ∈ Icc 1 J ∧ U ∉ B := by
  by_contra! bad
  let F : Fam α := (Icc 1 J).biUnion (fun j => powersetCard j s)
  have hF : F ⊆ B := by
    intro U hU
    obtain ⟨j,hj,hU⟩ := mem_biUnion.mp hU
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hU
    exact bad U hsub (hcard.symm ▸ hj)
  have he : total F (byRank w) = ∑ j ∈ Icc 1 J, (q.choose j : ℚ) * w j := by
    unfold total F
    rw [sum_biUnion (fun _ _ _ _ hne => pairwise_disjoint_powersetCard s hne)]
    apply sum_congr rfl
    intro j _
    calc
      _ = ∑ _U ∈ powersetCard j s, w j := by
        apply sum_congr rfl
        intro U hU
        exact congrArg w (mem_powersetCard.mp hU).2
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, hs]
  exact hB.not_ge (he.symm.le.trans (sum_le_sum_of_subset_of_nonneg hF
    (fun U _ _ => hw.rank U)))

lemma total_sub_le (hv : Pos v) (w : Test) (x : α) (B : Fam α) :
    total (subFam x B) (byRank w) ≤ total B (charge x w v) := by
  rw [total_subFam]
  apply sum_le_sum
  intro U _
  unfold charge
  split
  · exact le_rfl
  · exact hv _

lemma pair_tree {U Z : Finset α} (hU : U ⊆ s) (hZ : Z ⊆ s)
    (hu : U ≠ ∅) (hz : Z ≠ ∅) (hne : U ≠ Z) :
    Tree s 1 (fork {U} {Z}) ∧
    ∀ t : Finset α → ℚ, total (fork {U} {Z}) t = t ∅ + t U + t Z := by
  have hl0 : ∅ ∉ ({U} : Fam α) := fun e => hu (mem_singleton.mp e).symm
  have hr0 : ∅ ∉ ({Z} : Fam α) := fun e => hz (mem_singleton.mp e).symm
  have hdis : Disjoint ({U} : Fam α) ({Z} : Fam α) := by simpa using hne
  refine ⟨(Tree.single U hU).forked (Tree.single Z hZ) hl0 hr0 hdis, fun t => ?_⟩
  rw [total_fork hl0 hr0 hdis]
  simp [total]

-- At the final fork one may use the singleton and a strict extension,
-- or put x in the root of this last fork and use two distinct extensions.
lemma startK1 (hw : Pos w) (hv : Pos v) (hv0 : a ≤ v 0) (hw0 : a ≤ w 0)
    (hsum : a ≤ ∑ j ∈ Icc 1 J, (q.choose j : ℚ) * w j)
    (hd : ∀ t, Pos t → ∀ j ∈ Icc 1 J, t 1 + t (j+1) ≤ dd t)
    (he : ∀ t, Pos t → ∀ j ∈ Icc 1 J, t 0 + t 1 + t (j+1) ≤ ee t) :
    Reserved α q 1 w v a dd ee := by
  intro s hs x hx B hB
  have hs' : (s.erase x).card = q := by rw [card_erase_of_mem hx, hs, Nat.add_sub_cancel]
  obtain ⟨U,hU,hj,hfree⟩ := select_jump hw hs'
    ((total_sub_le hv w x B).trans_lt (hB.trans_le hsum))
  have h0 : ∅ ∉ B := by
    intro hb
    have hh := total_mem (hw.ch hv x) hb
    exact hB.not_ge (hv0.trans (by simpa [charge] using hh))
  have h1 : ({x} : Finset α) ∉ B := by
    intro hb
    have hh := total_mem (hw.ch hv x) hb
    exact hB.not_ge (hw0.trans (by simpa [charge] using hh))
  have hxu : x ∉ U := fun e => notMem_erase _ _ (hU e)
  have h2 : insert x U ∉ B := fun hb => hfree (mem_image.mpr
    ⟨insert x U, mem_filter.mpr ⟨hb, mem_insert_self _ _⟩, erase_insert hxu⟩)
  have hne : ({x} : Finset α) ≠ insert x U := by
    intro e
    have heq := congrArg (fun T : Finset α => T.erase x) e
    apply jump_nonempty hj
    simpa only [erase_insert hxu, erase_singleton] using heq.symm
  obtain ⟨ha,hpay⟩ := pair_tree (singleton_subset_iff.mpr hx)
    (insert_subset hx (hU.trans (erase_subset _ _))) (singleton_ne_empty _)
    (insert_ne_empty _ _) hne
  refine ⟨_,ha,by simp [fork,h0,h1,h2],?_⟩
  intro t ht
  constructor
  · rw [hpay]
    simpa [byHit,card_insert_of_notMem hxu] using hd t ht _ hj
  · rw [hpay]
    simpa [byRank,card_insert_of_notMem hxu] using he t ht _ hj

-- Put the reserved coordinate in the root as well as both leaves.
lemma startK2 (hw : Pos w) (hv : Pos v) (hmax : ∀ j ∈ Icc 1 J, w j ≤ w 1) (hw0 : a ≤ w 0)
    (hsum : a + w 1 ≤ ∑ j ∈ Icc 1 J, (q.choose j : ℚ) * w j)
    (hd : ∀ t, Pos t → ∀ j ∈ Icc 1 J, t 1 + 2 * t (j+1) ≤ dd t)
    (he : ∀ t, Pos t → ∀ j ∈ Icc 1 J, t 1 + 2 * t (j+1) ≤ ee t) :
    Reserved α q 1 w v a dd ee := by
  intro s hs x hx B hB
  have hs' : (s.erase x).card = q := by rw [card_erase_of_mem hx, hs, Nat.add_sub_cancel]
  have hcost := (total_sub_le hv w x B).trans_lt hB
  have h0 : ∅ ∉ subFam x B := fun hb => (hcost.trans_le hw0).not_ge (total_mem hw.rank hb)
  obtain ⟨U,hU,hj,hfree⟩ := select_jump hw hs'
    (hcost.trans_le ((le_add_of_nonneg_right (hw 1)).trans hsum))
  have hcost' : total (insert U (subFam x B)) (byRank w) <
      ∑ j ∈ Icc 1 J, (q.choose j : ℚ) * w j := by
    unfold total
    rw [sum_insert hfree, add_comm]
    exact (add_lt_add_of_lt_of_le hcost (hmax _ hj)).trans_le hsum
  obtain ⟨Z,hZ,hk,hfree'⟩ := select_jump hw hs' hcost'
  have hne : U ≠ Z := fun e => hfree' (mem_insert.mpr (Or.inl e.symm))
  have hZfree : Z ∉ subFam x B := fun e => hfree' (mem_insert_of_mem e)
  obtain ⟨ha,hpay⟩ := pair_tree hU hZ (jump_nonempty hj) (jump_nonempty hk) hne
  have hdis : Disjoint (fork {U} {Z}) (subFam x B) := by simp [fork,h0,hfree,hZfree]
  refine ⟨_,ha.upped hx,subFam_avoid ha hdis,?_⟩
  intro t ht
  rw [total_up_hit ha, total_up ha, hpay]
  change t 1 + t (U.card+1) + t (Z.card+1) ≤ dd t ∧
    t 1 + t (U.card+1) + t (Z.card+1) ≤ ee t
  constructor
  · linarith only [hd t ht _ hj, hd t ht _ hk]
  · linarith only [he t ht _ hj, he t ht _ hk]

end Jump

lemma Routes.construct (h : Routes q d W V on request a C D E) (hr : r ≤ d) :
    Ordinary α q r (W r) (C r) ∧ (1 ≤ r → ∀ z,
      Reserved α q r (W (r-1)) (V z r) (threshold (V z) (a z) r) (D z r) (E z r)) := by
  induction r with
  | zero => exact ⟨h.ordinary_zero, fun h0 => by omega⟩
  | succ r ih =>
    obtain ⟨ihO,ihR⟩ := ih (by omega)
    have res (z : ι) : Reserved α q (r+1) (W r) (V z (r+1))
        (threshold (V z) (a z) (r+1)) (D z (r+1)) (E z (r+1)) := by
      by_cases hr1 : 1 ≤ r
      · rw [threshold, if_neg (by omega)]
        exact h.reserved_succ z hr1 hr ihO (ihR hr1 z)
      · have hr0 : r = 0 := by omega
        subst r
        exact h.start z hr α
    refine ⟨h.ordinary_succ hr ihO ?_, fun _ z => res z⟩
    intro ho s hs x hx B hB
    apply res (request (r+1)) s hs x hx B
    refine hB.trans_le ?_
    unfold threshold
    by_cases h1 : r+1 = 1
    · rw [h1, if_pos rfl]
      exact h.request1 (h1 ▸ ho)
    · rw [if_neg h1]

theorem Routes.embed (h : Routes q d W V on request a C D E) : AdmitsMonotoneEmbedding d (q+d) := by
  have ho := (h.construct (α := Fin (q+d)) le_rfl).1
  obtain ⟨A,ha,-,-⟩ := ho univ (by simp) ∅ (by simpa [total] using h.top)
  exact ha.embed

end Spine

-- The basic rank term x n j is the number of labels at level j
-- divided by the number of available j-sets. Summing the interior charges
-- in the height variable telescopes. We bound the remaining diagonal sum
-- by separating its low ranks and its geometrically decreasing upper tail.

namespace TreeTail
open OMA.S_mo_168099 Finset

def x (n i : ℕ) : ℚ := 2 ^ i / (n.choose i : ℚ)
def δ (q i : ℕ) : ℚ := x (q+i) i

lemma geometric_tail (n d : ℕ) (h : 3 * (n - d) ≤ d + 1) :
    2 * ∑ i ∈ Icc d n, n.choose i ≤ 3 * n.choose d := by
  by_cases hd : d ≤ n
  · have hh : 3 * n.choose (d+1) ≤ n.choose d := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
      rw [mul_assoc, Nat.choose_succ_right_eq]
      calc
        _ = n.choose d * (3 * (n-d)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h
    have ht := geometric_tail n (d+1) (by omega)
    have he : Icc d n = insert d (Icc (d+1) n) := by
      ext i
      simp only [mem_insert, mem_Icc]
      omega
    rw [he, sum_insert (by simp)]
    omega
  · rw [Icc_eq_empty_of_lt (by omega), sum_empty, mul_zero]
    exact Nat.zero_le _
termination_by n + 1 - d
decreasing_by omega

lemma cardinal_capacity (q d : ℕ) (hq : 1 ≤ q) (h : SatisfiesLeafCount d (d + q - 1))
    (hd : 3*q ≤ d) : 8 * 2 ^ d ≤ 3 * (q+d).choose d := by
  have ht := geometric_tail (d+q-1) d (by omega)
  unfold SatisfiesLeafCount at h
  have h1 : 2 * 2 ^ d ≤ 3 * (d+q-1).choose d := by omega
  have he := Nat.choose_mul_succ_eq (d+q-1) d
  rw [show d+q-1+1 = q+d by omega, Nat.add_sub_cancel] at he
  have h2 : 4 * (d+q-1).choose d ≤ (q+d).choose d := by
    apply Nat.le_of_mul_le_mul_right _ hq
    calc
      _ = (d+q-1).choose d * (4 * q) := by ring
      _ ≤ (d+q-1).choose d * (q+d) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := he
  omega

lemma delta_bound (q d : ℕ) (hq : 1 ≤ q) (h : SatisfiesLeafCount d (d + q - 1))
    (hd : 3*q ≤ d) : δ q d ≤ 3/8 := by
  have hc : 0 < ((q+d).choose d : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : d ≤ q+d)
  unfold δ x
  rw [div_le_div_iff₀ hc (by norm_num), mul_comm _ (8:ℚ)]
  exact_mod_cast cardinal_capacity q d hq h hd

lemma depth_bound (q d : ℕ) (hq : 1 ≤ q) (h : SatisfiesLeafCount d (d + q - 1)) :
    2*d < 7*q := by
  by_contra! he
  have hc : (2:ℚ) ^ d ≤ ((q+d).choose d : ℚ) := by
    have := cardinal_capacity q d hq h (by omega)
    exact_mod_cast (show 2^d ≤ (q+d).choose d from by omega)
  have hw : (7/9 : ℚ) ^ d * (2/9 : ℚ) ^ q * ((q+d).choose d : ℚ) ≤ 1 := by
    have hu : ((7/9 : ℚ) + (2/9 : ℚ)) ^ (q+d) = 1 := by norm_num
    rw [add_pow] at hu
    simpa only [Nat.add_sub_cancel] using (Finset.single_le_sum (f := fun i => (7/9 : ℚ)^i * (2/9 : ℚ)^(q+d-i) *
        ((q+d).choose i : ℚ)) (fun _ _ => by positivity)
        (by simp : d ∈ range (q+d+1))).trans_eq hu
  have hp : (14/9 : ℚ) ^ d ≤ (9/2 : ℚ) ^ q := by
    rw [show (14/9 : ℚ) = 7/9*2 by norm_num, mul_pow]
    apply le_of_mul_le_mul_right _ (show 0 < (2/9 : ℚ)^q by positivity)
    calc
      _ = (7/9 : ℚ)^d * (2/9 : ℚ)^q * (2:ℚ)^d := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hc (by positivity)).trans (hw.trans_eq (by
        rw [← mul_pow]
        norm_num))
  have hs : ((9/2 : ℚ)^2)^q < ((14/9 : ℚ)^7)^q :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  rw [← pow_mul, ← pow_mul, mul_comm 2 q, pow_mul] at hs
  exact hs.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 14/9) he).trans (by
    rw [mul_comm 2 d, pow_mul]
    gcongr))

def inner (q r : ℕ) : ℚ :=
  ∑ j ∈ Icc 1 (r-2), (j : ℚ) * x (q+r-2) j / ((q:ℚ)+r-1)

def mass (q r : ℕ) : ℚ := ∑ j ∈ Icc 1 r, δ q j

def reserve (q r : ℕ) : ℚ :=
  ∑ j ∈ Icc 1 (r-2), x (q+r-1) j

def loss (q r : ℕ) : ℚ :=
  inner q r + 135/256 * δ q r +
    (if r ≤ 5 then 1 else 135/128 * mass q (r-1)) / ((q:ℚ)+r)

lemma x_nonneg (n i : ℕ) : 0 ≤ x n i := by
  unfold x
  positivity

lemma delta_nonneg (q i : ℕ) : 0 ≤ δ q i := x_nonneg _ _

lemma x_mono {n m i : ℕ} (hi : i ≤ n) (hn : n ≤ m) : x m i ≤ x n i := by
  apply div_le_div_of_nonneg_left (by positivity) _
  · exact_mod_cast Nat.choose_le_choose _ hn
  · exact_mod_cast Nat.choose_pos hi

lemma x_step (n i : ℕ) (hi : i ≤ n) :
    (i : ℚ) * x n i / ((n:ℚ)+1) + x (n+1) i = x n i := by
  have hc : 0 < (n.choose i : ℚ) := by exact_mod_cast Nat.choose_pos hi
  have hc' : 0 < ((n+1).choose i : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : i ≤ n+1)
  have he := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq n i)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at he
  push_cast at he
  unfold x
  field_simp
  linear_combination he

lemma sum1_succ (f : ℕ → ℚ) (d : ℕ) :
    ∑ i ∈ Icc 1 (d+1), f i = (∑ i ∈ Icc 1 d, f i) + f (d+1) := by
  rw [← Ico_insert_right (by omega), sum_insert (by simp), Ico_add_one_right_eq_Icc, add_comm]

lemma mass_succ (q d : ℕ) : mass q (d+1) = mass q d + δ q (d+1) :=
  sum1_succ _ _

lemma mass_nonneg (q d : ℕ) : 0 ≤ mass q d :=
  sum_nonneg (fun j _ => delta_nonneg q j)

lemma mass_mono (q : ℕ) : Monotone (mass q) := by
  apply monotone_nat_of_le_succ
  intro d
  rw [mass_succ]
  exact le_add_of_nonneg_right (delta_nonneg _ _)

lemma inner_sum (q d : ℕ) (hq : 1 ≤ q) :
    (∑ r ∈ Icc 1 d, inner q r) + reserve q d = mass q (d-2) := by
  induction d with
  | zero => simp [reserve, mass]
  | succ d ih =>
    rw [sum1_succ, add_assoc]
    cases d with
    | zero => simp [reserve, mass, inner]
    | succ d =>
      cases d with
      | zero => simp [reserve, mass, inner]
      | succ d =>
        have ht : inner q (d+3) + reserve q (d+3) =
            reserve q (d+2) + δ q (d+1) := by
          unfold inner reserve
          rw [← sum_add_distrib]
          calc
            _ = ∑ j ∈ Icc 1 (d+1), x (q+(d+1)) j := by
              refine sum_congr rfl ?_
              intro j hj
              obtain ⟨h1,h2⟩ := mem_Icc.mp hj
              rw [show q + (d+3) - 2 = q + (d+1) by omega,
                  show q + (d+3) - 1 = q + (d+1) + 1 by omega]
              push_cast
              convert x_step (q + (d+1)) j (by omega) using 2
              push_cast
              ring
            _ = _ := by
              rw [sum1_succ, show q+(d+2)-1 = q+(d+1) by omega]
              rfl
        change (∑ r ∈ Icc 1 (d+2), inner q r) + (inner q (d+3) + reserve q (d+3)) =
          mass q (d+1)
        rw [ht, ← add_assoc, ih, mass_succ]
        rfl


lemma delta_step (q i : ℕ) :
    ((q:ℚ)+i+1) * δ q (i+1) = 2 * ((i:ℚ)+1) * δ q i := by
  have hc : 0 < ((q+i).choose i : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : i ≤ q+i)
  have hc' : 0 < ((q+i+1).choose (i+1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : i+1 ≤ q+i+1)
  have he := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq (q+i) i)
  push_cast at he
  unfold δ x
  rw [← add_assoc, pow_succ]
  field_simp
  linear_combination he

lemma delta_qstep (q i : ℕ) :
    ((q:ℚ)+i+1) * δ (q+1) i = ((q:ℚ)+1) * δ q i := by
  have hc : 0 < ((q+i).choose i : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : i ≤ q+i)
  have hc' : 0 < ((q+i+1).choose i : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : i ≤ q+i+1)
  have he := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq (q+i) i)
  rw [show q+i+1-i = q+1 by omega] at he
  push_cast at he
  unfold δ x
  rw [show q+1+i = q+i+1 by omega]
  field_simp
  linear_combination he

lemma delta_up (q i : ℕ) (h : i+1 ≤ 3*q) :
    δ q (i+1) ≤ 3/2 * δ q i := by
  have h' : (i:ℚ)+1 ≤ 3*q := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℚ)+i+1 by positivity)
  rw [delta_step, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (delta_nonneg _ _)

lemma delta_down (q i : ℕ) (h : 3*q ≤ i+1) :
    δ q i ≤ 2/3 * δ q (i+1) := by
  have h' : 3 * (q:ℚ) ≤ i+1 := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ (show 0 < 2 * ((i:ℚ)+1) by positivity)
  rw [← delta_step, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (delta_nonneg _ _)


lemma corner_step (q : ℕ) (hq : 100 ≤ q) :
    ((q:ℚ)+1)^2 * δ (q+1) (3*q) ≤ 7/25 * ((q:ℚ)^2 * δ q (3*q)) := by
  have hp : 100 ≤ (q:ℚ) := by exact_mod_cast hq
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℚ)+(3*q:ℕ)+1 by positivity)
  calc
    _ = ((q:ℚ)+1)^2 * (((q:ℚ)+(3*q:ℕ)+1) * δ (q+1) (3*q)) := by ring
    _ = ((q:ℚ)+1)^3 * δ q (3*q) := by rw [delta_qstep]; ring
    _ ≤ _ := by
      rw [← mul_assoc (7/25 : ℚ), ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (delta_nonneg _ _)
      calc
        _ ≤ (101/100 * (q:ℚ))^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ (4 * (q:ℚ)) * (7/25 * (q:ℚ)^2) := by
          rw [mul_pow, show 4 * (q:ℚ) * (7/25 * (q:ℚ)^2)=28/25*(q:ℚ)^3 by ring]
          gcongr
          norm_num
        _ ≤ _ := by
          push_cast
          gcongr
          linarith

set_option maxRecDepth 2048 in
lemma corner_base : (100:ℚ)^2 * δ 100 300 ≤ 1/32 := by
  have h : 100^2 * 2^300 * 32 ≤ Nat.choose 400 300 := by
    apply Nat.le_of_mul_le_mul_right _
      (Nat.mul_pos (Nat.factorial_pos 300) (Nat.factorial_pos 100))
    rw [← mul_assoc (Nat.choose _ _), show 100 = 400 - 300 by rfl,
        Nat.choose_mul_factorial_mul_factorial (by decide)]
    decide +kernel
  have hc : 0 < (Nat.choose 400 300 : ℚ) := by
    exact_mod_cast Nat.choose_pos (by decide : 300 ≤ 400)
  unfold δ x
  rw [show 100+300 = 400 by rfl, ← mul_div_assoc, div_le_div_iff₀ hc (by norm_num), one_mul]
  exact_mod_cast h

lemma corner (q : ℕ) (hq : 100 ≤ q) : (q:ℚ)^2 * δ q (3*q) ≤ 1/32 := by
  induction q, hq using Nat.le_induction with
  | base => exact_mod_cast corner_base
  | succ q hq ih =>
    have h1 := delta_up (q+1) (3*q) (by omega)
    have h2 := delta_up (q+1) (3*q+1) (by omega)
    have h3 := delta_up (q+1) (3*q+2) (by omega)
    have ht : δ (q+1) (3*(q+1)) ≤ 27/8 * δ (q+1) (3*q) := by
      rw [show 3*(q+1)=3*q+3 by omega]
      linarith
    rw [Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg ((q:ℚ)+1)), corner_step q hq, ih]

lemma early_decr {q i j : ℕ} (hi : i ≤ j) (hj : j ≤ q) : δ q j ≤ δ q i := by
  induction j, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine le_trans ?_ (ih (by omega))
    apply le_of_mul_le_mul_left _ (show 0 < (q:ℚ)+j+1 by positivity)
    rw [delta_step]
    have h' : (j:ℚ)+1 ≤ q := by exact_mod_cast hj
    exact mul_le_mul_of_nonneg_right (by linarith) (delta_nonneg _ _)

lemma late_incr {q i j : ℕ} (hi : q ≤ i) (hj : i ≤ j) : δ q i ≤ δ q j := by
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    refine ih.trans ?_
    apply le_of_mul_le_mul_left _ (show 0 < (q:ℚ)+j+1 by positivity)
    rw [delta_step]
    have h' : (q:ℚ) ≤ j := by exact_mod_cast hi.trans hij
    exact mul_le_mul_of_nonneg_right (by linarith) (delta_nonneg _ _)

lemma mass_block (q a b : ℕ) (m : ℚ) (hab : a ≤ b)
    (h : ∀ j, a < j → j ≤ b → δ q j ≤ m) :
    mass q b ≤ mass q a + ((b:ℚ)-a) * m := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have ht := ih (fun j h1 h2 => h j h1 (by omega))
    have hu := h (b+1) (by omega) le_rfl
    rw [mass_succ]
    push_cast
    linarith

lemma first_cost (q i : ℕ) :
    (q:ℚ) * δ q (i+1) ≤ 2 * ((i:ℚ)+1) * δ q i := by
  rw [← delta_step]
  exact mul_le_mul_of_nonneg_right (by linarith [show (0:ℚ) ≤ i by positivity]) (delta_nonneg _ _)

lemma early_mass (q : ℕ) (hq : 100 ≤ q) : mass q q ≤ 17/8 / q := by
  have hp : 100 ≤ (q:ℚ) := by exact_mod_cast hq
  have ht := mass_block q 3 q (δ q 4) (by omega)
    (fun j hj h => early_decr hj h)
  have h0 : mass q 0 = 0 := by simp [mass]
  have d0 : δ q 0 = 1 := by simp [δ, x]
  have h1 := first_cost q 0
  have h2 := first_cost q 1
  have h3 := first_cost q 2
  have h4 := first_cost q 3
  norm_num [d0] at h1 h2 h3 h4
  have h2' : (q:ℚ) * δ q 2 ≤ 8/100 := by
    linarith [mul_le_mul_of_nonneg_right hp (delta_nonneg q 1)]
  have h3' : (q:ℚ) * δ q 3 ≤ 48/100^2 := by
    linarith [mul_le_mul_of_nonneg_right hp (delta_nonneg q 2)]
  have hb : mass q q ≤ δ q 1 + δ q 2 + 9 * δ q 3 := by
    rw [mass_succ, mass_succ, mass_succ, h0] at ht
    norm_num at ht
    linarith [delta_nonneg q 4]
  rw [le_div_iff₀' (by linarith)]
  linarith [mul_le_mul_of_nonneg_left hb (show (0:ℚ) ≤ q by positivity)]

lemma middle_mass (q : ℕ) (hq : 100 ≤ q) :
    mass q (3*q) ≤ 9/4 / q := by
  have hp : 100 ≤ (q:ℚ) := by exact_mod_cast hq
  have ht := mass_block q q (3*q) (δ q (3*q)) (by omega)
    (fun j hj h => late_incr hj.le h)
  have hl := early_mass q hq
  have hd := corner q hq
  rw [le_div_iff₀' (by linarith)] at hl ⊢
  push_cast at ht
  linarith [mul_le_mul_of_nonneg_left ht (show (0:ℚ) ≤ q by positivity)]

def late (q i : ℕ) : ℚ := if 3*q < i then δ q i else 0

lemma late_nonneg (q i : ℕ) : 0 ≤ late q i := by
  unfold late
  split
  · exact delta_nonneg _ _
  · exact le_rfl

lemma late_step (q i : ℕ) : late q i ≤ 2/3 * late q (i+1) := by
  by_cases h : 3*q < i
  · rw [late, late, if_pos h, if_pos (by omega)]
    have h' : 3 * (q:ℚ) < i := by exact_mod_cast h
    apply le_of_mul_le_mul_left _ (show 0 < 2 * ((i:ℚ)+1) by positivity)
    rw [← delta_step, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (delta_nonneg _ _)
  · rw [late, if_neg h]
    exact mul_nonneg (by norm_num) (late_nonneg _ _)

lemma late_mass (q i : ℕ) (hq : 100 ≤ q) :
    mass q i ≤ 9/4 / q + 3 * late q i := by
  induction i with
  | zero =>
    have hp := late_nonneg q 0
    simp only [mass, Icc_eq_empty_of_lt (by decide : 0 < 1), sum_empty]
    positivity
  | succ i ih =>
    by_cases h : 3*q < i+1
    · have he : δ q (i+1) = late q (i+1) := (if_pos h).symm
      rw [mass_succ, he]
      linarith [late_step q i]
    · rw [late, if_neg h, mul_zero, add_zero]
      exact (mass_mono q (by omega : i+1 ≤ 3*q)).trans (middle_mass q hq)

lemma late_charge (q i : ℕ) (hq : 100 ≤ q) :
    late q i / ((q:ℚ)+i+1) ≤ (2 * (late q (i+1) - late q i)) / (4*q) := by
  have hp : 0 < (q:ℚ) := by exact_mod_cast (show 0 < q by omega)
  refine le_trans (b := late q i / (4*q : ℚ)) ?_
    (div_le_div_of_nonneg_right (by linarith [late_step q i]) (by positivity))
  by_cases h : 3*q < i
  · have ht : 3 * (q:ℚ) < i := by exact_mod_cast h
    exact div_le_div_of_nonneg_left (late_nonneg _ _) (by positivity) (by linarith)
  · rw [late, if_neg h, zero_div, zero_div]


lemma late_shift (q d : ℕ) : late (q+1) (d-1) ≤ 1/6 * late q d := by
  by_cases h : 3*(q+1) < d-1
  · rw [late, late, if_pos h, if_pos (by omega)]
    have hd : d = d-1+1 := by omega
    have hh : ∀ j : ℕ, 3*(q+1) < j → δ (q+1) j ≤ 1/6 * δ q (j+1) := by
      intro j hj
      have he : 3 * ((q:ℚ)+1) < j := by exact_mod_cast hj
      apply le_of_mul_le_mul_left _ (show 0 < (q:ℚ)+j+1 by positivity)
      rw [delta_qstep, mul_left_comm _ (1/6:ℚ), delta_step, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (delta_nonneg _ _)
    simpa only [← hd] using hh (d-1) h
  · rw [late, if_neg h]
    exact mul_nonneg (by norm_num) (late_nonneg _ _)

lemma late_shift_three (q d : ℕ) : late (q+1) (d-3) ≤ 2/27 * late q d := by
  by_cases h : 3 ≤ d
  · have h1 := late_step (q+1) (d-3)
    have h2 := late_step (q+1) (d-2)
    rw [show d-3+1=d-2 by omega] at h1
    rw [show d-2+1=d-1 by omega] at h2
    linarith [late_shift q d]
  · rw [late, if_neg (by omega)]
    exact mul_nonneg (by norm_num) (late_nonneg _ _)

end TreeTail

namespace TreePolicy
open Finset Spine TreeTail OMA.S_mo_168099

def bulk (r : ℕ) (t : Test) : ℚ := ∑ j ∈ range (r+1), (2:ℚ)^j * t j

def frac (r : ℕ) : ℚ := if 6 ≤ r then 2^r / 64 else 0

def extra (r : ℕ) : ℚ := max 1 (frac r)

lemma bulk_succ (r : ℕ) (t : Test) : bulk (r+1) t = t 0 + 2 * bulk r (sh t) := by
  unfold bulk
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, one_mul, sh, pow_succ]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intros
  ring

lemma bulk_Icc (r : ℕ) (t : Test) :
    bulk r t = t 0 + ∑ j ∈ Icc 1 r, (2:ℚ)^j * t j := by
  induction r with
  | zero => simp [bulk]
  | succ r ih =>
    unfold bulk at *
    rw [sum_range_succ, ih, sum1_succ, add_assoc]

lemma frac_nn (r : ℕ) : 0 ≤ frac r := by
  unfold frac
  split <;> positivity

lemma frac_next (r : ℕ) : frac r + frac r ≤ frac (r+1) := by
  by_cases hr : 6 ≤ r
  · simp only [frac, if_pos hr, if_pos (show 6 ≤ r + 1 by omega), pow_succ]
    exact le_of_eq (by ring)
  · simpa [frac, hr] using frac_nn (r+1)

lemma extra_next (r : ℕ) : extra r + frac r ≤ extra (r+1) := by
  by_cases hr : 6 ≤ r
  · have hu : 1 ≤ frac r := by
      rw [frac, if_pos hr]
      have hh : (2:ℚ)^6 ≤ 2^r := pow_le_pow_right₀ (by norm_num) hr
      norm_num at hh
      linarith
    rw [extra, max_eq_right hu]
    exact (frac_next r).trans (le_max_right _ _)
  · simp only [extra, frac, if_neg hr, max_eq_left (show (0:ℚ) ≤ 1 by norm_num), add_zero]
    exact le_max_left _ _

def iw (n j : ℕ) : ℚ := 1 / (n.choose j : ℚ)

lemma iw_nn (n j : ℕ) : 0 ≤ iw n j := by unfold iw; positivity

lemma iw_zero (n : ℕ) : iw n 0 = 1 := by simp [iw]

lemma iw_step (n j : ℕ) :
    ((j:ℚ)+1) * iw n j = ((n:ℚ)+1) * iw (n+1) (j+1) := by
  by_cases hj : j ≤ n
  · have h1 : 0 < (n.choose j : ℚ) := by exact_mod_cast Nat.choose_pos hj
    have h2 : 0 < ((n+1).choose (j+1) : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : j+1 ≤ n+1)
    have hh := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq n j)
    push_cast at hh
    unfold iw
    field_simp
    linarith
  · simp [iw, Nat.choose_eq_zero_of_lt (by omega : n < j),
      Nat.choose_eq_zero_of_lt (by omega : n+1 < j+1)]

lemma iw_ratio (q r : ℕ) (hq : 1 ≤ q) :
    (q:ℚ) * iw (q+r) (r+1) = ((r:ℚ)+1) * iw (q+r) r := by
  have h1 : 0 < ((q+r).choose r : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : r ≤ q+r)
  have h2 : 0 < ((q+r).choose (r+1) : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : r+1 ≤ q+r)
  have hh := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq (q+r) r)
  rw [Nat.add_sub_cancel] at hh
  push_cast at hh
  unfold iw
  field_simp
  linarith

lemma iw_pow (n j : ℕ) : (2:ℚ)^j * iw n j = x n j := by simp [iw, x, div_eq_mul_inv]

lemma iw_transport (q r k : ℕ) (hq : 1 ≤ q) :
    ((k:ℚ)+1) * iw (q+r-1) k = (q+r:ℕ) * iw (q+r) (k+1) := by
  have hh := iw_step (q+r-1) k
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q+r), ← Nat.cast_succ (q+r-1), Nat.succ_eq_add_one (q+r-1),
    Nat.sub_add_cancel (by omega : 1 ≤ q+r)] at hh
  exact hh

lemma δ_link (q r : ℕ) :
    ((q+r:ℕ)+1:ℚ) * δ q (r+1) = 2 * ((r:ℚ)+1) * δ q r := by
  rw [δ, δ, ← iw_pow, ← iw_pow, Nat.add_succ, pow_succ]
  linear_combination -2 * (2:ℚ)^r * iw_step (q+r) r

end TreePolicy

-- A uniform choice for the larger surpluses. Start reserving at height
-- seven and finish with the second terminal fork. One internal level and
-- the leaves can shift. The total loss is bounded by a scalar expression
-- in the diagonal rank sums and a charge for starting each reservation.

namespace TreeShift

open OMA.S_mo_168099 Finset Spine TreeTail TreePolicy

def toll2 (q i : ℕ) : ℚ :=
  (if i ≤ 6 then 1 else 11/10 * mass q (i-1)) / ((q:ℚ)+i)

def bound (q d : ℕ) : ℚ :=
  mass (q+1) (d-3) + 1/2 * mass (q+1) (d-1) +
    17/32 * (mass q d - δ q 1) + ∑ i ∈ Icc 1 d, toll2 q i

def penalty (q r : ℕ) : ℚ :=
  if r = 0 then 0 else
  TreeTail.inner (q+1) r + 1/2 * δ (q+1) r + 17/32 * δ q (r+1)

def loss2 (q i : ℕ) : ℚ := penalty q (i-1) + toll2 q i

lemma penalty_sum (q d : ℕ) :
    (∑ i ∈ Icc 1 (d+1), penalty q (i-1)) =
      (∑ i ∈ Icc 1 d, TreeTail.inner (q+1) i) + 1/2 * mass (q+1) d +
        17/32 * (mass q (d+1) - δ q 1) := by
  induction d with
  | zero => simp [penalty, mass]
  | succ d ih =>
    rw [sum1_succ, ih, sum1_succ, mass_succ (q+1) d, mass_succ q (d+1), Nat.succ_sub_one,
      penalty, if_neg (Nat.succ_ne_zero _)]
    ring

lemma loss2_le (q d : ℕ) (hd : 1 ≤ d) :
    (∑ i ∈ Icc 1 d, loss2 q i) ≤ bound q d := by
  obtain _ | d := d
  · omega
  have hh := TreeTail.inner_sum (q+1) d (by omega)
  have h0 : 0 ≤ reserve (q+1) d := sum_nonneg (fun _ _ => x_nonneg _ _)
  unfold loss2 bound
  rw [sum_add_distrib, penalty_sum, Nat.succ_sub_one, show d+1-3 = d-2 by omega]
  linarith only [hh,h0]

lemma penalty_nn (q r : ℕ) : 0 ≤ penalty q r := by
  have h0 : 0 ≤ TreeTail.inner (q+1) r := by
    apply sum_nonneg
    intro j _
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (x_nonneg _ _))
      (by push_cast; linarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) r])
  have h1 := delta_nonneg q (r+1)
  have h2 := delta_nonneg (q+1) r
  unfold penalty
  split <;> positivity

def credit (q r : ℕ) : ℚ := 1 - ∑ i ∈ Icc 1 r, loss2 q i

def levy (q r : ℕ) : ℚ := 11/10 * mass q r

def plan (q r : ℕ) : ℚ := max 0 (credit q (r-1) - levy q (r-1))

lemma loss2_nn (q i : ℕ) : 0 ≤ loss2 q i := by
  refine add_nonneg (penalty_nn q _) ?_
  have hh := mass_nonneg q (i-1)
  unfold toll2
  split <;> positivity

lemma credit_le (q r : ℕ) : credit q r ≤ 1 :=
  sub_le_self _ (sum_nonneg fun _ _ => loss2_nn _ _)

lemma credit_anti (q : ℕ) : Antitone (credit q) :=
  fun _ _ h => sub_le_sub_left (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h)
    (fun _ _ _ => loss2_nn _ _)) _

lemma plan_le (q r : ℕ) : plan q r ≤ 1 :=
  max_le (by norm_num) ((sub_le_self _ (mul_nonneg (by norm_num : (0:ℚ) ≤ 11/10)
    (mass_nonneg _ _))).trans (credit_le _ _))

lemma plan_anti (q : ℕ) : Antitone (plan q) := by
  intro i j hij
  have ht := Nat.sub_le_sub_right hij 1
  exact max_le_max le_rfl (sub_le_sub (credit_anti q ht)
    (mul_le_mul_of_nonneg_left (mass_mono q ht) (by norm_num : (0:ℚ) ≤ 11/10)))

def w2 (q r k : ℕ) : ℚ :=
  if k = 0 then credit q r else if k+1 < r then iw (q+r-1) k
  else if k ≤ r+1 then iw (q+r) k else 0

def v2 (q r k : ℕ) : ℚ :=
  if k+1 < r then (if k = 0 then plan q r else iw (q+r-1) k) else 0

lemma w2_zero (q r : ℕ) : w2 q r 0 = credit q r := by simp [w2]
lemma v2_zero (q r : ℕ) (hr : 1 < r) : v2 q r 0 = plan q r := by simp [v2,hr]

lemma w2_last (q r : ℕ) : w2 q r r = iw (q+r) r := by
  cases r with
  | zero => simp [w2, credit, iw_zero]
  | succ r => simp [w2]

lemma w2_extra (q r : ℕ) : w2 q r (r+1) = iw (q+r) (r+1) := by simp [w2, show ¬ r+1+1 < r by omega]

lemma w2_nn (q d r : ℕ) (hb : 0 < credit q d) (hr : r ≤ d) : Pos (w2 q r) := by
  intro k
  unfold w2
  split
  · exact (hb.trans_le (credit_anti q hr)).le
  · split
    · exact iw_nn _ _
    · split
      · exact iw_nn _ _
      · exact le_rfl

lemma v2_nn (q r : ℕ) : Pos (v2 q r) := by
  intro k
  unfold v2
  split
  · split
    · exact le_max_left _ _
    · exact iw_nn _ _
  · exact le_rfl

lemma w2_step (q r k : ℕ) (hq : 1 ≤ q) (b : Bool) :
    ((k:ℚ)+1) * w2 q r k + (if b then v2 q (r+1) (k+1) else 0) ≤
      ((q+r:ℕ)+1:ℚ) * w2 q (r+1) (k+1) := by
  by_cases hk : k+1 < r
  · have hw : w2 q r k ≤ iw (q+r-1) k := by
      by_cases he : k = 0
      · subst k
        rw [w2_zero, iw_zero]
        exact credit_le _ _
      · simp [w2, he, hk]
    have co := (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (k:ℚ)+1)).trans_eq
      (iw_transport _ _ _ hq)
    have e1 : w2 q (r+1) (k+1) = iw (q+r) (k+1) := by simp [w2, hk, ← Nat.add_assoc]
    have e2 : v2 q (r+1) (k+1) = iw (q+r) (k+1) := by simp [v2, hk, ← Nat.add_assoc]
    rw [e1, e2]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> linarith [iw_nn (q+r) (k+1)]
  · have hw : w2 q r k ≤ if k ≤ r+1 then iw (q+r) k else 0 := by
      by_cases he : k = 0
      · subst k
        simpa [w2_zero, iw_zero] using credit_le q r
      · simp [w2,he,hk]
    have hv : v2 q (r+1) (k+1) = 0 := by simp [v2,hk]
    rw [hv, ite_self, add_zero]
    refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
    simp only [w2, Nat.succ_ne_zero, if_false, Nat.add_succ, Nat.succ_lt_succ_iff,
      Nat.succ_le_succ_iff, if_neg hk]
    split
    · exact le_of_eq (iw_step (q+r) k)
    · simp

lemma v2_along (q r k : ℕ) (hq : 1 ≤ q) :
    ((k:ℚ)+1) * v2 q r k ≤ (q+r:ℕ) * v2 q (r+1) (k+1) := by
  by_cases hk : k+1 < r
  · have hv : v2 q r k ≤ iw (q+r-1) k := by
      by_cases he : k = 0
      · subst k
        simpa [v2,hk,iw_zero] using plan_le q r
      · simp [v2,hk,he]
    have hh := (mul_le_mul_of_nonneg_left hv (show 0 ≤ (k:ℚ)+1 by positivity)).trans_eq
      (iw_transport q r k hq)
    simpa only [v2, Nat.succ_ne_zero, if_false, if_pos (show k+1+1 < r+1 by omega),
      Nat.add_succ, Nat.succ_sub_one] using hh
  · simp [v2,hk]

def fraction (r : ℕ) := frac (r-1)
def excess (r : ℕ) := extra (r-1)

def adjust (r : ℕ) (t : Test) := 2 * t (r+1) + t r
def ord2 (r : ℕ) (t : Test) := bulk r t + fraction r * adjust r t
def all2 (r : ℕ) (t : Test) := bulk r t + excess r * adjust r t
def hit2 (r : ℕ) (t : Test) := all2 r t - t 0 - t r

lemma adjust_nn (r : ℕ) (t : Test) (ht : Pos t) : 0 ≤ adjust r t :=
  add_nonneg (mul_nonneg (by norm_num) (ht _)) (ht _)

lemma ord2_next (r : ℕ) (t : Test) (ht : Pos t) :
    t 0 + ord2 r (sh t) + ord2 r (sh t) ≤ ord2 (r+1) t := by
  have hstep : fraction r + fraction r ≤ fraction (r+1) := by
    cases r with
    | zero => norm_num [fraction,frac]
    | succ r => exact frac_next r
  unfold ord2
  rw [bulk_succ, show adjust r (sh t) = adjust (r+1) t by rfl]
  linarith only [mul_le_mul_of_nonneg_right hstep (adjust_nn (r+1) _ ht)]

lemma all2_next (r : ℕ) (t : Test) (ht : Pos t) :
    t 0 + all2 r (sh t) + ord2 r (sh t) ≤ all2 (r+1) t := by
  have hstep : excess r + fraction r ≤ excess (r+1) := by
    cases r with
    | zero => norm_num [excess,extra,fraction,frac]
    | succ r => exact extra_next r
  unfold all2 ord2
  rw [bulk_succ, show adjust r (sh t) = adjust (r+1) t by rfl]
  linarith only [mul_le_mul_of_nonneg_right hstep (adjust_nn (r+1) _ ht)]

lemma hit2_next (r : ℕ) (t : Test) (ht : Pos t) :
    hit2 r (sh t) + ord2 r (sh t) ≤ hit2 (r+1) t := by
  unfold hit2
  rw [show sh t 0 = t 1 by rfl, show sh t r = t (r+1) by rfl]
  have hh := all2_next r t ht
  linarith only [hh, ht 1]

lemma fraction_nn (r : ℕ) : 0 ≤ fraction r := frac_nn _

lemma fraction_le (r : ℕ) : fraction r ≤ (2:ℚ)^r / 128 := by
  cases r with
  | zero => norm_num [fraction, frac]
  | succ r =>
    rw [fraction, Nat.succ_sub_one, frac, pow_succ]
    split
    · exact le_of_eq (by ring)
    · positivity

lemma bump (q r : ℕ) (hr : 2 * (r+1) < 7*q) :
    fraction r * (2 * ((r:ℚ)+1) + q) ≤ (1/16 * (2:ℚ)^r) * q := by
  have h : 2 * ((r:ℚ)+1) < 7*q := by exact_mod_cast hr
  exact (mul_le_mul (fraction_le r) (show 2 * ((r:ℚ)+1) + q ≤ 8*q by linarith)
    (by positivity) (by positivity)).trans_eq (by ring)

lemma bump_res (q r : ℕ) (hq : 20 ≤ q) (hr : 2 * (r+1) < 7*q) :
    excess r * (2 * ((r:ℚ)+1) + q) ≤ (1/10 * (2:ℚ)^r + 1) * q := by
  have hp : (20:ℚ) ≤ q := by exact_mod_cast hq
  have h1 : (r:ℚ)+1 ≤ 2^r := by
    exact_mod_cast (show r+1 ≤ 2^r from Nat.lt_two_pow_self)
  rw [excess, extra, max_mul_of_nonneg _ _ (by positivity : 0 ≤ 2 * ((r:ℚ)+1) + q)]
  apply max_le
  · linarith only [h1,mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (2:ℚ)^r)]
  · change fraction r * _ ≤ _
    exact (bump q r hr).trans (mul_le_mul_of_nonneg_right
      (by linarith [show 0 ≤ (2:ℚ)^r by positivity]) (Nat.cast_nonneg _))

lemma weighted_bump (q r : ℕ) (hq : 1 ≤ q) (c A : ℚ)
    (hc : c * (2 * ((r:ℚ)+1) + q) ≤ A * q) :
    c * adjust r (w2 q r) ≤ A * iw (q+r) r := by
  have hp : 0 < (q:ℚ) := by exact_mod_cast (by omega : 0 < q)
  rw [adjust, w2_last, w2_extra]
  apply le_of_mul_le_mul_left _ hp
  have hh := mul_le_mul_of_nonneg_right hc (iw_nn (q+r) r)
  linear_combination hh + (2*c) * iw_ratio q r hq

lemma d_upper2 (q r : ℕ) (hq : 20 ≤ q) (hr1 : 1 ≤ r) (hr : 2 * (r+1) < 7*q) :
    hit2 r (w2 q r) ≤ levy q r := by
  have hm : (∑ j ∈ Icc 1 r, (2:ℚ)^j * w2 q r j) ≤ mass q r := by
    apply sum_le_sum
    intro j hj
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    rw [w2, if_neg (by omega : j ≠ 0)]
    split
    · rw [iw_pow]
      exact x_mono (by omega : j ≤ q+j) (by omega : q+j ≤ q+r-1)
    · rw [if_pos (by omega : j ≤ r+1), iw_pow]
      exact x_mono (by omega : j ≤ q+j) (by omega : q+j ≤ q+r)
  have hd : δ q r ≤ mass q r := single_le_sum (f := δ q)
    (fun j _ => delta_nonneg q j) (mem_Icc.mpr ⟨hr1, le_rfl⟩)
  have hs := weighted_bump q r (by omega) _ _ (bump_res q r hq hr)
  rw [add_mul, one_mul, mul_assoc, iw_pow] at hs
  rw [hit2, all2, bulk_Icc, w2_last, levy]
  unfold δ at hd
  linarith only [hm, hd, hs]

lemma charge2 (q r : ℕ) (hq : 1 ≤ q) (hr : 2 * (r+1) < 7*q) :
    fraction r * adjust r (mulRank (w2 q r)) ≤
      ((r:ℚ)+1) * (1/16 * δ q r) := by
  have hh := weighted_bump q r hq _ _ (bump q r hr)
  rw [mul_assoc, iw_pow] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (r:ℚ)+1))
  unfold adjust mulRank
  rw [Nat.cast_succ, w2_last]
  linarith only [mul_nonneg (fraction_nn r) (iw_nn (q+r) r)]

lemma inner2 (q s : ℕ) :
    (∑ j ∈ Icc 1 (s-1), (2:ℚ)^j * mulRank (w2 q (s+1)) j) ≤
      ((q+(s+1):ℕ)+1:ℚ) * TreeTail.inner (q+1) (s+1) := by
  unfold TreeTail.inner
  rw [mul_sum, show s+1-2 = s-1 by omega, show q+1+(s+1)-2 = q+s by omega,
    show ((q+1:ℕ):ℚ)+(s+1:ℕ)-1 = ((q+(s+1):ℕ):ℚ) by push_cast; ring]
  apply sum_le_sum
  intro j hj
  obtain ⟨h1,h2⟩ := mem_Icc.mp hj
  have he : w2 q (s+1) j = iw (q+s) j := by
    rw [w2, if_neg (by omega : j ≠ 0), if_pos (by omega : j+1 < s+1),
      show q+(s+1)-1 = q+s by omega]
  have hp : 0 < ((q+(s+1):ℕ):ℚ) := by positivity
  have ht := div_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℚ) j) (x_nonneg (q+s) j)) hp.le
  rw [mulRank, he, mul_left_comm, iw_pow]
  have hi := mul_div_cancel₀ ((j:ℚ) * x (q+s) j) hp.ne'
  linarith only [ht,hi]

lemma bulk2 (q s : ℕ) :
    bulk (s+1) (mulRank (w2 q (s+1))) =
      (∑ j ∈ Icc 1 (s-1), (2:ℚ)^j * mulRank (w2 q (s+1)) j) +
      (s:ℚ) * δ (q+1) s + ((s:ℚ)+1) * δ q (s+1) := by
  rw [bulk_Icc, sum1_succ]
  have he : (∑ j ∈ Icc 1 s, (2:ℚ)^j * mulRank (w2 q (s+1)) j) =
      (∑ j ∈ Icc 1 (s-1), (2:ℚ)^j * mulRank (w2 q (s+1)) j) +
      (s:ℚ) * δ (q+1) s := by
    cases s with
    | zero => simp
    | succ k =>
      rw [sum1_succ, Nat.succ_sub_one, mulRank, w2, if_neg (by omega : k+1 ≠ 0),
        if_neg (by omega : ¬k+1+1 < k+1+1), if_pos (by omega : k+1 ≤ k+1+1+1),
        δ, show q+1+(k+1) = q+(k+1+1) by omega, ← iw_pow]
      ring
  rw [he, mulRank, Nat.cast_zero, zero_mul, zero_add, mulRank, w2_last, show δ q (s+1) = x (q+(s+1)) (s+1) by rfl, ← iw_pow]
  push_cast
  ring

lemma c_upper2 (q r : ℕ) (hq : 1 ≤ q) (hr : 2 * (r+1) < 7*q) :
    ord2 r (mulRank (w2 q r)) ≤ ((q+r:ℕ)+1:ℚ) * penalty q r := by
  cases r with
  | zero => simp [ord2, bulk, mulRank, fraction, frac, penalty]
  | succ s =>
    have hl := δ_link (q+1) s
    rw [show q+1+s = q+(s+1) by omega] at hl
    have hm := δ_link q (s+1)
    have hc := charge2 q (s+1) hq hr
    rw [Nat.cast_succ s] at hm hc
    rw [ord2, bulk2, penalty, if_neg (by omega : s+1 ≠ 0)]
    linarith only [inner2 q s, hl, hm, hc, delta_nonneg (q+1) s, delta_nonneg q (s+1)]

def begin2 (r : ℕ) : Bool := decide (7 ≤ r)

lemma head2 (q r : ℕ) (hq : 1 ≤ q) (hr : 2 * (r+1) < 7*q) :
    ((q+r:ℕ)+1:ℚ) * w2 q (r+1) 0 + ord2 r (mulRank (w2 q r)) ≤
      (q+r:ℕ) * w2 q r 0 + (if begin2 (r+1) then v2 q (r+1) 0 else 0) := by
  have hb : credit q (r+1) = credit q r - loss2 q (r+1) := by
    rw [credit, sum1_succ, credit]
    ring
  have hp : 0 < ((q+r:ℕ)+1:ℚ) := by positivity
  have hl : ((q+r:ℕ)+1:ℚ) * loss2 q (r+1) =
      ((q+r:ℕ)+1:ℚ) * penalty q r + (if r+1 ≤ 6 then 1 else levy q r) := by
    rw [loss2, toll2, Nat.succ_sub_one, levy, mul_add,
      show ((q:ℚ)+↑(r+1:ℕ)) = (q+r:ℕ)+1 by push_cast; ring, mul_div_cancel₀ _ hp.ne']
  rw [w2_zero, w2_zero, hb]
  have hu := c_upper2 q r hq hr
  by_cases hx : r+1 ≤ 6
  · rw [if_pos hx] at hl
    rw [if_neg (by simp [begin2]; omega : ¬ begin2 (r+1) = true)]
    linarith only [hl, hu, credit_le q r]
  · rw [if_neg hx] at hl
    rw [if_pos (by simp [begin2]; omega : begin2 (r+1) = true), v2_zero _ _ (by omega)]
    have ha : credit q r - levy q r ≤ plan q (r+1) := le_max_right _ _
    linarith only [hl, hu, ha]

lemma plan_start (q : ℕ) (hq : 1 ≤ q) :
    plan q 2 ≤ 1 - iw q 1 := by
  have hp : (1:ℚ) ≤ q := by exact_mod_cast hq
  have hp' : (0:ℚ) < q := by linarith
  have h0 : iw q 1 ≤ 1 := by
    rw [iw, Nat.choose_one_right, div_le_iff₀ hp', one_mul]
    exact hp
  have h1 : iw q 1 ≤ levy q 1 := by
    simp [levy, mass, δ, x, iw]
    field_simp
    linarith
  exact max_le (sub_nonneg.mpr h0) (sub_le_sub (credit_le _ _) h1)

lemma allow2 (r : ℕ) (hs : begin2 (r+1) = true) (t : Test) :
    all2 (r+1) t ≤ ord2 (r+1) t := by
  have hh : 7 ≤ r+1 := of_decide_eq_true hs
  have h1 : 1 ≤ frac r := by
    rw [frac, if_pos (by omega)]
    have h := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show 6 ≤ r by omega)
    norm_num at h
    linarith
  rw [all2, ord2, fraction, excess, Nat.succ_sub_one, extra, max_eq_right h1]

lemma init2 {α : Type} [DecidableEq α] (q : ℕ) (hq : 1 ≤ q) (hw : Pos (w2 q 0)) :
    Reserved α q 1 (w2 q 0) (v2 q 1) (1 - iw q 1) (hit2 1) (all2 1) := by
  apply startK2 (J := 1) hw (v2_nn q 1)
  · simp
  · rw [w2_zero, credit]
    simpa using iw_nn q 1
  · have hq0 : (0:ℚ) < q := by exact_mod_cast hq
    simp [w2, iw]
    field_simp
    exact le_rfl
  · intro t ht j hj
    simp at hj
    subst j
    norm_num [hit2, all2, bulk, sum_range_succ, excess, extra, frac, adjust]
    linarith [ht 1]
  · intro t ht j hj
    simp at hj
    subst j
    norm_num [all2, bulk, sum_range_succ, excess, extra, frac, adjust]
    linarith [ht 1,ht 0]

theorem embed (q d : ℕ) (hq : 20 ≤ q) (hd : 2*d < 7*q) (hd1 : 1 ≤ d)
    (hb : bound q d < 1) : AdmitsMonotoneEmbedding d (q+d) := by
  have hq1 : 1 ≤ q := by omega
  have hc : 0 < credit q d := sub_pos.mpr ((loss2_le q d hd1).trans_lt hb)
  apply Routes.embed (W := w2 q) (V := fun _ : Unit => v2 q) (on := begin2)
    (request := fun _ => ()) (a := fun _ => 1 - iw q 1)
    (C := ord2) (D := fun _ => hit2) (E := fun _ => all2)
  refine ⟨hq1, fun r hr => w2_nn q d r hc hr, fun _ r _ => v2_nn q r,
    by rwa [w2_zero], fun r hr => head2 q r hq1 (by omega),
    fun r _ k => w2_step q r k hq1 _, ?_, by simp [begin2], ?_,
    fun _ r _ _ k => v2_along q r k hq1, ?_, ?_, fun r _ => ord2_next r,
    fun _ r _ _ => hit2_next r, fun _ r _ _ => all2_next r, fun r _ hs t _ => allow2 r hs t⟩
  · intro _ _ α _
    exact init2 q hq1 (w2_nn q d 0 hc (Nat.zero_le _))
  · intro _ r hr _
    rw [v2_zero _ _ (by omega), threshold]
    split
    · next e => subst r; exact plan_start q hq1
    · next h =>
      rw [v2_zero q r (by omega)]
      exact plan_anti q (Nat.le_succ r)
  · intro _ r hr hr' hp
    rw [v2_zero _ _ (by omega), plan, Nat.succ_sub_one] at hp ⊢
    rw [max_eq_right (by exact le_of_lt (lt_of_not_ge (fun h => by
      rw [max_eq_left h] at hp
      exact (lt_irrefl _ hp)))), w2_zero]
    linarith only [d_upper2 q r hq hr (by omega)]
  · intro t _
    simp [ord2, bulk, fraction, frac]

end TreeShift

-- Above the cutoff the loss is strictly less than one by rational
-- estimates. Below it, multiply by factorials to check the same inequality
-- by integer arithmetic at the indicated endpoint for each surplus.

namespace TreeShift
open OMA.S_mo_168099 Finset TreeTail

def cap2 (q r : ℕ) : ℚ :=
  (min r 6 : ℕ) / (q:ℚ) + 11/10 * (9/4 / q * ((r:ℚ)/q) +
    3 * (2 * late q r / (4*q)))

lemma toll2_step (q i : ℕ) (hq : 100 ≤ q)  :
    cap2 q i + toll2 q (i+1) ≤ cap2 q (i+1) := by
  have hp : 0 < (q:ℚ) := by exact_mod_cast (show 0 < q by omega)
  have ha : 1 / ((q:ℚ)+i+1) ≤ ((i:ℚ)+1)/q - (i:ℚ)/q := by
    rw [← sub_div, add_sub_cancel_left]
    exact div_le_div_of_nonneg_left (by norm_num) hp (by linarith)
  have hb := late_charge q i hq
  have he := mul_le_mul_of_nonneg_left ha (show (0:ℚ) ≤ 9/4 / q by positivity)
  have ht : toll2 q (i+1) ≤
      ((min (i+1) 6 : ℕ) : ℚ) / q - ((min i 6 : ℕ) : ℚ) / q +
      11/10 * (9/4 / q * (1/((q:ℚ)+i+1)) + 3 * (late q i / ((q:ℚ)+i+1))) := by
    unfold toll2
    have hz := late_nonneg q i
    by_cases h : i+1 ≤ 6
    · rw [if_pos h, min_eq_left h, min_eq_left (by omega : i ≤ 6)]
      push_cast
      rw [← add_assoc]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [← sub_div, add_sub_cancel_left]
      exact div_le_div_of_nonneg_left (by norm_num) hp (by linarith)
    · rw [if_neg h, min_eq_right (by omega : 6 ≤ i+1), min_eq_right (by omega : 6 ≤ i),
          sub_self, zero_add, Nat.add_sub_cancel]
      push_cast
      rw [← add_assoc]
      calc
        _ ≤ 11/10 * (9/4 / q + 3 * late q i) / ((q:ℚ)+i+1) := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (late_mass q i hq) (by norm_num)) (by positivity)
        _ = _ := by ring
  unfold cap2
  rw [Nat.cast_succ]
  rw [mul_sub, sub_div] at hb
  rw [mul_sub] at he
  linarith only [ht, he, hb]

lemma toll2_sum (q d : ℕ) (hq : 100 ≤ q)  :
    (∑ i ∈ Icc 1 d, toll2 q i) ≤ cap2 q d := by
  induction d with
  | zero => simp [cap2, late]
  | succ d ih =>
    rw [sum1_succ]
    exact (add_le_add_left ih _).trans (toll2_step q d hq)


lemma bound_large (q d : ℕ) (hq : 100 ≤ q) (h : SatisfiesLeafCount d (d + q - 1)) :
    bound q d < 1 := by
  have hd := depth_bound q d (by omega) h
  have hp : 100 ≤ (q:ℚ) := by exact_mod_cast hq
  have hp' : 100 ≤ ((q+1:ℕ):ℚ) := by exact_mod_cast (show 100 ≤ q+1 by omega)
  have hu : late q d ≤ 3/8 := by
    rw [late]
    split
    · exact delta_bound q d (by omega) h (by omega)
    · norm_num
  have h1 := late_mass q d hq
  have h2 := late_mass (q+1) (d-1) (by omega)
  have h3 := late_mass (q+1) (d-3) (by omega)
  have ht : 9/4 / (q:ℚ) ≤ 9/4 / 100 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp
  have ht' : 9/4 / ((q+1:ℕ):ℚ) ≤ 9/4 / 100 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp'
  have hm : ((min d 6:ℕ):ℚ) ≤ 6 := by exact_mod_cast min_le_right d 6
  have hh : (d:ℚ) / q ≤ 7/2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num), mul_comm _ (2:ℚ)]
    exact_mod_cast hd.le
  have h5 : (∑ i ∈ Icc 1 d, toll2 q i) ≤ 6/100 +
      11/10 * (9/4 / 100 * (7/2) + 3 * (2 * (3/8) / (4*100))) := by
    refine (toll2_sum q d hq).trans ?_
    unfold cap2
    gcongr
  unfold bound
  linarith only [h1,h2,h3,h5,ht,ht',hu,delta_nonneg q 1,late_shift q d,late_shift_three q d]

def covered (q : ℕ) : Bool := decide (q = 25 ∨ q = 27 ∨ q = 30 ∨ 32 ≤ q)

def unitN (n j : ℕ) : ℕ := 2^j * j.factorial * (n-j).factorial

def massN (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (q+i+1) * massN q i + unitN (q+i+1) (i+1)

def tollN (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (q+i+1) * tollN q i + (if i+1 ≤ 6 then 10 * (q+i).factorial else 11 * massN q i)


def verifyN (q k : ℕ) : Bool :=
  decide ((q+1) * (160 * ((q+k+3)*(q+k+2)*massN (q+1) k) +
    80 * massN (q+1) (k+2) + 85 * massN q (k+3) + 16 * tollN q (k+3)) <
    (160*(q+1)+170) * (q+k+3).factorial)

lemma unitN_eq (n j : ℕ) (hj : j ≤ n) :
    (unitN n j : ℚ) = n.factorial * x n j := by
  have hc : 0 < (n.choose j : ℚ) := by exact_mod_cast Nat.choose_pos hj
  have he := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_factorial_mul_factorial hj)
  push_cast at he
  unfold unitN x
  push_cast
  rw [← he]
  field_simp

lemma massN_eq (q i : ℕ) : (massN q i : ℚ) = (q+i).factorial * mass q i := by
  induction i with
  | zero => simp [massN, mass]
  | succ i ih =>
    rw [massN, mass_succ, Nat.cast_add, Nat.cast_mul, ih, unitN_eq _ _ (by omega), δ,
      ← Nat.add_assoc q i 1, Nat.factorial_succ, Nat.cast_mul]
    ring

lemma tollN_eq (q i : ℕ) :
    (tollN q i : ℚ) = 10 * (q+i).factorial * ∑ r ∈ Icc 1 i, toll2 q r := by
  induction i with
  | zero => simp [tollN]
  | succ i ih =>
    rw [tollN, Nat.cast_add, Nat.cast_mul, ih, sum1_succ, toll2, Nat.succ_sub_one,
      ← Nat.add_assoc q i 1, Nat.factorial_succ]
    have hp : (0:ℚ) < q+i+1 := by positivity
    by_cases h : i+1 ≤ 6
    · rw [if_pos h, if_pos h]
      push_cast
      rw [← add_assoc (q:ℚ) i 1]
      field_simp
    · rw [if_neg h, if_neg h, Nat.cast_mul, massN_eq]
      push_cast
      rw [← add_assoc (q:ℚ) i 1]
      field_simp


lemma verifyN_spec (q k : ℕ) (h : verifyN q k = true) :
    bound q (k+3) < 1 := by
  have hu : ((q+1:ℕ):ℚ) * (160 * (((q+k+3:ℕ):ℚ) * (q+k+2:ℕ) * (massN (q+1) k : ℚ)) +
      80 * massN (q+1) (k+2) + 85 * massN q (k+3) + 16 * tollN q (k+3)) <
      (160 * ((q+1:ℕ):ℚ) + 170) * (q+k+3).factorial := by
    exact_mod_cast of_decide_eq_true h
  rw [massN_eq, massN_eq, massN_eq, tollN_eq, show q+1+(k+2) = q+k+3 by omega,
      show q+(k+3) = q+k+3 by omega, show q+1+k=q+k+1 by omega,
      Nat.factorial_succ (q+k+2), Nat.cast_mul, Nat.factorial_succ (q+k+1), Nat.cast_mul] at hu
  have hp : 0 < ((q+k+3:ℕ):ℚ) * (q+k+2:ℕ) * (q+k+1).factorial := by
    have hf : 0 < ((q+k+1).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
    positivity
  have hv : ((q+1:ℕ):ℚ) * (160 * mass (q+1) k + 80 * mass (q+1) (k+2) +
      85 * mass q (k+3) + 16 * (10 * ∑ i ∈ Icc 1 (k+3), toll2 q i)) <
      160 * ((q+1:ℕ):ℚ) + 170 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [hu]
  have he : ((q+1:ℕ):ℚ) * δ q 1 = 2 := by
    rw [δ, x, Nat.choose_one_right, pow_one, mul_div_cancel₀ _ (by positivity)]
  unfold bound
  rw [Nat.add_sub_cancel, show k+3-1=k+2 by omega]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ ((q+1:ℕ):ℚ) by positivity)
  linarith only [hv,he]

lemma bound_mono (q : ℕ) : Monotone (bound q) := by
  intro i j hij
  have hs : (∑ r ∈ Icc 1 i, toll2 q r) ≤ ∑ r ∈ Icc 1 j, toll2 q r := by
    apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hij)
    intro r _ _
    have hp := mass_nonneg q (r-1)
    unfold toll2
    split <;> positivity
  unfold bound
  linarith only [hs, mass_mono q hij, mass_mono (q+1) (Nat.sub_le_sub_right hij 3),
    mass_mono (q+1) (Nat.sub_le_sub_right hij 1)]

def endpoint (q : ℕ) : ℕ :=
  ([73, 77, 80, 84, 87, 90, 94, 97, 100, 104,
    107, 110, 114, 117, 121, 124, 127, 131, 134, 137,
    141, 144, 148, 151, 154, 158, 161, 165, 168, 171,
    175, 178, 181, 185, 188, 192, 195, 198, 202, 205,
    209, 212, 215, 219, 222, 225, 229, 232, 236, 239,
    242, 246, 249, 253, 256, 259, 263, 266, 269, 273,
    276, 280, 283, 286, 290, 293, 297, 300, 303, 307,
    310, 314, 317, 320, 324] : List ℕ).getD (q-25) 0

def valid (q : ℕ) : Bool := !covered q ||
  (TreeBounds.pass q (endpoint q + 3) && verifyN q (endpoint q))

def block (start len : ℕ) : Bool := (List.range len).all fun i => valid (start+i)

lemma valid_of_block {q start len : ℕ} (hl : start ≤ q) (hu : q < start+len)
    (hb : block start len = true) : valid q = true := by
  have h1 := List.all_eq_true.mp hb (q-start) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le hl] using h1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma valid_0 : block 0 10 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma valid_10 : block 10 10 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma valid_20 : block 20 10 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma valid_30 : block 30 10 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma valid_40 : block 40 10 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma valid_50 : block 50 10 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma valid_60 : block 60 10 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma valid_70 : block 70 10 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma valid_80 : block 80 10 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma valid_90 : block 90 10 = true := by decide +kernel

lemma valid_all (q : ℕ) (hq : q < 100) : valid q = true := by
  by_cases h0 : q < 10
  · exact valid_of_block (by omega) (by omega) valid_0
  by_cases h10 : q < 20
  · exact valid_of_block (by omega) (by omega) valid_10
  by_cases h20 : q < 30
  · exact valid_of_block (by omega) (by omega) valid_20
  by_cases h30 : q < 40
  · exact valid_of_block (by omega) (by omega) valid_30
  by_cases h40 : q < 50
  · exact valid_of_block (by omega) (by omega) valid_40
  by_cases h50 : q < 60
  · exact valid_of_block (by omega) (by omega) valid_50
  by_cases h60 : q < 70
  · exact valid_of_block (by omega) (by omega) valid_60
  by_cases h70 : q < 80
  · exact valid_of_block (by omega) (by omega) valid_70
  by_cases h80 : q < 90
  · exact valid_of_block (by omega) (by omega) valid_80
  exact valid_of_block (by omega) (by omega) valid_90

lemma medium (q d : ℕ) (hcase : q = 25 ∨ q = 27 ∨ q = 30 ∨ 32 ≤ q)
    (h : SatisfiesLeafCount d (d+q-1)) : bound q d < 1 := by
  by_cases hq : q < 100
  · have ht := valid_all q hq
    have hv : covered q = true := decide_eq_true hcase
    simp only [valid, hv, Bool.not_true, Bool.false_or, Bool.and_eq_true] at ht
    have hd := TreeBounds.of_pass q (endpoint q + 3) d (by omega) ht.1 h
    exact (bound_mono q hd).trans_lt (verifyN_spec q (endpoint q) ht.2)
  · exact bound_large q d (by omega) h

end TreeShift

-- The remaining surpluses use a more precise recurrence. To bound the
-- size of kernel computations, pack a vector as digits of a natural number.
-- A reversed product gives its dot product with the vector of rank charges.
-- The digit bounds below rule out carries into every digit used.

namespace TreePack
open Finset
def digit (B p j : ℕ) := (p / B^j) % B
def revPack (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | k+1 => f (k+1) + B * revPack B f k
lemma digit_succ (B p i : ℕ) : digit B p (i+1) = digit B (p/B) i := by
  simp only [digit,Nat.div_div_eq_div_mul,pow_succ']
lemma head {B p a : ℕ} (ha : a < B) : digit B (a+B*p) 0 = a := by
  simp [digit,Nat.mod_eq_of_lt ha]
lemma shift {B p a i : ℕ} (ha : a < B) : digit B (a+B*p) (i+1) = digit B p i := by
  rw [digit_succ, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha,zero_add]
lemma plus {B p v i : ℕ} (hB : 2 ≤ B) (h : ∀ j ≤ i, digit B p j + digit B v j < B) :
    digit B (p+v) i = digit B p i + digit B v i := by
  have e : p%B + v%B < B := by simpa [digit] using h 0 (by omega)
  induction i generalizing p v with
  | zero => simpa [digit] using (Nat.add_mod p v B).trans (Nat.mod_eq_of_lt e)
  | succ i ih =>
    rw [digit_succ, digit_succ, digit_succ,Nat.add_div (by omega : 0 < B),if_neg (by omega),add_zero]
    have hi : ∀ j ≤ i, digit B (p/B) j + digit B (v/B) j < B := by
      intro j hj
      rw [← digit_succ, ← digit_succ]
      exact h _ (by omega)
    exact ih hi (by simpa [digit] using hi 0 (by omega))
lemma times {B p i a : ℕ} (hB : 2 ≤ B) (h : ∀ j ≤ i, digit B p j * a < B) :
    digit B (p*a) i = digit B p i * a := by
  induction a generalizing i with
  | zero => simp [digit]
  | succ a ih =>
    have z (j : ℕ) (hj : j ≤ i) : digit B (p*a) j = digit B p j * a := by
      apply ih
      intro k hk
      have q := h k (by omega)
      rw [Nat.mul_succ] at q
      omega
    rw [Nat.mul_succ, Nat.mul_succ, plus hB, z i le_rfl]
    intro j hj
    rw [z j hj, ← Nat.mul_succ]
    exact h j hj
lemma dot_aux {B p k C : ℕ} (f : ℕ → ℕ) (hB : 2 ≤ B) (hp : ∀ j ≤ k, digit B p j ≤ C)
    (hc : C * (∑ j ∈ range (k+1), f j) < B) :
    (∀ j ≤ k, digit B (p * revPack B f k) j ≤ C * (∑ j ∈ range (k+1), f j)) ∧
    (∑ j ∈ range (k+1), digit B p j * f j) = digit B (p * revPack B f k) k := by
  induction k with
  | zero =>
    have c : C * f 0 < B := by simpa using hc
    have t : digit B (p * f 0) 0 = digit B p 0 * f 0 :=
      times hB (fun j hj => (Nat.mul_le_mul_right _ (hp j hj)).trans_lt c)
    simp [revPack,t,Nat.mul_le_mul_right (f 0) (hp 0 le_rfl)]
  | succ k ih =>
    rw [sum_range_succ, Nat.mul_add] at hc
    obtain ⟨lo,eq⟩ := ih (fun j hj => hp j (by omega)) (by omega)
    have d (j : ℕ) (hj : j ≤ k+1) :
        digit B (p * f (k+1)) j = digit B p j * f (k+1) :=
      times hB (fun a ha => (Nat.mul_le_mul_right _ (hp a (by omega))).trans_lt (by omega))
    have z (j : ℕ) (hj : j ≤ k+1) :
        digit B (B * (p * revPack B f k)) j ≤ C * (∑ i ∈ range (k+1), f i) := by
      cases j with
      | zero => simp [digit]
      | succ j =>
        rw [← zero_add (B * (p * revPack B f k)), shift (by omega)]
        exact lo j (by omega)
    have t (j : ℕ) (hj : j ≤ k+1) :
        digit B (p * revPack B f (k+1)) j =
          digit B p j * f (k+1) + digit B (B * (p * revPack B f k)) j := by
      rw [revPack, mul_add, Nat.mul_left_comm p B, plus hB, d _ hj]
      intro a ha
      have ia : a ≤ k+1 := by omega
      rw [d _ ia]
      have x := Nat.mul_le_mul_right (f (k+1)) (hp a ia)
      have y := z _ ia
      omega
    constructor
    · intro j hj
      rw [t j hj, sum_range_succ, mul_add, add_comm]
      exact Nat.add_le_add (z j hj) (Nat.mul_le_mul_right _ (hp j hj))
    · rw [sum_range_succ, eq, t _ le_rfl, ← zero_add (B * (p * revPack B f k)),
        shift (by omega), add_comm]
theorem dot {B p k C : ℕ} (f : ℕ → ℕ) (hB : 2 ≤ B) (hp : ∀ j ≤ k, digit B p j ≤ C)
    (hc : C * (∑ j ∈ range (k+1), f j) < B) :
    (∑ j ∈ range (k+1), digit B p j * f j) = digit B (p * revPack B f k) k :=
  (dot_aux f hB hp hc).2
def pack (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => f 0 + B * pack B (fun j => f (j+1)) k
lemma pack_eq {B : ℕ} (f : ℕ → ℕ) (k : ℕ) (h : ∀ j, f j < B)
    (hz : ∀ j, k ≤ j → f j = 0) (i : ℕ) : digit B (pack B f k) i = f i := by
  induction k generalizing f i with
  | zero => simp [pack,digit,hz i (Nat.zero_le _)]
  | succ k ih =>
    rw [pack]
    cases i with
    | zero => exact head (h 0)
    | succ i =>
      rw [shift (h 0)]
      exact ih (fun j => f (j+1)) (fun _ => h _) (fun j hj => hz (j+1) (by omega)) i
end TreePack

-- The first component of counts bounds the number shifted in an
-- ordinary tree. The second accumulates the smaller subtrees attached to
-- the reserved path. A terminal jump may add up to four extra coordinates.

namespace TreeMid
open Finset Spine

def on (r : ℕ) : Bool := decide (3 ≤ r)
def ask (r : ℕ) : Bool := decide (7 ≤ r)
def force (z : Bool) : ℕ := if z then 2 else 1
def pen (z : Bool) : ℕ := if z then 1 else 0

def counts (f : Bool → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | r+1 =>
    let p := counts f r
    let a := p.1 + p.2
    (if on (r+1) then max (2*p.1) (a + f (ask (r+1))) else 2*p.1, a)

def peak (r : ℕ) (t : Test) : ℚ :=
  max (max (t (r+1)) (t (r+2))) (max (t (r+3)) (t (r+4)))

def surcharge (r u v : ℕ) (t : Test) : ℚ :=
  u * max 0 (peak r t - t r) + v * max 0 (t r - t (r-1))

def cost (r : ℕ) (t : Test) : ℚ :=
  (∑ j ∈ range (r+1), (2:ℚ)^j * t j) +
    surcharge r (counts force r).1 (counts pen r).1 t

def hit (z : Bool) (r : ℕ) (t : Test) : ℚ :=
  (∑ j ∈ range (r+1), ((2:ℚ)^j - 1) * t j) + force z * peak r t +
    surcharge r (counts force r).2 (counts pen r).2 t

def totalCost (z : Bool) (r : ℕ) (t : Test) : ℚ :=
  hit z r t + ∑ j ∈ range (r - pen z), t j

lemma peak_shift (r : ℕ) (t : Test) : peak r (sh t) = peak (r+1) t := rfl

lemma counts_double (f : Bool → ℕ) (r : ℕ) :
    (counts f r).1 + (counts f r).1 ≤ (counts f (r+1)).1 := by
  rw [counts, ← two_mul]
  simp only
  split
  · exact le_max_left _ _
  · exact le_rfl

lemma counts_req (f : Bool → ℕ) (r : ℕ) (hon : on (r+1) = true) :
    (counts f (r+1)).2 + f (ask (r+1)) ≤ (counts f (r+1)).1 := by
  simp only [counts, hon, if_true]
  exact le_max_right _ _

lemma counts_hist (f : Bool → ℕ) (r : ℕ) :
    (counts f (r+1)).2 = (counts f r).2 + (counts f r).1 := by
  simp only [counts]
  exact add_comm _ _

lemma surcharge_sh (r u v : ℕ) (t : Test) (hr : 1 ≤ r ∨ v = 0) :
    surcharge r u v (sh t) = surcharge (r+1) u v t := by
  unfold surcharge
  rw [peak_shift]
  unfold sh
  rcases hr with hr | rfl
  · rw [Nat.sub_add_cancel hr, Nat.add_sub_cancel]
  · simp

lemma surcharge_add (r u₁ v₁ u₂ v₂ : ℕ) (t : Test) :
    surcharge r (u₁+u₂) (v₁+v₂) t =
      surcharge r u₁ v₁ t + surcharge r u₂ v₂ t := by
  unfold surcharge
  push_cast
  ring

lemma surcharge_le {u₁ v₁ u₂ v₂ : ℕ} (r : ℕ) (t : Test) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    surcharge r u₁ v₁ t ≤ surcharge r u₂ v₂ t := by
  exact add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (le_max_left _ _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) (le_max_left _ _))

lemma cost_base (t : Test) (_ht : Pos t) : t 0 ≤ cost 0 t := by
  simp [cost, counts, surcharge]

lemma cost_pair (r : ℕ) (t : Test) (_ht : Pos t) :
    t 0 + cost r (sh t) + cost r (sh t) ≤ cost (r+1) t := by
  have hsum :
      (∑ j ∈ range (r+1+1), (2:ℚ)^j * t j) =
      t 0 + (∑ j ∈ range (r+1), (2:ℚ)^j * sh t j) +
        ∑ j ∈ range (r+1), (2:ℚ)^j * sh t j := by
    rw [sum_range_succ', pow_zero, one_mul, add_comm, add_assoc, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [pow_succ]
    unfold sh
    ring
  have hs := surcharge_le (r+1) t (counts_double force r) (counts_double pen r)
  rw [surcharge_add] at hs
  unfold cost
  rw [hsum, surcharge_sh r _ _ t (by cases r <;> simp [counts])]
  linarith only [hs]

lemma hit_next (z : Bool) (r : ℕ) (hr : 1 ≤ r) (t : Test) (_ht : Pos t) :
    hit z r (sh t) + cost r (sh t) ≤ hit z (r+1) t := by
  have hsum :
      (∑ j ∈ range (r+1+1), ((2:ℚ)^j-1) * t j) =
      (∑ j ∈ range (r+1), ((2:ℚ)^j-1) * sh t j) +
        ∑ j ∈ range (r+1), (2:ℚ)^j * sh t j := by
    rw [sum_range_succ', pow_zero, sub_self, zero_mul, add_zero, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [pow_succ]
    unfold sh
    ring
  unfold hit cost
  rw [hsum, peak_shift, counts_hist force, counts_hist pen, surcharge_add,
    surcharge_sh _ _ _ _ (Or.inl hr), surcharge_sh _ _ _ _ (Or.inl hr)]
  exact le_of_eq (by ring)

lemma total_next (z : Bool) (r : ℕ) (hr : 1 ≤ r) (t : Test) (ht : Pos t) :
    t 0 + totalCost z r (sh t) + cost r (sh t) ≤ totalCost z (r+1) t := by
  have hp : pen z ≤ 1 := by cases z <;> decide
  have hpath : (∑ j ∈ range (r+1 - pen z), t j) =
      (∑ j ∈ range (r - pen z), sh t j) + t 0 := by
    rw [show r+1 - pen z = (r - pen z)+1 by omega, sum_range_succ']
    rfl
  unfold totalCost
  rw [hpath]
  linarith only [hit_next z r hr t ht]

lemma force_le (z : Bool) (r : ℕ) (t : Test) :
    force z * peak (r+1) t - t (r+1) - pen z * t r ≤
      surcharge (r+1) (force z) (pen z) t := by
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (le_max_right 0 (peak (r+1) t - t (r+1)))
      (Nat.cast_nonneg (force z) : (0 : ℚ) ≤ _))
    (mul_le_mul_of_nonneg_left (le_max_right 0 (t (r+1) - t (r+1-1)))
      (Nat.cast_nonneg (pen z) : (0 : ℚ) ≤ _)))
  rw [Nat.add_sub_cancel, show force z = pen z + 1 by cases z <;> rfl]
  push_cast
  exact le_of_eq (by ring)

lemma allow (r : ℕ) (hon : on (r+1) = true) (t : Test) (_ht : Pos t) :
    totalCost (ask (r+1)) (r+1) t ≤ cost (r+1) t := by
  have hsum :
      (∑ j ∈ range (r+1+1), ((2:ℚ)^j-1) * t j) =
      (∑ j ∈ range (r+1+1), (2:ℚ)^j * t j) -
        ∑ j ∈ range (r+1+1), t j := by
    simp_rw [sub_mul, one_mul, sum_sub_distrib]
  have hpath (z : Bool) :
      (∑ j ∈ range (r+1 - pen z), t j) + t (r+1) + pen z * t r =
        ∑ j ∈ range (r+1+1), t j := by
    cases z <;> simp [pen, sum_range_succ]
    ring
  have hs := surcharge_le (r+1) t (counts_req force r hon) (counts_req pen r hon)
  rw [surcharge_add] at hs
  unfold totalCost hit cost
  rw [hsum, ← hpath (ask (r+1))]
  linarith only [hs, force_le (ask (r+1)) r t]

lemma le_peak (r : ℕ) (t : Test) (j : ℕ) (hj : j ∈ Icc 1 4) :
    t (r+j) ≤ peak r t := by
  unfold peak
  obtain ⟨h1,h4⟩ := mem_Icc.mp hj
  interval_cases j
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

lemma hit_one (z : Bool) (t : Test) :
    hit z 1 t = t 1 + force z * peak 1 t := by
  norm_num [hit, counts, surcharge, sum_range_succ]

lemma total_one (z : Bool) (t : Test) :
    totalCost z 1 t = t 1 + force z * peak 1 t + (if z then 0 else t 0) := by
  unfold totalCost
  rw [hit_one]
  cases z <;> simp [pen]

lemma start {α : Type} [DecidableEq α] (q : ℕ) (z : Bool) (w v : Test) (a : ℚ)
    (hw : Pos w) (hv : Pos v) (hv0 : z = false → a ≤ v 0) (hw0 : a ≤ w 0)
    (hmax : ∀ j ∈ Icc 1 4, w j ≤ w 1)
    (hsum : a + (if z then w 1 else 0) ≤ ∑ j ∈ Icc 1 4, (q.choose j : ℚ) * w j) :
    Reserved α q 1 w v a (hit z 1) (totalCost z 1) := by
  have hp (t : Test) (j : ℕ) (hj : j ∈ Icc 1 4) : t (j+1) ≤ peak 1 t := by
    simpa only [Nat.add_comm 1 j] using le_peak 1 t j hj
  cases z
  · apply startK1 (J := 4) hw hv (hv0 rfl) hw0 (by simpa using hsum)
    · intro t _ j hj
      simp only [hit_one, force, Bool.false_eq_true, if_false, Nat.cast_one, one_mul]
      exact add_le_add_right (hp t j hj) _
    · intro t _ j hj
      simp only [total_one, force, Bool.false_eq_true, if_false, Nat.cast_one, one_mul]
      linarith only [hp t j hj]
  · apply startK2 (J := 4) hw hv hmax hw0 (by simpa using hsum)
    · intro t _ j hj
      simp only [hit_one, force, if_true, Nat.cast_ofNat]
      linarith only [hp t j hj]
    · intro t _ j hj
      simp only [total_one, force, if_true, Nat.cast_ofNat, add_zero]
      linarith only [hp t j hj]

abbrev NTest := ℕ → ℕ

def peakN (r : ℕ) (t : NTest) : ℕ :=
  max (max (t (r+1)) (t (r+2))) (max (t (r+3)) (t (r+4)))

def surN (r u v : ℕ) (t : NTest) : ℕ :=
  u * (peakN r t - t r) + v * (t r - t (r-1))

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => sumN f j + f j

def costN (r : ℕ) (t : NTest) : ℕ :=
  sumN (fun j => 2^j * t j) (r+1) +
    surN r (counts force r).1 (counts pen r).1 t

def hitN (z : Bool) (r : ℕ) (t : NTest) : ℕ :=
  sumN (fun j => (2^j - 1) * t j) (r+1) + force z * peakN r t +
    surN r (counts force r).2 (counts pen r).2 t

def scale (d : ℕ) : ℕ := 2^(2*d+32)

def initW (q d : ℕ) : NTest :=
  let a := scale d * 11 / (20*q)
  let b := a * 2 * d / (d+1)^2
  let c := b * 3 * (d+1) / (d+2)^2
  let e := c * 4 * (d+2) / (d+3)^2
  fun j => if j = 0 then scale d else
    min a (if j = 1 then a else if j = 2 then b else if j = 3 then c else if j = 4 then e else 0)

def bin (q j : ℕ) : ℕ := q.factorial / (j.factorial * (q-j).factorial)

def initial (q d : ℕ) (z : Bool) : ℕ :=
  let s := sumN (fun j => bin q (j+1) * initW q d (j+1)) 4
  min (scale d) (s - if z then initW q d 1 else 0)

def toQ (t : NTest) : Test := fun k => t k

lemma sumN_cast (f : NTest) (r : ℕ) :
    (sumN f r : ℚ) = ∑ j ∈ range r, (f j : ℚ) := by
  induction r with
  | zero => simp [sumN]
  | succ r ih => rw [sumN, Nat.cast_add, ih, sum_range_succ]

lemma peak_cast (r : ℕ) (t : NTest) : (peakN r t : ℚ) = peak r (toQ t) := by
  simp only [peakN, peak, toQ, Nat.cast_max]

lemma diff_cast (x y : ℕ) : ((x-y:ℕ) : ℚ) = max 0 ((x:ℚ)-y) := by
  by_cases h : y ≤ x
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero,
      max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge h)))]

lemma sur_cast (r u v : ℕ) (t : NTest) : (surN r u v t : ℚ) = surcharge r u v (toQ t) := by
  rw [surN, surcharge, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, diff_cast, diff_cast, peak_cast]
  rfl

lemma hit_cast (z : Bool) (r : ℕ) (t : NTest) :
    (hitN z r t : ℚ) = hit z r (toQ t) := by
  rw [hitN, hit, Nat.cast_add, Nat.cast_add, sumN_cast, sur_cast, Nat.cast_mul, peak_cast]
  have hc (j : ℕ) : 1 ≤ (2:ℕ)^j := Nat.one_le_two_pow
  simp only [Nat.cast_mul, Nat.cast_sub (hc _), Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, toQ]

lemma cost_cast (r : ℕ) (t : NTest) : (costN r t : ℚ) = cost r (toQ t) := by
  rw [costN, cost, Nat.cast_add, sumN_cast, sur_cast]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, toQ]

lemma init_le (q d : ℕ) (z : Bool) : (initial q d z : ℚ) ≤ toQ (initW q d) 0 := by
  change (initial q d z : ℚ) ≤ (scale d : ℚ)
  exact Nat.cast_le.mpr (min_le_left _ _)

lemma init_max (q d : ℕ) : ∀ j ∈ Icc 1 4, toQ (initW q d) j ≤ toQ (initW q d) 1 := by
  intro j hj
  have hj0 : j ≠ 0 := by have := mem_Icc.mp hj; omega
  unfold toQ
  apply Nat.cast_le.mpr
  simp only [initW, if_neg hj0, Nat.one_ne_zero, ↓reduceIte, min_self]
  exact min_le_left _ _

lemma sumN_shift (f : NTest) (n : ℕ) :
    (sumN (fun j => f (j+1)) n : ℚ) = ∑ j ∈ Icc 1 n, (f j : ℚ) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [sumN, Nat.cast_add, ih, ← Ico_insert_right (show 1 ≤ n+1 by omega), sum_insert (by simp),
      Ico_add_one_right_eq_Icc, add_comm]

lemma cut_initial (s a b : ℕ) (z : Bool) (hp : (a:ℚ) ≤ s) :
    ((min b (s - if z then a else 0):ℕ):ℚ) + (if z then (a:ℚ) else 0) ≤ (s:ℚ) := by
  have hh : (if z then a else 0) ≤ s := by
    split
    · exact Nat.cast_le.mp hp
    · exact Nat.zero_le _
  have he : min b (s - if z then a else 0) + (if z then a else 0) ≤ s :=
    (Nat.add_le_add_right (min_le_right _ _) _).trans_eq (Nat.sub_add_cancel hh)
  cases z <;> simpa using (Nat.cast_le (α := ℚ)).mpr he

lemma init_sum (q d : ℕ) (hq : 15 ≤ q) (z : Bool) :
    (initial q d z : ℚ) + (if z then toQ (initW q d) 1 else 0) ≤
      ∑ j ∈ Icc 1 4, (q.choose j : ℚ) * toQ (initW q d) j := by
  let s := sumN (fun j => bin q (j+1) * initW q d (j+1)) 4
  have hs : (s : ℚ) = ∑ j ∈ Icc 1 4, (q.choose j : ℚ) * toQ (initW q d) j := by
    refine (sumN_shift (fun j => bin q j * initW q d j) 4).trans ?_
    apply sum_congr rfl
    intro j hj
    have hjq : j ≤ q := by have := mem_Icc.mp hj; omega
    rw [Nat.cast_mul, bin, ← Nat.choose_eq_factorial_div_factorial hjq]
    rfl
  have hp : toQ (initW q d) 1 ≤ (s:ℚ) := by
    rw [hs]
    refine le_trans ?_ (single_le_sum (f := fun j => (q.choose j : ℚ) * toQ (initW q d) j)
      (fun j _ => by unfold toQ; positivity) (by simp : 1 ∈ Icc 1 4))
    rw [Nat.choose_one_right]
    exact le_mul_of_one_le_left (by unfold toQ; positivity)
      (by exact_mod_cast (show 1 ≤ q by omega))
  rw [← hs]
  exact cut_initial s (initW q d 1) (scale d) z hp

namespace Fast
open TreePack

-- A digit in column j stores the coefficient before multiplication by j factorial.
-- The common scale at height r is unit q r for ordinary weights, unit q (r-1)
-- for the weights of a reserved path. This makes both rank updates shifts.
def B : ℕ := 2^2048

def unit (q : ℕ) : ℕ → ℕ
  | 0 => 24
  | r+1 => (q+r+1)*unit q r

def entry (p j : ℕ) : ℕ := digit B p j * j.factorial

def startDigit (q d j : ℕ) : ℕ := (24 / j.factorial) * initW q d j

def init (q d : ℕ) := pack B (startDigit q d) 5

def coeff (j : ℕ) : ℕ := 2^j * j * j.factorial
def touched (j : ℕ) : ℕ := (2^j-1) * j.factorial

def prod (f : NTest) (r p : ℕ) : ℕ := digit B (p * revPack B f r) r

def damage (r p : ℕ) : ℕ := prod coeff r p +
  surN r (counts force r).1 (counts pen r).1 (fun k => k * entry p k)

def touch (z : Bool) (r p : ℕ) : ℕ :=
  prod touched r p + force z * peakN r (entry p) +
    surN r (counts force r).2 (counts pen r).2 (entry p)

structure Line where
  w : ℕ
  v : Bool → ℕ
  ok : Bool

def nextA (q d r : ℕ) (p : Line) (z : Bool) : ℕ :=
  if r = 0 then (if z then 0 else 24 * initial q d false) else
    min (if r = 1 then unit q r * initial q d z else (q+r) * digit B (p.v z) 0)
        (digit B p.w 0 - touch z r p.w)

def credit (q d r : ℕ) (p : Line) :=
  (q+r) * digit B p.w 0 + if on (r+1) then nextA q d r p (ask (r+1)) else 0

def nextB (q d r : ℕ) (p : Line) := credit q d r p - damage r p.w
def addV (r : ℕ) (p : Line) := if on (r+1) then p.v (ask (r+1)) else 0

def M (q d : ℕ) : ℕ := 24 * scale d * (q+d).factorial
def cap (q d : ℕ) : ℕ := (d+2) * M q d

def allowed (q d r : ℕ) (p : Line) : Bool :=
  decide (damage r p.w ≤ credit q d r p) &&
    decide (nextA q d r p false ≤ M q d) &&
    decide (nextA q d r p true ≤ M q d) && decide (nextB q d r p ≤ M q d)

def gen (q d : ℕ) : ℕ → Line
  | 0 => ⟨init q d, fun _ => 0, true⟩
  | r+1 =>
    let p := gen q d r
    ⟨nextB q d r p + B * (p.w + addV r p),
      fun z => nextA q d r p z + B * p.v z, p.ok && allowed q d r p⟩

def safe (q d : ℕ) : Bool :=
  decide (cap q d < B) && decide (cap q d * sumN coeff (d+1) < B) &&
    decide (cap q d * sumN touched (d+1) < B)

def certify (q d : ℕ) : Bool :=
  safe q d && (gen q d d).ok && decide (0 < digit B (gen q d d).w 0)

lemma B_ge : 2 ≤ B := by decide +kernel

lemma M_lt {q d : ℕ} (hs : safe q d = true) : M q d < B := by
  have h : cap q d < B := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).1).1
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left (M q d) (by omega : 0 < d+2)) h

lemma cap_lt {q d : ℕ} (hs : safe q d = true) : cap q d < B :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).1).1

lemma sumN_eq (f : NTest) (n : ℕ) : sumN f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN, ih, sum_range_succ]

lemma prod_eq (q d r p : ℕ) (hr : r ≤ d) (f : NTest)
    (hc : cap q d * sumN f (d+1) < B)
    (hw : ∀ j, digit B p j ≤ (r+1) * M q d) :
    prod f r p = sumN (fun j => digit B p j * f j) (r+1) := by
  rw [sumN_eq] at hc ⊢
  unfold prod
  apply Eq.symm
  apply dot (C := cap q d) f B_ge
  · intro j _
    exact (hw j).trans (Nat.mul_le_mul_right _ (by omega : r+1 ≤ d+2))
  · refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hc
    exact sum_le_sum_of_subset (range_mono (by omega))

lemma touch_eq (q d r p : ℕ) (hr : r ≤ d) (hs : safe q d = true)
    (hw : ∀ j, digit B p j ≤ (r+1) * M q d) (z : Bool) :
    touch z r p = hitN z r (entry p) := by
  have hc : cap q d * sumN touched (d+1) < B := of_decide_eq_true (Bool.and_eq_true_iff.mp hs).2
  rw [touch, prod_eq q d r p hr touched hc hw, hitN]
  have he : (fun j => digit B p j * touched j) = fun j => (2^j-1) * entry p j := by
    funext j
    unfold touched entry
    ring
  rw [he]

lemma damage_eq (q d r p : ℕ) (hr : r ≤ d) (hs : safe q d = true)
    (hw : ∀ j, digit B p j ≤ (r+1) * M q d) :
    damage r p = costN r (fun k => k * entry p k) := by
  have hc : cap q d * sumN coeff (d+1) < B :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).1).2
  rw [damage, prod_eq q d r p hr coeff hc hw, costN]
  have he : (fun j => digit B p j * coeff j) = fun j => 2^j * (j * entry p j) := by
    funext j
    unfold coeff entry
    ring
  rw [he]

lemma startDigit_le (q d j : ℕ) (hq : 15 ≤ q) : startDigit q d j ≤ M q d := by
  have hi : initW q d j ≤ scale d := by
    unfold initW
    split
    · exact le_rfl
    · refine le_trans (min_le_left _ _) ?_
      apply Nat.div_le_of_le_mul
      nlinarith [Nat.mul_le_mul_left (scale d) (by omega : 11 ≤ 20*q)]
  exact le_trans (Nat.mul_le_mul (Nat.div_le_self _ _) hi)
    (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))

lemma startDigit_zero (q d j : ℕ) (hj : 5 ≤ j) : startDigit q d j = 0 := by
  have h1 : j ≠ 0 := by omega
  have h2 : j ≠ 1 := by omega
  have h3 : j ≠ 2 := by omega
  have h4 : j ≠ 3 := by omega
  have h5 : j ≠ 4 := by omega
  simp [startDigit, initW, h1,h2,h3,h4,h5]

lemma init_dig (q d j : ℕ) (hq : 15 ≤ q) (hs : safe q d = true) :
    digit B (init q d) j = startDigit q d j :=
  pack_eq (startDigit q d) 5 (fun i => (startDigit_le _ _ i hq).trans_lt (M_lt hs))
    (startDigit_zero _ _) j

lemma init_entry (q d j : ℕ) (hq : 15 ≤ q) (hs : safe q d = true) :
    entry (init q d) j = 24 * initW q d j := by
  rw [entry, init_dig q d j hq hs, startDigit, Nat.mul_right_comm]
  by_cases hj : j ≤ 4
  · have hdiv : j.factorial ∣ 24 := Nat.factorial_dvd_factorial hj
    rw [Nat.div_mul_cancel hdiv]
  · have h0 : initW q d j = 0 := by
      simp [initW, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ 3 by omega, show j ≠ 4 by omega]
    simp [h0]

structure Bounded (q d r : ℕ) (p : Line) : Prop where
  hw : ∀ j, digit B p.w j ≤ (r+1) * M q d
  hv : ∀ z j, digit B (p.v z) j ≤ M q d

lemma allow_iff (q d r : ℕ) (p : Line) (h : allowed q d r p = true) :
    damage r p.w ≤ credit q d r p ∧ (∀ z, nextA q d r p z ≤ M q d) ∧ nextB q d r p ≤ M q d := by
  simp only [allowed, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, fun z => by cases z; exact h.1.1.2; exact h.1.2, h.2⟩

lemma permitted (q d : ℕ) (h : (gen q d d).ok = true) (r : ℕ) (hr : r < d) :
    allowed q d r (gen q d r) = true := by
  suffices ∀ n, (gen q d n).ok = true → r < n → allowed q d r (gen q d r) = true from
    this _ h hr
  intro n hn hnr
  induction n with
  | zero => omega
  | succ n ih =>
    rw [gen] at hn
    obtain ⟨hl,hh⟩ := Bool.and_eq_true_iff.mp hn
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hnr) with he|he
    · subst n
      exact hh
    · exact ih hl he

lemma Bounded.plus_bound {q d r : ℕ} {p : Line} (hp : Bounded q d r p) (j : ℕ) :
    digit B p.w j + digit B (addV r p) j ≤ (r+2) * M q d := by
  rw [show r+2 = (r+1)+1 by rfl, Nat.succ_mul]
  apply Nat.add_le_add (hp.hw j)
  unfold addV
  split
  · exact hp.hv _ j
  · simp [digit]

lemma Bounded.no_carry {q d r : ℕ} {p : Line} (hp : Bounded q d r p)
    (hr : r < d) (hs : safe q d = true) (j : ℕ) :
    digit B (p.w + addV r p) j = digit B p.w j + digit B (addV r p) j := by
  apply plus B_ge
  intro k _
  exact (hp.plus_bound k).trans_lt ((Nat.mul_le_mul_right _ (by omega : r+2 ≤ d+2)).trans_lt
    (cap_lt hs))

lemma bounded (q d : ℕ) (hq : 15 ≤ q) (hs : safe q d = true) (ho : (gen q d d).ok = true)
    (r : ℕ) (hr : r ≤ d) : Bounded q d r (gen q d r) := by
  induction r with
  | zero =>
    constructor
    · intro j
      rw [gen]
      change digit B (init q d) j ≤ 1 * M q d
      rw [init_dig q d j hq hs, one_mul]
      exact startDigit_le _ _ _ hq
    · intro z j
      simp [gen, digit]
  | succ r ih =>
    have ih' := ih (by omega)
    obtain ⟨_,ha,hb⟩ := allow_iff _ _ _ _ (permitted _ _ ho r hr)
    have lt := M_lt hs
    rw [gen]
    constructor
    · rintro (_|j)
      · rw [head (hb.trans_lt lt)]
        exact hb.trans (Nat.le_mul_of_pos_left _ (by omega))
      · rw [shift (hb.trans_lt lt), ih'.no_carry hr hs]
        exact ih'.plus_bound _
    · rintro z (_|j)
      · rw [head ((ha z).trans_lt lt)]
        exact ha z
      · rw [shift ((ha z).trans_lt lt)]
        exact ih'.hv _ _

def shrink (t : Test) (a : ℚ) : Test := fun k => t k / a

lemma peak_div (r : ℕ) (t : Test) (a : ℚ) (ha : 0 < a) :
    peak r (shrink t a) = peak r t / a := by
  simp only [peak, shrink, max_div_div_right ha.le]

lemma surcharge_div (r u v : ℕ) (t : Test) (a : ℚ) (ha : 0 < a) :
    surcharge r u v (shrink t a) = surcharge r u v t / a := by
  have h (x y : ℚ) : max 0 (x/a-y/a) = max 0 (x-y)/a := by
    rw [← sub_div, ← max_div_div_right ha.le, zero_div]
  rw [surcharge, peak_div r t a ha, surcharge]
  simp only [shrink, h, ← mul_div_assoc, add_div]

lemma cost_div (r : ℕ) (t : Test) (a : ℚ) (ha : 0 < a) :
    cost r (shrink t a) = cost r t / a := by
  rw [cost, surcharge_div _ _ _ t a ha, cost, add_div, Finset.sum_div]
  simp only [shrink, mul_div_assoc]

lemma hit_div (z : Bool) (r : ℕ) (t : Test) (a : ℚ) (ha : 0 < a) :
    hit z r (shrink t a) = hit z r t / a := by
  rw [hit, surcharge_div _ _ _ t a ha, peak_div r t a ha, hit, add_div, add_div, Finset.sum_div]
  simp only [shrink, mul_div_assoc]

variable {q d r : ℕ}

structure Checked (q d : ℕ) : Prop where
  hq : 15 ≤ q
  hs : safe q d = true
  ho : (gen q d d).ok = true
  hp : 0 < digit B (gen q d d).w 0

lemma Checked.up (hc : Checked q d) (hr : r < d) :
    damage r (gen q d r).w ≤ credit q d r (gen q d r) ∧
    (∀ z, nextA q d r (gen q d r) z < B) ∧ nextB q d r (gen q d r) < B := by
  obtain ⟨hh,ha,hb⟩ := allow_iff _ _ _ _ (permitted q d hc.ho r hr)
  exact ⟨hh, fun z => (ha z).trans_lt (M_lt hc.hs), hb.trans_lt (M_lt hc.hs)⟩

lemma Checked.a0 (hc : Checked q d) (hr : r < d) (z : Bool) :
    entry ((gen q d (r+1)).v z) 0 = nextA q d r (gen q d r) z := by
  rw [entry, gen, head ((hc.up hr).2.1 z), Nat.factorial_zero, mul_one]

lemma Checked.b0 (hc : Checked q d) (hr : r < d) :
    entry (gen q d (r+1)).w 0 = nextB q d r (gen q d r) := by
  rw [entry, gen, head (hc.up hr).2.2, Nat.factorial_zero, mul_one]

lemma Checked.an (hc : Checked q d) (hr : r < d) (z : Bool) (k : ℕ) :
    entry ((gen q d (r+1)).v z) (k+1) = (k+1) * entry ((gen q d r).v z) k := by
  rw [entry, gen, shift ((hc.up hr).2.1 z), Nat.factorial_succ, entry]
  ring

lemma Checked.bn (hc : Checked q d) (hr : r < d) (k : ℕ) :
    entry (gen q d (r+1)).w (k+1) =
      (k+1) * entry (gen q d r).w k +
      (if on (r+1) then entry ((gen q d (r+1)).v (ask (r+1))) (k+1) else 0) := by
  have hb := bounded q d hc.hq hc.hs hc.ho r hr.le
  rw [hc.an hr, entry, gen, shift (hc.up hr).2.2, hb.no_carry hr hc.hs,
    Nat.factorial_succ, addV]
  split
  · unfold entry
    ring
  · have h : digit B 0 k = 0 := by simp [digit]
    rw [h, entry]
    ring

def S (q r : ℕ) : ℚ := unit q r

lemma spos (q r : ℕ) : 0 < S q r := by
  unfold S
  apply Nat.cast_pos.mpr
  induction r with
  | zero => rw [unit]; decide
  | succ r ih => rw [unit]; exact Nat.mul_pos (Nat.succ_pos _) ih

lemma s_succ (q r : ℕ) : S q (r+1) = S q r * ((q+r:ℕ)+1:ℚ) := by
  unfold S
  rw [unit, Nat.cast_mul, Nat.cast_add (q+r) 1, Nat.cast_one, mul_comm]

lemma s_pred (q r : ℕ) (hr : 1 ≤ r) : S q r = S q (r-1) * (q+r:ℕ) := by
  obtain _|r := r
  · omega
  rw [Nat.succ_sub_one, s_succ, ← Nat.add_assoc, Nat.cast_add (q+r) 1, Nat.cast_one]

def W (q d r : ℕ) := shrink (toQ (entry (gen q d r).w)) (S q r)
def V (q d : ℕ) (z : Bool) (r : ℕ) := shrink (toQ (entry ((gen q d r).v z))) (S q (r-1))
def A (q d : ℕ) (z : Bool) : ℚ := initial q d z

lemma w_scaled (q d r j : ℕ) : S q r * W q d r j = (entry (gen q d r).w j : ℚ) :=
  mul_div_cancel₀ _ (spos q r).ne'

lemma v_scaled (q d r j : ℕ) (z : Bool) :
    S q (r-1) * V q d z r j = (entry ((gen q d r).v z) j : ℚ) :=
  mul_div_cancel₀ _ (spos q (r-1)).ne'

lemma v_next (q d r j : ℕ) (z : Bool) :
    S q r * V q d z (r+1) j = (entry ((gen q d (r+1)).v z) j : ℚ) :=
  v_scaled q d (r+1) j z

lemma w_next (q d r j : ℕ) :
    S q r * (((q+r:ℕ)+1:ℚ) * W q d (r+1) j) = (entry (gen q d (r+1)).w j : ℚ) := by
  rw [← mul_assoc, ← s_succ, w_scaled]

lemma scaled_rank (q d r : ℕ) :
    mulRank (W q d r) =
      shrink (toQ (fun k => k * entry (gen q d r).w k)) (S q r) := by
  funext k
  rw [mulRank, W, shrink, toQ, shrink, toQ, Nat.cast_mul, mul_div_assoc]

lemma Checked.damage_scaled (hc : Checked q d) (hr : r < d) :
    S q r * cost r (mulRank (W q d r)) = (damage r (gen q d r).w : ℚ) := by
  have hb := bounded q d hc.hq hc.hs hc.ho r hr.le
  rw [damage_eq q d _ _ hr.le hc.hs hb.hw, cost_cast, scaled_rank,
    cost_div _ _ _ (spos q r), mul_div_cancel₀ _ (spos q r).ne']

lemma Checked.hit_scaled (hc : Checked q d) (hr : r < d) (z : Bool) :
    S q r * hit z r (W q d r) = (touch z r (gen q d r).w : ℚ) := by
  have hb := bounded q d hc.hq hc.hs hc.ho r hr.le
  rw [touch_eq q d _ _ hr.le hc.hs hb.hw, hit_cast, W, hit_div _ _ _ _ (spos q r),
    mul_div_cancel₀ _ (spos q r).ne']

lemma Checked.first (hc : Checked q d) (hr : r < d) :
    ((q+r:ℕ)+1:ℚ) * W q d (r+1) 0 + cost r (mulRank (W q d r)) ≤
      (q+r:ℕ) * W q d r 0 + (if on (r+1) then V q d (ask (r+1)) (r+1) 0 else 0) := by
  apply le_of_mul_le_mul_left _ (spos q r)
  rw [mul_add, w_next, hc.b0 hr, hc.damage_scaled hr, ← Nat.cast_add, nextB,
    Nat.sub_add_cancel (hc.up hr).1, credit, Nat.cast_add, Nat.cast_mul,
    mul_add (S q r), mul_left_comm (S q r), w_scaled]
  have hz : entry (gen q d r).w 0 = digit B (gen q d r).w 0 := by simp [entry]
  rw [hz]
  split
  · rw [v_next, hc.a0 hr]
  · simp

lemma Checked.step (hc : Checked q d) (hr : r < d) (j : ℕ) :
    ((j:ℚ)+1) * W q d r j + (if on (r+1) then V q d (ask (r+1)) (r+1) (j+1) else 0) ≤
      ((q+r:ℕ)+1:ℚ) * W q d (r+1) (j+1) := by
  apply le_of_mul_le_mul_left _ (spos q r)
  rw [w_next, hc.bn hr, Nat.cast_add, Nat.cast_mul, Nat.cast_add j 1, Nat.cast_one,
    mul_add, mul_left_comm (S q r), w_scaled]
  split
  · rw [v_next]
  · simp

lemma Checked.along (hc : Checked q d) (hr1 : 1 ≤ r) (hr : r < d) (z : Bool) (j : ℕ) :
    ((j:ℚ)+1) * V q d z r j ≤ (q+r:ℕ) * V q d z (r+1) (j+1) := by
  apply le_of_mul_le_mul_left _ (spos q (r-1))
  rw [mul_left_comm (S q (r-1)), v_scaled, ← mul_assoc (S q (r-1)),
    ← s_pred _ _ hr1, v_next, hc.an hr, Nat.cast_mul, Nat.cast_add j 1, Nat.cast_one]

lemma Checked.decr (hc : Checked q d) (hr1 : 1 ≤ r) (hr : r < d) (z : Bool) :
    V q d z (r+1) 0 ≤ threshold (V q d z) (A q d z) r := by
  apply le_of_mul_le_mul_left _ (spos q r)
  rw [v_next, hc.a0 hr, nextA, if_neg (by omega : r ≠ 0), threshold]
  refine le_trans (Nat.cast_le.mpr (min_le_left _ _)) ?_
  split
  · rw [Nat.cast_mul]
    exact le_rfl
  · rw [Nat.cast_mul, s_pred q r hr1, mul_comm (S q (r-1)), mul_assoc, v_scaled,
      entry, Nat.factorial_zero, mul_one]

lemma Checked.join (hc : Checked q d) (hr1 : 1 ≤ r) (hr : r < d) (z : Bool)
    (hp : 0 < V q d z (r+1) 0) :
    V q d z (r+1) 0 + hit z r (W q d r) ≤ W q d r 0 := by
  have hh := mul_pos (spos q r) hp
  rw [v_next, hc.a0 hr, Nat.cast_pos] at hh
  apply le_of_mul_le_mul_left _ (spos q r)
  rw [mul_add, v_next, hc.a0 hr, hc.hit_scaled hr, w_scaled, ← Nat.cast_add, Nat.cast_le,
    entry, Nat.factorial_zero, mul_one]
  rw [nextA, if_neg (by omega : r ≠ 0)] at hh ⊢
  omega

lemma Checked.init_eq (hc : Checked q d) : W q d 0 = toQ (initW q d) := by
  funext j
  apply mul_left_cancel₀ (spos q 0).ne'
  rw [w_scaled, gen]
  change (entry (init q d) j : ℚ) = _
  rw [init_entry q d j hc.hq hc.hs, Nat.cast_mul]
  rfl

lemma Checked.a_eq (hc : Checked q d) (hd : 1 ≤ d) :
    V q d false 1 0 = A q d false := by
  apply mul_left_cancel₀ (spos q 0).ne'
  rw [show 1 = 0+1 by rfl, v_next, hc.a0 hd, nextA, if_pos rfl, if_neg Bool.false_ne_true,
    Nat.cast_mul]
  rfl

lemma posW (q d r : ℕ) : Pos (W q d r) :=
  fun _ => div_nonneg (Nat.cast_nonneg _) (spos _ _).le

lemma posV (q d r : ℕ) (z : Bool) : Pos (V q d z r) :=
  fun _ => div_nonneg (Nat.cast_nonneg _) (spos _ _).le

lemma Checked.top (hc : Checked q d) : 0 < W q d d 0 := by
  apply pos_of_mul_pos_right _ (spos q d).le
  rw [w_scaled, entry, Nat.factorial_zero, mul_one]
  exact Nat.cast_pos.mpr hc.hp

theorem from_cert (q d : ℕ) (hq : 15 ≤ q) (hh : certify q d = true) :
    OMA.S_mo_168099.AdmitsMonotoneEmbedding d (d+q) := by
  obtain ⟨ht,hp⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨hs,ho⟩ := Bool.and_eq_true_iff.mp ht
  have hc : Checked q d := ⟨hq,hs,ho,of_decide_eq_true hp⟩
  rw [Nat.add_comm d q]
  apply Routes.embed (W := W q d) (V := V q d) (on := on) (request := ask) (a := A q d)
    (C := cost) (D := hit) (E := totalCost)
  refine ⟨by omega, fun r _ => posW q d r, fun z r _ => posV q d r z,
    hc.top, fun _ hr => hc.first hr, fun _ hr k => hc.step hr k, ?_, ?_,
    fun z _ hr hs => hc.decr hr hs z, fun z _ hr hs k => hc.along hr hs z k,
    fun z _ hr hs => hc.join hr hs z, cost_base, fun r _ => cost_pair r,
    fun z r hr _ => hit_next z r hr, fun z r hr _ => total_next z r hr, fun r _ hon => allow r hon⟩
  · intro z hd α _
    have hw := posW q d 0
    rw [hc.init_eq] at hw ⊢
    refine start q z (toQ (initW q d)) (V q d z 1) (A q d z) hw (posV q d 1 z) ?_
      (init_le q d z) (init_max q d) (init_sum q d hq z)
    rintro rfl
    exact (hc.a_eq hd).ge
  · intro h
    simp [on] at h

end Fast
end TreeMid

namespace TreeMid.Fast
open OMA.S_mo_168099

def verifies (q D : ℕ) : Bool := TreeBounds.pass q D && certify q D

lemma use_check (q D d : ℕ) (hq : 15 ≤ q) (hv : verifies q D = true)
    (h : SatisfiesLeafCount d (d+q-1)) : AdmitsMonotoneEmbedding d (d+q) := by
  obtain ⟨hp,hc⟩ := Bool.and_eq_true_iff.mp hv
  exact TreeBounds.subtree (TreeBounds.of_pass q D d (by omega) hp h) (from_cert q D hq hc)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma at_15 : verifies 15 43 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma at_16 : verifies 16 46 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma at_17 : verifies 17 50 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma at_18 : verifies 18 53 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma at_19 : verifies 19 56 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma at_20 : verifies 20 60 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma at_21 : verifies 21 63 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma at_22 : verifies 22 66 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma at_23 : verifies 23 70 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma at_24 : verifies 24 73 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma at_26 : verifies 26 80 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma at_28 : verifies 28 87 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma at_29 : verifies 29 90 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma at_31 : verifies 31 97 = true := by decide +kernel

lemma few (q d : ℕ) (hq : 15 ≤ q) (he : ¬ (q = 25 ∨ q = 27 ∨ q = 30 ∨ 32 ≤ q))
    (h : SatisfiesLeafCount d (d+q-1)) : AdmitsMonotoneEmbedding d (d+q) := by
  have hh : q = 15 ∨ q = 16 ∨ q = 17 ∨ q = 18 ∨ q = 19 ∨ q = 20 ∨ q = 21 ∨ q = 22 ∨ q = 23 ∨ q = 24 ∨ q = 26 ∨ q = 28 ∨ q = 29 ∨ q = 31 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact use_check 15 43 d hq at_15 h
  · exact use_check 16 46 d hq at_16 h
  · exact use_check 17 50 d hq at_17 h
  · exact use_check 18 53 d hq at_18 h
  · exact use_check 19 56 d hq at_19 h
  · exact use_check 20 60 d hq at_20 h
  · exact use_check 21 63 d hq at_21 h
  · exact use_check 22 66 d hq at_22 h
  · exact use_check 23 70 d hq at_23 h
  · exact use_check 24 73 d hq at_24 h
  · exact use_check 26 80 d hq at_26 h
  · exact use_check 28 87 d hq at_28 h
  · exact use_check 29 90 d hq at_29 h
  · exact use_check 31 97 d hq at_31 h

end TreeMid.Fast

-- Small trees. Each coordinate is a bit vector indexed by vertices.
-- The data specify one subtree and a family of coordinate permutations.
-- Check all edges in parallel, check distinctness within every orbit, and
-- sort canonical representatives to prove that different orbits are disjoint.
-- Sorting need only preserve the input and produce a strictly ordered result
-- on the supplied certificates. No assumption on the search is used.

open OMA.S_mo_168099
namespace TreeSmall
abbrev Mat := List ℕ
def read (a : Mat) (i : ℕ) := a.map fun w => w.testBit i
def val : List Bool → ℕ
  | [] => 0
  | b :: t => (if b then 2 ^ t.length else 0) + val t
def cmp : Mat → Mat → ℕ
  | a :: x, b :: y => let c := cmp x y
                      c ^^^ ((a ^^^ b) &&& (b ^^^ c))
  | _, _ => 0
def dif : Mat → Mat → ℕ
  | a :: x, b :: y => (a ^^^ b) ||| dif x y
  | _, _ => 0
def pick (m : ℕ) (x y : Mat) :=
  List.zipWith (fun a b => b ^^^ (m &&& (a ^^^ b))) x y
def min2 (x y : Mat) := pick (cmp x y) x y
def act {α : Type} [Inhabited α] (p : Mat) (x : List α) : List α :=
  p.map fun j => (x[j]?).getD default
def canon (ps : List Mat) (x : Mat) := ps.foldl (fun a p => min2 a (act p x)) (act (ps.headD []) x)
def swapWord (s m a : ℕ) :=
  let c := (a ^^^ (a >>> s)) &&& m
  a ^^^ (c ||| (c <<< s))
def low (s : ℕ) : ℕ := (1 <<< s) - 1
def stripe (n s : ℕ) : ℕ := low n / ((1 <<< s) + 1)
def step (n k j : ℕ) (x : Mat) : Mat :=
  let s := 2 ^ j
  let dir := if 2^k < n then low n ^^^ stripe n (2^k) else 0
  let m := (cmp (x.map fun a => a >>> s) x ^^^ dir) &&& stripe n s
  if (m &&& (m <<< s)) = 0 ∧ m <<< s < 1 <<< n then x.map (swapWord s m) else x
def pass (n k : ℕ) (x : Mat) := ((List.range k).reverse).foldl (fun a j => step n k j a) x
def order (d : ℕ) (x : Mat) := (List.range d).foldl (fun a k => pass (2 ^ d) (k+1) a) x
def sorted (n : ℕ) (a : Mat) : Bool :=
  cmp a (a.map fun w => w >>> 1) == low (n-1)
def edge (a : Mat) (start s : ℕ) : Bool :=
  let m := low start <<< start
  (a.all fun w => ((w &&& m) &&& (w >>> s)) == (w &&& m)) &&
    (dif a (a.map fun w => w >>> s) &&& m == m)
def links (k : ℕ) (a : Mat) : Bool :=
  (List.range k).all fun t => edge a (2 ^ t) (2 ^ t) && edge a (2 ^ t) (2 * 2 ^ t)
def valid (N : ℕ) : ℕ := low N ^^^ 1
def sep (N : ℕ) (xs : List Mat) : Bool :=
  (List.range xs.length).all fun i =>
    (List.range i).all fun j =>
      (dif ((xs[i]?).getD []) ((xs[j]?).getD []) &&& valid N) == valid N
def closed (n : ℕ) (ps : List Mat) : Bool :=
  ps.all fun p => p.length == n && (p.all fun j => j < n) &&
    (let ys := ps.map fun s => act s p
     (ys.all fun q => ps.contains q) && (ps.all fun q => ys.contains q))
def flat (a : Mat) (N : ℕ) : Bool :=
  a.all fun w => !w.testBit 1 || w &&& valid N == valid N
def chooseCol (bits : Mat) (mask j : ℕ) : ℕ :=
  ((List.range bits.length).foldl (fun a t =>
    let b := ((bits[t]?).getD 0)
    if j.testBit t then a &&& b else a ^^^ (a &&& b)) mask)
def buildLow (k : ℕ) (a : Mat) : Mat :=
  (List.range k).foldl (fun x t =>
    let s := 2 ^ t
    x.map fun w => let f := (w >>> s) &&& low s
                   w ||| (f <<< (2 * s)) ||| (f <<< (3 * s))) a
def addBits (_n : ℕ) (parent extra : Mat) (k : ℕ) : Mat :=
  let s := 2 ^ k
  let m := low (2*s)
  let init := (extra, ([] : Mat))
  let t := parent.foldl (fun st w =>
    let p := ((w >>> s) &&& low s)
    let u := p ||| (p <<< s)
    let z := ((st.1.headD 0) ||| u)
    let next := List.zipWith (fun a b => a ^^^ ((a ^^^ b) &&& (u ^^^ m))) st.1 (st.1.tail ++ [0])
    (next, (w ||| (z <<< (2*s))) :: st.2)) init
  t.2.reverse
def unpack (n k root : ℕ) (a b : Mat) :=
  let codes := ((List.range n).map fun j =>
    (if root.testBit j then 2 else 0) ||| (chooseCol a (low (2^k)-3) j))
  addBits n (buildLow (k-1) codes) b (k-1)
def occ (p : Mat) (j i : ℕ) := ((p[j]?).getD 0).testBit i
def view (ps : List Mat) (x : Mat) (g : ℕ) := act ((ps[g]?).getD []) x
def initial (n G : ℕ) (p x : Mat) (ps : List Mat) :=
  (List.range G).all fun i =>
    let y := view ps x i
    (read p (G+i) == read y 1) &&
    ((List.range i).all fun j => j == 0 || read p i != read p j) &&
    ((List.range G).all fun j => (List.range n).any fun c => occ y c 1 && !occ p c j)
def ok (n h k : ℕ) (p x : Mat) (ps : List Mat) :=
  p.length == n && x.length == n && ps.length == 2^h &&
  links h p && links k x && flat x (2^(k+1)) &&
  closed n ps && sep (2^(k+1)) (ps.map fun z => act z x) &&
  initial n (2^h) p x ps && sorted (2^(k+1)) (order (k+1) (canon ps x))
lemma low_test (n i : ℕ) : (low n).testBit i = decide (i < n) := by
  simp [low, Nat.shiftLeft_eq]
lemma valid_test {i N : ℕ} (hi : 0 < i) (hN : i < N) : (valid N).testBit i = true := by
  simp [valid, low_test, hN, Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hi.ne')]
lemma val_lt (x : List Bool) : val x < 2 ^ x.length := by
  induction x with
  | nil => simp [val]
  | cons b xs ih => cases b <;> simp [val, pow_succ] <;> omega
lemma cmp_spec {x y : Mat} (l : x.length = y.length) (i : ℕ) :
    (cmp x y).testBit i = true ↔ val (read x i) < val (read y i) := by
  induction x generalizing y with
  | nil => simp only [List.length_nil, eq_comm, List.length_eq_zero_iff] at l
           subst y; simp [cmp,read]
  | cons a x ih =>
    cases y with
    | nil => simp at l
    | cons b y =>
      have l' : x.length = y.length := by simpa using l
      have hx := val_lt (read x i)
      have hy := val_lt (read y i)
      have l1 : (read x i).length = y.length := by simp [read,l']
      have l2 : (read y i).length = y.length := by simp [read]
      rw [l1] at hx
      rw [l2] at hy
      have hc := ih l'
      rw [cmp, show read (a :: x) i = a.testBit i :: read x i from rfl,
        show read (b :: y) i = b.testBit i :: read y i from rfl, val, val, l1, l2]
      cases e : a.testBit i <;> cases f : b.testBit i <;>
        cases z : (cmp x y).testBit i <;> simp [e, f, z] at hc ⊢ <;> omega
lemma dif_spec {x y : Mat} (l : x.length = y.length) (i : ℕ) :
    (dif x y).testBit i = true ↔ read x i ≠ read y i := by
  induction x generalizing y with
  | nil => have : y = [] := by simpa using l.symm
           subst y; simp [dif,read]
  | cons a x ih =>
    cases y with
    | nil => simp at l
    | cons b y =>
      rw [dif, show read (a :: x) i = a.testBit i :: read x i from rfl,
        show read (b :: y) i = b.testBit i :: read y i from rfl]
      simp only [Nat.testBit_or, Nat.testBit_xor, Bool.or_eq_true, ih (by simpa using l)]
      cases a.testBit i <;> cases b.testBit i <;> simp
lemma pick_spec (m i : ℕ) {x y : Mat} (l : x.length = y.length) :
    read (pick m x y) i = if m.testBit i then read x i else read y i := by
  induction x generalizing y with
  | nil => have : y = [] := by simpa using l.symm
           subst y; simp [pick,read]
  | cons a x ih =>
    cases y with
    | nil => simp at l
    | cons b y =>
      have h := ih (y:=y) (by simpa using l)
      unfold read pick at *
      simp only [List.zipWith_cons_cons, List.map_cons, h, Nat.testBit_xor, Nat.testBit_and]
      cases m.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> simp
lemma min2_length {x y : Mat} (l : x.length = y.length) : (min2 x y).length = y.length := by
  simp [min2,pick,l]
lemma min2_spec {x y : Mat} (l : x.length = y.length) (i : ℕ) :
    val (read (min2 x y) i) = min (val (read x i)) (val (read y i)) := by
  unfold min2
  simp only [pick_spec _ _ l, cmp_spec l]
  split <;> omega
lemma shifted (x : Mat) (i s : ℕ) :
    read (x.map fun w => w >>> s) i = read x (s+i) := by
  simp [read, Function.comp_def]
def Unique (N : ℕ) (x : Mat) : Prop :=
  ∀ i j, i < N → j < N → val (read x i) = val (read x j) → i = j
lemma sorted_unique {x : Mat} {N : ℕ} (h : sorted N x = true) : Unique N x := by
  simp only [sorted, beq_iff_eq] at h
  have step' (i : ℕ) (hi : i+1 < N) :
      val (read x i) < val (read x (i+1)) := by
    have p := congrArg (fun w : ℕ => w.testBit i) h
    change (cmp _ _).testBit i = (low _).testBit i at p
    rw [low_test, decide_eq_true (show i < N - 1 by omega),
      cmp_spec (by simp), shifted, Nat.add_comm 1] at p
    exact p
  have mono (i j : ℕ) (hij : i < j) (hj : j < N) : val (read x i) < val (read x j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with e|e
      · subst i; exact step' _ hj
      · exact lt_trans (ih e (by omega)) (step' _ hj)
  intro i j hi hj e
  rcases lt_trichotomy i j with t|t|t
  · exact ((mono _ _ t hj).ne e).elim
  · exact t
  · exact ((mono _ _ t hi).ne e.symm).elim
def moved (s m i : ℕ) : ℕ :=
  if m.testBit i then i+s else if (m <<< s).testBit i then i-s else i
lemma swap_image {N s m : ℕ} (h : m &&& (m <<< s) = 0) (u : m <<< s < 1 <<< N)
    (i : ℕ) (hi : i < N) :
    moved s m i < N ∧ moved s m (moved s m i) = i ∧
    ∀ a, (swapWord s m a).testBit (moved s m i) = a.testBit i := by
  have dis (t : ℕ) : (m <<< s).testBit t = true → m.testBit t = false := by
    have z := congrArg (fun x : ℕ => x.testBit t) h
    change (m &&& (m <<< s)).testBit t = (0 : ℕ).testBit t at z
    simp only [Nat.testBit_and, Nat.zero_testBit] at z
    intro e
    simpa [e] using z
  by_cases e : m.testBit i = true
  · have b : (m <<< s).testBit (i+s) = true := by simp [e]
    have z := dis _ b
    have p : i+s < N := by
      by_contra! y
      rw [Nat.shiftLeft_eq 1, one_mul] at u
      have ul := Nat.testBit_lt_two_pow (lt_of_lt_of_le u (Nat.pow_le_pow_right (by decide) y))
      rw [b] at ul; contradiction
    refine ⟨by simpa [moved,e] using p, by simp [moved,e,z,b], ?_⟩
    intro a
    simp only [moved,e,if_true,swapWord,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,
      Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
    simp [z,e, Nat.add_comm s i]
    grind
  · by_cases b : (m <<< s).testBit i = true
    · have bs := b
      simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at bs
      have z : (m <<< s).testBit (i-s) = false := by
        by_contra! hh
        have f := dis (i-s) (by simpa using hh)
        rw [bs.2] at f; contradiction
      have t : i-s+s=i := by omega
      have t' : s+(i-s)=i := by omega
      refine ⟨by simp [moved,e,b]; omega, by simp [moved,e,b,bs.2,t], ?_⟩
      intro a
      have zz : (((a ^^^ (a >>> s)) &&& m) <<< s).testBit (i-s) = false := by
        simp only [Nat.testBit_shiftLeft, Nat.testBit_and]
        rw [Nat.testBit_shiftLeft] at z
        grind
      simp only [moved,e, Bool.false_eq_true, if_false,b,if_true,swapWord,Nat.testBit_xor,
        Nat.testBit_or,zz,Nat.testBit_and,Nat.testBit_shiftRight,bs.2,t']
      simp
    · have zz (a : ℕ) : ((a &&& m) <<< s).testBit i = false := by
        simp only [Nat.testBit_shiftLeft, Nat.testBit_and]
        rw [Nat.testBit_shiftLeft] at b
        grind
      refine ⟨by simpa [moved,e,b] using hi, by simp [moved,e,b], ?_⟩
      intro a
      simp only [moved,e, Bool.false_eq_true, if_false,b,swapWord,Nat.testBit_xor,
        Nat.testBit_or,zz,Nat.testBit_and]
      simp
lemma step_unique {N k j : ℕ} {x : Mat} (h : Unique N (step N k j x)) : Unique N x := by
  unfold step at h
  dsimp only at h
  generalize (if 2^k < N then low N ^^^ stripe N (2^k) else 0) = dir at h
  split at h
  · rename_i b
    intro i j hi hj eq
    obtain ⟨il, ir, im⟩ := swap_image b.1 b.2 i hi
    obtain ⟨jl, jr, jm⟩ := swap_image b.1 b.2 j hj
    have ee := h _ _ il jl (by simpa [read, Function.comp_def, im, jm] using eq)
    rw [ee] at ir
    exact ir.symm.trans jr
  · exact h
lemma fold_unique {N : ℕ} (ts : List ℕ) (x : Mat) (f : Mat → ℕ → Mat)
    (step' : ∀ a t, Unique N (f a t) → Unique N a)
    (h : Unique N (ts.foldl f x)) : Unique N x := by
  induction ts generalizing x with
  | nil => exact h
  | cons a ts ih => exact step' _ _ (ih _ h)
lemma order_unique {x : Mat} {d : ℕ} (h : sorted (2^d) (order d x) = true) : Unique (2^d) x := by
  have z := sorted_unique h
  unfold order at z
  refine fold_unique _ _ _ ?_ z
  intro a k u
  unfold pass at u
  exact fold_unique _ _ _ (fun _ _ => step_unique) u
lemma read_act (p x : Mat) (i : ℕ) :
    read (act p x) i = act p (read x i) := by
  simp only [read,act,List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, List.getElem?_map]
  cases x[j]? <;> simp
lemma act_act {p q : Mat} (h : ∀ j ∈ p, j < q.length) (a : List Bool) :
    act p (act q a) = act (act p q) a := by
  simp only [act,List.map_map]
  apply List.map_congr_left
  intro j hj
  simp [List.getElem?_eq_getElem (h _ hj)]
lemma canon_min_aux (x : Mat) (i : ℕ) (n : ℕ) (ps : List Mat)
    (pl : ∀ p ∈ ps, p.length = n) (a : Mat) (al : a.length = n) :
    let v := val (read (ps.foldl (fun a p => min2 a (act p x)) a) i)
    (v = val (read a i) ∨ ∃ p ∈ ps, v = val (read (act p x) i)) ∧
    v ≤ val (read a i) ∧ ∀ p ∈ ps, v ≤ val (read (act p x) i) := by
  induction ps generalizing a with
  | nil => simp
  | cons b bs ih =>
    have l : (act b x).length = n := by simp [act,pl b (by simp)]
    have l' := al.trans l.symm
    have z := ih (fun p hp => pl p (by simp [hp])) (min2 a (act b x)) ((min2_length l').trans l)
    rw [min2_spec l'] at z
    simp only [List.foldl_cons, List.mem_cons]
    dsimp only at z
    refine ⟨?_, le_trans z.2.1 (min_le_left ..), ?_⟩
    · rcases z.1 with e|⟨p,hp,e⟩
      · rcases min_choice (val (read a i)) (val (read (act b x) i)) with t|t
        · exact Or.inl (e.trans t)
        · exact Or.inr ⟨b,Or.inl rfl, e.trans t⟩
      · exact Or.inr ⟨p,Or.inr hp,e⟩
    · rintro p (rfl|hp)
      · exact le_trans z.2.1 (min_le_right ..)
      · exact z.2.2 p hp
lemma canon_min (x : Mat) (i : ℕ) {n : ℕ} {ps : List Mat} (h : ps ≠ [])
    (pl : ∀ p ∈ ps, p.length = n) :
    (∃ p ∈ ps, val (read (canon ps x) i) = val (read (act p x) i)) ∧
    ∀ p ∈ ps, val (read (canon ps x) i) ≤ val (read (act p x) i) := by
  have h' : ps.headD [] ∈ ps := by cases ps <;> simp_all
  have t := canon_min_aux x i n ps pl (act (ps.headD []) x) (by simp only [act,List.length_map]; exact pl _ h')
  refine ⟨?_, t.2.2⟩
  rcases t.1 with a|a
  · exact ⟨_, h', a⟩
  · exact a
lemma closed_spec {n : ℕ} {ps : List Mat} (h : closed n ps = true) :
    ∀ p ∈ ps, (p.length = n ∧ ∀ j ∈ p, j < n) ∧ (∀ q, (∃ s ∈ ps, act s p = q) ↔ q ∈ ps) := by
  simp only [closed,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  intro p hp
  refine ⟨(h p hp).1, ?_⟩
  intro q
  have e := (h p hp).2
  simp only [List.contains_iff_mem, List.mem_map] at e
  exact ⟨e.1 q, e.2 q⟩
lemma canon_le {n i j : ℕ} {x p q : Mat} {ps : List Mat}
    (h : closed n ps = true) (hp : p ∈ ps) (hq : q ∈ ps)
    (e : read (act p x) i = read (act q x) j) :
    val (read (canon ps x) i) ≤ val (read (canon ps x) j) := by
  have h0 : ps ≠ [] := by rintro rfl; simp at hp
  have u := closed_spec h
  have l : ∀ r ∈ ps, r.length = n := fun r hr => (u r hr).1.1
  obtain ⟨r,hr,eq⟩ := (canon_min x j h0 l).1
  obtain ⟨s,hs,e'⟩ := ((u q hq).2 r).2 hr
  have p' := ((u p hp).2 (act s p)).1 ⟨s,hs,rfl⟩
  have t := (canon_min x i h0 l).2 _ p'
  rw [read_act,read_act] at e
  have a := congrArg (act s) e
  rw [act_act (by rw [l _ hp]; exact (u s hs).1.2),
      act_act (by rw [l _ hq]; exact (u s hs).1.2), e'] at a
  rw [read_act, a, ← read_act, ← eq] at t
  exact t
lemma orbit_unique {n i j N : ℕ} {x p q : Mat} {ps : List Mat}
    (h : closed n ps = true) (hp : p ∈ ps) (hq : q ∈ ps)
    (u : Unique N (canon ps x)) (hi : i < N) (hj : j < N)
    (e : read (act p x) i = read (act q x) j) : i = j :=
  u i j hi hj (le_antisymm (canon_le h hp hq e) (canon_le h hq hp e.symm))
def point (n : ℕ) (x : Mat) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => ((x[j.val]?).getD 0).testBit i
lemma point_mem {n i : ℕ} {x : Mat} (l : x.length = n) (j : Fin n) :
    j ∈ point n x i ↔ (x[j.val]'(by omega)).testBit i = true := by
  simp [point,List.getElem?_eq_getElem (show j.val < x.length by omega)]
lemma read_point {n i j : ℕ} {x y : Mat} (l : x.length = n) (l' : y.length = n) :
    point n x i = point n y j ↔ read x i = read y j := by
  constructor
  · intro e
    apply List.ext_getElem (by simp [read,l,l'])
    intro k hk hk'
    have h : k < n := by simpa [read,l] using hk
    have z : (⟨k,h⟩ : Fin n) ∈ point n x i ↔ (⟨k,h⟩ : Fin n) ∈ point n y j := by rw [e]
    rw [point_mem l,point_mem l'] at z
    simpa [read] using z
  · intro e
    ext k
    have z := congrArg (fun a => a[k.val]?) e
    rw [point_mem l,point_mem l']
    simpa [read, List.getElem?_eq_getElem (show k.val < x.length by omega),
      List.getElem?_eq_getElem (show k.val < y.length by omega)] using z
lemma edge_sub {n i s t : ℕ} {x y : Mat} (l : y.length = n) (sub : ∀ w ∈ y, w ∈ x)
    (h : edge x t s = true) (hi : t ≤ i) (hi' : i < t+t) : point n y i ⊆ point n y (i+s) := by
  simp only [edge, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  intro j hj
  rw [point_mem l] at hj ⊢
  have z := congrArg (fun t : ℕ => t.testBit i) (h.1 _ (sub _ (List.getElem_mem (l:=y) (n:=j.val) (by omega))))
  simpa [low_test,hi,show i-t < t by omega, hj,Nat.add_comm s i] using z
lemma flat_sub {n N i : ℕ} {x y : Mat} (l : y.length = n) (sub : ∀ w ∈ y, w ∈ x)
    (h : flat x N = true) (hi : 0 < i) (hi' : i < N) : point n y 1 ⊆ point n y i := by
  simp only [flat,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  intro j hj
  rw [point_mem l] at hj ⊢
  have z := h _ (sub _ (List.getElem_mem (l:=y) (n:=j.val) (by omega)))
  rw [hj] at z
  have z' := congrArg (fun t : ℕ => t.testBit i) (z.resolve_left (by decide))
  simpa [valid_test hi hi'] using z'
lemma act_sub {n : ℕ} {ps : List Mat} {p x : Mat} (l : x.length = n)
    (h : closed n ps = true) (hp : p ∈ ps) : ∀ w ∈ act p x, w ∈ x := by
  intro w hw
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
  have e : j < x.length := by rw [l]; exact (closed_spec h _ hp).1.2 _ hj
  simp [List.getElem?_eq_getElem e]
lemma sep_ne {N i j r : ℕ} {xs : List Mat} (h : sep N xs = true)
    (hi : i < xs.length) (hj : j < i) (hr : 0 < r) (hr' : r < N)
    (l : xs[i].length = (xs[j]'(by omega)).length) :
    read xs[i] r ≠ read (xs[j]'(by omega)) r := by
  simp only [sep,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  have hh := h i hi j hj
  simp only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem (show j < xs.length by omega),
    Option.getD_some] at hh
  have z := congrArg (fun t : ℕ => t.testBit r) hh
  simpa [valid_test hr hr', dif_spec l] using z
structure Checked (n h k : ℕ) (p x : Mat) (ps : List Mat) : Prop where
  lp : p.length = n
  lx : x.length = n
  lg : ps.length = 2^h
  top : links h p = true
  bottom : links k x = true
  common : flat x (2^(k+1)) = true
  group : closed n ps = true
  distinct : sep (2^(k+1)) (ps.map fun z => act z x) = true
  upper : initial n (2^h) p x ps = true
  unique : Unique (2^(k+1)) (canon ps x)
variable {n h k : ℕ} {p x : Mat} {ps : List Mat}
lemma checked_ok (v : ok n h k p x ps = true) : Checked n h k p x ps := by
  simp only [ok,Bool.and_eq_true,beq_iff_eq] at v
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,i⟩,j⟩,l⟩ := v
  exact ⟨a,b,c,d,e,f,g,i,j,order_unique l⟩
lemma Checked.member (v : Checked n h k p x ps) {g : ℕ} (hg : g < 2^h) :
    (ps[g]?).getD [] ∈ ps := by
  have lg := v.lg
  simp [List.getElem?_eq_getElem (show g < ps.length by omega)]
lemma Checked.lview (v : Checked n h k p x ps) {g : ℕ} (hg : g < 2^h) :
    (view ps x g).length = n := by
  simp only [view,act,List.length_map]
  exact (closed_spec v.group _ (v.member hg)).1.1
lemma Checked.first (v : Checked n h k p x ps) {g : ℕ} (hg : g < 2^h) :
    point n p (2^h+g) = point n (view ps x g) 1 ∧
    (∀ j < g, 0 < j → point n p g ≠ point n p j) ∧
    ∀ j < 2^h, ¬ point n (view ps x g) 1 ⊆ point n p j := by
  have z := v.upper
  simp only [initial,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq,
    Bool.or_eq_true,bne_iff_ne,List.any_eq_true] at z
  obtain ⟨⟨a,b⟩,c⟩ := z g hg
  refine ⟨(read_point v.lp (v.lview hg)).2 a,?_,?_⟩
  · intro j hj hpos e
    exact ((b j hj).resolve_left hpos.ne') ((read_point v.lp v.lp).1 e)
  · intro j hj sub
    obtain ⟨r,hr,hr1,hr2⟩ := c j hj
    have hmem : (⟨r,hr⟩ : Fin n) ∈ point n (view ps x g) 1 := by
      simpa [point,occ] using hr1
    have hmem' := sub hmem
    simp only [point, Finset.mem_filter] at hmem'
    unfold occ at hr2
    simp [hmem'.2] at hr2
lemma Checked.upper_ne (v : Checked n h k p x ps) {i j g : ℕ} (hi : i < 2^h)
    (hj : 0 < j) (hj' : j < 2^(k+1)) (hg : g < 2^h) :
    point n p i ≠ point n (view ps x g) j := by
  intro e
  apply (v.first hg).2.2 _ hi
  rw [e]
  exact flat_sub (v.lview hg) (act_sub v.lx v.group (v.member hg)) v.common hj hj'
lemma Checked.lower_ne (v : Checked n h k p x ps) {i g g' : ℕ} (hi : 0 < i) (hi' : i < 2^(k+1))
    (hg : g < 2^h) (hgg : g' < g) :
    point n (view ps x g) i ≠ point n (view ps x g') i := by
  have lg := v.lg
  have hg' : g' < 2^h := by omega
  let xs := ps.map fun z => act z x
  have len : xs.length = 2^h := by simp [xs,lg]
  have t (j : ℕ) (hj : j < 2^h) : xs[j]'(by omega) = view ps x j := by
    simp [xs, view,List.getElem?_eq_getElem (show j < ps.length by omega)]
  have a := sep_ne v.distinct (show g < xs.length by omega) hgg hi hi'
    (by rw [t g hg,t g' hg',v.lview hg,v.lview hg'])
  rw [t g hg,t g' hg'] at a
  exact fun e => a ((read_point (v.lview hg) (v.lview hg')).1 e)
def atIndex (n G : ℕ) (p x : Mat) (ps : List Mat) (i : ℕ) :=
  if i < G then point n p i else point n (view ps x (i % G)) (i / G)
lemma parts {G i N : ℕ} (g : 0 < G) (il : G ≤ i) (iu : i < G*N) :
    0 < i/G ∧ i/G < N ∧ i%G < G := by
  rw [mul_comm] at iu
  exact ⟨Nat.div_pos il g,(Nat.div_lt_iff_lt_mul g).2 iu,Nat.mod_lt _ g⟩
lemma Checked.inj (v : Checked n h k p x ps) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) (iu : i < 2^h * 2^(k+1)) (ju : j < 2^h * 2^(k+1))
    (e : atIndex n (2^h) p x ps i = atIndex n (2^h) p x ps j) : i = j := by
  unfold atIndex at e
  have hp : 0 < 2^h := by positivity
  split at e <;> rename_i a <;> split at e <;> rename_i b
  · rcases lt_trichotomy i j with t|t|t
    · exact ((v.first b).2.1 i t hi e.symm).elim
    · exact t
    · exact ((v.first a).2.1 j t hj e).elim
  · obtain ⟨u,w,z⟩ := parts hp (le_of_not_gt b) ju
    exact (v.upper_ne a u w z e).elim
  · obtain ⟨u,w,z⟩ := parts hp (le_of_not_gt a) iu
    exact (v.upper_ne b u w z e.symm).elim
  · obtain ⟨u,w,z⟩ := parts hp (le_of_not_gt a) iu
    obtain ⟨u',w',z'⟩ := parts hp (le_of_not_gt b) ju
    have ee := (read_point (v.lview z) (v.lview z')).1 e
    have d := orbit_unique v.group (v.member z) (v.member z') v.unique w w' (x:=x) ee
    rw [← d] at e
    have m : i % 2^h = j % 2^h := by
      rcases lt_trichotomy (i % 2^h) (j % 2^h) with t|t|t
      · exact (v.lower_ne u w z' t e.symm).elim
      · exact t
      · exact (v.lower_ne u w z t e).elim
    have t := Nat.mod_add_div i (2^h)
    rw [d, m, Nat.mod_add_div] at t
    exact t.symm
def index : List Bool → ℕ
  | [] => 1
  | b :: bs => 2 * index bs + if b then 1 else 0
def inc (t : ℕ) (b : Bool) : ℕ := if b then 2 * 2^t else 2^t
lemma index_bounds (xs : List Bool) : 2^xs.length ≤ index xs ∧ index xs < 2^(xs.length+1) := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [pow_succ] at ih
    cases b <;> simp [index,pow_succ] <;> omega
lemma index_pos (xs : List Bool) : 0 < index xs :=
  lt_of_lt_of_le (by positivity) (index_bounds xs).1
lemma index_inj : Function.Injective index := by
  intro u
  induction u with
  | nil =>
    intro v e
    cases v with
    | nil => rfl
    | cons b bs =>
      have t := index_pos bs
      cases b <;> simp [index] at e <;> omega
  | cons b bs ih =>
    intro v e
    have t := index_pos bs
    cases v with
    | nil => cases b <;> simp [index] at e <;> omega
    | cons c cs =>
      cases b <;> cases c <;> simp [index] at e ⊢ <;> first | exact ih (by omega) | omega
lemma index_append (xs : List Bool) (b : Bool) :
    index (xs ++ [b]) = index xs + inc xs.length b := by
  induction xs with
  | nil => cases b <;> rfl
  | cons c xs ih =>
    cases c <;> cases b <;> simp [index,ih,inc,pow_succ] at * <;> omega
lemma index_upper {xs : List Bool} (hxs : xs.length ≤ h+k) : index xs < 2^h * 2^(k+1) := by
  rw [← pow_add,← Nat.add_assoc]
  exact lt_of_lt_of_le (index_bounds xs).2 (Nat.pow_le_pow_right (by decide) (by omega))
lemma links_sub {a y : Mat} {i t d : ℕ} (l : y.length = n) (sub : ∀ w ∈ y, w ∈ a)
    (H : links d a = true) (ht : t < d) (hi : 2^t ≤ i) (hi' : i < 2^(t+1)) (b : Bool) :
    point n y i ⊆ point n y (i + inc t b) := by
  simp only [links, List.all_eq_true,List.mem_range,Bool.and_eq_true] at H
  have u : i < 2^t + 2^t := by rw [pow_succ] at hi'; omega
  cases b
  · exact edge_sub l sub (H t ht).1 hi u
  · exact edge_sub l sub (H t ht).2 hi u
lemma Checked.map_top (v : Checked n h k p x ps) {i : ℕ} (hi : i < 2^(h+1)) :
    atIndex n (2^h) p x ps i = point n p i := by
  rw [pow_succ] at hi
  unfold atIndex
  split
  · rfl
  · rename_i z
    let g := i - 2^h
    have hg : g < 2^h := by unfold g; omega
    have ei : i = 2^h + g := by unfold g; omega
    have h0 : 0 < (2:ℕ)^h := by positivity
    have hm : i % 2^h = g := by rw [ei, Nat.add_mod_left, Nat.mod_eq_of_lt hg]
    have hd : i / 2^h = 1 := by
      have x := (Nat.le_div_iff_mul_le h0 (x:=1) (y:=i)).2 (by omega)
      have y := (Nat.div_lt_iff_lt_mul h0 (x:=i) (y:=2)).2 (by omega)
      omega
    rw [hm,hd,← (v.first hg).1,← ei]
lemma Checked.map_low (v : Checked n h k p x ps) {i u : ℕ} (hu : u < k)
    (hi : 2^(h+u) ≤ i) (hi' : i < 2^(h+u+1)) (b : Bool) :
    atIndex n (2^h) p x ps i ⊆ atIndex n (2^h) p x ps (i + inc (h+u) b) := by
  have h0 : 0 < (2:ℕ)^h := by positivity
  have hp : 2^h ≤ i := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hi
  have e : inc (h+u) b = 2^h * inc u b := by
    cases b <;> simp [inc,pow_add] <;> ring
  rw [pow_add, Nat.mul_comm] at hi
  rw [Nat.add_assoc, pow_add, Nat.mul_comm] at hi'
  have hm : i % 2^h < 2^h := Nat.mod_lt _ h0
  simp only [atIndex, if_neg (not_lt_of_ge hp), if_neg (show ¬ i + inc (h+u) b < 2^h by omega)]
  rw [e,Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ h0]
  exact links_sub (v.lview hm) (act_sub v.lx v.group (v.member hm))
    v.bottom hu ((Nat.le_div_iff_mul_le h0).2 hi) ((Nat.div_lt_iff_lt_mul h0).2 hi') b
lemma Checked.step (v : Checked n h k p x ps) (xs : List Bool) (b : Bool) (hxs : xs.length < h+k) :
    atIndex n (2^h) p x ps (index xs) ⊆ atIndex n (2^h) p x ps (index (xs ++ [b])) := by
  rcases lt_or_ge xs.length h with ht|ht
  · rw [v.map_top (lt_of_lt_of_le (index_bounds xs).2 (Nat.pow_le_pow_right (by decide) (by omega))),
      v.map_top (lt_of_lt_of_le (index_bounds (xs ++ [b])).2
        (Nat.pow_le_pow_right (by decide) (by simp;omega))), index_append]
    exact links_sub v.lp (fun _ z => z) v.top ht (index_bounds xs).1 (index_bounds xs).2 b
  · obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le ht
    rw [index_append,e]
    have t := index_bounds xs
    rw [e] at t
    exact v.map_low (by omega) t.1 t.2 b
theorem cert (v : ok n h k p x ps = true) : AdmitsMonotoneEmbedding (h+k) n := by
  have C := checked_ok v
  let f : TreeVertex (h+k) → Finset (Fin n) := fun w => atIndex n (2^h) p x ps (index w.val)
  have fi : Function.Injective f := by
    intro a b e
    exact Subtype.ext (index_inj (C.inj (index_pos _) (index_pos _)
      (index_upper a.property) (index_upper b.property) e))
  refine ⟨⟨f,fi⟩,?_⟩
  intro w b hw
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨C.step _ _ hw,?_⟩
  intro e
  have eq := fi e
  have z := congrArg (fun v : TreeVertex (h+k) => v.val.length) eq
  simp at z
lemma pad {d m : ℕ} (a : AdmitsMonotoneEmbedding d m) (hm : m ≤ n) :
    AdmitsMonotoneEmbedding d n := by
  obtain ⟨f,hf⟩ := a
  exact ⟨⟨fun u => (f u).map (Fin.castLEEmb hm),
    fun _ _ e => f.injective (Finset.map_inj.mp e)⟩, fun u b hu =>
      Finset.map_ssubset_map.mpr (hf u b hu)⟩
lemma concat {d e m : ℕ} (a : AdmitsMonotoneEmbedding d m)
    (b : AdmitsMonotoneEmbedding e n) : AdmitsMonotoneEmbedding (d+e) (m+n) := by
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  let L : TreeVertex (d+e) → TreeVertex d := fun v => ⟨v.val.take d,by simp⟩
  let R : TreeVertex (d+e) → TreeVertex e := fun v => ⟨v.val.drop d,by simp; omega⟩
  let F (v : TreeVertex (d+e)) := ((f (L v)).disjSum (g (R v))).map finSumFinEquiv.toEmbedding
  have inj : Function.Injective F := by
    intro u v q
    obtain ⟨l,r⟩ := Finset.disjSum_inj.mp (Finset.map_inj.mp q)
    have l' : u.val.take d = v.val.take d := congrArg Subtype.val (f.injective l)
    have r' : u.val.drop d = v.val.drop d := congrArg Subtype.val (g.injective r)
    apply Subtype.ext
    calc
      _ = u.val.take d ++ u.val.drop d := (List.take_append_drop _ _).symm
      _ = v.val := by rw [l',r',List.take_append_drop]
  refine ⟨⟨F,inj⟩,?_⟩
  intro u bit hu
  let v : TreeVertex (d+e) := ⟨u.val ++ [bit],by simp;omega⟩
  change F u ⊂ F v
  unfold F
  apply Finset.map_ssubset_map.mpr
  rcases lt_or_ge u.val.length d with t|t
  · have he : (L u).val.length < d := by simp [L,t]
    have hl : L v = ⟨(L u).val ++ [bit], by simp; omega⟩ := by
      apply Subtype.ext
      simp only [v,L,List.take_of_length_le t.le,
        List.take_of_length_le (show (u.val ++ [bit]).length ≤ d by simp;omega)]
    have hr : R v = R u := by
      apply Subtype.ext
      simp only [v,R,List.drop_of_length_le t.le,
        List.drop_of_length_le (show (u.val ++ [bit]).length ≤ d by simp;omega)]
    rw [hl,hr]
    exact Finset.disjSum_ssubset_disjSum_of_ssubset_of_subset (hf _ bit he) (by rfl)
  · have he : (R u).val.length < e := by simp [R]; omega
    have hl : L v = L u := Subtype.ext (List.take_append_of_le_length t)
    have hr : R v = ⟨(R u).val ++ [bit],by simp; omega⟩ :=
      Subtype.ext (List.drop_append_of_le_length t)
    rw [hl,hr]
    exact Finset.disjSum_ssubset_disjSum_of_subset_of_ssubset (by rfl) (hg _ bit he)
lemma base0 : AdmitsMonotoneEmbedding 0 1 :=
  cert (h:=0) (k:=0) (p:=[2]) (x:=[2]) (ps:=[[0]]) (by decide +kernel)
lemma base1 : AdmitsMonotoneEmbedding 1 2 :=
  cert (h:=1) (k:=0) (p:=[4,8]) (x:=[2,0]) (ps:=[[0,1],[1,0]]) (by decide +kernel)
def perms4 : List Mat := [[0, 1, 2, 3, 4, 5, 6], [1, 0, 3, 2, 5, 4, 6]]
def pre4 : Mat := [4, 8, 0, 0, 0, 0, 0]
set_option maxHeartbeats 5000000 in
def tree4 : Mat := unpack 7 3 1 [
0x4c,
0xa4,
0x78] [
0x41,
0xa,
0x90,
0x24]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checked4 : ok 7 1 3 pre4 tree4 perms4 = true := by decide +kernel
theorem base4 : AdmitsMonotoneEmbedding 4 7 := cert checked4

def perms7 : List Mat := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [1, 0, 3, 2, 5, 4, 7, 6, 9, 8]]
def pre7 : Mat := [4, 8, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxHeartbeats 5000000 in
def tree7 : Mat := unpack 10 6 1 [
0xc0248f496d03d83c,
0x1170e1b9ca8a1764,
0x201299e1e63c91f0,
0xe8d000611406008] [
0x8d14960a46201860,
0x54c17104890b0512,
0xb24a0a103050828d,
0x602701e100846000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checked7 : ok 10 1 6 pre7 tree7 perms7 = true := by decide +kernel
theorem base7 : AdmitsMonotoneEmbedding 7 10 := cert checked7

def perms10 : List Mat := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12], [0, 1, 4, 5, 2, 3, 8, 9, 6, 7, 12, 13, 10, 11], [1, 0, 5, 4, 3, 2, 9, 8, 7, 6, 13, 12, 11, 10]]
def pre10 : Mat := [84, 168, 16, 32, 64, 128, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxHeartbeats 5000000 in
def tree10 : Mat := unpack 14 8 5 [
0x44e3d8eefba78c8549aa6fc34d0599afe999c437176e6f93b2123b2c2bf8d4f4,
0x6d41c10f68eb28c408de0e450db4403664cc001e382336c0c7106db09361920c,
0x6a9d35550e1c7727f827b0a977fb759897636b88ad0ba66d79e50fc7dc70dea0,
0x933eba48b372c1d8f7f9b11ed80a0241013458e3c290193f2cc8d23b269725cc] [
0xa98c807032b080284206e300149402000830012501a200002488103210208800,
0x102a450148410a100922a8140040280080020010840004080015e10002014163,
0x352aa84a10c754200711400512ad0910408408a0818822003000a880c842008,
0x60b110e0401209a5304050db0100014741440c000244704280000005a1101680,
0x4c054f0b9ce8800984880021aa0104283281b2407001099558620440404a0014]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checked10 : ok 14 2 8 pre10 tree10 perms10 = true := by decide +kernel
theorem base10 : AdmitsMonotoneEmbedding 10 14 := cert checked10

def perms13 : List Mat := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16], [0, 1, 4, 5, 2, 3, 8, 9, 6, 7, 12, 13, 10, 11, 16, 17, 14, 15], [1, 0, 5, 4, 3, 2, 9, 8, 7, 6, 13, 12, 11, 10, 17, 16, 15, 14], [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 17, 16, 15, 14], [1, 0, 3, 2, 5, 4, 11, 10, 13, 12, 7, 6, 9, 8, 16, 17, 14, 15], [0, 1, 4, 5, 2, 3, 12, 13, 10, 11, 8, 9, 6, 7, 15, 14, 17, 16], [1, 0, 5, 4, 3, 2, 13, 12, 11, 10, 9, 8, 7, 6, 14, 15, 16, 17]]
def pre13 : Mat := [21844, 43688, 4368, 8736, 17472, 34944, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 0, 0, 0, 0]
set_option maxHeartbeats 5000000 in
def tree13 : Mat := unpack 18 10 69 [
0x70876b77da7afcfe79b5ef5257f7388be9fd9fedcbe373d54b06b63faf3b1fe54b7c6f66f7f77b5dde7f937f6c75bffd70b5cdb784e7eaff7775798902b771973cf2b3d8c4d174ef77f77a9fdb037557e675f11b667e3bd2f925fbfff0dff365b72b72767abd27a586fffde7a147e337f1dbbce57ff54dfe7f68c67995920ed8,
0x204954952c5f7c84c038b6cc173f95d55487a320819c73870a4d20b016772d56c854923a169c775522bbb04d3c44a51c0069d31136a3b1020cd482c4910352db1605b35dc45107294ec64b90e0d7045da7d40a45321694d4993fd51b608c3a880c383182636728581094d0158e94d337f71c0c9f5b69d341914204705ca26908,
0x8dcaa2e82d4aecc834d4dfcc153318cc7f0ef7b5fd1764085b44647c6f66ec130971df8bffb03edd6c6ff0ceeb88c9dc844df6183fe7a4cea0aaff5d748e2c53f748c4f82d05a82e470eee29ecde26c1ea4005cc06d35fbc5fbb9b4ee70e52bc84bcf006fceed478759636891665c48ab92d89f7be49f7e482bc0d36c8f11330,
0x895894902747ad2bf1495f9d31bdc576bd22bc39131d051b7d7d3be0b94c2c13fd2a919ab92e5ea1a5fdeec9516a0b2c2d5e13407b51b9441afd9f5fd157234b423d4c8d14f3233c797ecd51e2d60d09fbd51b47111e8d07007bc526ac215ebedc7845b53d62defa59103d125fd595dd1787e17fce08d2c9899fb8515ebde368,
0x1220000210a00200020200228840220000400002004088608082000100801208028000000040800200000030001110030200002000084221000000200a0080200002000202084000800110000020c020002a402088202000200020001010000020010a480010000002400000200a080000000200000200124000008021000484] [
0x614000291cc0308488c04001002888c016420003408e2e0008628184c01c30a90802c600820000200000824218400862020000100000030a00000000005018084c00c208000120000005026200120186000000001280009140040882040181500004040900120900000820004018d5000408900800014005480088080205700,
0x61121a4228013f808128015e024041103082400002100001010080aa0100102008214412108380180208004a5c4001201031600002174040006002102838850e0000026040202126d2c80c00400010861048002162110522210401100010024210022000064844400004000000100000800a0204000803a98004110000060000,
0x202344884048005802e308a02101810011024124600100080010184239722440020082a1a0442c00944200000810480800461880800498040c08a824008030000819008c07408000200482081304c7400e90b08608060040081300010080400084c8012300108002403808fe032a300000100021000400400342000238590038,
0xc01a0a405146010b014c252009a120a06101d4088b1b72632a80200120800c601001044424890a00090a6000200a441cc80000041000503128040804200080153201012181600080c322180842200018001080004400a0400800402c0200100220006800004020d0301010050404284212504520c71e8002031803004000842,
0x1ac4067500a290061a00400008a03c038884021b01440846e818000180824014449d80102504424548245191002a10400308830c2ce802804001110311420a400006010020894c01010100110080002001020100008020100048b2440c0d80280101101c40220120a4c000008084002810000000120000160008464c02802005,
0xd048c918b212c0274450b409cd45406442298884470a0118054145240004080128420109001021003101000080a10210000004721000200801160448840040322000e001000000d00000004008580800002446589000d080c220082013022480483488002980180018027401280000034e807088618200000800200141008080]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checked13 : ok 18 3 10 pre13 tree13 perms13 = true := by decide +kernel
theorem base13 : AdmitsMonotoneEmbedding 13 18 := cert checked13

def perms16 : List Mat := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20], [0, 1, 4, 5, 2, 3, 8, 9, 6, 7, 12, 13, 10, 11, 16, 17, 14, 15, 20, 21, 18, 19], [1, 0, 5, 4, 3, 2, 9, 8, 7, 6, 13, 12, 11, 10, 17, 16, 15, 14, 21, 20, 19, 18], [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 18, 19, 20, 21, 14, 15, 16, 17], [1, 0, 3, 2, 5, 4, 11, 10, 13, 12, 7, 6, 9, 8, 19, 18, 21, 20, 15, 14, 17, 16], [0, 1, 4, 5, 2, 3, 12, 13, 10, 11, 8, 9, 6, 7, 20, 21, 18, 19, 16, 17, 14, 15], [1, 0, 5, 4, 3, 2, 13, 12, 11, 10, 9, 8, 7, 6, 21, 20, 19, 18, 17, 16, 15, 14]]
def pre16 : Mat := [21844, 43688, 4368, 8736, 17472, 34944, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxHeartbeats 5000000 in
def tree16 : Mat := unpack 22 13 69 [
0xfad8d592c433187772af7edfd1e07e97aa76871695571a7bd2eaa9fc946661efff57e718d6be0aceee3f863edfd28021f36a6975ac731421f56eeed637b290e74e487e13d2f5dfbf06b288b55d74ddcbdadbb87e5bf75ecdf682aefdad97f663bff56007dcbfc8e7870b128e2237a48ffdc630e722c8aefedfbd6b659d5320da6a69cc6bf69a597db2ad76f69ee7ab636c1be2cfcad674efe9433597bcd373f7c71557f829f7b7f4d1dfeb9eb03319a55e1ebf5892552a96e7fe423b182bd4fe137c41e26d945ae4c23a8d64e356b9666a573122fad6ec8b757fb2af91864631dd93747c7ff39e32d06eb99cc3ffc74fb80a983158f99efaf1f1d5c38d86ebf2a7f6f9d3fb178ed2b8aca912f73436ef544f6585ee97df9cdb2fbe766e7b473be6aff6b70479bf9a1bada7bec3b0f25f3617f6f69259a9e2d83706bfcc46d3ef7dbe8b6ff622eab181ac7ee6a6ac9c776a6473a1961d5763a31ef0bb6393e165de1dd6cfded7ff02bafbea3d565277ef47b9e636f57e7b1177b4e7f7d219dd877748e4ff6dfabed8e19a96157e7fdcaebba7755fe5877292922c8eb6f0344c1bfe77b37ffffe324ed696c3bf7b9489ffe27267e747b25ff9f7d6aa9c53d3eff722c6bc0a975a479faa9624cf87f5d9ab06f972f71055fbc5f97348d64af003e7a223b4a2d32fff15ebab4e1e7f53ca6576fbb80b2c3ffc8d67f7d37e9a59b4fbef4cc25b7e73c482e8eec66eb1a247ab62fb7384bbaf7abaf567afbfcb1418d7dffbede5efbd55dce6f2d9f6fe1306ee4e95b124af8e5b97e6bffc86b4c1eb43b20f73f9fea8dbd4ffeef99ff6d6d73ef99557fefe2cdec974f63fd65c543df5e646cbb29ff8b56df278d5d6f50f98f51616abfcdc5775cdf198ac3f9dbabeff5576e316de07efeed3300777f27d6cf342fb7c236efb39c3f43a228f8338ba52f356f48a5c7762b73b2bdf17dbce7c7eb7dff417547e6de51b21d793cf7303c167bfe1b3547facf38fefdef267dbc345b32f7acc4fba33be86d296bfd6b676fedf92c7ffcc92feaccbc7dfea853397b2d96567d3c1c0d39c7c3230e6f5d36e6c9effb2ae4ff4f5efd779c9a1e797489dff9fdaf06344c9a617d67caa672a43f533f87a245ef72a6786a5b6d887ebf7e7cdc5b3fbed92de5863a97fcee39c39a6efb647f72dff5a5f7bf7f1976ea22bebcc3f22f5d5030cb89fa9f4f6a463c8de4eefedb7578312bb96967727fbf0d8ec836f7ecf96d6a2f1f29f10987237a244d497fbe6c38f278dd6dffd3f941abab4d376c77e3c506f77cbf35315379bdeef201d390eb21ad892cdfc24e7141df316fd7b51a2ff377eeebefe031f63b66c3bf1e37c9525566df9745367db8cdb6efbefa0c99f19e980770e07ef6edff6cdbd14bc8ebfa7ffe3773cd6f8e8eeed6f18af915f49faadb50e796eb6722b69dd58,
0x7d001b7820039f09203539ac500a29eddc579e3685cbed25b0046ac420679f950fa86b12c3ca1e8a7dcc630fe132ba02ca55401bb541b64bc17159203b69266c4b7d12c80410e88a61f55c43610f0949bd94015d281331795a08a3871bcb11c269de645bed131923d667c0b0e7b070214d2d3410c757968806dc38724d63c09078d0c21807a78a5463f1256963cfc8c9c8b7bc9a4e2f102168b8235c233b7742659c0843002a516806b5158065e9f02cc917470024cd22786889812169a1215854b10319c535680073863433502f5ba25f336962ff8e116d9020c43deccd722128610c21684a0c409472428df6721661d95634178507ac10fc0c1eb542eb8568c6f9d482ce3a7133ff409a0147c94743f1e050535113286843f8b074f3e962fb7d5b8604b443102b43d03528784b5eeb7530d2d30e32fd90cdbc821574e85811cc409c17845a1229d10a666b51e52aa358d50356d30f812e4e3334e3e3725dd100c15c502286122866581d5b745b416d90ac86af6c89ec1adb480883e3df909a12e8d2ad0d2231b21d6f5a415cf441d4c2c3403b5de36d344c891840c9e1a0d96a9806340a0da936ec7391ee04b21f51a98505d1e7807829c23f76d4ef69012d81d404384182d0c86ae90d49c73d2813ea89e2b96db2e2238583056915610cdabc38a2484267a9815745cb405d194bf20fc1815986a8512183961140c058501a7a3c421954aaa07cdd434a7268a3501286d620781c403191e65e1d41c95940809040b4902f1d0032cb52cb620f85d1280944817466726e22688f83b6e10121aac1844530474784b6325751257c3826d14835c8aa46c32c33a14c0969b16373a34e07b7a8a09398558b266345600963d2e2c691aa503c01350493b75425efdb7f8c2a359f7d697288263702ab3711082112000c51e243c2ab317914bf316612aa4f025602c1e75726fe61074bf04a48401a1a603f15019d30f9187128347e0c134f3bdc47e002e002f9ca71805a425f09d4425715d4e56490e82d38e0c488806b001cc1183c962a1775286bba63ab500bd88c566875c6d4534ae80ab8546944832105a440835c20286cc93012d1e3fa081b4e1b496b87bd7e602645b02d8201438697605a4c086880d0a828b276c2771979a93828505764a1866620d082d6d4e3731f43ec5c893d21a63107ccb141445181b2043a003930080cd03b1a5967a03c2f6a3b75c34171a12ce034d36800b1e40e200a3220b46b6ecc3b7491fce028f2e8722ae26ac5d7975cb44f3b2684b6265c286343a52466904de0e2524e300d00c17118fe5da466f8e82d04398875c5da08598ec88a8b0088674855c8f51339299c94d1a533510161c0893a75812e00ba771a1700796910457a630f2a4010789466e96d2158704ffe1d5fc4010a92fc643103a8e89c1c875133307b1781cd9648,
0xbaf6b6cdb727f039adcb3db9d2161ddba592d0e33b630b398fb03eedfc7a108cfb2da2d47ac942d7ac321aa3c37ed4f59eea86957267f95ba95aac857e84c1753950a24d3f2a897e04bbac2d12e75756c8b2bff62fc900262139c0e410856c5c6fef5fa403a59db924d118e12353a1dcba12fa1752d0e39d65d1b8e7b2f637822050e5010a3be5d52451b7f702f7be553732d18f996cdb3b3f4796b6c05d70869049736df4121b47a83a34b8681e22f2f5d08694e74b737bb1fb45e7077c19f913103412b68ec0d7e621a2d9abc70c142e8a00b39c8367902af52fc19fba1deb1f8fe763fc36ea0d0fee97fdd47b7bdbea8880d8b721cb00222b42e300f6b467a2eae393bfc83180ec3956e10922225e5a5aad8502019b18d03416e0e14c4b422111faa773b4e0dcb0a685eda226670370f7ebee04e689cdfa5333ebe677818f4185e00ba197c2cc25973bd75cd26c6b0428100b5d7b645b8d5179e9b4d2f726a121515b32bee3d5e3fdac8559f6fc790121a162b62a7d4f4b1354c84073f1e13317faaf3044cc8dc6109225425bb6e1b1b59655f197a1c1891af9e810120757af7662bc816bc42f7510ad7d95fbd1d83442a14e48a70014fc901f84ced6b02b3cfa97c5f461ebc8fb1b76dfe31a922fdab247b76164aab3a621d27921efd3e6a1315fb625149d27a01a12b000c4e56522f67b072018655bb9f0f1f073ea3bb7e3952fbef2109523eaf0077d77dcfee491e04682f474acc26169501671c29382b2f607ab3823a53d7ad4ca603323217d1806d773765217333dc9672810f3265ee87a655be6319eb5a3e022f5621a9a70628346bcb230738fe4d23ec101cb1484b1dacaf4d4e6c742a68a20c94d170550ce0eb55f72b23388af7b42b3c699a37b0146c1510599623f8af336539d93442766871197b2ccb1742ab169916cb2461951217b90070c6be0ef1f7aa5e210fdcbebe3f7e11a362a4a0dcab85b32d8f1ac132473823c0a972781fb87a4115f60f2b93fa582e38081e311aa74b707f07150a3e2a53d15eb636c61995e41c94e00f68c30aa4938fbf8d6595714a349170b1400295939b607cff43146c364aeb6416b0eb3ab584c3ba7cb19a1a0e32e7ffdfb6baa4d177432993985fbf7f319fbc8a68c90523181a1590eaf3336e189ca06d4a4ee8ee61ae60381a50302212194116f0374795532dec758cedec7244611895b5354a8e76a77b4de40bb9472a42ff29331d547a1c7cd96b0f1a92755f421f44bd731e8784df32beacfb151a0e57bf7d7a2c14bfd669b521cb9d71393a23fb13184968603f6685d4accd1690f8ac78a48624107b7af61c5b720e4a864297a56c42e4205f109d036173b60c4d272c8b9b0e17f60a88212dee5e69a961f33096e1baddb304084ff00711306e31ebf348b21566d8b16e9c126b7de25f86a5f8e6c90,
0xb00d06ea65eac20d3622212a17d7e5ed2c585a63414a0306e54d23a1e9c53aca4b7cf70b084fd99a5b076e7b5b75df426c2e35c256d1e24e99d4f4b11830662807982dd8ce45682ab751856b84fb8d06cc5dcb2bae00047e004df61ad6830edd756aa71237469dd909f24dfc1566e18401fdeb9e6f565e48524c351ac6660147dd9d5f4ef86d8e18155c2b41d1ca43d10a78301a8fb8e51e2648eec0662c62c6498886d36524e7a3036435c155ea25a18505c38967cd6cfa4c4955e3674465fd18600e95c14be716e47be51f44514393a5647d2f7f46e74e62443e9a2e9c9a5d4e34aa1b6fcb4b5e44416a493f8cdc3ec481610ecdfbce85030ecabd977264549e4a6cce0ca8b165c6287f052b3906ce1cce1c0eb94f286dc7946fc3e72cf2ee759e61d87ceea98947e4436c3dc207c758b4460fcfe7811c0faa4602f379845d74dd510a23d0ef385dcfad6b7bee633b2dc00f4e5b8f063e9e99a5c7e76df5540708401e23c86e44c00c26ce3c5cc93e4c5893e3ebdb640e4f0d0a9a7ed68496126c9798ac27ca86cd424d54210606e304422c3f3d86636fdccc976b450c10de83375a2ab2efa07a205c8f4a24f3570e47d4910e7773e4488fcc5f099d60223b4e11692b4a178edd6669484a515e0df7ef2c454b7d2fec3e1596046d0755cad268d44e23d6c0414bd71a4e8fe54cd3ea4b062d5a57c9012cafb48529468d4cba50395508732f2166598edc5564a2d2b3a52b83fff7c4684d2eaa164607ccc50290eb2afe28c4807f0a0397470550412fcd99c17e6bd9eeea4d0c5b6f214c339fce071786d9938fb2e06a646aafcfafe537444e4be7e76282d489622501472b7ac2936e8b476ba60a375f7e49e0c00747c941510a953525000c1f36b2018b615a50a1479143cca678271fc38f3d5991a64d040010c14ac624051d44fe254b6b4e6fc562cd4d42ab11ec9eca546dd385500a0a2d2259c5022c0f0da62cb3bd0c4aa54c52de2d8f2e8a91082b013642ca0a9cd2e70b9a98004a246c234c4a69460f040bd188718de5d32108a53edb1a404b4ce5d3ec35c640dbcb6947204cc93e83455868008bc16e8f6458ec7a43600e580f8e050d7dd7a7ea8825302c9afb0f4f18020b16cb49070c000aae3eba66ef3a014c2e8cf44bcc0bf60223d41e4f0c63412bd3cafd64c9498606bf14191da4485104c896415cf00d01dacf2970e43d38efa7b668084fe0a82fe101da3e4aace3406820ac206920478ceaec019f58e70b2eb6a62f3ecf715a08e403eaaac9ad2a40b037c922adaf594b4e661a59f245a0944065ea5ff96e6fd4e9550bcfc9224b79c416a93c0c679564158cce6505f8422d4c0165775000400f8cb2a4402d2e5cf71b4e524c669d3161f0292a0848a34662cbac2000001fee79c342cb6f16d86cfa4bc855c0885a918a3259c090b5b430,
0x45a2e9118a1425d288dcc6042808021253a5249c3ea4f4d81890541a1218c530948108a02500242580f091842488208c1091ca2c092c0da0660b034e854d8983f027d024209a1654480e7294790032a131220480108cb1015cb00900016cb120001108cd40a86204700cb200c8891e69d602046190a92137a80382843199fe3802220091050021a3c802c08c2c30242ee1850e2070010ac0d0b1112a11008d383467080c9ac8081c3c0b4a3e0a05d21e30e81836983291051336aa1090989a02e48fe12a1ab000091984188018a8144c509982d0003810a09c89414451636482a0ca10848010a4a13b9c940200012180337c9e810204315a5ce03400600d1b0b401512204014469811c600fa54c6e921a330c2f044b084022042001c18800d1188601c0380011474881a98804039b83087493910301856033004b9dc08846922832226f45c0c10862200409084111484d23fd0312430a98141640a180800088b78e6ae20c42081ab0582d13080a12680b0076c0c002491f190e2942101202b49ed8208400388113912b5a0aa8489d91c503cd08082789c10231320801ad3e520508824c045000f810aa13000880ca020080b4e31880c108710210072208f8504812e929485883122001283340c80a20810429800828000404a68bb10b88a250c170b01dc0919109428e5a17000a20414942912a488163e1210082a963832a34105c288e78cc05a99261121889819284c58141c00001897120015802920333a3c68001000d5127b8031a82018d0aebe9020620c8100241015804000105ab2042031a8a809006c6009119519000020000a00bab0101018147c0b049088eab8c4040d2c1104381418b4088081b60f36682830a80e042ac88a7fd360094d3a440404ae0c982ca022100658c03c1040860618b0c887ce049431181ac09b00188494a180288d30a299140c014015880020328bb0b5929ca638f512f0b248d10c00931158910c01d25050456604c448c92d3585432d10f40447de155b838c012000b990f9242a0182201008167700012481ae80220a2c01ca382c241092985b0334c02cb084075c740a90100b8312001c0db1831061d032800850157548cf1101049010a47d94e81034d0d379040101451900857223004103a422f008dd9c094130d21c18402800000124b448c8406ac4404b1622c82608aaa00fd2b02010d40f18420710104010b1800f57901a880040b4031c3d9695109c10dd8823040362008108b41149100001308c05a10b9410003400818c0e0804894210a6241088e48409a24b4baf92158006011022068ad430325db48420a8504080800201805120982805941210ce1a88a9af0ad02008032380d0000880b12ca10120889009c090c4861008881051da580fc0008438340490480482051425a2377600600481002d6a40430c] [
0x889040a040100658110c00200840548488241888000200222a02200406048230048000c92a80e22408c00000045900cc5002684008880021081039500410a0024400000c4e8000000b8000020808000200000008080c8100200002d68220002001026710820c000014180c20084092804249544041c0050502a0008020aa00000008500409c002800808042049e024000c008402540000208512880a000090104183000080220c300410018011100201208401008040800202005080424b880003000000050100088090411251200404c300014000802100a502204200300040042900a4847284004040082000108082002800005a0004848002007042020008c00020011200200200304500004a6001000040b008294000002045000c0000001180400504c002003301000080044208820400054040000a100000041c0a91400a000630029040000010004088a01000142004880200a02001090002500520900040801800001000000600880040840002002848002904008041000c0822000200408600000a0c00c6000e420440102a0084020400802400440020080008026004010812008002000248400602001006800801206600800800242c20005004040100010000000820018080800121048002000000000400000840008808000024440000519960000110002040004c02010002100000008030000000100000800931c04002000480080000080080822000c2822002100400110000131100040020020000041046801010204030118054000050811004510090030000804001800001100011005048002012040000250040408004000004000000888000400c0602c000080009020602c00040000000003020080090400003025402200040000020080644204411004000620816000020a042000a860000010001001a6001010000006400000001400080a008280100048200080c10080000000041042000048810482030400080010000080000280800a6000004200200608100401000204000800000040018004100818001002922080003801a20009006090a180900002152832800000028601000204004208000102000000044400001040004080200450010002340402800002400002c0021402010000208000000004040128400610000000008084800000120000008a0010120424011c93000800a000222200020020048500000000180004c0a8021100000280000100604001a1800232080000384421081800181080000080040419040000001600011011000c0801021100049400008119000800014205000100000040400082200008000401014801000001805200080000a00000a440808030804144843680000000060480040122a01243200000200020000020000506280040408010404521000040084270400030c440104,
0x20c0412420888008636a0c0250521310802801400020000000042400004800024540184e30441008206c4202906000930024f424436e005418010480100a004200100483000190054830478c000225c410409c0000941000084202302140080338008041000400a000c80180800102000024a1c220080c48280c0c069120002098060c004080000280404802424250180100021e00060280048905880000c100120223044a1220000844080421200c8000140008021202140070101801118020c084048001000040024800080000000860500098283818502c440201018400048801035280501008c12808030008048048010110401a2001800a0900040600200410003808000000c0000000009100800020000090401000082000840000000000800423340000102000800014c100c008000000201080201420040448012080008980020088000112802c48188000000004080108100408080200000080800008420c04080040886101004018004180000090098204110040080804601284a4408001000004200440000011000008304000844000008004004300020041305005800012000420020089000000c07000428000800004880448022940000c85204000002828221020018102000050000001040008049000006012000424500008d0400088050004006a02000e010000902002000042049140000000035008020008600a00001002024000000c240050000008000000008650000242240022800000098010000000800220000018004020810b81022000400022200481010800000080220040220380000080a0816604004000101001200180040b004110030d10301002100008404000100021118220000e80002000058014102108080808840020002190010200080800210080000213120400018001208070407000008322080240c902900000800180245012018050b000281400a51500800002200000ac01000020420020003b1018a00201420411000002060009410500201910c8010009110000404000000004440020440010010000c042014181420000044012800110042400c0000000000004480088000000080000980018060080088241a01401a2210102808200006000101100002800004061420051008c00a000030800000010044002040004c0868001100401000c188310042024403003110018404608040880200002105000000200600000809a10001160200042402000d01000020830021002101028081010860113000000a3032840021302a0480911002380068400084010202009460000080411000008021109148004414000108000000a000000880020681400002a8400500000400a0100040010202020022002000101000a8111210180000a022802112009219810004098000040001800010088040420001010,
0x2621488420171888110010484a080f344c6329440001010d00310060180184030044011002086180101000060010848006204121002a5002426104082010299400a42003242806090498872440060120009044808604022046881c1c4004000308c0c0000a82024310080021080800101000210280000888080e80b1a4003120460000206010c24420a411188008094104e000340018120a00402092810024024208400158008080000212202020000064880200300211104a0408120080000210000008040c02465012020268009049800101180030302000200500018e000a43040000a080384308808180410ca40220c02402c0100124050161060003810410200818000a08a0042d8000640200411000442000080c244016242000300541200a000010280020992000040120311a0014010ea4000000190c082201882000800002840060042040001008012130609902000a200416140014840cc010208050100223020804000885010704c0005100005040020681088824090000000103200040c01010201014220040000020186051e0029802a20c0808010108000a0400a08002000120080401800200080162100122000400020004190008040428000020802024080001008001b10202800305000800008c24b080030210a20414000803140002600008000c0000c20080208000000281802100040000020224000400080081080808004100880906400108000000402400081080408000004109009022800000829000802060600040601007048210680000089028004402008020000102408004404209015012000005080000d0000100001e88040020020a08000042922606004240041069080590820a001400100082a01000001950022086000040040200080201400880c4481448044012842004048000002000000000000010a1410004a871018300000a00008020a001001800000201b0450004a020300442004140882004000400040000002000210c9200210202080404408016401000008b99e0000008a80080a0222c8000c400200040000002d00a02024001404848010001004105000c0ab0490000000090285430500212101208001b002408000940a041008100000100082a00181c80000080805008220c04a000020030400612220909004210001400402f0020000004800088a100582080014808d00000911480008000004002a2420000580000108840a0200098804042004044024048808002400038070a002002080001a201000001000208004014208004000e101160490010604023000001000a080cb014800400044500c004081038000000a300040481900c00023410020000024054100938000090a00400d8011044010200000844a000401040081180080145002c001100160242010a08062c000a00840980801,
0x400402481508042048044020200486000118084810072e008410000018014005000b4200e00000268b00a50d1012612096100a94a091440aca1c6c80000c81690195b0e8842104021d8214008b880021212201004000034002004021202122908420508d1808181048122a20624845200002088c042002000a92000000084040e00013d108804100008000c100d1002230412000282988a30140504411c002074806202080204244008b80004410230080460701088a0581610049440820941000058048040200000805170e0020840110290420001000101024008258400202020000044400088100510200004200001410c480010005440600e0e08885818cb8000602161a04020000000600889520000881002402041000d00a181000410028614a08080062200400006801046002100400808408a40b8805010010400040401001019001a90c8060902022050000082201405020281610448223002004d0920810110044022600100420000110080b3648000100020c021002401c80220000219000101000800220100000000002000041025028044801040109001088008811012480200041001000020d0804890001641258900000022004980201200008b000d0c00c000a004040000304501808085c010102148012480400910522070701883000002015053020a10000610000b01c2400a04008200405400004009015120010000800210101665000000204002524001938400a120000402c88022906004562000140084040000003428008228004044022120c0000400004101098002b04002104000004080200000810020400a00510000440001008004808102001000404020420001100004400001080000000129502106820c02000d40011004348400002880240211000000228a04089000100501010000800082dc410083038a120090a14100000025205004444014001002010008001002a0402a0410000004002014108450082014800900001408500001030c400c00504020406008400402642000803a13008200050003000000128000000040c0070000000002812000000000021c403080c0083081002605425120822498000400a0200000400380000042000200a040082082c0180001410060415480020421004128001082200080005404021820400280a2c09c40a102400292000020a040000014400108502200004a08ca88a180050828042460020a100000486100120004522008841100011a00808040004000000800081200804a890028004040204940049040600020081032400005408c10081a2000c00600122022001818204a82820424800248081320244020030400061010081c08010082020820050541000172880a040009048400030000800c81080080080002028822020008100004210000001088013218022,
0x149126032001922308008640c20908000a00410322d84511082800184492087089a0808a4404c101100012b024009200080100098c1018b68110020c400001040260000453882009030080085c084402806402891100c3cd500416060801008c400584320870c001002040d3015e801a4008102100089025602001000032800101a8d006116082201110212230100108000000401080000000802000004540900101080208cd60000200404018480001d0220a0240a45802180d80620282088052108007080c003a30500001900040c2000420021280840942e0502000000800408a320000234000080206861900200201102800820000201020000521000801040500000084002009b52281e0000081c890523c1008800002880001025c8020140c004002d0180054400894022000000160302811221310020228082400012004220000084044000018028001002000042840020140008006880410200800024020a3884102081180028b800510041240000002508000000125208003001008881802d0482248500090012000bd2008210020818002150002100a000202010720003008014804000502e0149032004080080844a00b000a00044202019010020002000400112810a0008800640004840202a104180009200105808040000400000a02033000400800840a00800200205104a09184000480110080188081180000000400044001501a961001000a00201040091004052020414000808000000000001008c89282200585c800a0882804000032000809010004482042284080003e14400982000800900108000a10a2000b36020a208b1800030020010244004288c000081001100088880102002005440146104000200080080880000104020e8081042188053100c025001001400004000080242000031482110080200054008410028021802802a00001024402202c00080280200a00824000008c000010080080110882000000400604b42c241000204100004000100000028002209008062c41002033000000101040090801c010a2400c18008030000840100224408842200000241021009700001000404402a200002000300010b41420140a018002084820d00001210001208140421014000800808000824100280028040440581e80000021220210101004400000001002001000024400000860006000000952c0040212004006000200010010300063404000009049800018400200881000414440040160080000070d1040000a80000810068015804018020000208000082800000802c000000108c840010c2300001008140000020020120040201401104466008180102804808000088722080000820000000601830c000004200000024000228444108081140005260300064101000200010808080068100800404000006088,
0x640ca060812608c0100028180c4840022140120a8112808e6c085ca0830591980008a1208f8a40e40452000009869100610883880080000100ca232200008400180198102d5008002444000100041808081c3005ea082410008f20081c88040007402b0400010c4104054005050030002e51140040d70802111052806081100400010030a04410514c25008421080000ca2494200540201456188027c120040502800458000015901500062080004a6428004850840000008000200084062510046220002230300082204c0028402a300200084004064000021048088821118001028c400100204000000100c081900400001e4480c68400010000080008000000600104002008140208090008060810224600000a040324900414030820020800120014000001810004440228081d2004160100008000044040025082204010210474940100000028050007440804412200800000121000011000040100290000000000060000000c68000180200a20008020502010848200400120806041010500000220001400a00000829100d180000000100010400118281044840040000004800042848820402001800200090008100101060010010500000150020805b14010010480060442043444080a8202c0210000e224000084800208000080900000000048800002100801400210840000484100004100044e081aa407008523000000002b0430080020810001812d09409210490000090024a8811340402c00d0400084100000012008004104000000080400801000208240140808900127000040804014c080010222404810010008108900604844802010001100018000010029104180028018002018002e00400a40088b840a00010044000260000000801c120008001000860202560020001120005a04980428844900040610010000840004000000014004064d000801901200012081020040400820918900019000f23108800004058a002880120040090020000020818000880208082020000240108000040000a8424422013400100606c0109400214410420000168080c00160080108520a4a0084002040002420900400c00800400002080a400120005009440002c000400084400c0102000800020203910020a024100002100408001080800498900401c0002168101040003040608204041000000041100002201080000080208007014121a40080000508000400005044090000200200800000031802002000400620100040a040040800004400044120080800400000241200000040802220c0004320003200040040402406808080411008300a0504080020400109000000020402c01810008020400022a060000814c0000801000000000484800000081000427420210440400400080002708440820087070002001002010000000240,
0x892010141e56205400814091319435ac102384806c40486033c181c18c6024014a041c0000131c0200988d220a480404020008400000020123c0c0290da0788087800901000041900008200220f182104680423204070400f290084000101956005200b082020502c200000080024384000000008300e0120048005184040e0842902088001a200820009600028426070a90498902100c4808264810068838282848104020010401e04210894005800a4580d0043841002a02000400004c000c080a5a3850810a9080820040800d00010182000c410820248009004406000c4918440080380040000204b0202204012d0060000350200088280900001200044002803840414441411400044810304204040028810101604021028500a0803083c1000000c068000c80290800a000000800800c4300000a80200002210182000502000440200010601102400000204018c041029c000d800000023080125400200004400000813500020420080202a000204900a0840300403000140a000110400044682100c88120100d08486000000408d0002804410012000020a049240600100042c01481411c380404210001002004600000000001d030900000000000080209e600100041c1041200200001004000000072004120100020411220021020281000048208028000400410508d12018400024801022823008360000840204c2284402780214c0020400022421000400f000020c080000080003408000041422094000127600410100021980001005200000008004488201001103002060064410008820008302a0144000440804980200000008200621a00648634241002004000008005900281600420080004821110000400604004028014000002d1201100009200104008000088008110000808000010000100002204a88042000c804240000000442000680000080000000080005444404300225404402010100c40000207008000103004042001010290c086580814480902041812100081000812a00210000180540401008200048000000004013000a00a0000810041010002000008408501800a00000310000303091900004094008600800000504800002000100000090c140093924c400014424000a408020010000c1105018130c020010002410a080010000a0002808102000580400080810000800004e4880100002010401501003000004055081100001808040603a00000601081810009400400a0000009800040460200402912643404030040000c00402800a0200204085800102010040008088000042302080200109020402082082000110002040903a4c0020000140001010104041012001410100000041001208400829000c01b08005c0104000088290050004020800800000000040802180000e00105080070123080020400]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checked16 : ok 22 3 13 pre16 tree16 perms16 = true := by decide +kernel
theorem base16 : AdmitsMonotoneEmbedding 16 22 := cert checked16

def perms20 : List Mat := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [1, 0, 3, 2, 5, 4, 6, 9, 8, 7, 19, 10, 17, 24, 15, 22, 13, 20, 11, 18, 25, 16, 23, 14, 21, 12, 26], [0, 1, 4, 5, 2, 3, 9, 6, 7, 8, 24, 25, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26], [1, 0, 5, 4, 3, 2, 7, 6, 9, 8, 21, 12, 19, 10, 17, 24, 15, 22, 13, 20, 11, 18, 25, 16, 23, 14, 26], [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 22, 23, 24, 25, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26], [1, 0, 3, 2, 5, 4, 8, 7, 6, 9, 23, 14, 21, 12, 19, 10, 17, 24, 15, 22, 13, 20, 11, 18, 25, 16, 26], [0, 1, 4, 5, 2, 3, 7, 8, 9, 6, 20, 21, 22, 23, 24, 25, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 26], [1, 0, 5, 4, 3, 2, 9, 8, 7, 6, 25, 16, 23, 14, 21, 12, 19, 10, 17, 24, 15, 22, 13, 20, 11, 18, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 10, 11, 12, 13, 14, 15, 16, 17, 26], [1, 0, 3, 2, 5, 4, 6, 9, 8, 7, 11, 18, 25, 16, 23, 14, 21, 12, 19, 10, 17, 24, 15, 22, 13, 20, 26], [0, 1, 4, 5, 2, 3, 9, 6, 7, 8, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 10, 11, 12, 13, 14, 15, 26], [1, 0, 5, 4, 3, 2, 7, 6, 9, 8, 13, 20, 11, 18, 25, 16, 23, 14, 21, 12, 19, 10, 17, 24, 15, 22, 26], [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 10, 11, 12, 13, 26], [1, 0, 3, 2, 5, 4, 8, 7, 6, 9, 15, 22, 13, 20, 11, 18, 25, 16, 23, 14, 21, 12, 19, 10, 17, 24, 26], [0, 1, 4, 5, 2, 3, 7, 8, 9, 6, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 10, 11, 26], [1, 0, 5, 4, 3, 2, 9, 8, 7, 6, 17, 24, 15, 22, 13, 20, 11, 18, 25, 16, 23, 14, 21, 12, 19, 10, 26]]
def pre20 : Mat := [1431655764, 2863311528, 286331152, 572662304, 1145324608, 2290649216, 50529024, 202116096, 808464384, 3233857536, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648, 0]
set_option maxHeartbeats 5000000 in
def tree20 : Mat := unpack 27 16 1093 [
(((0xc977a28fbb559ddd1baf4d15ffcf9d8ffa363a1f175d2dbf04678b1bd697975e6456eed59d3a17e61ee50f7f6a5dd4deedd7f7d69d1e09d8a4cf2d4e8a779fa88bc7ecd481940d3f7353235ac91bf765886f9753e9d40240b2479ed4deb7dfaf7173bd13ff6914b33f95b4d579b7befd23d1a9629612c918b1ffff428f0ffcec13e7b8f3cf3b66b69e0da11a5a9633bdbbd59afc431e656e4e16dd9caddc168578f4e0a220fab98ae5ff25456c4eb43ccc47ee3d1b9cf52eda1e27e7ea8af3ffbcc4d4375b86fba993878b7e91d4e3bd3087ab0aa49bdc77ffdbcbee9b8d97f7615cfcaea9ba5fb6a15a3ad2dfd9bbfdbc1eb2d5da598a89d75cae1db6dd1f576bf8a6230d83fefc49e31294a19caffd4b72fd4f95b29fbc7ec2b1bfa630d7872e54a7515bfdbbdeab9fb4f76f0f2519fd9fea78943ddeca3fd7af74da28bc0b56259894f8dafa107da5a7d9633d772cb9c9fa546f906ddbfec21b4fcaf6dffcff7dfa9a8fbbf5cacf51355ac48b6e773793d5057f86d77ddebbedc4dc54defc49dabf0fc4481e76bf54d7ca88da5eb49f4f3ed86cf524ee9e7cea3eaa1ef7ba45eb1e3b130c690d9d04f4c5c3d9624ccddbf2c6cfde47f59f4fababaeb8f1e9e284d0bc3d85df9aa17f203b47c86bf99d9dd745c3d90e50c5efcd0fecd1475c00ff98e41e58a8fe7a5a8e77ccfe17fe0df0f7f8d39ee5b93934fa54f6bcb7dda56ee3bed8007665092e72315bdb85ae9d62ab72664cbfb534edbb9ea9d3a5797264981adb363df8d2363d4c2a825fe69bd86c497af523df843f88164ef9f749bfd3915fc8de9d3936fead7e5fd5efb79bd50fcba8df5f9a7abfcad030e8d592d86acfda1bf8f3ee2e969d76cbdc3598849fcf66142877ff387020f78e93d3f9cdce6a20cc9a7c1d03df471f2a13b3dc4f3f3fb88dca463daa4e8a948fdeb5779df57589e2567d47df47ba546ddc81b68b5e93d89fd0c36ad7718cfaf6d95f6eb4d650b66eaaa6419b1e9bc9fae1ad7d5fdfa6fa4a1fb4e94a7eb97ac834bd764da78f74fb30a388a45ed755ee8aed5844da882618b698c39762ee4f6e9f8616dffca85ea8fcb691e8a4b97cc7bc87cd48dfcc342e3cbf76827eadd96f94f7d0cfbf7d5a15fd230c2f6ce2567952c4f2bc6ed6302f8bb61a7b45cbb0aebb27e8d6e49746be95ebbcd9e4fd9d42accff35f32d0048b7cae1db3fc5a5fcec4b2c5f784f8ff19d340efee8ea3bea29e95ccdf739a479cd4f9f416f79b32498634dfffc663926a36ef67c5b5f65babece3dc9cd2d746c4941d98f3fbd5f682b8bffda693bef6bffc59e4e9771d0606f0fc68fcdef6e75fdd0a44d83e9b162c8afd771ffefe1cf584a937afbbbb49cf4d65e0977fa28cf008f705f74b9ffdcc6f35c408c0fb1cec210af4b110265c8cde679c149e3bbbce7417f93f17f9e6def67cf6 <<< 8192 ||| 0xcffcc2e294d51ed8996bfed11dbd17f59902df295a5d954d592f1bb87ed4b56dfbf7cb0abf7a19cc7e4286decb7be7fc4bd6371e8d3aef78a267b83edbbd9e0dc747a3b6db9ef8d9fe7ea67aed3d267dade7e56510dc2fde32ffabe296d399f7a4acf779dfd47d3e7a8434edafddd6e77cdb03129d1d0eb9262ed7df989bdfedc7fcfe6eeae9aaadd9fdc54489f5bffe9fe8f7b1d215b6843a4b55ada9db2aba5c573fb83b919d70e37ef35b97cd97ce7d85d4de9f2bef7fdfc33fff78f96ffc0dc4d5bc9d8caa0ee275e93362de3fd9f0e7b1804527df11f307ea3dbaca69805ebda0f635f23f3ce8953b5efbdf973eb7dc1ae6ebbff1ec83f87815c81910afd2cefe139cac9d87dc9e6fd58f8fa7a5d37b9e2acfeca10ff947a3d6b4b82005a6c6b80ceb6a8b5cd219e99d7d92bef955deaf7ec2db1179ef978ff29cfaf7d191e4f05f1b9cacbd2c97b97a8d5cdbf28c5e8f2cb799e5dd9ea39cc2cedcfd89e5aef91af8fed1265306776cc3ded3ccb5ce12408cdb87747bccf2b6dd227db5db57a9db5b759f86e6c447e137d6d752a25e3a5e649b479b5ec8f52babd9af5245fede3bb9431d9d49e8549dc6ffb3dcc453f7f1be1793bcbaf42bbecefdc799b45ece77a0eee41c525ae3c6fe5ac65797c7fd3d060f7fd452bcba09fc5762558679b63798af1a68784cf11ddd1927deacffbfff9f0d41fcfeb459d2bd06ff58aab3375fabdf7eaa52fd3106cb375fff2facd70a945d260777f536debc99ed38ead5cbbb84ca33759eb62bf6565d1e43d9db99ec0f5d1acacd4df6d7f63ec785fdd3be5bb0e24daff674efc4ebe0f49c53ddfd01cd56b3febabb3d5cff657dffae0aec7aeee11a84fa97761ed89b34fc6cda1bdf2edc9f283fda2e1fba9895b9317ece3c181f72960453a803eca877defb23fb77fc04199ef5df9ea56ddb7f64a1e3e1e6f1a28736aea0f3cde55ffef88cfbf9cf7e81c9b9778568e4b4dccefccedf3fb29df3b90cf3bad95e4fd93ddcd3410e960c063f5ddd5e545d387275f89ef31736f168806f8caff5a6fca4efcbcd1adfddd45647c75f7fb41ecabaa0f649dad6e20dece7909ce4bdb526ed95a48964aa76df58ef3513486a27ae96af4c4176b0d74bdc7270771ef747ff8c2e16a5ce6fadef9dea52dfffe5d4cf9adc16ca953e95ef9cf610c64eb7cfe1653d7db3771737afeb9ce4d64d9b6af87f47bfe4c432af3811967b3f45ba75de1db68a5ea3face05368dce9fb63f4cfb52b18d7c9d9cb66c5eedbc1af46396484703ffbe92bb491e6d36b1e32ea9789a7459f9937873a0d8543fba7bfc7744f6b863fa5836b2d5bc935655bb7ff993f9ed45bfef9efe1e4cfb1e3e866514194d754ebd97c481bc95bbac39b56af6dc6c1cf7c7845e6ad793baf670f83873b04218dbbefbeb3f3525c43c9f3990a5f5c7b0bd37) <<< 16384 ||| (0xedd4e8b34f94cfa9f380301ffd06c7e18c3cfd35a2f617856b87f8c98cd546db60d5bd5ea3fa1bff7a523554bab9df4e9cfa9bdccdfcad7ff8dc72d4672b5c70eac38b7e328dbff204fee4fd7065275373dfb3f5dbdf6777963361b6d9f1a25f8fd699ba1d932dd4280d7bd22fd583e88b7697c7b6d517867a7fa4ccfe153dab8e48f68e8eaf27b8e07a97ba99c83770dbdfabd6ae0d36f899fa62a58f4aad90d9c7a70b19bbd6cd7a5c9fbe2bf52f48af4889de3d7b4795b79ff590543d5844c7d626b7defd876b6456af7ce109e7480f8a87a7bb2c16cfd187eedfd07fa5f1394cadd2f73bb1bb64ecef753a5a65be471abb2af5b48eff3effe467da639793dd77ec9928de2f557cdfcd5db6ad1d9a7a6e9af7ca94b0acd7cea776dfeab74ff57aabcebbc4a7bf1bd1b782bf1dd8b21163e767ec5cc5dd9964b94d49199fad29cff81c19466eab8e7ee379001f07d93ffe9bff5edc2fffd29ffdc5d28decfff3ad9c7b1ad29c35a2f2b6dff2de66acef9eaace96bead4ef52d6b43ff34c7b40ff7b032ed966432923739acf1ea159c63729d015e47bc14fbd57e5c1ef5ad587af47e9b2b2399bb8ec65f1df35f57aa5c5e7bafdc9bfedd7d8d7596dbcfc26ff996af1e8abc6884f5df9534c86d2eb2bdde8b5182b00ba596887e9e9f9fbef1a0b52a1fbdf0b4d4ae97f444fb3c8f9e4f2a7f5aa9a4cfdadfdeff5eccd2f1fe38d62656e5d6f2f9d996ff752bc17fdf987a18d5b95be10f1b760ddc3b6fdf53f0f694a3e55c9bacac46775645b360f5f45f4bad035ecb5099eabd7b24f8dfb65ebf28928da17abc0d4cfb37cbbdfe7d32fbfa61f7e81a3b308afd812789e94fab9f815538848ad528d4396a803e0fdfeb7e9ee8cdfed5905acad7c1bf1a9c1d5a77ae3e9bf78ded88d7f5cf1decbffd8f4093d5eabf9c2c4fcb62cc255ddfd5521eacfad9d5b9d446bda4f3b16ef0f7985eb04ed96ca7f758f36e861dabb73e953fa6feaeb238aefe5ff09463b61bd517b1a35faa995fe6748ece26df5c766b85fde6463d9bb92ca298fa3fcbe517dc1b578746bd102813f6867ad5dc3c1d757bdee6e2e920fd2a4af4711388455f0d9f5676bff534270e4ba59212bede1f550c52a6e3f77e9e67bfdabbdfeefeb65edbd333c6b3919af5ab54eef7489cafd5daff288df612cc613f976b168f7467ff34c40f8abc2e89e6e2543de5e5118cfecd3bedfeecb4a7f6af1b7427d9edfcc221da588f83fdb315beceba168b91b039aed62fe5965c2fac76f06dfc9ede6b7fa19eb9cf541cf6dffb647a7c8f68febd38d0da2bfa9cae268bc4f67ecac1e7bc51d852159cbc97f98b57e79fa97d58b6e1eebe86a872be026adfbd3f2d8d269b0e75afb647d711ddcc7fb2ea37dc8efa175cbe97831608edaefe7b7c23be8dee6de7fef23d5e62751b3b494eb99dff9f <<< 8192 ||| 0xb7d7a1c5ca6787b6f63c8d387cb9c9ec5e67903e660c9cb99bc6f91b1adf87bd89389dd839c50a2656df5eaca7307612b05bdade0f568bd7c49be7855c64fbab8d7a688efda4da11735b7bd9ad267e9c57df43978a05b5d2d65b561eec2cef575aceafabfb0d26f7c2fd155c1df4bf3776525bf72413037c9c942c97afd355ad9a6eebfb93f0e932e74aa6bdc93c11def7d5fe5efa7a63ff8f7daadb2b9b2dd940dee9c7fc86bbec36bc9d5d833bdd373eabbbe6afd7a2eeffe26567441ede5bb73ef4d07acebf849fdd8e0202399b7d4bcdc76d10d8ef6d5e66a4ce8f158e7cc5c6fd6f6b1ba5dd36f9f4001ede6dde9dca3377f48204d9477da6ddd07e9d94bedddf1681dfaae1cfd48ab0e1ffbd548fec496ddfb11fdc87e2ad5efceeff5b7cf650569f34fbad2f7625f320ebc5bedf7f7d42d5dce22678076e42cf586c0cdf74b65ae268eed15ffc830ce5e3f6d4bedbfdda0dac9f09d656ff7fab14f2f7b89faaa290c9aaf2ce32827405fbbdc83ddf22554c97a42d806eae9bf7f433d4ebc2df3ba7b9e6b3eff6efcecc34b9fd9cebe7af868428c776fdfe4c8fabb7f667c6dca4ad7f11fa95613ffe5f7f26d97ef878d9a6cf59f66dbdd5df92ee577cdf07b890bf70d5649cffab5e87fdabff8d9fb6eab4ee0b7c91baf5bfaa4d9b1e92f43e5e975068449cc2efd613b86f88fdf2db5cf68dcfd9f94aa889b91fedfec55ea1badaa48ee4c75ef67e9b79a56419631eccd210af745c6fd372b7dfdbd79df298ab47783c68c87bbdeee952518d30b4da45b5d1b9a4b7de0bb4eec585287b55f1fbd8acc905959ea077cd39aad6df17f2d8b06eef8722e7aea0decc6dbd1de6de1fbe56f0ee2a2697e4ca90efbcac07b71bb8c9245e7ec7e1846d237fbed4c3b66bbbb4ea8678fcf1bc4d16ac99aa50bc9884d8673566ca664f9d74f5fb07d476b95c33f2f36a7ea831bdbd177bfade57a9da6251ac5db3aec7ecdb0fbeb78947bc34b46a259d5c326ceef827cfbce28358ecd0e328f2aec8f5d50fafc65ec4abf1e37cbd9e79f5015d61c96feaca9f9362f6dbc18ad3fee20ded691dc7db9d36a695bca6ffdfb79145fa630d9d7662824f2a66aeeef7674fdb97d776d987d6341f9ff5faaddd8cc554e373db0a5f46375225bc75ed09f27bd3c4b4afcac975f1da11968c2c85becfea05f8ff68b6ebacc886d7975bd0cc9ec59f0e9bcedbd2c7b09af4b9904a2ecf8ad244e6dccd12bf7f54132bf7b5af32b7b8aab3fada26b47ceaf9746fc6d6445381a85554dee97b60261787ff3bef0601ad3a9bfe7f55977fe169096c1e93f5597933b98ef55ac65b8bc93ee8855070585f5beebf6f37eadebc445392b65771aac43d3ffcdaead7e538781b9dd6f2b952861da017a89ddd3f8b9aeb7ffe97fa55afb7bfeeed4bbfeffc383faf8bf8dda4df7c7377)) <<< 32768 ||| (((0x73ec6726933a3fb5fedfde3907d98d98bc731073ede5af4d9fec38ec319ef4b5df52789addedb33ddc7ef8ee4ffb7fb162dafa4f2a7adbf10f03a597d0d4ff397fba30c89d67a6e49b343f498bdc66f51653ef0686feff0cd54becbfb89866f6dd8aecefd8d0a525f6c68bc4e58833f63c1bfe0b3fbccdffbc9e79978f0075b7d8c7ff9f7840d8871fdfddbcb2f47bddad3b8bb7affea755e7ee529a3dd5e1fa81df399e7da72aff5bfcad14c5db875e93df7706afe5db5b1edc28d619f775cf62e4e00895a03d861adefcb9cac93f5ff6effe1f0aec8db7f12ef2959cfdcc62fea97e3b4949a39f3cc7b04fe9c6a7ce5d9b1952add91f7e1e7e7f15ccb77a2ca7fc0e4eebbc85d59322ac5cd813c5a68f4790886998bd590bea784efc1dc2d185ec9eefff642950e3c507fde2f11ddc6becbbc496f882f4195fa6b48c2ee8f4df7e3e5ab51cbee48317e2b49ee8f64d8cf8ee88ecc1afec57ffbe71a0e1f2c42037eb2c71d0afd7c57cf66dccac17ddd852e20f808778a489ff84d53b04b3dbf3cf4ef819dd49a9e67ab3d53e95e8ec8f97fffaa48812cb69ede69f8abc37ff33d5b4eac7341db45bf5ef76364bc5fe38d29beb2f7933a328f60fc7bddefadd947702d27bd4d0543e9de9fec557572b6b83b62b1459d369bb1a2a8c9c681a7544081fd9df4c39dd4674771212e9f7a77d9fd966dcc91f6d3ed7a4f3bf1ba958fdffe68fbf768fd4b8fb67c2bc3fafcdd7a73a9f87b48d47e8a1bc2a1dde6cec <<< 4096 ||| 0x4eb4cacb2fd9b5276ddc9fa6c7bba9bb858c0b97ef0cf5f50c1b24f4b876a4b9de1e21cbb04ef423fff9af54ea35c659ba3e73dcdb618370c74d96afbeb1d77516d6347b7c9fa0ffd8ce3c96fc9eb6fefc73f741be97c0ed86bfa4c2ef257c46d74d9b6e1df26f38f65ce071e999376bfa729f7a8e157fddffd3e5588fde65da18eb0e369eabc7b4205e5f055cdbaeb8fbc7fa571bd145fd8a97b2acaaace3d1176bbadea9407f26a7eb937ac89ca75e32a27f09f5e6cf97ece4f4d928ceb3e01ce6e37ac858a4f9dbd7e9b62b20fb9b0cd57e21bcbab715bbf5e747e95c77f183fb3e941aaaafdee7deccd590a79fd92e40be48234c81b7731eef6edf913efb40febc3d5ec6f9f9e8f5248ea7d93ffb339f1f64a4510ba2cf6a3fc4965f980d5f6ef2be438cbd3a7f8da2cfedcdff7de311a36c86dc2fd752e29042b53e8e9d7def91365e7f496850d73948768926b6551a37de8e9284dfb784dd8cfe979bfc5ad6d27e12eed06fbf5f5736c399b55c96fa22beae47b51a8c7beece0dc32df243e6aab2f0ca9dd8db54dccaf4d800dfd96d6f486b98b7f3f731ae61d2dcf27d6475f23acc545b8f5cd7e49d6c598fe31f0fb9f686dc4f64334b50062dd5b25de47c1fb7f79de3567f1dafd75e8c0bbfcd92f355b58de79b1d966f060b32bf5da65fbbbe45fcbdc3cbb6fb3cb35d3befafdbeadc6bd92fe7867f4d568c31c2da) <<< 8192 ||| 0x2ca4baafa608c76bcefc5d77417dd5fcf9c9f3d766d5e5588d7e7eccb7399724aad5abaea8ce7cb342fcb777e3d575d1928eaa3f2d5f03f842bfbc4abfe8b6d9e71e0b1233a27c1cbc35e817ca9d27f08dd6beecd2829987cddfaf2e6910bcba779ce297999e54e7eaf4f11d628c3719f6919d5ae45259edde71d1f9cff53e975718d81afbdefcdbd8a9a596a95032bcace2369b548abb969dfee67afedc28e8dab3bf97ffb2fbeb9fdc3a24ff649ffd1b92ce8e9c0894e4adb8e3c4741617478af4c669bbc83e29095cb552cfd8debc0ef3667eec18e4530b8eb8278ba171705d75b1f5bd1d4ea9e9dd7b5dff749febb86e6175a9d86fdf0ecebd2dcad7f53a58dd46b1c89dabed4ecafee4f478d13a5a66dfbd2dafbbcb2edeeedded9eaff8e7de52f6df9576ba1c7fefc7c9bd057e524e73d4dab2298efa1fce6ef72e05fd5f5416e29f5107b06b7f7c14e01d87b2162bb54da2fdcfd5de7f3bf8adf5ff913698a3b59c0e3af5d6f5c59ecce3971dcde68276987fb59ca93fe2642418d4989bf132363ef422de7b1ebb4491d09d0d33c2af62be8bad5bdebe2753cd5d5ef737d4ae77ec857b90b6673ab4cf903de96a6c3fd1c9326537db5b26c02b9ec7e7b49ddd977db3e714fad42fc482b657cfee427e9abcd5c49fd7767e3dfcb354879edaeac18df6f2b95cb5c535a2c49ad5c9f7fa4c3b5b76bbbadbebff5a9fe3ff1ef4e598b3faa73c6afe9cd337a161de3c6f1e3eaf9deb5f3bef6dd90b09ffe90cc1624c869eb56f191e7e59b1cb2cac68fd3c8d8e9c97f4737c43f584bd9fce43f5d5e4e1cc85157d10fcd41fdff550151290ef0abeecd66afecd74f5208e5d5eccb7be477ae79d91ccb5ff3c7edd5e8f49a911083b2c8289ee5d94ad4898d6bc94f9ae8af098dc3c143f5288d917c40cf21a9b2f050f2594d6ae40dbf55e5d1a5ecfe031abb0525851eddc7327b0134ddcb36cd7bbd24f519eff1cabfdacfc8164ac7a15faeb38bc5cab07ee909bde996f3c9cad1539ae60fb0ec69d7a1f0fd7466ac3a1700446f442eefecdd9ea9d9c8dd447e695bc8b3cfcbababd59778fa483efdf19971bd5be4118d6cbcd33d6f076f204edf3f8cb8312f7aa042ba3d95d5a8d5c32609fd59fe6ad03a65f06d2099d0e127f6e6bf47bd7463915f976f4c9fe9e7da3b52daf3edfaa557db00d1fbb53a491a2ceb795b28fef58cc8ef73521cc7a9fadcebfe2f6dfd9779b88aef52b4cf108bafcee8eb4f9d0efcefce67d359deecd35bf38a5f8fcae70edcb5f9d7ee01a3ae6dcb71833ef27f6abff9dcaa0acaaceb5249622a98aaee64df3e573adb79e68a2076ea5f33d831bd7715dc4aecbb8180a72b9f7bd523e5abfdaffd0585faf538e4ad05ff6dff052ace9bfdcbcb0dc198d9cab20b15585704fe27e9d43f7a50c9414e35ffa79f60fdf7d6f30) <<< 16128 ||| (0x82fd9c1bf210bdf0bec8b5b47ad08d1d31610c66ee8d420e1bd6be2c1d1f27cf1736f6395cb6e63959efa395d7fbb3c74681b87cf9c2370972fcef64b7c41188ccffee54417aa85cad5efe76da8b85dc613ff24ebcdb6648bbe4e514f67eb61eafd61c2ed99cf625b81ebdd7ed818ff92e6e3b296cc10e1cfbce8e4a720d7bff8bee98a78654a7447f56a245f19bbaf6bc7aca3ba99c0179357a5c86affb1755858edb7430f77637414132d6c5e477fe3dd3e03cd9ea433f575e55243938b5fd8217997a6c9eb614df10c7c7f5bf2ed45e7fdfd2351ead2ffdb667423d1cbfece19e2288bd7645a8a2f5fd32abe3765d2cbc96d74530161e2b346679cbddadde05c6f9f221559604c89eb0458e4babc6bd527a30abd7e9cbd1fc33b3a613d2e8f17a271aa8fbd423f9559df6f4452fccc2b7ab0fad7ed75790f8e8b40a5ff895dfc69c9e6cadaa56ac6cad56fcb8b7eca95997dabb29bedc3fceb4feaf5bb0bff374b2ae2976e78499d9b305ce5cacc7e528ab8bfa1c1dbdfd4a83daf3d854df84b7e30bdabf07a44bdce6a66db9dcbeac4f531edeb5868c9e496ef63a61ffae6feaeaca92b83d3fc74d9c4dc2e938fcd74499ce9a1587b8dede12f52ea6adec0bc7b0a1a210efbf2fbdb873acd0fc78138eebb2a2cb3e7eafffa54e3fec1ab6ef9c5a86cba9afbdad87aade543f0554d6d9fc71cd7d109e43aee631fcb136cf87473c141b7b5f0d3342e2d6ef9eaeba7ac6ab46ec981d3a46e5f7889b0d9ecccbecda160dcdcadc4bf5452f2c6817b81dc2a42f18cceddfdfd71e48fe53b6f5f5ddfb5fdf13adb1dd4143d70fc1f38678f2fa97c3959ab9bff5a74e9f8ff2e48616bed201a406329bdf66c298501f1eb7fb9ee7de6eb62efb2dfc7b803d3d85acd4ff530d79dde3f19eb59ef2e595cc5c16b677acbebed45e4cf5dd49a97aebcf64ee1f5aec8f8302d82b1f4f457fc0f507e5ace9dd2534ff992ac3fbdd7fc7a6df3d179f1f16f0dc53ff501c9ee39ef3322bdebdecced89bb82c05beabfafdfdda6539961bb5e5f32fc65928df3ff89ffd3bfc9cd21571fa47a9db24e2c37bbcf781d7ce7a9f9efe64e129b3bdd19d4af8ca6d546dd7cd74a64d56dd907ef801b298bdc9eb2bcf35767279097dfef9e6bfbafbfd3bee7bdd2eab5e0acdb7f3cd7c6f1a96ca9fbef9745452c77abf5eb7debffcf61ac7e9fcea6be7ad59dff833faa2949b40fd179b2ef13d8cf73c92977f93796fcc2d3fbfdd6a44bedfb748e0de38dc0903ebd8e2ce953fbd4a17c6ab7eb4e7a248e4a6cd71fabd8e9b5bea939305305ebbf9cc53bab674bbfc73fdfdb6d51598962ff67d96eecdbae9677b1b7564e330e5b5b858edeb32f3d564ad2c5ec4444396f9ced47cba59e89e316813a43c7e19c6e40798faa9cdc4dc25d8966dafcfce8a9e7ca7cf65fea76a39e7 <<< 7936 ||| 0x7ddb63449c95a896c9dde919bbcc17ff3cfff6b291afd6e5df76ee67c698649fd774fe9f77f0bbb4b787faaae4a5537ace04df1acf3ba135db2eeace3b3fc6ffb3e57aa7aab6fbb8467a652ff118bfdab37fad7ec95ebfdd574e5e78d49c3b9ce95b0195be74bcbddf234b67cecfd1ed16f4f4569ff69f940c2fbac2cae1e37a87ff5639a20f3fac9fce7ce45a907dca7b512925c29ca0a6ac5637bb8f1f9d2edef3a0b3fb47c51f7f6ee5e68f9d66f3a8f1bb758db5abd4bafe8369bf4b85ddc958d4949ab489707ae6e475d27f57a4a5e1ef6bce8d77f43c45f9fadf10ddbca35cfb5fcd06be3c1ed1e7269f5073f6b42a9f63926ff407bcdb52c4b9ff4dbe7fe9baaa0163356c5fbeff76cdbac7e43ccafedf4b34675c9e6634d523e5fab7e646abf2aee2918ea29b8254e7bb331609c7d37fd0dc32b0abafaeb91eda3b1c80c1ac71eb2a749d3e966f46afd6bbbb6c7ecb42de71593053d1b462ce9a2defdd68e552ab999e71e08a9c96df692fdbc835dd348ef69d66476ed58edc562197803dfd89e9c2a5c92c36b8946f9d7fdc8eef3e7c0915f96cffdee819683d365c57d79dec05db26e1b17ee25cb3e0155c10bb3adc6f68f6cad267ad4597ceb57e5ddde37ef7baa9a1c789b5afce89379f9a768761ef302a02c2bf379a4fd19fa1c483b939fad8da17965eb1cfd5b8367ea1d5bb92ee8666f05f5cccd5a83e8cd7919d763cf8fae4f2b9b4a72598e5b67cce1cf7f89f823eb57a9c754ff9f85fe624dec0a39f392766ba59d0bddee89b9dbfa4b1ed0287df043dcac3d4d97f63620afd029fb3ba93bcd4c8b99069bf5b8d87e86eb5ed0ce402ffde7cd732e9ef57c5b43d42a68697fb5d3ca87de7ffc7c55cd6788d2bd8ab5122162c5776175e556e66b5ffbf70ba1cae51177f6fa4c6f7549eafd4ad8ec84907af8c64df10bfd0397fb10faf9caef55b9747d3fe9feebcca5fd813fefe2c9e2ecfffd2cbf8fbbafbf6c2cbbce5de8747a63e8ce99f3664b243d1d75e32e3b4a8cb8f90a2937f511a77a2de5cb129cc2f573e4aa1bdfee6599fc7ac99aacbf1d09abf64daa0baa5cb4acb596dacce33b5bf60cb9c9fafed8737950bd47e2fb6b3e8db58ecc6a117c9593f47c87e2fdcecf07d06bd9e9fcef87e7ef22e38b09b2ddcf55eecb3298b4d1abb8849571f48db7be4ffb575886d96e5b23c8afd93754f54dffd2aef46ea28fcdd71e719115a78ccdef07a92d2aa657aa65e3dddf36e8df435b76fab16acfbd2a654869d674393ffcbb8cf647a51cbb5bd9c38e83f0ee80b926ef3fe27dffe2b7fcdeeded7eda7cf0ee8ba5afd33ebdc6cd3f3f3fce9eedd0030c15cdf78be8c05e4dfdf7edecc30bf8b1ed6a804bfb95ffd3767c8537421dcbb51afeb70))),
(((0xafce0f0e178539e2dc1c39cc0de89a05fd9cddf2876469d6a4c8052d5719918dacc5ced8a972532cf454ffef2651d8a64f591bbdb120a7806029733c7f3a85989dbc45c11fce7f0db3c767078d18f3aa1e8c5d3eb13767823dabd1375537fcfb2e127c06878d220aef1f42ebdf7cd36a9a164d6c10971c9bc1ce2fba5b7fe0de5dd9a66a3a8c98ad423bfd8134b2a72f377e01b72946e6d0f5397981cff77705b447a2231f9999ef56d19799a14bcc2b93f00fbcf52037816c9170a41d3dbc259d9c54a6b02c7dc48b1acda6a1b2b9642dffcd16483e2832b58d7b265c328561a73a72720b3dd78a64ddce05a152ef088e5d7eac9c568eee4f0959f1712a5b19804fcaa2712971afa29f0f9be748d12faf6952397d561c5c50ad2a3352342e3db11ec71995f98d2a6fdfd62cc836a3ed1d70be18b4b5c6ee91d69f554d3e9d1ffe5b5524f4110c3ec31cad794bcdf93b353755f979a8ed93e783e53181b9f0a0b1762e2af58dcfbc8f13491b5ae42aaaa15463a03e94b93611dcd98543bd204587becca9a8b970ed1f196913bf05897a151d931b23d6ec8a761bfdb1d7f231ac3b9b6eb9967d4f3b7ffaf53c8e4f4b92479db2a0798723f64e3a17332b2d363fad91bc6ceb24e1c86d8a93abfc7c275b47c2ff5857795099acc75cb91fce01764cf33fc19359648a9ea54942115762ee2e662a372341f98bb49aac16e19e35f16e9c542ebf807088555a256835753cbeb156c4be35a064e6a9960dd14d9e0468a8de5cec18de6895fc75f7ce83cf2b116db4e38adf6dadbb73b17e6fd6c55db5baae1d69fdbeab3cfe19ad3aa5186e570ffb61c74fedefe365cba5c03c222a7e2cb85c2d5f2e4f9ddf7fe5a0e71baac34e95db33ba08391ffbbef4da43bd530741340fa0862ec7af4518391f1c1ae15ba33d97f0519428ab7d241891553150248acd89a01c0d1d668f417e98b18bb52a57ccb78e149b75a7f7bb483179b1f8a4befd36854ddd62d543991deb6b098600f5f140af34d49816e9bd41155c0c048fab537fd5917903bff3b1556ae207966584cca7db1aa658a57578aa1d789621e03152dff1c05de94f649c5d31f29805aab695e01aef2da122a6803e8f62af094b3cbccbe175decdc8fcb606bef9790b5a143c5fb4c12efba7f79b0fdf4869f18d649a1ef1528c1fa2f017a61716cb863e7dacb2196ee100877e10fc6a41bae659b11aa5719ed97439c7cf37b183d81efdc39d6e9299a650ab00188f9b826f320536bd2e5184e22db30bec7481eda6f718f93e0484f9fe51cd5e208f71c6142362e55f62e951db57b14feedf4f5519d27e3b3811aab9f44c2e37112f758eaed1f3fc16562181b616097d4e5d114a6de38460dfcfdc7901f5d2b377e32fcc89586f4eba1ffcd448ec324d072a89fc191599f5bccfd5875a4fbf861eee9671808f7f <<< 8192 ||| 0x2c0ebbb168d7f1ea7f49c8096f9cb0305d2555e7363665d4e6ecc18d5d89f88993ff1fe214dc258a16b762ef06fec3e1c55cb1f49b5409ff175d9f5779316259fa0d0c9279acf52c1c5d5e962536942beb2821b5b086bde5bcd14944207ee52f8d8f466b31e563a297197021627888dcc53dbe4e6900af18cbd963525a90fe481b83a96d3d18efcd51c41d33f7afb90bf326a00d951d20cf453b3bb98d52252f8644eaf8997f7d2c9329908785e983312357fd316b567e3a017857bd76c548bed9f670388b4ecddace863b464e98ce033d7575052defadd61bf31e3ddc1c7f0e0dd0c68f2994553d849386abee6b895a5774f79baf3211877512ac047cec8bffe75d25e533c68a962f1e09e6ed6a8b277527b80db5c6a55b07f89719d53f288b0597dc883deb4bc9b6f3716f98cdc9ac4f1c49fc23f2bf3a54fd2b0373b919c191d235216f98e1c5ec5f50b23f19de7e14183ea155849695a2888662e6adf474c95c6baba004c51ac38fafa10341a7a2bc14e617ccedc579fd32c51aca49ac0d27224c6ab72269598ccf4d182df49afa4f1ec13fc067abe5e13a3591abc40f47a58c862bb634f89baffcaa1e1bb5fbd7819d221bbee55dd9749f5cd860b6d5437ed6bab32dfbd2da893c3dfffeda893bcc9c3e3f9d469093672a0b990718a69c39989eb8af5bd60e8d22258a7c97498de13cf7729dc97db317878d503d2c3540ec7cdf2a1c1cb2c9209587db05d0811eafd79ce0fca32015459e062a7e26cb40a1dbce49ffe3098a629daf2217d9aab335155aeb380eb5ba29bac0bff0fa2f0d84c4f251f50e4ef9a69b080c0e09f31ebffa9ba1bd90ac4146adfa985921bf3533780c0547291c2c6a7b87c3bf3d0b88fe15eda3edcec00f8e82ef4b9005bfcc9d8cbdf4e28466a48e907e015fd580cf95be539632ce0ec2edda620398659970c75d65bf30e2be6bf4c06797bb13922e443c04213c70650bd19ae590d7b16340e7919667b90d4998052faf882f35108b8b37a29244e52c8632a9b1f2eff5b20d2a63bd62ff2e97dc60d512f36cdf9c70d5775d22fc768186b3dc69979bb862bd17477d60e3a0486dc7396a935ae2531a3d8e2ee91e62f4d965bbad094a1987e11ab4b49109f45cfa71d154442bfc6a89063c9a0d61354f38e10b751c5d3df8e5f4f6eaa4ebdbf5d9a83c335b9e1ab848fc38683a5168be4321c5afba56158c38adf2b9a59a8fc034932c66309ea2857aa7c224a5ee73a5235978b87db5b5492d5abc3711832f6b6a5b3fe41c2620b5db884a3ff0217f704dc4de6d13fb1f066a3689a42deb4f2a3f02e53d1991e515e00b45e8387166ae337f837fdb5fdae068f0325c27686900ab054de07b1a38db357e26ee8d5ba320613a19622cba3ba83be5f5e5a9ce4478baeed315f33e9f3535f71b895cf55a2d8fc580894f02ee2d97) <<< 16384 ||| ((0x21b31aa42928b52d14ed83e99b7acb113e5e9194ed212623588b5e290b8de973b39fd2255ddfeea3c73c138369d323d33ec89c2d37a5d9d2d75f959d5055d18b8090cd237d9f422ce6b3d2bfec7acb37f28aa6b00dd00b8b6b0dace20794765e4594dcdae96b4f9036fa68c143a93fb11ddb79bcbe61e6bbf5540b5628358b9c23b12f51e8c204852dd545315d1652dc9da40f9eb98bf86145cb98715c0503feb13c4e6fb057efbae389ee040efe01f6cd5a4d4154a43b2577894ddcc222f3109b77da69bfaee92a2090bdc36d6a231a612ec1734766540ffe9aa289149e0ae4f9a3ce5df182dd0f8b9e39b846fa079cedd217ea118d7895d1d0b05c6a052772751e5dfdce8b79b41d0e432bdc96bba04a0c74bfbebdb6b30f7213a8003b71c235890c81db3f67a29d87731223dfa968bd3d482d30077d2cc7cae0335420d151ff67144db71ce901ec9c5596d430420d692e6cbbb58d60a1cc24988c56ec3e97675fd45d63699d2b5eceb6201ce189e42db344469ddf695fb9925f7b3b0b8f5be20cbe3b0366db8e6341dc96cfaf2980a74cc7f438c4f81a1803cf22ddc9c561bdcef56dc94e6323940fe90b15950ebfb4b4e90338054e19f5e771ea6428ab1090774c28beee9299636e618ae18a85ee351a4787fba58e0e3314c094b83b1b6daa5e2e2d14de3b5fed1eaa9859accdd09d9ddd708f8c2dba1f20ab043ba5162cbcc0cd99c98b9497459e4a97cfaae9196792efa5d834aab0c538293eefe115bc <<< 4096 ||| 0x9619e1439f316b4e7cce9116589d83ac7e3d2d438104af115d5a53114198b5d8a61ee503295fc58f19365e8fe309f5bdef0e5d2098677c14b21f3a09dde06d9c8557749a807fe131cad23acab8e9135494996f2fbdb6219f64b221d0a55db40cbd7937f972a82ff3441e0280b993d138781e2c3a8b696409c2cb8e46abbba53d275eac5d253d432030f0a2e7d0c817f4c2df906639f31538d5d239b1611cd99b5152a32ef8511ea1551c87172da8edcda2e24e81cd10458a63f93a381ebb3065f51447eff765fdf7cd9bfc21e9fd9b22e9971fd01916f4263503ae788fe18db367cd2bac2d44ca3835332698df382b539b61b5f3999af1b7de9f0c33c96b2819eaa9223bb2f5aa2675d6af00bd1a931ccc94a30dbe50e8b88dfef45f5cd5af2d82fdee8868a8493d4d7f6f8bd19c9169abd6690e73bfcd83300e1d791f1ca34329c9d9ddfd26803c3e8510ed9ce0ab222e12ea0423d955d46b8d3d225fb6dd8cd648c7f1b96c200c3dd613c7be928d8f27e4d1033148b0773557f917fd97195d56ab64ec143fa0b99a8001bac6cbe1abdb56c07331a4176d6f8d418a67f965cc1d7193e19403ea4804506b5c25bac5fbb77a36a218c845dbad9c5e30d4dc1736b4db3579c1b441ca97d619218cf46a1ba64d3e65a3c3575bc7f1dd685c1cbce8ff804404f0509398124a5a025b365f0a6e5fddbc8f275c1eebbc1f89df3009bd) <<< 7936 ||| 0x40292685ce1b2839c1323f72b951a992351d69bda42b7da312665c9d51819535459acaa8c0d658182d86799abd3e4ac0375f2b1a45e6514f53b9270bcd675262029e78d6e7f31f1926afb33fca4fe6f5f2d9f130f33d75b49f6edce30c96196db6160c2e9b0df5ac217af96a7411a73811d60d9e403aec869d027431d90c4002b43c3f45af45ab1bdd2329316ec585fb901af5a011214487ff886c05fb24fc819f951081951c7b81712e06c3e5769592c1bfa0affa4f4a301dac23a4de00eafb3aba1345e11f3bb2ab9e92dad95fa4273db41f267234ffff038f8635621325a5968a1b01e9c72cea3caf19e9ffb4b9da61e6a28537469225433c3c884f63979ebc08dc679d973f15ec5b43dc5c84e5261bbcbcbf3b80952956d0d84f592eed91900d401b668fd383f80dc5e1c07dbd346a6e19aaf5263c2a0d60d2324db29426247eeee5af37541b945de60db8c4cd30e7d0ede08e42cc8f1bc55ad367a457a3ac112cbfeb36270725c93397f8188d0dafdd20a015d000ade787c890a911b36820fb98019840274f158af83435bb41bda7775877bc509df4c73b7fa7cda8991d1c7c5651380e950c4410af8599f20ced2a9cc4e7c8dbe5743cc470095dcafe8adc82f2f3b9be4d1c46ef4bb3ddc878674d580d3aefb589bb47e0188d6b520ff5668766647ffe659534ae7c3c977c19853f0e9b203d457f5fafc2fefc5bb5d51f769cf4bd300c58ca039c52d77d68af59db5e8fb9174402cf12b7ce5adfae93bbdfef8e3cca7275cd3d8fc8f3d2e36bda0b8dae514be5474dad019fae6fc97b87cdd2159e20fac6bf8dab493997da4b46d2f8645292a6a59472355118a08891910a3e0dc97b126a8ee41e0df31a1aca89af4f2147c5c59997abb5079bd29b3188b796fe3b03545e080e5a6ae1fd6ea5f31d2795813d0d46a4f79d562860b43d470620e83878152eb3432942f1a90b64027ddccd00c950361f55cf2a951b8c2eef2da6e67eb581a71bc59f6706c5c88114a6417f1096e6552f4c75f2b1fea699d3b63af6aff98fbfff6cceef5b05c73631761cf08de8572d97b08ccf89473e8aec14889580b54e0ad7738b319b46f9851e6558ac17cac23ddd96783ca1e7dc14dfb0ee1e89ef0e703b4d9dde921a328048260f0b9934244b937aab51e86fc9fe12803367a91c0c4676b7d3086b2b8926af464c1e3b3264ee3f24802f7ada47d50926947cec63ac47cd040ab1935ca08b2bd910a02a595e302e79da961781e3a100dc0cf1391607b789fc38468334048ba2009d69195895fceb47ba4d9c918dfc2b03370ce80cbbc680e9b85fc0a9b54cc1ed15b2b9c0d6bf12219b74994956e994e0991c280b3a372d39940a69c0788faa37421db39e16d50a659b0f013f809a21)) <<< 32768 ||| ((0xa899d0806a3e2a3cc9dbc8004b545517a3cfe70d81ac35d0cce78a9ac5a1521b24ada464368bbd4a8fb0ba90562b8bf3ac176621c4e27de6f2d914b75fa56e75b3849e68392681d9dddd9da94704f3f1bb3dc2dfe5a46d2631f206855bde6f4e202d74a5569f097252e42f0e4ad64c8fdfa31b6eef2ac3507af0dfdf432f746b8e941e08d3f9e5d48d2eab8a0cf8e5adb92b7577d525083c680304b4d9f4172a06d99d29afb0ee0a3d69a16b5b1f37b60d6515248ff44493d03f85ce29d7c1464f1a13690997cb0cf1251ebb8f94a8899793baa539a0944a0efc4319c6b133c92c7b6ec8b49134bcc12fe0117aefe139beb7f7398fc7e6aeb5f92b24a5c6c0abe3f4be482b4088716ddd0b4c2532c3d62babff6e812dd389cc98e821d4c3e968ec34f6fdb846c7f558aaf3c1f6541320c09c9a13da9fe987ec9219ad0c19f6a88709da1f18e8e6a16c6e567a9a08d261533e0e48b7460b8d18a17aa10e9ead5dd0992be9f40a5094ff338acb3f38814b6fb824697646cec96a0ac538e810078b96fbacdddf265944af847dfde9b4ee9f6bb28ad2b9dc1157dde71691cc3d314980c808299853f1202ddb2a3520caf5ec7f359e68cf64f5bb4eaf7c85ebbadf393b9ea43dd386d8ac65972d9bc13c040aa1ae3dbc35ccf5755579384ddfae661df1bbd28a2bab5db3c6ba53cff66ba958d79e3739dbac72b6e554525ee7faad1985860af0150709a60e396591723b2385251efaf193cc5bcf82ca72b91e6338c370cce6bdfb1c6bb2cf3142591ca8a7ffc75e8b3d9b2b7ba0174c8498f73f524d54bcd2b0deec614a55f159cb46688989b824ae397142d4a92ebf457112dfd2455ba5f67ad6351446c510a88362f0c02e13aa0165b109734ed49d4a3219270e81b715160ba91009892b8ed6baf73ad36b9f06838554bcf8f579252d1bc7653302b91ac4e7edce69ca561b6bdb4e5ba46a2d382eb3052c8ade1d1824da7de2492d96801478c1a099a3f9976d633f72bdb8399e890ff4f408dfc59e93790e49ed3f551a2838ccb67af2573dafd35ceda56bbf9e60497f078f19635a95f5e43fabf8544486446a3575e64dc2470a5d6133b92ce6949ef374051f37b74bd1d93cb232318b4fad906809d34696405950fc0ca8fd4b1821fae7bfaa14205f65f725f7dadd9ecee8ab43d307d4845678487150d76f77ffb1364fe33f9701ce15557ddca50cb67b070115878c7735cf3ba873aff425d4b5edc045392fbdfa29d6e60cdd7d15f96dda7a8f6f74dc36ea3a7ca2bcc0bb0809c69c95f821531c2ba298285c41213f0663c7647c6f31fe24a71cfe1750fca70faa3005b4a37fefb111b38b3ce9a24b15eb428bd5ea8bb59f669b149e078f46d319603cd1a1d9528490df72048032fccab77852dd8ca83c5bae4b8a05a550fefd0f3176490a71118d10917b65e1 <<< 8192 ||| 0x48854251b88f7e231c65dcd95cf951b21158648a563a8d818d2095d0a3ee56452931c99fba1ce971ed7cbbb695b72911b78185b21cdc4bb4791e63e252b4dfde70b7eb50e109ae9b2a2e36bac31be1d4fd0eca071b8ae17688ecfa91b99847e2fe4affea03a1758e75a36279df923d3fc5c2cfb11786d8b51d8928baf30069cdd8966a3758ea2ff011b05953e9228887dcee1a78027113c5ff5cdc3d419d163cb03b49316bd23e9659246d6878a5524059ca792bd599f6a719796f4b039369475cdde30bbd895b24d5107a8302bdd8e4d2e273a45df750c27db57310abfac964c1d1e7755e6479ece6751c4a3165f97c196c45d1f8fe04fc410cbcb1cf8b5d8b2865238dda878eb278cdfbf0195331d355e8469fde874e2a5a41d35af1cb165b2d807f83bef94ee06ee9c35319374d38564039cb20c1dbcf392323fd352c1a65cf45de6d9860a4e8482fffbd762994ad58ecc84f9d02c4aa4f0352d51696341a97eb1200dcda2efce834036e769781b160f1e857b9a79a310798fa33b9af364e036fb65d22584d798bd8232e5295963998f04ac70c7738da7596f859bd74b668e0ff7fc456b0ef8c8c5565a9f4d93bb8e72e4bc6216dc1e460380ab0721f0604718cf6084acb70516a2f46a6e3a777517f2e88e112c6bebb2dce0b15af66c638e5b7f6dc144e517cd840db81139b933cd27644f5aaa7d2b471b675303b0ddce97fd7d41e920c687dd9e924af77aea5daf6584b98ab6e46fbf254c13cd304b6192a72141ebf4f37faf2cfc9dff1c15e8b8c8b8040f34dd7fdd343b40ae369f85f008668878f65714de9e7e33b565fe76ef9fd5b1c59bbb9ca50d2a8ae3453d7aa71f586b795e6f983bd9ba5c8d6cb3dfe43fab2d9c39083b8583c9eeeb55e1c2e9137629980962bb712548a156f8f95605224bc23579a21d98eed8284f6fdded3bcf162a944e0410bf5aaf644d08a9e102d23a7bf71405c4c02e1e4b1f0df11bf628038097eeb749c08217a247100543980c5fad3b1f7a43fbc4640462a68b1a85b2bcf7afdf6567aee83dd94d08cd8e51cbde7b0bc1ae9a05d99b800d84bf814f189b802dd0e2bd200aaa899793eea567206a261dfa66c2990b102e0953ca0be81d8e71853747824d2b6f8013cfd5660614164bef6464842fdd43dbc17fe113950101954602095ecd0fe7c9d5a546b5d50bcef23166cfa2780a827bdbb6612f5d0fceb167424d1956c078c9d9ac5bc274b08d9e32b570b1419309001ea4a28b895a1ba6b171f5f523984765276d0207742ed48ff5dca2a34d32da195d3820533f9bceed251f6cb595d1998e53cec79f656e9005ccf201bcf54ea6c964ddb794b8470fa9db4a761ee815296b27bc2b8e318e5cf32e17aab225e632ef37042da22d333013d52e088c4739a8987843b07ec9880ab02e59c64597d1652ae167ac96) <<< 16384 ||| (0xd2745fd929468b3d479e0333a3a116ecafa88049fcc181073f9f7a91e79a07692f1b41aea84648997d93559b97fa3328d72ac61876167cfcddfad85acb7455a3e2e2b1f1a97bdaf6d49fab0fd1b7bd1ff0365d56ffcc9750a5fb3a3a870b8735e8390de1b94c782b47918643648b86862d1c1e219ede6c2f76a6ac62d9d7f5a60470ff8ea58212c3dec632ccefc2db2daa59fdfad4f1deb29f802ea9b6e219416bdb0d249427918cf57036b4153114632e7160ff2936ad3c76b5985b4bbcb1a16a8afdb521c68689c64dd07dde5e7863b1d04c3def40ccc17364c89dfa4f11902f9239bddb51e0d6fdd9c5b37d64de8f12fe294fb1e7531ad54df900ff94305f2dc0ed991955b796e4c2a403cdefce70b70e838782692699eadf6a9dcda38303f2bf2a414311bada3f95468745cd3d725f6ab7f08dc2be87600b96e2c1e96f05b5b88eb94a4b70ba1d774da5814c8408a7dc4d92013ceb487f5fae27d5136e0f34bbecd19be366826ad92acebf3f13b97799cebdbf156b3483bd3b4e45b293dc554b1f6119a043844837258f02b602d4efe66a075c9e001d829eeb681b1f291f7b0407ac549f5961bcd974e3fe8cb3582202ff6d1e9c70a79fd3d1e3d55f4de2d2552283d47b280aacc20a062d7cef05853f7c824536a3cc1cafe9f9ee11b73fc04140d4d01b54c964171ef1223b867177e64d842254d0cbe0f9917aca85b8b51947aa8d21025f3e628cde884e1e8b62749ebbfb3d7bf42764a9b389507be85a1412c71195a8353d24f4ea25733fa396ecbcb227a877b817ec437d9c79d99815a1957423474f008a6d8497103cd602a70c42d0fe61192fbfb89888f91c3c820836f2cf4a80e752ef9c036fb04af90dbe6982549812fcaee9755a11ab4c8e645c54b50acc8d655d661fe9c47365362faa6501c1adb10aed3f5152d0e19924a203a20baf5f2f664b9d8c85fe1d44a141f3f31cc178c0e48cf8a6afffadd7969cad81368d1aac32b0dd2e16fdcff9e0a64e6d4eb3bf23e3b431819e5fa3111fc7615195922b4b0e1e0a03868a0853082d1b2d308f35601a6f13738aac5d4201c42115aa0388904363d31b555039ee5879eba9777984e1c11853e1529f92f750619145d56caf3fad0a2b988d291d1c84f1fd4356ec12b126458e538ce23b1bb77938cc4f7815bd52fb69a3e38417a53be9ff355227773f5795d5471514a48de816d6068ebcedd93b9e0fefbe561b514ca303db76da719c448fe7e461928a51887ee6af10642dbffa382b05d5054bd77b69b8777a75b08461cfe0abe74088d4a995b43db4d54894f18fb13682dba1f90b1f62958e14c782c35b33405a3e15c143c41536d57c306ba5f71bc7abd020c20a55e6fd30a190ec70850b5e3909606e0c024e4b168e611557a0b5dfef375547dfe1d7a3c0c888789f8eae0ad3eab47ed5f7b8 <<< 8192 ||| 0x9c9a6c79d4e8eb5d890535f7fd1023fb1a7551072919b1280b73bd82dec3620ba1528fc894670762458b4e304408c564217d96b7c9ed068ce7dc2b610095e908455b1a08bb59afa0092004d35bc21c40f5c258cd236af2c2d744769eefb841933d1990adbdf4fc16cc6542783705592cb37887972e62938291c9190165c2ec13200ae1fdc2761a08094ccbbbc0285c93445ed65831e3d709a39c0d152f396f747c9f13edf7c346955906902317de629eff37ae1be886ccb00b4e810b01d9d9daacce6d8557cbd96f94992198171d43d726364df8d18845bb6e51849fcf47c035c0dba985040c2c0c4f492b359c9960eaa00aa829b5484d3daa23079a131b9f003699a66dd2a084887bbb11ecbb1aee2e575c432250a52ca881c224ef37019bac137b50c71e0e892ba7286a3add0b8b23a70f49a39b2a81d15c914009e8ea14298916007191b43e1873963d47ec0a91eeacdeb039a9f1242d03fb299d3a5e13aa6687033a0aea6b80a8739cd8421ea50c94af1fb460e88598a68bee750cbc8f7fe9345c81499cea1e419b08d50b79831214b69ba9d6082e52cf03005b1af966aa027afab22b882c02e14fd8c95ab8ab2560dc98b1a661c3038058281e5006a095cfa81048dd0c40a6450f1ac9a786b998551f8c2506a6bfc04d898b0b010136e8b1a6f6b33d2497990bc3e23e93f171262a9066abeb266ce5384c38b349e443cfe8b134dd05ab121182c1cc1b481645e0f8220f1741c2088edb03e1310a3c0567877ab83f4004e68da849b8e90e2b8c61f3931d647d746a2bb7abd9c0235a2ee6af33376b9524408fcb1e0bec29fe258055bfa3274ef9181a0ebe534900c4cea1b9a02623cd978bbf219a999e151e553b013e425bc1835a86440a6895b7e6a59b1943d124214e99ba63238b99804a4f452590dca9eaf78d9a68980b2e631aeebcb0b4179359ecdc4621b763cdac1ea88a9d424305332ae88b3a488b31cee0eecae1adce1623b04d5b3a5d422b8845e2387ec913fa152d4e24b120bd8264b3fd40a7ec4008763f0a223538462e9fe08bf41c3d2132b045053c7f36225e480fd004e9fd80b2467fc412f4957ee6200db12ac451223903347f33277d7a6c24c4eed1cfa63a58e13651b8cb170db8ebf06c0ff69a6bde13db210e29b1aa980c0f23202dcaefc82349277e13ba581057b32b391214e318bc0468aac9577911810fc1c9d60d47083950fde039066907680420e14d5eb5a5613491224bae77ad54397930333ed1bf34158cb3ffe27235bbc920f587d92e6dbb2ac7295502c5fe31f1bcb5875809a06a88a057108c5511a512fa1d3f87f08c45abee518b0651a19e51026a5d0569970f3175213b79afac5805548080895cc10e1953753cad6ea6a90a033e68a1131ad89b924ca4349428b1665e0f9a65a147a79d39b150a195d40a4af240))),
((((0x5b09966649d9f575d891d7d0c6d9c4ae22d524474e01b219131072f8b9c476510d29a435e657111a752d5aff532b933e15213c35a8f94c4d1d2dd3d643fc6a659e23da45c20e0306140aec5d1175b4c33959bafda4d6579d7f10218581e113d4ce77eebc4e50d39f2d47550b2a7082931e58483cce80c0a2c527dae22ca3e96303417ba607647e519739cea1a1f449d24f37cc7450e3aaf21808056150220ac80d8b7df6db94e111280ec1ddd015627658cbb6df70ececf88b6bac21da66267aac5838d415650fb9155de893e1abcb870501d08ef5c7cbd163ea15ac05f9e285631b67547467896da300bd35ebb7fd816d6dae615e9ccb540f61109329d5c2ce7a67cd778e5b6a51cc79c8f41000ebadd221b9f4d1a356831d184ef7cd5e4d6507053a1f1a04e2a9730499231640356340a33ee749780b764d1d4abb893ecac5a41a7ecf1fca47f10c39790d8805305e9ee347a98651a814aa2f87d4973481e869092f5c58c021274191dd9a8d5e7b8bb9481e2b54c3d21df96192058c21d8b4253f2838cda60ba60c858dc2206f87ae594316c55daa6b13d98354faa1e8c730c14ebae44e2156c0c852ea614c151e170e04cf7d269f57b3c03762e9e7f17ce458d448a50161ad4a2108c27f24a031824d01d8b53cb4ebab59bd80c12995be819b1350b5cc149d6bc0623b378031c306f7a96ea5c49c08e5ec4be864a572d314bae16871d2d017228cb2f7bd22214b668c11b4967043f560ea8de0ecbac47ec4 <<< 4096 ||| 0x4d1142f6818baadba5849109de10cf2ae028b04ca1b0fd720edf2b318b0528e7b8cd29c709abc1f4c266eb4d28d5b2a0c5519b0ef4860a3d0641f47d9da2586e554fef7f03b53a0ba154210f3e41f06f1933b8345f33d3a367117fb340677db39d18bccf7c5d3172f181ccc3413ce99458d29e07ea94ebfe7bf9557840ff0fc928052cc9d947e1ba5b323f69c48d42adde8316114881a95d334a95b90d689268133ccaec111e938c4de3e845019435f11e150d2684d1952e074a842423f3e94c582fc33cfd4ea66660bccb19b7f72012512616be45f25d360851f7dfa9696e476e34de355915cf9a0865e615265fd72bedb8dae00080e3d94b69e200bb250dfb4a637e13bf819e70ae1bf311b5042c355cc33abfd9f0b94f2626551c5eaf4e64af41fd3b8dc36fa90c59a0990581334d1443d560d43cc11be60d999239368fac01f1d214610885a0b130e930de8c88ab1bb2571ad52ebda64789525645e9e1e3c86bfcdc492a71b0dd5988c51969acb83cf0c51099a11a47acce3b35556c4e20449d771d0cf4c323af8380a7cae7582b7df9dc7f368029b85a7ef55b9a7008b0e6b9bae967416d62eb22a6c08431b4754c83bc522e781d88720ba32197903cdf4825d2b8abfbdfb48781754927f46f77ed23267798a0c3350b4faa6e21b250a96279ce7f0c4b4325b1109c3c8ed1c5f7c579f5614d2ba19b055fa86d820ce988) <<< 8192 ||| 0x6d2ae6ed01a7cfd6d948562f70a5ba38b007381dcc3cf5a6d0f4c2b707824f90122a79759ce10cf5b3aa09a6517785525816feb15dd3d73bf90a19284f858c64194243b08922eaae5941296d31984b2328621e44c5ed31a4d831069935e388a04c63fca96942b440bf1089203c83fe640c02fde48ad26f1be388da617cbbf7a7c02b1824643a535d44c3c64e4231692fd58b22f00faf291fdb8b883a89b7b801d908976cc4ccfd891865ed25838b64e73468f418d8d2c8d5d508d9fc0cd204f36811d3e46d5eab39c81f72d8a2b51af4c2b1806690e27f1a73c1636425b4c8448789f16ecebd6b419d4dcabb4422ceaf114acaa4c123fc14883bc0961be3bf52de289c7200871d84972c3479c113c82138553abb9fb95a299151fd68e97444a205517cd502c7f8686140048646913d8c0f4597f07845ea196b53f16f33702169381bac524dbd23e29950cb64dd6a4b096bc29efd98c410122c1b646c87047a35eee18a87fb388be91d878ba14eaab42fd3f6c6c133d4530e0c8b805524703ab805fb6a83c9af93541511635dca20f6b630c23ea4fb08ba49ebdba428a6ca2cfcbf115fc3dbb29f199421e824850f32ad8f537af024fa429f8781a2eda100f9e97054eac9c115e9b544f662df22f87a661c37269dacdc9b4b5464ce34b2e03e90bbd80eff63c37f530784fcb9c23b061f102f6cad91f2ed46802dc2a2b1f0759876a132e57914634a4161ed5570114d8c24825c354000fd3a40d7055b291452625495fe97e7b012844bf09a4198d920d3382164c57c7cae70cfc306a1b862e4d43f17d1b62106eb3c810f0bca246c6db30cb8b60b36bf8b5453cb52d9eeadf82020304a1125c9a5e199c2e7ef03b9340061c3bc7ee072cdcd33c4237d4eb4aea94da72a3707898a2769f167304349e21a7de1829177399e2401e350603e7a223d004194f74aa62d168f5b89b932adf7420d42755c91b8e00afe0065202d68f4ca2b819ae82d73e0a51511709c8fabaca3146928c185a3d2b05b5dcafd8dc07d485604b09dbffd1ca5e1c046f545dd41bf009973049a178c7003b402c13b93f6882c3da2739c314f19231ba82b67acff7e13427ab6be7881108f382254abd79ff03b292f6936048b151497c6291e2af3a374498cb4a8b19b114f2c4be00181fbc019b16e70353d03f0dfa9a6150b7a2a605a2fe26476e64fd91f47fc0b748d6c892c418c7c57b0b1b6d30ab673eb9ac7025928b83d45daf3fcbee514f40596ed20456868652120d9d45589a289cf19c5b64d8f69c7fb56c71c655a38340d63bca7b0ffbbed1ca04a83e788415d5161a2a832452a21f05ad90be8003385affa4e9860a272364d7b0b76294208fe6fdd509a8b127231a485e71ece499cb1deb4632465c94045f56dcbd090e0572fc3214c7088a10ceb7c85ae71ba470e12148b9c11) <<< 16384 ||| ((0x6d79c022ae15e6ef39e0e694e2e74f20632796d08689ad8988f124b7991e17e87dfe69f88ed0bca2a95495190dc7b8f535668043645ec349c04b7ccca85f47b41bbb35a847035156ad41aa479971cc2301658c11f9180559bc497ead606368581bdca915a49593cdf989c876959ff49f5ae8a6516bd0792a89020ffe079acc1d6ddb9284942549209c20ea31491140bbf3194b81403c74a172450b108ce9f5904fa02535c1c180a12d29e05e9a1593f2bce21c7504936a113a42b3309b0a1cac6c68d496b9d55c56841894780578a1fb9b8b0a238ff55e9bde19ed638513509008cae5d65203a7b13c03fc1059fbec6ba1a176105bf36b254aefdae26fb90d38197352f1c681314f3ec9ff47c1334c3729d5ba568e331a81c4119a152de578142e81c000cc18b65a73619167496d7985e1878c307d79121d0bc8ccf637d3e81e05b0f3392e83f9c2e911e81043a99a227829862821fab099ed4cea92c850f8b0fce1a2577803486c87711a670db06e7ad6a58cb3c50195170c0ab360c2333ab98da97a95b41339aa6159a1dd5742c2642e7735f4a1c83950a44890988ef005d145aaef506007cd2d8d208a699104d836b905841d80c1565125c0656343425ee46ceaf056538839006a6b654907e1baf13257203d30f0e8084ec94e01c0370cd6d98a1a57be1fcb728b0d026914b41df33d2b42702cd1bafdcbc5f66c2c32200b44d188b9d8c66370a1330e3c9c5d54b53942f9bd5ea944462ce1f0e20d390a2b <<< 4096 ||| 0x7b4236cc94a56fa444a90ee203e1b87c6ac1f4b5889a53cff7e2fc61ae9020e44af85c85652397f9000d4ce9fd37461399c1e3cd1029e37d018b50448dc35ae46703593c89468908124a60223da254336e66bdf1d0900bd10383fe843cc2ded46219792d0cb95ca04f1971dc4d116c1b6d13f9a4940274a918398c42e4f387b0803926e468acd55a8c4853df0aeb670259eb5e5003ed8255bd060df04222bfbf27e038960823a969f76c91c3b628383be458b809f4dd1bc672f98312aad740e20bcb1ee61bbac1f34042e85f1b29b7bd9869347e46c50d7a9c54e9c6cf195bc56d58f9b4e534bb51e188f66f06953f93817afcfd1880b33689798932a1a19deae710b86b0e6e0886fd26a4d706a0ca94390dba9687c1d59137eae1776cd65cb95d6e5076296b13d26f58c1e666f4c188f9632f1dc4a09ef2802614e30641fcdb270f9efdedb276dac5b0c132f1901cf23803feecc405abd933a8852442dc6790ac27679f45c57d2345c0a83f0b912d7219006598f9614306bac2584200731e45681b0c42c9cee4f81b03eb2c1284d92140c4777ac0c5c41031401acc828049698032f2c01ee09c1b2d81efaa5ed295b2f010caa0e4c49969af0843adac13ba1efec95cb42fa4b6fa54d0b66115e385a810a41ec35e836dcccf310bf43d533e41e54d40b52026372b0e0d62676b7f2dbe41c3ae5148a60562cd2bb8650c14626c) <<< 7936 ||| 0xc106cdc8071842984183a55d678a2e0db512fc5f9cd2f34d8619e1630dea81b769b386f50aaebaf28f025a180853e693973d16b5064044da04c9cb53f917cdd07948def666a0c9efc012e439a0a3f490fa9bce1181382d9219432137c6c46a41e1f3e41f094fd687f54ce2b1f1aed21a58387f3c48bcf3d8bc4bb867acee327dd2747dff014122058710f94f1c897f173c23d96826e2139a8892d00c85d3d9944b1155ac1c67ed7b2e03f9071f8a889b717bfec129b91365734483758d1078755c4664e89e191364826dc54110a9cacf7b352c35e09cc3bbc4c262822d9b9bbdd9c32b8f434c72a2a23b9db5552712978101b22632059172ad0b15a195f26c644e68471897dc2f12953c5901188e30f94b03db5018ff573001ee9a0030c6f16637f11f3608409fba6189ff2c7888e4aa2c1b0b29b59a3bf0843d4a9f0c43fd438dca80760cea72844934c2060da2b8f85900e5752d9ccd75b12e818c5edbec224100cdfa7646e79448198619e615f01ad493af916599d5701bc8b9184b32cef44a68be9de51551320968ff44558bd0105840ae35c8a4d90e58210c614b765c1349a9703dede83d428903965e0e50a0e70486047da44a8070281fed4a8c197919904a76e71e2971f0469048834c12e2aa890992f3aec849f3c9a56eb828aaa60aad67ef182585eba3ad7ae2a0b91fad9275602203c9ad6d4a02bf003405172d3730e9497f0f919d5203e49d21a987912163666d10accab29eae1ed8e8279081fa11213a5b49b7052065400b0b7354dce27dc0a854d51db3b82f94746255c7d460c86ca9b339fbf741ab0e4161dc59b133702977d4bccce9c95e48b2d255ebfc44a55bf1614d403dfbbcb1ae056331c3f24e0ad06eb53128eabb6b03812d2a043878cd15d39550f7e0fce153205203d4ff3003ccb21c94d8a5b2f61724fcc93b3dc7cdf081c02eda740b15dab68d3cdf792b811ea855880fa69709eb42211dda321ac863e73c4160389c8c983b4a8d897ab721fc533efa51403c1bdb4d44e5fc341ec34a6d7084f9ae0f4a7651b02d0b912101ba16d8a7ff581a1ba4872d0822272147d8c00dc9edaedb989aa38d8d009003e3b50b5bc8879baf5200e268d286be79dc72d56ba1c8b78900d4246298e2cb1ac380a35caeba526569cc02a4a3fde441c3a368852863ea541b4c8e8ce8241a09096da4cf474cc1f06263513ef9548bb844be2040b6c8310c65805ddb0ead093708965d2692313683b9cc8c4e0ca33066dd0b4387002f4a0a2f0400bcf1c0260cc3de32061c5ac2436000c65b25b8307f79522867b62de1e74e650fbbd5ab4074410877fbea196010054a6182b6fca16b40143feff369da0303a0e51688a3f4b9205467cef1e398c819c5a42013214a)) <<< 32512 ||| (((0x4846679d0dc6efc6c00fa463a4b0ce367a8bbbf47c2130e704e2ea7a88e41abc224c258e575a7ba45921494df180aa289882778288d9ae6815a9b17e059e9dba4b40811425707aaba839d3299585e22008aff2d7aceb0cb80f1598d8d2879a096fe044f31fb120738f5307610b6b2e20ecc0dba910f97928a3bbe1e3865d2ce812b2f64e014c935b991963b28f5002168825dafe71af0b1ccb4b70ebe420898113a4fe748e6e45daca20a3f87648aa94424dd9f06699c9e62d1044432139c99e414a89b15c79833bed9f67ce26b3d6fb606ad48674a4898d015bce463cbc0743bf897ab8f38eb9bcc380e5990c7dd53898b80ab17cd4b008ca066f8031da9e890405ef1e711fba982439b331133dd1459d24b408f9208f08094f5cf2cce7e9a16b21add44d2f8b315ab42f9943e597b84156dfb2fb99d5d1064aae896914a8059d47769039543241008e4322f1058e9b24d3f9f6833ea9fa85235ada27cd29a163e5d7bc322a9cd75861c2800d5a9d729873fd3db295dfc5b59489455781fcc346006f926fe69aced2144a02ebf4e110dcd93e844aa1301981d2b80b0020aa246f2db9d586cba9213888b85c894dcd2f14eb5eed8505900fc5c0ddd6ad360bfc0174120d47f7ed3b319486843fe96ba711132060ad1392b808154db20f71eafa2d58e7f51efaf838c098a9149d79ec2a426b9661ae304df05d7a3266b1b965002fa93b1406156e0b0c5ce4786afa3c3cd345265081743e0f189b5a3cb1ec4871 <<< 4096 ||| 0xe60ecd5dae6101bb9188270058b93f51f44681a9ceeb421885a206a584017ab9b02713599fe870b3b82f762a57a6f706c61feb9a6d00dba9346bf42c682e9dac6492f3b64b8f7e1842c17ed06e8348843eaee381297902c9d8abb6dceeda020fdf13ba623c13a29e484ab4523f1703e40f0a3eb60805590c7430941a9b02d74cc4f0d11f2696b758c908c90a22cc9b13c41705ca880e801a836de04df8b6e8358d13c6eb190751195d4f83f2f114c61d203afe2a6f32a6cfe11c8451530a8de738833f7c77e2aa19880b02050331a27b6918bd426117aa0f2c0162a0af5a53d7fc068f681f565383d39c75a92bdcab348098236e40e527bca9b880fef9c0d210db589a41e0828669351c2093eabc0bd35827c3e79a1daf858fc89088040637c45c5b577465acd741cd7e6bcef6c7275400b2800bc860bc034078a9d08c1d5705f002033f5a08c8b920c88f1a68a103ed3a18c644958d570d801fec207a1ad764742daeaa4371b082b2163a44511e431a14e8b2d649bf0ee31583421762273933e11ce3f96026d3705e9c9dd49f92e8f97497b313e9012f72fe1d5ee4235d731fb2d48bf2c168f51e2c9d25f025084b93b336ac1dfaabad3014f50624e812da9ba223dd3c37119338ca564b1838d5e22beffdba4368c7569d98cd6a445739ee881604a35f8145909a8a82b3d274b6052c0307e322b9020d86a583110ac532b6b) <<< 7936 ||| 0x64d1683fd503f564a75d0ea5858b08f64f638564ba03dad43f0482e4f01133a466a61d02ef9a497c4da4f4c542742fbff5d13931ed310971b814766f476c404d0670a7e79cd24984133342d4cfccc0bd9020226e72ce4dd990191c280e18beb223d499ab1ee269020c6f70578d31ceb93829004cff996afa1c6d0bb463f96de80a090a92fc83dbe94e0943e18235806194036a718d02cf1bbb420ea38d46cc0d8af8ca750093eb659c908c85f16d3916186d7bb5d85db1948cc96c2deb23ab82a0c9f5b4054c27d26501c0004e5515c65120769c52e28827d90549ed0442d5b80c90dae1ed60c41b8589836a6d0c643802abd374f4787c5448a9e33004b17b752500e1a11549590acb47b0a4940549b11a3d6a028d5d1ad5ed1d13f09870d5bb6109660c6b21d62ab3b3e74d90390a16924ada05cc24a3266dc3104541a1bbb02e4f6449cdce6b3e9219fc75b0b90f21c8f1dd49390238c328e33efe6ac6e8ad5c4c3ab489103b132fe9a6e6b1074826232ef0ec084fef17156d5082d2e41da144c052f2fde06fa4151c059931e169b6c4c47111d6401a2c2e0a355dc6041a3a08bf45d628bf33a20695714987ef5c7932eec08795f0014c2201ba352226b8be63a6b84d4562316e9d4c9cecd5c4ba187988f5144c5fa1acf8abb0248a511df93a68ce3dad83a260380ffa364fc76b36b201dd353ed08222db098aa5cb723cec2d6da70445aa290f1c49891d497f409431135a2bd2c2f15a6084fa641d195b04e5669c543c30935b7f59e15542b2e1bc82638a794df4e99ac02f9b6d28ab4a37ade7203ced6618703501ae044dadbab39e4a1e8d4fa47ed7581f14ec8086e65b0ae034dcc13d99d9ef80c37d98853c3a5439afbd686fdfdb45aacaa942604fe4a3a06fe854b6e52386e4c04e894d050f4d8cd877b5c23a2f0403905b275ad4e1602b43a46826b3be6025f4c913805659c4344db5f1ce4853782206ea28b244b90a69d44fd67e41f306d3f84ed2979f00416c0fa71585f12a6a63fdec0c608cf710e7db9644298f0fd01b10a58e62fc63217d7ba00bb43d4f09781a22d0a5dc17e4476ffe47126bd14c23798c0ec891346344293dc4fe3722300777fcf83e8c631862e995b607b2c6852867030a846ca94199b61465c0f7338c4f5410c7fe68c74037d295e874ab95545dc725053758ecfe43b0e5acb0f13faa909e0b02e016828d471303cae3e420fd05fc2fa3c5821e84343738311c6a26a3afd81958a350c04d6a3060400e4314f840e6688f8ec46f4062dd804dccf2132e4c5c5946bc48f3172877e41709a90f67d166892ed130b78043a8cd855001a9d3aa6aa70c12ba7009ccef5a54087ab5258558bc24cdbe011328eb9031d82dc06132cb4b0e50a1bc) <<< 16128 ||| (0x36cd4cd34d8d6860e7399bf0d91141c5d5e971e897f993704f9a15e86ce94de1b589f731a1049f1d88c5dfda8acd659b2fed74b40724798164c476e90674c1433dde7ab47c858de233e7c33a27f0f17c7f43a7ea5152b1b4e717da802eecfac5fcaf887544db6332610d40841a2c2faf136378d429fc80dd843172c703ecc41bcd2466e9c500c04123967b0bccc67c84ed0ec593d4005f87821adbc8128656f6aa4149754082a16011a805ae0b9af53ad9814ff3058c9e2d0ec50cf8fe766c6b59c05eaca18c93a003e1b30f000a2e58a111788e64c0a0338a2ca98d3249beb048791815f428515792b2a26c8b791b912849af43045491923f619fe6908064db6148c7359adeeb0ec86a642e96b42eb0fa0076be728f654e14e230273aa91d6bb8177af55e24ac057d99aa3e0472b262f123b84fe280a2ab8e025375cf8055eadfe0d5d7a15efdcc7f00708123e7e2aa5921e01cffbc6dd044027e5a0a99404b22096ea4c65e3f419808eccdc535182b3d284ac688b1a8e2c0419e821c9499446aeb9ccf1354cb31e429a0a38be9551af1980e8ef5f2b9787b09002348b3130caa0b6d2a55d071711b296d02baf54de46acf7a4206cd7f65db029f4239dae0beef0bcf3c0de2ea646e28d5fe7de0019e63713e22de947e863f46b2b8ad93676036819865bc4603f74459c83983d1d8e5bcd00d3c4d04abfa0a58d9c515d278255a28107ae240dbe4a2a87f2b82293b1b1125fe77ef2b58dd1b38a9c76fa2d9ce4700d93b99126b49a0a9c081b32e240e9c1897b18d09f1b14a40d3a649b50fe108a19aa0ee0378028cf1801e94c94a06856f00452c9047519c2948a800d92dd90be2ffc4503288ec942d888c809648361a6004702d69f700bce985a86cc944104049ea36f0c64b0e8569807a073a491b32075c351eeab154d18928a885e6bcb99e011aca232dc8030119a70f1c012a2d000a7700c600261a0271b25f0615d9a0d9384d1f4ef15967ec0360e39ad6e9b34abbf2684cedaf501ee57101a3039eb56360fc61e091fe24b0fd8f801da89e2a7c87dc61cc01d171afab09722d381af2542d1ca363974562b774ed6f0e21863da1a51de10d9908f38041263b54ea363944fe68f440d2353025824d1759820c7f8e78822374b63bf408774e0d4180b09142ab68185926626e1545e0db860de12a3cfd3eb54b00021ca19e6a6d6554882d2eb82cf7578761e8ab8d00e09421e37d409aaf727699f1aa76aaf7b9857aba6c21d3ecb0a9a8f2f80319af902c19427b1ca3ef3d5d3229b300a37bf74798c4d4438d97de81d3188989444835202ff313ad58ce7321b0cb49b243c82246d3ba878f71131b5019b655991d433489aaf56468a8853b2cf766038d325f13011cc8f548678230ac95f80ab869c4862ca9b5265bc05e51b3f99b06824869634eea88f1 <<< 7936 ||| 0xd110fe1051b9c9a30d02205d2784e20388d9494c6cbe93302d2b7e2354d56c9d052344e04814ea489f00e0a00e80ddb188831c71e4a34be689b40b1a20c2781a68c9c56568eb16659388f4a958247ba9788b5476f0b25acdde22d065ad1532b9538b7e54e3ac438d09f15eb29f734d7bc19dc1ae3d97f28b5cd6c9449d331da2090bce510cb621a6a24b07299374aca590fc78a08349ad7310a770778e2560c266d6fb2f8a993de2b82a60298d773e25b18daab5da74fdb9678ff2e164948c501424706947051ec0192b69350f84cb239704803de11098794d875e36cec7f931a4106c718de36362a39c71a7e503207a88a6972e6b7c69d13008f5bd44bd6001a99ed3243c56abe1284f6adf0bc3523e65116c1f44a0ff9a33d3e9812c1217be3aca3ce7a08944f284f9cb4080226033754258d52898e6c694c92c45ddcbeaad500b9e2114821a3f225f18cd39d07df7056056c105b341cc92c0a9a19d36c0842140dba33955f5312fbb5209224cc31169db72908ba0eab293ce464e7d1b744f3de110bd2f4d1053fe2c5c4010712dac7333f0b1543c0a6ccd718bd1a55500509129763c684db36446ff5ca1661e6af457b821e412c3f14d923ed68848893587551a94f15a6750c81f1ffa5ce72dce01df3ed83401ad3f76d7c0fcda804d4a462177eabf61a20c310d2e48cba82469154c6ba8dd29985acc11629019c7e289ae427335642d2b113f4355c0014d50f81b3e88c48131486b1dff45ddc84660e014d97c9e53f5fdd3a98900526467396b2708bdfe4052b04813f103cc08063f9c762e38d88b8c64c991c49ffef405e39436f216f9a02a5d3b072a69ad3fe39a1e9e19a855e7961b71760cc0f55d62878b54640d2674640239716f46c894ab4181bd7705077470224feaa6095caf32ca9b638968306117f104b31e94d6d7adcdc86b68c2cc515f6aaa5ef6d19e460f80a8d93322ad0ee97ba1f2bc2949a3b87b0d7a9f06ab11af8042ea8e4382215800c2ee1c49cf58190a73d2e20b504d5ecb708bdc042f0801c4ac446b7b2b4c7bc060c1074b582ac66b961767113c4be8116bf692aadcd83d7abad50997d940a5ac87e10a5f8e55c4c293e5ec04c66db383f8ca5f2812356db7b033e142f2ff9c701e02e0f982a76f273d4b5a9bba576c28660184c52ee7a158e09924290c72cc0f3e34c30c70d77389e86b81faa16053f0056a8d3f90883a308aca261f3757e7734feb8306730dd52420e225716a31178570222c482d63d6c96c5494e08cc50cb301cc4de2df40ac47c0833990a7b41c18b72392b28041cc891ca35ae218327cd838c02e3880f30b0b4ca004a9441ff12d0b1fa5dd410b0a39163d717c3fb1480b9351ceb6ab8ab36eee0dfaa705aa335ed458))),
(((0x8e384250b6f7222fc76a09b87222b651e9b24789b0a8706a60ac4c3802a20ab758165b91d4a8e5e578614ea1ea9475c98a977a796311f432c7592b215d085f224078b03cb679fae0fa3412ae6381b8fd44a68d014aabefa0a00e5b836f0b602437d948463b2833e8ab511245cf1a0d2768e5dea133fbb7471b01303dd0788624e2a25770f227c16f5ce78cde4d3d309806c971ab971c1689e6f6631eac5981b7ee24712166ab3e6896ba87026de4358aa183f3196831c08f084d54b0073b50c841abc3badadac462522d59a8df14f5c9d10e6079901831390b9d2399248f0bf5df9e8a29dac9676cfcce9f4da94a73af989099156762b222a19bc548c0727464c49a3b814dcf9be692817e1879d751088c5e902f61f8a960a827f2ed74a1d03bdfc1417174a4145dd128a16cceb969a0273d6160664232a5cf70045431c50531232340e07d0ea263806304891f73e0a9511d9d4360df36190091f86868023e77a129c6318bbe53b0174d77751222c3a5f4b3b3d5a87cd6f803b8c9ba6d2bf529dc582e6cbbf1e420ea2f8bcc67d771c143787b03b011f921d76e234d59b9fb6110b95d4312d1bb2a46a590ba1943e9ecf323c042d091c3012accf8bc709ad6b03d0a7358fb5a222d7267dee8a199daafe03e8d4bc30a13c412c1fbd1d873412c4479c10612812a2c8ffc11cc7bab62c14204aa6c984c362342ee170b6a29f02b7b89a22116efcb9402053d78cbc83c814f6e2be9ac795a0ad5fa640f0128b138d2abb98156a86028623bdb7c494864b12c57a9720a568110c3e3d6773e3f95f97253563d726da222e1c5992ec06ea0c4630244fc4088b060983f9b12451ddc89d473880dab14387d99bb4af46bd5d693784b8e4a1e6562a943e2a000dd81138924c977b1811ef9ce493d1004e059f6a11200c26809e930c9c202ab04bcc014665c73c21c26d37b00118a0d093e1f704763a26b620685b38c3db76fada74e75fd72115721e62a7634008f15b2fda8686e311bb6494ba8e3a8b3b8aaa9140082e9b42124a18b89da634ae2216ccacd5cb80e116e65f01de3498386a128398ab1b0a5c96a5c362b61607f0814bebebce9559e5e0161b1603e0571141681045af99db3829ffd30a8e8851aedb1096238d5a8c3308bd411c785b4abd2a378a391943022f78241eaa1d3736265eacfc83d4a2f838c489e60463bc603e6b334cdc124dfe407796b9ece7e561d8f86cae39dec5916c9d2644893d21ff16d3470da380419621048213e019a289e0a33e8c8d0931de57dea4f6959e409822156e6acc13df8f9229cf37c8b3fd01798af5967691fd88c503341400fd22313bf59b147057fb2a2506328195e9a01fc95503cf60b4267e4b5c721c80430c401c5093021eaa2299d4a50d9552c3167a56ec7ed50c69011436a412c5579744cf6c88a818efdd587 <<< 8192 ||| 0xb189490195a1fd9b7cec73c21a233ed444a68898f6407e082aab86396f78cebe48814199f2c034251381d979989547ab1f49526a06e56baa482b265801e80d67a0d1c8d5f2221f61df68ceedf909f2bad16824cc42d9210520611413d2a3bffb63388a475bb90a6515e9b7ddbe2e6bd997cfe5a75906e9e2a787f0d8d24ca012f62a145095b4c73641287bf74fb950d6ec39f4b5e20cb2495e6c6a87809c0b71c906f6c1006ae8201a5e88bd6fe656011c21002b703490b93277612960a90624a5036c2fb61b414d798833f6528ef299e4924a410f8490b3b204eb29258ff3088b2f0e18a7e72a68375718cb68c07303491bac18e2588022ad24e402d8ec3721096e5f00ce60123d53a0746458d477d365b8c17bfff856e4f10056a9240169a82350d38141f1a39c592a0b2a62e841429592949c70a7a60e6a115d240551d10563aae20df7884306f628bae982070429c0a240a9438b726b386d1cb04e425a300d2a88b52a22440d1646e4ba601651384c09b104f52668a96a66332722f3f17a373f75901f51611f597370f4f153c6800401a847c92a87e1e03eea2b7009e041db6e41551872ac067fc80202c748e10bc0ed50ebe1045a2a0ab178ed5f68511172d828acac81a2ef73af3b712048514d402ca65f4201a8711d767d09d9d6c1cd43b3d7c4056f0a22b66f9caca4d0c5c95780783b528e282a8b6aa819741b5a2f4e102011966f8ba4f9eab64e3a437c297a180b5a66981229124331b164ba217f0945423383cbb4b05b83de16891d13e2ea296807b057b36d138302614623e41cb90803790823e373208968daf2ed4b3d786b515a0045508bbdb1d6c79adc13b84e000a49dff004c9a71165bd43bad121a9079068fb9af4aaf68c0a38435c6c72c7632de928f2277bff9caf11df01de7b8ebda080390d343c55b31805f51ef572343954e178f6f875430e07482244ab3b8007e86a836680d942982fd5533dbdb2bb2dca3d912ec2e9c1acc708f29728b57adece232cc630b0b2b48b2e8707c2f9d43cc037ff841712dbaa7d44307ad2dc6a8c96298018b40203b82c4a788f4364aab846e1760fe1c54f2fa216f0237acdfea2c47b64e8b387b4c3dc7f00ed88b7da924d0143eaa8a6aaafa754a47b01844691e5e0b100bd6f2eccd49145a494b7263249b256ca21d9476330ce46bc1421e257556c030ed2aeb2d265056e3b5a28fb0b316bd85d2d1a1073bf624f26610737117d1bc21c31a86d24e04878b3427b8d0a6107bb0a0b656c96a59c1e673c6dde8d6069990c082f0082820b817b5c6c042e4214a5d516a098316537e6437259b8304e6531389026a8a4b1db439fa3e52838c10ba316a97013785f23c24a55c7d618564301dca7dd81bfd9936a62782693a989d0120a28d159bed10090847a7826ed916c68793969a8f662b2c71f50ea) <<< 16384 ||| ((0x1f00ad31213b7843783333fc0a3c33e67f3f76242aff728a0575d3c56139f5bed110ac5853e3362493277f58f52b3f9b2640e184da1592ad0313401906ae2d4d4002563a42089bf9313f6071ba3e2e05b250686c14ad75b213a9820158b59d1ac042064d99c5b185552904b96e67fe1d668062467c36d822d3b0c2cb7fc95628c18b414a53af70329be5f2f829422abc603c7055a1e8a2958fb5e885922298706043445948ef3bd63b9f916e9ea3be8850a4f06b8c14a076c13f697b235bab2bd649416636a0f75df786b2bc2ce1ca074d1526287e2b81aa276cea917531683269fc886c23ba26a0f72d6b08fe155c1ca48ce65450fbc16925f4e63818ea377e82282b18f719512bcbe802e7cc81f21546198de8c000274ba000069d42c73188f2e47c0f3b5de3a4520430985a536348e862080865dbe4773b2e550d903a5e6ff25eab53526b49a438056f4cd38394eb722853c6230bee635a4233088c29d3b81403cd19b25dc71e98ae272ee4f54ddd1b62b95d52a9c62c0af11665a0b79a58e43643709018b7d750ad0098f9c2bc8586583069227c0a58e2b5bb394d7d281f6577a1db4220f45c0a679d24ec7a6015c929b2aee82ab4b78a1a365f496273696831508793203ac3b57c40170d768f497b027ae4a408f0abe36fab0908e4850af9212d08bcadc1ad1e9d167e81da020cc822113b508fb62fa83b0eb9079ed2b1fe750910c819706b7cc83ca2962a334d569cc74c920a2ee27c3508a3f84c48a1 <<< 4096 ||| 0x273607e6ab0d768b3f8454430f79214b0c8902ec811054a90b35294df144484c30ac48324c31b55ab661e02cde5957c83b77a5697a29c429b250f41d5a2e7218bd0fa64f9a9de9a07704b2178302bc6866bed7786496ac0af8e472b27b362100c3c161ed5ed7f737fd20289cca3e1eddbcdbd06a46fed12b9af5f399e0b6523aeb1d0b2e5a2dfaf7b42654216024c1348a40f67b785aaa07a74563140befb6d1642f5b1b836322e4618b53d0d2def43cd01600ef10113a27123d770ba6436321e80bd2c876ed26b1150baa18321a4a2cf2e148f10860e0348d40faa44799b6c8a2186919e561be64a92b24e82f7c74445a32e92d81fcf1e9a0230e093173b42a3cc70763ae4bf4604963969c697c41740053f2c0f82e750c5e133281505861a05a2bf11cb35b37755aa812acbcabf44870324545eab3bf22c11977290868350de60906a8979166dd98c662b0480aa3755ccc836a3a92201c135beb2c332f8bb9dadae0274869c9a9225f09dc46ed46d5c609319f0b3e0038fa12a16b46e7317c4d220c48ae412be53219d0957a255787fe6d8a54b08ae4bd6cf0a334ff1d95aa96aa62bd3b30db07d308464acdf0c76d982b4885229d3e2b7e30f5c92803b9824984882c43ef632c422a7978c619a0ed9ee381493aba6183952fbc3dc970e26c5a1526c0737a492d29210b9ca388f23df9597984387f826e5802d2928bedc726) <<< 7936 ||| 0x5aaa4c485656e840d4a386995db151d10b370154d468f63d02012010ef6b5a2a1be9b01bb8e7a55eb0ed032a6079f16250fc4b0546afe8b827cd19c57110be518c04ad2e13d84f88f1480232eaaa18f53682084f7b52de15622898b4ce3d7aa114292c3402033b7cbaeda0e03c693fb5546211f21ecf9c2c47a38a680173d4fc00694821779333bc926a0d3a66f0fce4e3444445b136e960097c6a50073b23cb30bba301fcbb4178cfe396b091725cee9827e6ba230aa42061e96dd9502d17a122c8bc393ac9b12658ed3468e038f635ee2c047f3343c7068432d7ab03effa31b39a0e55a18f7bbaac30a3ae834090adc80b50ca28f1aa28703d0cc143a0c91a58338571906349c890ed702ee47f6c486e33c05cf2ee2bac0b9589126925939f47da6ddca8ea53c62ec9675ac0ba75f496cd8c850e40326ee107b68cc2ab42b07c092664dc9ca2fd0c365601e6b082057a3b558440402c05e3039948d15845397a376c8c124a4de636ac39891f6d727433787a2f5047722a9650035f0c6721899695a3a4c43c3aa982e7fcff2b051f703b7800589023e79b232b413a50076a52613a47d30c386a01f7c59db86537c01ce802514b7b7f2429f79966401c0b02e444301d9eb3edd709427c3530e625509f186be1ed91f0b2a756e03271f08cc3370109fab8d4d9ed6802a39b60c2c195d44a74e2a97903b22194dc0a61094858246a4bc1e9ae60009fdaac2a7d8c6ae764429b477ce703b03befd17e5799a957c113bf642ca268228ce40232e7429ba70ec2882c6c09982ac1d3a44d199807752d533dc198cb8d23609d9f75cd0c03a61bce89d4a84082e983e029021da8b0c80a21c2e1a4c622083e50a3372e219aa04541525d8d43aaf76090af61c4b89b823a6106b207842a4344492c33d06dc2b6ac0819ff3976af84112f5178bc9494d349501244a073aa031a507bd4ff6d6708c46d28fa4d422b46470d8963ab10b360e920100d6a1d1c9ec9f46b1748544a8420fc28611589b2b0f074a2853d8263e488561c085802bd110a5ab31f0cbfb67494104fc384d321d9ad61a0a2a88b6157b0e326b0d8383a56406733810d9a09686aba4cfc7c0a0e082a662d4200933959115cbb441c0a6af37e7c76e4347e40782fc435615de195f08d6a0d6c3cdaaa958554138802846cba62feaa767395cad72b1a2d6640a5548438f25a38cc417c82420ebd519352cbbf1cbb4852417d9716b1012f42131a38d08a76989a2845951b3419ba45e32e2a77c7a9ba2b1828e1e3745423213a58ec870936dc2b29a63493c1d622d011f852c08579a4d07d8d83162d666ca04c6921b400918e6f89229a97c4400ab05e9349b1268c20aab8ceaef5518ab5402c4733a614ed616a5a00a15211)) <<< 32768 ||| ((0xfcaeea651848c4a80bf5555ae2e29d8c559fd8d891471e863c62a877cb7d852c9981c86942fab8381322e33c4886c1721524364f471eb638a89634a123fb31706e337071d46521166a8f4bf8cc79d303c1042cfdf7f3123ff6d4f87962213b7d08122a488acd4c7181a2095a32fa12d9c8c84425524b7096caa6fd3be37000601e18bbc4f2873b08782d4285c81cbc054c3c80424a58ac0e32405b296532533fca4dc8787676e3a87e283879775271a96d30610180d0b0b083a83f041a08173da52b4382fc37a2e1e5ec565c4fd2d4ec0371ec6be1c232349ea9a98c4e41d7a9b235626c8e4dfe680361186cd2a8a0618a05ec68cb1ce4a96d2e29a84be0aab1565ac7478629c68571a5117d9f22ace37de20fc3825078af767b8052c9b2f9a4503a4348226283a15027cb1f2c672abf0213e371998659322ec9e3103312920851f6d32c2259fa61cd2890ebe2f81024bdd3e8454ea03b2ae131a145566af9f962a08062e2914e67626460102072e07b438424247a40b409d2552580ba70d1060e30e0658e8962a92d9a742dc5a1842f6719f0da608e71288aaa468c26e9242dfa2f04451e2a28a130aab0ad6681bead4b505470355fce4c76a94435fe45c1a227cbc6a02bb7c7bd9d427e37d67970d1c815f1ba4a52bc092c342a80030f912008abac7a87cd0734c8f939eae11c54f80e78ccdb02a03bc0ddaa20b85134905d52ab542ee26087e7233c51a26203bd14a014c1aad06bb00f13870f304a97f3bdac1615e77e489bf41aa01a27c40f4e6c6a82d02e41c49b54c629253d181957a081a1800a379b976ccc766497b93df59a58abe658283349c77389849c99be28255208c89a7728f0b0146fb81d3a2513478f1d5042fb7ad10e25e94b2db85801e00a62c06400670836f7c323e8de24a356ce31d4cbe9e0af22da644d4a5133771d926600f103ba69434b2c039c9e1c1ff3942841809adea03a47c8c022504b912a00b2c563dd56c4897eeec67f1757b18de822f4cec63f56485749938066f619b99368c3a9168180a7787a75c1d442368f6a60001d632954c612bc6618a8e34e204e3a5f9151c6fb190edf9adcc1ce6aa969ced48b786fd44326eb487ce3b36fa2c0304180592ecb8e4300382ce86b040c870764c8e302ab2c226c4c71402023d181e26c554b1a69d80c29b5d4409098a052086c6de20ce4a8b5027493edab11b0b0788001aaea7b81f00aa62b20b00180b7976706d54c7da27036784939326717b797455d73f2273567a1de7e34744281371c5229b406b22f4bb6a135f47e1219b21925159aaae0ba6cb6887ba262110c0839587aba5d0a50a0a349341b93003467ee95498f099460e5645faac34252f0db92465b61cba805811ebad196eab38e624be441b64f768a10350020b5077b50000d1c3c615e1ca4ea34065dc22c0bb1 <<< 8192 ||| 0x5340a03823534c2ce23b36f6cd9b94456d18e4c5e888b8032eac6048d28a6529721cb5e6a24b22f8d536037fb02e222c0eaf8808f166177f9631b96552c79595596f2c4922db4b3a7825206fd4a56a488f08740a0848e62dbbfa677118a67b28d3abece9426de1192210cf001fb2d0234800dc60420cf609421b0a5dd383adaaa30fd93c25e9e71ade5ed4bb231712db470648698920e38a7837321e33a88d48920a56cc6ac97d241b21b528d84667ef491a4d2a08cf4501da3154192a02d22121b0704803eea0563060dd346c49a6e55a5c150bf05521a9573412a94128b8b15556650e7b8b07c1f0491778884053787f418462413bb223fe6830744695d0ade8e2084e730eb02498cbbfe2f4797920b84de940610d3219f839a23a5589665beb37202e10887e2c7a32c595a630a6ecfd117a204a2ab0a6c5c11ab43a4a0c38901d05437e65f7f9a12d67760fd8be4e31c00d6da121e58637826961008f3b0d30870d5195096af284c03d83af6f386953b58f7a69b7f12e000bf49a777f1462c5030223b012ba11511d80bb650c38ed2842e113ae78e4357c0bc3a1cfbc95503d23e07962e3cfa0989bad19c4112af45221efb75138d02819f4a35d6e328fa9b23b5330185291ce52646be2ae8e89881789d6e90843b6df626ee3636aabb981e909a839db0220471b28a8de581c3a2880710be44918d3ee8bfc55ce8fd80f40cb0049107099180252ea61164dbb35b8c511de43b0699b4c0c156ce823ae8006578375593aacb623d152d15cc97d900df97ff2cac00874004b7a72ca5c8a5113d6d37857c62950e1b9e843b8260291699c24057844ddb73dab6b052a43a1207d3c0b330e0a0527d5921e131085436ed46480ee0c340612e19d757003b2553589bf1a7a591803750afa3e29f9ebce340d60ddcbf3ad5aa38d2768aab1fe7141b54f13cc89f4ac76ae2233d4a2e7337c44af0548ea221122a57a590b5dc47abd45ec7b10352a40dd8cd98879bd51f0f3e1ce3330c1e33ca7998338ba99f23a012091976808a02df8620bec8c32a7fd72fc4a8368e291a0a12887d7fb1547bba147a0d1a3318401f76c7125a7a8eec9d06b4a3a0b78614d3c54499e2091fc8ef88943198c3d3c473e4292e4d25f4b125484c8d3955dd75dd6f1539332f4095122b80a685499ac6d57271a194173a1f2243515bb9ef33a0197438da48a290052013d220049f13af854b02906c8d0a47596c14286c0601a99fa6db3a12bbf3b2953b837c2265150a3c00b37bf2b91cba15fd02411be11334b3bc8945fa3b129c1ed2d618b15f024494bd213e622fd5f36fce2494359e9458390c1cd58b47d8ba12b33fab244b6a33b6a6f5f66501e527bf295f9352b5ef932036f821222388b438268e25fa84bee8e56a11a4e554ea02d4c0db630f461500630021181902979085001) <<< 16384 ||| ((0x60130b94f2c9064f93ebe153ddf14beb5501706be393332884560e4882337841e763e7109b245645084dc00b2eec5c3fa05fdc37690b40836b854a2b9811d03976b249474a02e2e6cf60909c4240136c2413c351e31992479eb2e13d5acb2139a62185172a36f2774ace3c8530048a1990b1d33c018524024c6a4c4903bb51aa4340e5818a382cc547a33850d6d0104168205700dd82fb39630c89f1c8b27234313304929b5ebad3496d4150a63a89473a493ae0da6980000ef1b4aee714b1b17b1b0600ae381b9ea41663e116ab0215b22e1505f13330cbc12af26b4a97a2a488abe0cb5147d047469f8070a4d031a14a62932108861cc0418bda31b20ae085b70531600a42ea6a7fea4813bf095c265220411c782b5eed2a824820297e1a25248362026600bef3af97f750c98850835adf1d618b501c709a2346f8838f19d955e922a3e332a3fa1a31c0206b084811263821fc585fb60d23e9161b6b7ab585783f3a0c1bac0d01f3ed06d24716a450c4c6d24b3542d1a3fe417ab974fe25ad82e8987e2101923ab6b612f93a7adf00f09ffcb913c152a81b05b8b563735f226b1146bca4e275e6b01a0f513e3a3d6d4c493b601220a22b5d552b01852f11ff92aa33dd3a0ed2ab589192144f025373555a0c116d312337a709b18de42118a91234e0e4714eb696f042c420c8ce5f30ee082479216fc13900a2c46f0469a100443ef519e13170e17926a74d3730e205612a75e341f46489b00f63a9fd24df92 <<< 4096 ||| 0xa210d8544c5665225ce318b17f7271f8923181289067e72ca103411041d0a6297b7a00c156a29f693af5bc686435d04772a52dc4527afc0a00a9bc21a447745d614a7050925984d04a0e16e028bf087953408f2642623c26520ce4367161922270bf1607f6887321487fd3b2c569f0f5d41f2b87c25a91c708166a5f4928b8edfb34c5d9261bb63816cf6205ea4436a54bf052bd4111d1ab9bda457b6b99c70a64fa680cd6513a40f223a070857f5e1cc2100af03ad4d97168c268204b8b3919614b84713216e8608d3d024c2f03d1418157944e761ff32778b302eb547c1914488f64becb27923ed4017167f340305ff63812cb7abf223e0011614cf287075c7b22965897f5309d58603ab4cffa686a170a221be5433204627a9fe47ca5c10e3308c7c8ae2482a6e9ed177cc77623096003ed480028231f81c3b048f233ca221ba287f30a19007936481d357b325f9dd63a08582a3736814640b49cc542b000f07d97e88d92765640a3eb328b4a3188404440ec882969d45ada2945490642dbf04ec28f50d6720ded27de476104e2a1c3818042e0463d64920d8ec8d8d638682823603152bb217ff52921f71cbe38c80a8750c8104bf0221227f7b8c925442161797604fe61d00397a82c5d62daaf987d81b281984106312e97135855c393422232654f4a0697f05f063a293b444063b22a8108430ec595f3a3b7dd71953ec9) <<< 7936 ||| 0x3a2f84eb2c677dd4b76a198ac6771e0c752241071888bb8e6ac80db4c91a9bfd2a728784bb2b0117597ecd5c17fc642476be3383bb15163e650b77c9a7eb01a0e822fad3b682462a76763d7aa05ce108674029b98269362c255123ba4212b0553c5d801a9141b2fd7222214884c63aa640382c45614d5a6447ea85b94d4d8509d82027b2c6808c60089178f7080d62543a53a55454ae5e2c6e00d2b178024235132071512aab03255f011e4be288d140405355df407fc6648a6315d11a2ab7be2b4b17129b7a603b9a9c93b341e6245f64b9d4ea1c47388ada7f32918238d16a757324a270b86c9d203a2bf042aeb25545317a9014009a2a5efd1b23402b9464004b2cf0c2e16030bc5800183d3527010a6c0a2c1259c3b9c4af26baf3ae6f48c92143285a32b78db3c649b191452ed9ce04266adda95911fa9fdf2211042dd88d71628e6295bb44d931402cdaeb34a4c8092479039caaa3bf8e40116acfd6a1004ba0ddc62671ea51c47962ce38bae7daa602ebe0e7360931317028d228d3b0c2007c4b721a622c25a91b308abf028a3003e14bbee427901201550210ea77ad11d48c6746ff4070282923922aa5bc93a1506019c4bf633211ccc23644fe6a7cb6866f2108952e7cf80176200b7320ff38816742d252c0800339382c392170b8142b95cd0ad7a352668442d1c771a3880ad75837d2a7e539db84bb26925bf351ca2d628b8ab37b29242e24f021e2bbf5cee9b16b4233e4e0953cba3cab2f32abb119672481163c30758b3692b9caf8dc4848d21bb142a2e95665227240588089cb87575c644a36681f2bd9098d287be8082130cbd02983f48a9d06400da36b2ccb124a10ee4d00c0a83113ae5aa1f5228a72954a5083468798ad74184287732b04eafa0e9b0d2407d244d2c9c0fb4139c7878e1c67437b47e723220c10a00404c7c52868c0a9b3be283b20c9e93a312824c9c14059497ccd6ed314540a55161d5e0315470272f59030426ff36fbd658179035004f2a56f1de211f908617d0d2131ab50ab9e2a1281b042cc1d247a4d38b001265cc214a063af035d981fae002435d9a106d309835b687967e41382b05160a052a079b578e39882f003c171b4308c0dbc8bb1456c0002972900683a75a00f098aa0b2cc9aac4c1a082cd778d876ba1241914422fbaf62a89a35dfa179a6203a5b81adc1477518c10b748880d7bd4a00bf4360ccfcad06089e09000403397a2390301e32417442680156a9d0774042bd7928e12b91af639172ead0489429d53e24db1a780249546e99c36ee6685c4c44127c51f41219c715e101133f833e13ce6b15a6ef3b187324d7e4b61ca2c793e5b3ac2d144d50c803404f32056e42b0dc3e22d08108422570c0970dd215c8))),
((((0x64d3edbf05025e123cd3f66f25a56bbc056dfbfaf5ff4671fdbf8686d16bdd8ad7f3a50a28dbdaca8f92b1129ce6ae74f7e8c44a8c2ebb0c50f2d4f7b493901ffe9f259b7c52f4f8cdf744b1e4a24e1e9ff3522ed639b84e1fed4c7ebaacafdb58aa1591e096ec77d4aeeb3a94e9fd14f38e358fa56d3ec5fadc0ddc5bd0389bed3e849f35dabe1aebd651257e8bd74399ba3f1fe8d9b93fbbebbe8772a3fb7ad15b8adf1d7383e753017afb93ab5bf17f344dc09e83366737a6735f7dd5efb0cb738709afb81add6df2965f2aef1a569ef8afd44ae73eceec74fc72eb76dc1abce111daa694b0124db7409a1619845436e345aab1af74ff7eb67ffcc723248abbb5f4fa70a0851b377e358bcee8b6f667bd6f10ba4db6e6f7ef1d1ab3dfbf9ad0faf4c8e55bc5660ef346d9a1fecedcea4add19a1b66c08b20372234ef2fbb6ddfc8f338035bc1effda1aa670c08ed34c7eaabc1d2edbeebf707ebad9fbed9f56c659a67217be5ef07e0847be65bc5c42e4ecf4d7b929c3d647367fb3de2fdf8be7d3962253fd9b65fa743d97a8fa6bb8b4edbecb8e927628e51fb7fe4608173e306298e5f2a4b7baff0ddfa6b697dba85416a33c6abcba75f19e171907ab1f87bb2fe3d6bf9c77dff439969e77ec449ffb329a14e35c4d2f3e1036338ed4eb6c8ebfabe5bb4494759dcebb3dd83d1d3d7f958b3ef31dde8f85becf9fd30ceac076979eed3b9cff75574a47f4b6f357e2bdd41edbb60d7f19179ec1fc8fce07 <<< 4096 ||| 0x98fee67e6173dfb79dcb46b3b1ff39df56a557b7a5081e25f518f4c8b1daaa1ecdbcce30bfd03e9d0fa10491f33b576b3c2ef4002771fddfdf706da31af2a7e7aa9015b0e46b85d256ed7cd814a62b7ce3f855f9a1d69c44909fdebfbb6c8c7ebaf3494613a18ab11ee63a6bb7e2107bedcd35dfd4360f329d3fb6a7fb39e31bd39af8e75eb886ef2efdc0a6d2e23e78bc30fcffa16e56c30accf046cab5ae924cab2cd3a97548bbf7644e3f826a871fec6af215774b7ed7f4c577dfd4db5fb7aad2fa9716d37d1dbf539eb71c18fba7f86471dba7a93e7ce69e48b71601d3ea02abb5abe2e09c5f957ec1cb59231ef672a1bf1ed3539cdab6afb976117bc226fc3da0ae417347d2d1d24cee9beb5bdfbb1ad141e62c5abb8c99acc74950d8d7d41e0dbe647eb49e29b25f22fef64580bc9caadf2fb36eb8dcdb64a7927bd0324bbe8f98c727bb538a717415116353b2693eadd5b3690de9be766789bfd35ea295ff27dfa4d525df2253cd3b573a74c65b8f3fe9b6eefe743dd048995a9fd29f1f7c600ac213ac5fe85d526e111a23b7b3a6ef1afce8cc4fa5c1a6e4a9e7864c496385179c3b17fe11f64e3631e2bb0ab36a7954059f877bfebcfcdeec67cfa6e7baae66b0c7ee4b78dfb8967139b5c2a4d1de51e30f89f2b1a31572eb0cab489ef6b7be6b3eae264797afda74f8e9292b971efea8a75ab1ffc0519631d31757) <<< 8192 ||| 0x82781c72a11562fb6cb7ab00cf42ac558caee4f7bacb06053f9ebdebee4ff0da7ffa972a2fdf811e000571120a9a1c850e9b4a3bb62edc3a9f3ee2b5a46c729cfc933dbe244f95daee9ec48241f19438b9b4faf936d9d64779fcbe27ca9d3ff7999d83a79e976973905b74dbf24aa4b163de035a65fadc663db7a43436418c8e37d1cd73eed4b7de3d957fd238089dfa4bd6b9ddfd5bffc2853cf6d6175e73435a3aab912af2bef627fb5ac92c759d169bb51cf772593a6e6df73406e3349e8ed1fcedbfda19d483fd608f35953acc79aa6877395d8f3ffddea79fdbb653fbd2be9322f421c3053aeee69f9ba3f5987cbed73f05381b80f37effbd59d18e56cfb5f36fedde1adc73eed3fed79d7db7ff8aa6ec21e55cfde3bf6e22d76223aafcce3f8ffaec72b5f899eb6b1435f04bc679c8bf1fb07e9dc6972ac29338b12fdfc2f016afd3d39ffce1b91a933391a47721bc6d5b6bba6e9f96f51d99f9d98eccd8d8dc3de4ee7c52e6b88e5f9ea849affffc7fb09c7cbc7ebff55a981216d39ffe9099dec75d77abe217fcb7399f0e955f2eed5e18f344e7f52ed753b1831ecec8aff45e453f35f2adc4141b97b14d62fbf9d9829fc2bdea7ac393f63aef2622bda0091ff6f0d446e1191f13580ea8174bf34e808863b7457d1f37ab81f9e59ee4cfdc62f530906dfe7f0af18cccc3d681f716f5fa2e579a7faa5a55db479ee5ef9a1dd87a2998ffbc4e10c9dbe6b07cce6cb30affaa06d3f430392c02d8b89b2ebff508cdddb4da175f77af6536bf6287862eaef79bdfbf7244c13a679bae07f1f3e4bf88db5de250eada77bf85beded7776ff7c5407b97a174d5e7b1d383c5ccd7b1dede11189e626d5068b0deebb17d5e5ebf0fcb33e28828fdb2b8e2401ff3de8e588d5d75ca34df98769db614c5dfee7dbddcdf6ff6bf7f973f4187dd8b611a65c86cd97db376d77ef7c162c71711bdb840627b1fcb05f7fe8fdaad1b15face2c5402a6dffb6c5c8ed3d1d5773f36e7cbbe2baf2ecdfca357b5f3019e8bddcfab1ec1b2ae7a9adf59aa9f9aaf32b77e9e9b79b316faff3bc71cfd787f2bd7e79eac6a09b7deddf41ab399d3ecdbf9bb964804e736eff0b719eb9a716a4b1dcbd45f896396ee7b700bb5f9d7afd61d88facbf6f528bbe5bf36b79e6e850740fe8f8ca2c2dc47afde51dba095dffce9f29771bd693627d2d80fb70e6c9cf2b3b3ffe1a8f5265333c95acb35bcba8621f38796f6937ed0b7595c7f7e699397bb979fab1a9b411fef9edafa21561f8ff3c332baccef3ceb47b5064cbe14585897c32e34af7db4df1c97bee6b7ad936ae9ffed7ede0446d43ef58c76d415117d6f5bad6afd54968eb6cdeed3fd33afc3ddb6aedbdf3a86f27516b80f30eb8eccbaffd38e5e90b10cefdfacd1b5da189f73c2e98bd51addfe3a18acfcbfd62bec) <<< 16384 ||| (0xb2ca57fd5c2cc9daec9f88eb0bd8b0f599383e7b30d27722ffaedfca73d1bab7bef11e054df3605fd6499f468699d5aa893b9f9fd32038bcedf6dfd3462ad8a5f68dd9e3f4fcee6b5af6bb3a411e31febdbbfe7b82eaff3d2783893693bebf77fe737ef9eb602dff06363e8df6fdcd411fd3deaa5c26dcab765fd670fdfd766f87bcebf6bfd8b47f85d77c91a54ede37aff724bee3eb9fcabe52b2cff3360ede383ffed8a11f6cd6d0c41d8345e25c94623ffadbd858d0c45c3f552e04c087cd8297679b9409fbb53bd3d293f8a3fbe17b7574d96508bef4f307119d22cce86d27d516e6a576f4ded3f317be335a0afc3976f11e3cebd4fafeb3bc7e9514c687479fa58cc0fac859ccb6ccfb85c8b5fe979cf7c899883bf2cecec0f297d384fadd3837e7aef6b7df45e23ebbb4a0c3561dd7f44cd414dd5aa5bdae9998e61a46daf20aa6c1ac1a4d575dd1f58d0ae561e0c56f838b557c33a6ba1dbe5f8f046f039bdd8966ecbbb9ffdeed76262d837a58bfffde25bbd7aaeff240c6b18ac362da8a9b66e6cf42121da8767399ad1ddbe59ac25846f7c2aa3df74fe1b6157c9e3f4107b47d5bb75a5293fdfefadb73df42e8fdf27bdfadaeccbf94fc35ada19e074e17b2a9475eeb71e21bb72a36cdfed3b5ea82a70b0ae1d7f651fefb69e70e04a2f5eb306285848572f59ee1cbc894ebe6bdba6fbf811ba58a77d7c79cdfeeeb4bff5472ab98f7d0b8e3e832068ffef2e4ec43f05a2acdc41ece36d61772e08af3d7c9235e8af3bb563fd8319683b6d53c031ec507bea609950b9ef4ed8d973650fbbab5fa7c0ef3b28bb438f9da99bd213897bb491b97af7eaf3b96453f7fbc9e9ed361082a5e6dcbdf6bb3dd63e653bc6f8fa141faa4fd3c0c339e28adef9de21293f552a75ff1d72e9603fe3f8b53bf001da69d9ceeff1255fd7a144867cac43df55fcb3f0b2ff42c2fcd258838a7e5ffb6fd8a3d382773f0bc79fdd40e59ee0529c3dcd5daea4307968073c5d718a6139eb73fd76939a754bfd142ba2e9db3c5de9c5f0716ff0d57a3f493c2daa597dfd0680bde951fde552bcca4e7ead2bf14dc49a1448fbeb529e19102ea4affa4041f076fc8f9f7aed1bc1fcb9e199d0246f799a1afda01cd7d797b5d1493cf5ffea1415442ddf8370a9af3bf6bf62af23e051a8ecd0a17b7bc5c058316ef27aefcf169477dcb4515079ffc2e47665cb15c90a3928e474dafbe23b02be820b6f8ca406dd3bea2cdf35edb303308e353d9bbd72ab280d83dbf5fc025eaba59a39f9c6e4f36b982d71b3637d6a6eb7f1f95fd7dd69300cfa4ed9cf5907322c6b30a9f5d7d3a6b2643e76e17e9eaf28daae709fee41aed437d9d0655b9cc635723be59bfd6213eae4ad4968276e759f3a5bee32b98999cd5ff7750fff63f1fd3a39e6711c5f0d4a3b3fb6c40d4acc808 <<< 8192 ||| 0x8d93b3dfcfd9d49fa1f8b1d212cafa4c9e6cb72bb39bf95ef7f6df5fb38bac97f8a13ef41d53ba258e7e780395d58f782fa1b0a8fb681f9779f6fabab65b5d2ad3d052d99c72516d3657ede7f799ed4ac9ebfefad9acbbca4772746f2368224aaff2d1818d5d96921fb75bd79fde8a6fa2bd3dc53a84b3db7ad4fecff4b6bfbfbf16b688caf88c734d93f4461d5523dfbdd7301b1ecb0c8ff63213bdfb519d96aac9deb0a796f49b68b641ffe7c783c9c2582fd6cd9535df6f1f9f63f3fee40bbd7e629284965a1dd7568ffbf761506a91d7bb88867ef82adac7289c3295810e2d71909f7c70841f335b745d1ee34f2227feeaac83463dd7be1db337925d66e582789ca221a394776f94c289bb18aa1ee0c879f90d1bbe9d16f4f21db21ead9330a398a70c273c7df1f33cff2755cb0ad8b62633f3aa2d87fe3145dfee399c9dc076c1db27b75c43dbcfa8fb994f75bdd764dcb79a7fd2b27bae76f7921b3aae859173f2c9159959c25bdc7df0df84832ab78b8097f23f1a09c7f2b2b1b0d29f893b7a1539899c17368e43c000caefe6c18fd1af5e9e3a2bf442aae42d45b0a9bed3e06403ee3eef5abe02b79ac42f02372fff249791ef81ae7e9bbf7590659dafcec6a10c06aafef7bfaa2bc8573778b7a86e921f3e2e1a9ea1163452f79ecabab58d4f29529a9ffd71061d359e3a7b77bf3d5e05e5d99e6b1b349ec6e487ebc7ac3c569bdfdf301795dd9317b05a5dbbcfddbf0254cf71e82ce5eb726a9abeec029f533c563efa29f1cf8c9748582c1dafd2bb67151d7a7dc3b3a7a5ef92d2eededba714782e5792dd5ed015fa1071327a5bfbb77f4e4e87fa9ffbdf19322fffbd5a1cd94c15f895859e5f12e54a1e3faf0a73d3351c8acf77db344f040257deb80c96b3df9c3f37d6ccda10d7681fe7a32ac2c3ce9efd902cfa6bc36dbcf3a773ab534c8f3cdf0f96ab9b11e44f2b537c36d9b17914b2bd73f85c4f7285023bb7ee8fded30183adba6cd7a303239e475efcbb7e7d1e5d89c13af053de3f5ce567fe8bf9725f85a17ce6973578b3ec2fbe37f9c515867bd6ed0057fc8a8847d0a8a993c2ab28faa855f8fa4df2d554ddba00a9f7d1b715bdd6fdfc7642b0dcbb982fe7f7301c5121e339d733834f07dbde1e30303a5d668177f78d3175605b83e9ae9fcd5a564c35fd83c9b93319b0214e792df3e16c498d1517d9dbdd7427f45a6896057488b30df2bdf2523c8aeb2af495ba71e937110237d9fe904ea45f82f9e2dc9fc4b6f6e3c9dee255ec5eea69f5fde4d117fa27f826b7f7c0d338d6b18074b630ff857c43c9ae4633026acb39bd7afccd96a4a7ba695c3d4dc3698bb1b2efe50071165a13e501b051494807fa92b31ab00cf3677e1a25bd20528d8a9333bf9261a49f477426972bdc3d525baafcafbc7c8a5839e38f7692feecfe83)) <<< 32512 ||| (((0x76bfbdf6e31047f3bfc953571375364def67c4a2b3cd8c9fff5dd346af1bc8cec935ceb0a18a96b9b7eab4a21f7f352e7f6f9b7961085c82eb374380e3f7c483b5b592da861fa75e7746f4d6ef76fd7bf3701dfaddb41f2fc57026c4347f57ded1bba415853e8fdff6b0787e3526c37ab20774f4fb87d7e3ddf59ccec029f6c52d9234b3db114cd525d7144f98a5bcee9686b23d7313b5ef7cb3c79927dbfe32fe9a9df73019d72f299bc186113d29723932069e9d0cffdb33d73bfddbe63e275cd614d3b3965dd7d6ba7e3011594b16e3a633fd36da7b52fa9156bb735bd496e181b12659721f2abe5f82a2a1992b58e21d756effa7cef69d51bb351a6d257bebddb492d5a0746fbf4e7c22dc9a07baf9781cff464ff40bf7a2b98db7193efe1acb44534be2454e36db5f463513eecaf28d36d3917f64e3ec545296bf1f579af49aeacd97abdcaa3f933cbe5bda5b842f3d07c87dd346f767f6717fc1bbb6d4ed9a2c93d5f2bf66d3ac8ebad27a4ad1e8ae03219d732ebe374ff93ae0564294b93e98c59159f75b655bddc9100a19121727818bd89efe92771bf3f242af35c288f0372f8c301adac3ef460133a237f492be8f572fb52f96fbe7177fcee1ee4ffb93efd77022724a9f4b285dd416095bbbe37ebd8b77ec7fd399f20f44c72f87df10bad939994c5b3fc79e79d79412fb7a99534e155ff798ea68e4d913609a7393eb2472d0f7c0dbf2b3ddd999b473d3bdf390b8febbe4dbfbd6e0c3c703bad6 <<< 4096 ||| 0x678f5ffdcd310ff7130bdeaf2ec66c66429c9de5b610defefcf6dbf4a74f7f586d7fbea5aa911eff05dd430f17c97019a3ee2635052fbea1da3254fc56da322fedb4d585b64f23d559d37c131887c815354d1af7717b140b07b5e297a412defb2f15c65df875967e1fc3fcfa8106e3c5dedffc77df3faf83b0b99e5f5feecedeb3f172ac28b39c9ad17d7b0d35e31e2293bc86b203db1deaabbf6dae2935565ee13efa8587765b42afad8e72d3cd02f4b19bd6f84d5ef88944cf90ba5f97f58f9de7e06a2891d4a6713d4fefbffca446553f2277ddba86a85c39a797340cd0cdb1979b58a68b1677be57ddf77f9631f5ccf0fdeb1ff4f444fdc7f3b0b5fb7efeba5996c3a4f756a7f97e5eb705762f1ead6f929110530507e7d1fef57ad3d60efb9f7ebaf5b096efa7b85953dbd38f7ff8e4da3b4bf972354ef976f6537db0a1c86fbfa608553bdaf8fa358d5be70dfba877edde5bb14fdbb7ef5ff2b99f572fa9d916e73f9cf3a7d38b7e95aaa65fd7a792e2d7d9e6febd1ede37df6d5dbe8ad1be61d621ff835bfa92b273b6bd9d5c64f598eec132defafebd4e30f08b0cff95b6b7ea8978b8feb362f73bf9235eeadd7c040a10f16773fe43ea9bb0dfd40ee1bfc78d7c06d2cf31dc88493e62a3f6c2a43e1b9d73873e93131abfaf9db11676fbae125de929d65bc3dc80c9b09e9523d4f18cc4ba68a3d9cf82bb0694dada) <<< 7936 ||| 0x271ed7f66ef4b2dedb5253181b7ed7aef07cdadb55a53d9b8451d183265b4c47a84cb2ff955596c353cb12bbb542df9cb3ba8397877efe9e17a250a094abdb47fc173cca7a35b298696d3c281cf25f4419ff77975d35be1127c66fb674f7417d9dfbe707b52192beb752ca7c279e9112f7778bf1f17494fde7c27b8f4c379ede3f6ee5bd9c483e9dde3fbecf59ea701265edfb347ff77ea468c7fd5e6eb967daefabbbbae63c58be6f3fe08e7fbe848fe13e921133e60e1c43165fcb9d7a466e4f37ff99c0e390cf1f7224ee12aae6dd8fb29e9a9cb71db827fad2956bbc9ac7e7ea67cf3b73b9833df47ad1c3c319d79db4a48b9785863b9b5ab5ca165976cf3b2b1ebca322acf63cf89898f2cbb435c7b7947826528e7082fbfa9737e76af0dfeabbd7d89ea95d17561aa64fd4f58d29b630b897421cd9cf84ae13928eacdff334fcd666b1c5eaaf42178093e6e0ded6bd36de539752c096e42d11b16b1b7e826ecfcf739b8474d7565a9a1fee76dbfd9b185bdf7737a5ae93debe2993a25efdae2d0f82bb8c19edd3de5b512ef67f311a8f5efd9cc8f0c9a5ccb23570a0ce73d2b6eab65d9f89f5ff9636bbe1a3967b1d935b76afbeb1dccb23fab969d3e90cff37beafbd2f7ca903f2fb9a3acbe23ed228f3dfa43cf3b7fc17cafdafee1e816f0ae6c1445dcfefd02c4a90babf7341902ef734bbbdadb4d5d517b5fd6eaefbb81db3bbc2e3dae6a61ce397a4d7d7e76afb93b1234c61de737a9be6f6aeb3da782a8b909368aaece386afb2b89a2be9bd71e2f2e1147d2fda8e9e5f5e7ff250f9cd83d39186264efb52529630cbb88fb6f072f0c0dc7a1a85a35b533f9f2a91ff5b5237922470996b129575f8c3adab56b254d092956a2f73f4163d98a2824f91dc82bedf0a8f3d4bbe22269b0cfcb3706f8e1cc75882ea6d4be4d585b74f1ef812bfcb510f5da79373fda87aa503a9f8b75b264a9e569520b5961244feeaaeba1dd2088baa990d3c5d13392a0efabb91744d9eea4b4b85858767029f1722cb7e71aabbe860f96dfae788b019a3a9fe8ee45f10aa823cecefe85def7edce6848b8a21c8ce8c3ae59816f87738ca8bd4e2c0c44c09807cb2f98dc2de055f9a7eb392024cdbeb707e5533a8d0cbd26e957b3d9f5d3f0d5e775052eef081086ab89949a29f93599ec9401c8abccea13b59be4cc6cd828823598a0c94513fd82a0a20a83400909419a4039fc210b93804173fced7ba6b20ee7e174b86c640e6b617d1df5d4ad0bd9980b5231575c40ffa12dae6930691985814cbb8e66cdcb78f09f4100ff1d5614a4cbb9aa5c03e632a39eb5ebab3b71f0eee2415de47dea822eec514e6a0f3319a5e5a368ffa1ae460aefe95d7586594dff7cd15b521aede5f) <<< 16128 ||| (0x99222bed525abeabe3d664ef952a33727eb28b1d9cd6bcf7847d6156d76abe9ec949bcd6b7593ddb26924c62b5860e50d03e85a70c5e8cf6fb031a96398bfe7c4a52c9ab92bb5d9d5d29babf178f1f27eca46c55fa2cca6f9b4993fb5d018b2ca0b37bbe7c829dea0ef8cfbf007b58c6c69d86dfb23b50e2e4ef3038dc530d8efa999b053afb7dbcbc399ef552a826091283bb4c056abf0f49cd6475c8c9e808d4b43ecfdbbb8cfbffffde1fb9510f2f0fef28582611cff2b639bf9795c9934db728ae4592634dcbb04e1e7b9ad5dd1b5d95e6bfca615eb5acf33236c0a31b3b9c76cf9f7399bab4cd1dddf17406a2f3bba296f9fbdba913d1ef109ce6febb3edb3d19bf602a04f977611aba7977bd7c25adcbd734a3b3af695d8d5d4564a6b6a6828c48bd9912dd87665c5b7fbbad379d4f4e918c011892fd9745eeb4ed8a1aa39de6f9b64252bb0cb7b73c10a11ad39fb019f7c0df9e62b939818452655b429cb727cb7c91257a69af5f221cca63590ff7927c2f528507fefe6735fc4fe68d11fe707334383adf1f27bbca9197a2c7aab6a475c18f590702beb11ce75cee513db59c25efc7ad94e5f65bf365358e171035e6e46122dc4258776a0cc2f9df13d1f6305bd299117a8f472290923bf20f8c7e9bcd9118b68377111c94cbcede0bba5b63ce06f2fc120e7b5d5678e33eba97f7c28ab683de73a757981eaadf84b115f7e78d858332534d1525d410c186058d1e36db5dc4b213bc063ebfbe5376d1a4db2eb46bcd90b646123b1710da8e990ff3f87b6b3703f4bd2e6697523ad83e42afa60f45eefe4eb58ead336332b7ba1a23bf0950ff61564e4796d5eaa6b4bbd60920b8afeffddf37003d3577ffa6c3c0b8f56865916c9196f394a413879faa07ef28ae428c04f5ab00df813c2bf17ab5c92d8afde54e3a2c373a86b61672e6fbdbf737b4f2f57cedfe5ef2f2b8f0d399ff98578c329ecf6e3f57b028f282eab6f0bbaaec09b60e53dc0c3d71393eca8e6c06a110920437e35a97dc70dca482107412910df0615a4ada3e3cc6a7453508cec93eb75e798efd561e9dd3dbe8abad08ebacb848dbb7c78b8291304dbec400af3cf6a21a77d33f18a08f230fa3a6eef5bb3e36b3f49e9e1fb0cab4c1cb0611445f9e97df9caa76b017f39ffa198db44492e7f1f35513c29e0a8e9cd4bcd16981548b80f4a81ea38b903332b16f5fdfc2d31d3078873847564e5e7788da673b937693ada6967b85358a9eee31a1b6dfa83f17977b8de31ef44094d2f79d8a3c1215a10685529fe7ea84242b68af9f3fce7dc02d049e7616535fc8da818f13f381b58bf66f3c39457c078f95165e3c7e8ec980ad9a0a942e52dceb3500187e83766988b78a9878a3c54ca71e794eb4bd595897c6ab2bfbc3fdddb691a72e0d8c1df627e0d536d23cb4da261c19532e <<< 7936 ||| 0x83ac4a8fbad2366c223586b3513ac8891b923ac9d7612c6b15b0d39c2ba5a362a88d783f80abcc4e647d0fff795b8b57b959a0d41cf6d1c986fd1474dc10134c16ba0f1c5f489106a9150a51d6fb08b710873681771aa4b3f095619db3e3c44a01b6e4ea6492c40289df989872a9a5583be7ba099a9a8cd9b3317effa29edac4f36071ce5143fbd3c6bccf9a3dfa13dac5ae9efeb873e298f3dd8f8694c010d9bd9d0cee05641a5a82910e7035b2a3ae768ede2ab50a03dbd5a88e36744d68a3e693af8f3ce9aedce5d54aca2c00316889fa5f82b3fae7e397f8a563756b069bdaefc394bf188bf74fe39e48b1fccd0963dde8bf418222bf6b36ae9a07509a0b1690db579f9c8fdf93911b0030b43c0ba7379733b8df1c07d338540bce5d581057f6769dbddd2a115d15b69f0accd9eaa1b97b1333270c9f6c50838f2ea59223fff6b9bba458855bf760feb345384351f3f3f3bea40f9f6d2c7bee1e56703b1a6e9d3f08db6b8acf3055224d419255f414491c1f700b10b9ee19bb518fe18e2b57ff06b64931df27d9d3625ff4448473c3fc1fb4a2dab0ebefb64a7f539b99c3ea3b939398827a9f6d50f82f1d7a8620fc47d6bff01c988e2d83391aa3319f92a131989611b01fb3276a85d794d0deb0a2a120de0dfef4ed3c62c6e5362e387f6b980e601f6d3ccea1c12e361ac7c69351a856e00778b887a0f36da2302028bc3c56cab735d48e54015bdeca068a478a31572e9cf17e9dda22f306a3d8930d0c0e23f1da12a149dffaf6c94d9036175972f30556edfa30fa23be9d1d25812ecfb13025f4cb1da893abf004eeba5524d29e1f867a3482389a55a291028c5cd480726bb67f09721a1ff65786820c600a8ea302a1309e65cfdee1db27ef15eca480f2ddaca8c4fe594855f6a1328b11e81c3ae0e48b103834d4b8c889db976bdaaeb00ad69f995351a013ca75b826fdd3d69fb652ff2214c23a93f60a8fb60ac8e1c0180a3e48df9c7f319cd19e96668f1867bcbc67aad50c8815fca6778f94aa7cef880b35b3cfd5b2ddb4f3b201179f0ef562edd5203c7d4c08744287774f7cd8ee3636318e17198ef2ee3c3ff66947b273a979d72b010e18165334a070fc036be1d6c28a42108b62f70d8290d241e0f9ebb24509d9c3e561b16122f303d6b6761fffe4607b810036cc87d74002ea06c35d97ad564802909a333ff88af51fbad113f62cced1de5661b1a3a0dcc9d93cd6ec9129a383cb3e1dd49ac44992528bf32d8356db39e6a6981a62341d77dfcae63ad9cb364713c1faeb7d4a71b1a3cf373155d533b72b6ea8983aa3b7ef079aab945716aebdf083561982bb9a09a205d0462adad252a6e3a722acfde2e93275bf404281696efef1b18e8d2344fe2c6904)))] [
((((0xa00408200682030023040040020210280200010010800808482426000020300204c0200000001008048000004200000000010026100022029001004a22800200220100e80110000003e028000000180000c100227220d0004001200414000020a212400640040803300260832044b420328000040000000602001004312c201000a0022830440220022040001822062204000026a2a0011604001044a480308030a01000022000c0000430020020002110202204210038022020206222c3000080122004343e101002841300508224903082120e200226a341e22024100200024000220418000031004602000002100002223402030038100020000000a840008002120000002212030420401200100900622800208200601e820a428120921a1041820021463048000018001002172032a0142a20201812100330010808023a20401020180222002064002a38a870102006020440d2181065ca0c0401021102808040003020400824392243002087080220808001c0981031800804030020203401002e10068224024620101820142000711009a21001241182180230a4a8808023400d0001005010800040240000211000242020001934820000602503000020020004300823021460312000a25630100009141082088024460214d4008102122828200aa4520a2024820212222210020b1044188040022028300614200020a4c23a240800610211810a0889220012000822081002009c8023100c15028 <<< 4096 ||| 0x158026042000000210000114000022004100401020025022800b00080020000100200000040230060801020200008a0d00223800008424000111d002c80580011040000000412a20001020012090a02021a240258004000102000000044208608023220100008064210240200190a0031204020110480001a8400200104006020000102102a10a2224904a21022100010000040080002a01002108000052415003000a30000000400040002100000001002228002010001000060e0042a05008a2212cb40220285b011030800400300011110c1003232020000262000c01080000002a0000664041100260030600000001002011100004000253020040034010208008080282204400008042008208401a81000300c00840041128280404c88000010a0000090002002000100412200400215000400002000809280006060b008010040202000834210008e200100000000222220841020010040030804100400108a40020400200002800600003000848a40a2000820006a381c08340002000100004100000200401222200000218200a110c13402d00020042401200400d0000014020200100a000200400104000000081012420400205026e04427540600812000a84a005200204100a0020009080062000c280000c01008001000000340000102a0201000804223020000008002000010000208000000028005020082063) <<< 8192 ||| 0x2300080120410401150201008004800002030090000123002300010002201080220a6200082013e4002100120a21802002204401010528108b146a00028000000228220310552002000200020a0000c1020002084040042280000c01608140008005002002012164002020c00201088150c04804000060088020980086010000a108642400002257000320020000020010807440280240090001008080010004000000010401200400300001808011428200000040004042004330000100120301051491040029240001102000c08309020000804810080804000c00022048a0012802010001204001020840a408002041002040408002082e421202008808010008a4300041122102004802000300c201020a120020182480004670a420088001a2010201908a608021020002040004c0000c000044003080100000c00024001001224600008e2200420000208000006020481a0000000242700201220012018301483000460100012a224010810020e341220080010004a0044080b001a042120b880400300000020052000000000220020c00c100061000180309000000042010080001020008212200181e02082004000212815200018071004020e8102022001100800402040092088200a0208002400000000100010400080220c0020040014010000c4004823000402880202000000022401022000300440040180082020008020004000004000114080001190602000028000206002105202060400020020010100188002400004204008a8082032080004002040010ba00b002120000048000221200020283085a6000220000000c04022118000420202820000000a00f2a0100000e25022012220018820252020021032428000200960000600a4208080414010008e561080200203026000182200000000084011000080800a0840024440202c50090a100244011100603000005d000240122001010102c280082020b40a012010091400206000000020420000c0001021082004200400c200045b00220400001000400040800000000020914803100d400a29300000320c0282310000409048016014483202102010010000200400080008000040340000014050400022218008050004000000003800201a00803001100000111400035c341098101124040200281000129842500aa1020404844004100012041140002802200001a0c0200c0018280a001112020000418004b0000c00a049a000a002040082882434c02902281240002001004420b81c8000600c944000101100820000140128022214008210000200108c300080003600004b641600002816020403060002a3208048425089124014020001201281302009a0810201804006040080000d0000108001100036ac2860220229200001040020089502200070d09000040002000) <<< 16384 ||| ((0x1008a022800200e030816301082002110006042000600200030040080003400102612e0001200022012040108000000a000030200400000020e080008000110202001a01000000248501001200060220022424200029080484004402005642110220860202800402608b000424c0183010004800306a021101215104a42218004000004000900208040b48214220200002204c21800a0280000008080100022242212210003100824840001300a02000014200500031001101020030038260000208402000400002204000002020000900062058262820000490401820000002020e1000021202210028180106200020000100182002010008540000804800800201080a80801f01098100000201080200000420c0000820016004800010c000120800300026020001000208400140846213100120200222010091800008200004c000004000014000922110101a0009020000005000100182000a110048040000010c000080024400000c008200a01200030011000008800081013040800a421300400400820c402401400020800000000004000000128000180201048120000005240000022900001000018000200102000800202020001006000500a02200005040110a2000842182020200b002030000000004808200060000030080800283200001200100008008222202003803000020110000002104010a205600488200000000049480041190480080800a0840402c00000160008080010802002220 <<< 4096 ||| 0x80028003204202000000022120422220004010020000000a0a06680010090c3a02832a80004000420000004112088000000008182008200001028000002003092304044000240007000084012280082000000009100828a0010180094002002900020a000001000040020000c0a0200140000800000000018d02000800800280201008380002040100021001020380030011002822180280001400000068860001002a8100000400002041000002004c020088021002000000c8000200401840100000022000000800b001000200a000000000005001820300b12100a06008000400000001100008300100020000000050006c030091a0430520700100818c20002100010020121422000000000080002220040100142811180220810189220001001060000000200800080300280112110002104020246444000202020000600102680105202c0800304420800100080100400008e000008100000100000000010640040080a0102106000021280004000002000002000142012200028a2a0020200121080202054000600025041000000100018002001500401002804009004840200c0840080042000000081002000c600010424080404002600001400080008c00000082500018004326000081000883000070800200004000004900000415842004240040400001003084048800000004000148000220480000006082c0) <<< 7936 ||| 0x8004000200810000800004000200800080000c420481280480c102004800182000800000004100004040002911000000641002201000000202c0c1000400000000200288020001400c8002230111018000000002400000000200000010000601082102020438020000098002080008000a000ea102001800000002000008400000800028001003040000180000000000a0004003022000a002580200200400089109200025001020448000100230008840028002000a880025010400000252000000a1a00002124800000200228800010000200308800000100000000006206020c4046002002480028208101424000100002100040100a022010208002006000002040200001100210200100000100404001020000022000201010192029000240200800010000885000004228200a220000c2100002c2100310000000118000000404000a0861020000400038000200104001018143000240206000000000200028001324c8000200000010002000002006000202010000305000220000020008002040000000028014100000000010002000210200004400884201080000b0043220000008402810002010040104030021008800002000000300820080000000a00280000040030202080000000161200080000808002000000051192000010a20200000000201500a2020084004502202801000200800018000224040000000002402800004103a0082000000420901010000020018000000001020482404600080004000500000d06000004040020420001712100020014022022404200000040300004200000600023001000000900012000014a0100030002000000000c200800000a0900004000400280000000204800a0800200000040240002280140800800004200100001c02082000008000804000002c0801000080202048800a201001012000a208000041100000002c20200800102000003320100200300042040000000000186020080452400102000202042100880008004080400400200140280000084040000210800040008a01088094001002020000042000000800000100000404202040040000008010000c8000182008000040000004040080408002001000400000100002c100010001220000011010000020022000080000044c000000000080020400004021402000040000000000102000008a2402802000124004400008400000040042000281404109a000100010980010850000000818100002400a608100011204010100030005002a0910010000180900800201004004000914420000000201000000200022011031200002002200618000000081004240100000a000201002001002020801008200022280280401000000000012000)) <<< 32512 ||| (((0x21401100220000000000440004088000080410000024008004208000808001404000002082001040800100c0060008800000205600882800120008084404240000040000000012c00000000640290000000000000800202000200a010300805100210402000400080280000020001002000000000008000080804001004080c0008000114818004012208208002000004110040100220000202002880820080000102024c81280000000002100040001000000000024080211001800000002002000001020000000000a2000100200000002120481008821001001000000080003000d0028000270801020700c01001002c00511082404028032c20200c002200000241400000402000000001a0c0003000101000008002000500102043400000a00000080000321004002a20c000000e000410028100008000400000802000100080000000100000021002814100018400049000a01200000400000000008080c2002004000000000000400010102282149890000000100000000000400001000025000000920132800820400003000003004002a2c000800080100040808010000200002000202000402204a41410040000000001000088800081000884c0100800a00021000c0058080001020120000014002810000002600020000000600008000004c0800004200010008280000008000120090100101000000002040040408810000008000010000000040182020004020000010000481201080000090 <<< 4096 ||| 0x1020001000000200a2042280002080200800402954001010204804001110008808200000000004001400e120000000000002000004204583d20082000000000058504080208040000000004000800a000040800051000c00000000200810000200800060101004400000030300884000000000010000602002c0000080000008020081510081001002000619000100808308100202000a02001000021000004000028004040001410011000440000139010042830000088403200000800001c020000c80300000000000000000010402000800088002200020400000000000200000000021080010000100040080448220880002802020002400000000000010020001006002804000a900000000434408000000800800001100214000000400100020000001244003000000000020202091021800044c20000508100090400084102020000001200000000000800944020002100002002000844010043ca01020092006008000302020000290a000000000033010600800000050200000000430081020008120008812080008400a00002000152291040000815020000810881000500020210c0040004420200821800001000629220000100284044082e1c100024800008000024008000000001102020000228000c100204010000260221200044200001060000042001101c00802010020220100008000031000800006) <<< 7936 ||| 0x200001108002140000020602000840300810000000010044200309c41000040c04400a2201004000000800804140000000044010000000080040200000004000008011009061a0004a00c0000a0000000008802008040100050ca0000000288002400000082000001058024000140004050041200504000100000600048000402000003100200000016000000000020001010800010032182000020004301200000a93001309080040010000000508700000800208000200080022000230010204000002000000400004028000150008000000000480440a0000000000080080400040108004c060000000000408010280106401010400815020020180810800008080800021200b00c008002020040000004000802040200a0008800300000200000840a008a48000086a02008001001000000001000000460000500300100000040204020018010c000002801000000480200800400000a00880c0181490000228411000c82008004a00000000000400a0010008c01202000000206000004108008605040200004010200003040000c40087000048000010050102900108480000002000000082090000400244026010000240400000800100c0c00934060810020910060012080000942008100a00200108000408008001086c088120c106000680010000000001040010000110009000042408000001040401200000000020021100000000482090000418c0020800101001481300000000188100422c0000002802200003003008004900000200001044012106000010004000211a8202620218010ca420000011e0410108082000800812500008000a00000060028000020620404287c80000683000898124010003008001048081000002a0841000000000c288008402200050010108190a0004022104080244000000b80000001010000001001000200800050012001082848000002000420108001090120000201a00800501000120000000400000000084000000081008200000020040050c0110a260010000120200108202440201002c20010040018668000002101000010000000050202020800240098010010001046821020900004a0002100204001a00393d002009000000044c8080002048000600020100001200000000900010000000380900040000400080811000201200026810030904a10108000188000002202300800402644201100000004002104240100030400000400000200283140004400102208200a080080818000020100080400810000110041410000240402b080800302004030908141008010020102800000004080800040404c21000000020202000420580082000800000184800010240000224020040120000040090) <<< 16128 ||| (0x28410000000200003000101021000100000008c0020830008015001004442000000820200040009099441004060000300081981004a00800000404180090080100010124030100000240000088081001401000000004000000100000000001000000840043042400200001108100002040009100040000240000000820202000080801100000020200900001020000004000000080108e18222000020040200000000000000000001000400cb10020410c2240012000202260001400080000400004040000001042a000044208000804100000004020020000042a220100200010003120400251940400104001000000104048a089220000020119004800051078808000002024100000008000100040048088000280020000020200103101010000800100000800004000045210084068100010000018008020212080010000001182014000280000400acc0020000020c0204425900002804004100022240c0000838d00060000180040522c0020440000064408008003040004020000018100908010020000a031000002000100c000044820e0008108020c0082102058200080004010040045002000002080220000140600004880022010000001000001060012004000001004104200000884220100320220400a0400300802580120a0022910004580100000000aa0080000400042a000000900100981028018000001200040000001000400200002040000206000002040004004008800045002c410010040800d020000a80048000800004821002022008312020400a1002004002321007400044c0852c00a10420000081029e0000a40000000000131008030060c0840008210000080900000002002304000024020000000028090640c2c0c01008006000040022002004020880030000222401008006001028040001000140818004000000100000000822001041000000100440101800001000001000040000023002003080004000200880404000000402440801400000020000000410000008080001040a180450408b00448002022000001092400000090006000800480a0400000254980408202000040080000000000000004000000804800000010008004501061000c800000c1004201200088401001c000100080400904024081120140000030001210460800000200802000140020400810800050898000402c500094040800000808400120486021483080822810000020400406010080042101000121000002000402000800c08000889102040803508000189210814800000000040004000014480040000011000800000204000299012080164221011000102004100000308081804005002600605080810008084018002000005020080002200240010104050000800000002022c00000002002450048080300000040c080 <<< 7936 ||| 0x10440000204812000810408140212020000008000004000000013000000001443098600020000000040410428004000421000000001808000800020004158000264004400204200103080040a000208aa8c0001282000080802218180020081400001200020200200000000040000403004001200100224420100280010004002000000401002240020008012200200810044100005008318001000000400000410049308122100000208002008030910228000249000810014010080010240c01000002428ca208000000000404400000040000050008200410083402041408200080801000610001804005081c2011a0000000080800004802000000a0000080000000200400000008000000000141800500000200040004020200000030820808c40218400500002020400040180080000000002004040080000100400000000444010000408408000000001008000a0026000080100000000000c400028010000300000001580414490a0800416010000000100441001401c00600c000000004001000540024000000281510220000242001005000000440008300040002000006240702010221000000060000829840003000080a0000102a4481210400001a00002100c40804990401013000020008020002602000005200581082000400000000000080088134416844400824400000011000004000040004020100064902010020000041004000402040004514004000040110820088008004810800040240004010c00001000010000c8010012100408000210d5000800001808000000480820000010800060a0c0400100810620802000902430000000201100000a1141010000092801011c0820000884000010004100000800101100046010228000250010a000040020a052121000000400204004848600a200005180000000400102050119004020200400000000890088c800011000048c40b814402040082000408928801221020108010200000140040140340a2104808041010028a14000000008001021a802000040210000a0000020040000010002a0000000004001100140da18422830080028008110000000000200001806001080804041004800068400040008200808110080481010150000400001002180240006400000201a1004c801c04840040000000000200002080100100002105400120500480010030b01805000000400006201001000010000a076ac10004805810000003004308030005011012000000000080c90028084400000900404080005020010c008000488014802104000000060202100041000000204000010020000226200000000006000000a00624000405042040040024000002402008110a02c100010800608))),
((((0x1201a8289165d98221200a08222f2610810006486052317550494031302105200a47b28220402602441012422240541040a9202468004224a6000273066040190c811301121300858321003012203000c82b02ec380012004cc992008fa1b00c845088045018806201100863c0010200e42c430980030b24831f0d540108a819cac624110955c32400245218c13085a101180418010819914a4950054e8050071aa830a1aa080f00020a2890d18159c010c13810082220548704ce1b4011294a021048028901618088544411f0a0a401244092e64824e30c0414f012c480312b72106000a48a661209d96b1132871c6040025602f80c03280240c24706a9ce5a0144c0d18597480448a1e000a0e04400a10588818a0e4600e49d1001084140a19222a1a4280d80911560c02198308980086e4008007a12b1f5756228060cc2631004e1344cce4888884d63880e281890c282419798f8820582b905b9080c029900037d220020696b1500010418a4a0829b6914032573089e5a002301b1051e09a304882a1181a6006248488b9408800299410a5880842002121196800eeb106090202603000a0408cc0d8c1d00020182122108e1920a08a600a44f0a095d2811231081913140051d1a00bcbd14c54199e790182029dc400863816e0d81065224057015cd48456e0e2192408001948002929000300e0486ed98a9d008080cc0aa210208b01000002c568002118482c1800389807f810046a0022200209a2c102c <<< 4096 ||| 0x61381a269202067086226200047d000000220d2008081c0005000e192a04200007a32331502800042107336008104880040a98e17184008028438000002042ab4b8e29031a04404812018050150115800c1040a9019800208860c21581152081020a068218808b8000582818a00126200d26c09209608a20005a100522111020e25e8c8031c41804602001c28041080428a4080202d21820910026480082b880085008054a5440431200b20000880010010024800032506046190101011000000008c0812d0a00152103a00c206847c8220810c80000208a0110082a3d0093028212e0000b9ca18ac2211808a081a0a100540901080087400120a28008118e40d0c300c185291110cf0072406c012004e422540040405402091c00828300c0431908850082004061081a20040ca080cd08282430201a030088119320008500000020400400410c0002480000401480e022a0001c8124382f61098c20008019002a8121ca0102020040886080990800020140031951d14002000000000004509158800820820011444420204822d0030404a00001240000301430000c091202810338020041800864231410062cd41043842828086101023838020020004022040000010088a26065802430e40a1464203080100811802409245349b0038800008580809c820000033082408d0151001000c34812530384800003090308531c10) <<< 8192 ||| 0x401000082802101042549104040000800d40a2290066100208988021098064020040000820400088060a222800dc20039119a8300002c03040e080805808e001030021800001102a02101044d104800d44c20042012210c0021c086618001311660880402001005028e00404a140b020014042014104099818004a000008960d10808001618000600c0880d050098c50200811418921080c03100605014305962860108602200002080084800802004040062a80421310060400041a900008060a880241006280c28352a892009018400060000029040447209b0200300000204608c0c00400410040210018042471000004e20302392a030125613002000488000001091c02000010a0c040020400344841042b008861001888080484c02022104c002180a80c01030050312093040220c8b0000c4040008190a01a044201024041001060050024423020120c004042441002012016830c0c910832000820b280022403a840854802c6d8488000000a0200c9bb221920aa035c100f22c0388006400200002241fb000800041e204010988088013001002183004244028005192049093106a410f4020a00200400a0ca8180408820048810014084101051840201280006101080010004502820181020014824204202800000d000411302304284c61884001800210806021400094040932a1040180f00c230001414860009201001860820080222498000200660108024800c0980014c200006200620060812c010020204000024136c40000080c1030d4109019001008800001981000de10010203a4488013b0140224024226004002818ce24050c4005188101810008202a0100250900244188000304c029a4000190208000012908233100402500000188000000082002000accc0901ca021c1102040000060003d1d1409005040004442401022280012120c107c822410a8400080085a08409400180054c20005031000e400040100900005220407202307557212558a03a8403a310246864004830900200004008008002000500003814f01807249c4c20009032101811008220800c0080006003040088001284002c000000623402228402047cc00417a210bc0440000ca40102a82042042380022448a0000c4001180b700482410004041088042001162001488120400010280082261208600602008822112081510800c200003a448510000010802162358fa7300502406000c00e4101000a408261ca88501104800400a0004402161000106000000e44002100850000102005606003211000460cc08002010c028c602004000804088104a00e800080100024a100a010360c31148030006012428510a00004e0840a24080804050c002488320ca0082020036008002414000a8011004800a900281b00e00401120041060884021010180011006) <<< 16384 ||| ((0x401080094c010000001040000840002240302000302801021181a1060041407088000a2205300410002a20060b2060c000820081a00100b1060c0040000208614a2008109499600080a890e80240402991881a00c160800008000c42800440008048a40d0080ca20c00200002a810008830080010040009810804800c0022e1000413963220cc1010030020001200000080880000c80040c4a000120008a19068c0081382000008080680001000a039010401000238004e8000a1344400360008c1122e304104000030108040410b0000001904006222321130428251010000c488170800409081100c4022000000a18028108238000028020a009012318012028400511c2882406004264000600007001414002001006000101200cc2806004000080205820000021430000a802000300002004108201004c21010001402020011008800000d08041e84220500402a80000008210020841045280005a18840202200001080030008080114020080380820362000010000010040000658020000c482903400602080083441408240088210000c0198c04c16009100010c00a010009000240046400004080000002400258218000024100b284c00880000a43100109802802080208591621050004004150900160008830006600342852002201011160200808811a40004001120810b120850800a28008010024036004134c80528200a042400200a006424040800000a0012100c018010244004004000482 <<< 4096 ||| 0x440001200c02040080030820084044020800023500a44000800440840400041000024020001000800a0000000000a22000c018000006000000511400441000000012440920400142180002400b0120204010030000102000095822400810140300001409000a00c0080859806002000b200e80000080820a4008c0a0225031160809208040004000820000400100a8cc400040100120000200000000a0000012300031440008800a0158004002800003209210b000240004009220600020100080508130051808a120003210200110680a800382000200000400220002014202000c00402480006602240002000000006505000000480d000902005448082100380002100002002110208021585002000008730318040000c10048448402840080100d90032024c0a48010411800001800a0040802800200508260a500019002894400240192100001010062002004108220400c10028001220240000018000230b00000000482a0000800240610a04001a000004182000009200011025200000d242208008401009c0001504100068085040800070021000a02020003011480902805800020022008091031006900000100080414011600b9888408080040000020296080400a20001005801200000040c02400600039402204002280000200a800018000c08c10852000010210001008000000421000808102100440000000) <<< 7936 ||| 0x15c000200110c24404400000040000c8020010040010001080200821022d0098018900000003080180008004000085400040000045800010000420c40a12612002446100005008870100088041000006880021000b0a88066002013801840800602900042000109804000401002082011000010a00004259404009046063000140000800104085202120e008030000040021242000060004000a280800020050000005245001404902480122000001002a00044c20541c2000400809004d80d2109208202301c8080260030014011500081180000030001002a80220540a00000000588404051a02606000204001860003048200600048010000601003400000041063320202000100001201000000009000280803800210480400402800088000083200400000000000488238480002000280108100000400000005160a244720010018440000080020000d00120110004008084000480a0020300280000c08000210410900008002000000080408008c0080100000c00021400881000400600004000002510300000804000003020001400800009280000041000808122880001000982002000060002010002a0201064000016a04880008150a1001000080000000004200011a840000002400020000050000002e011010460800200400308800184401460a084090048021028000b89c40108004894211003000120000048000042065c0188008002400900042080000200100101000000a000001801420000240f416e440004800c010092040000618011000008000029000484002009024490000a90312050502a000800404811500840000800100040800008800000040001000200004008001a01000000330401000000e000000090400088000800a1800128047002100004b08106010100020008200404000000408400800007c0008884680902002820000406000000400012824015200420404001810004401400020e004005010205080010000042884100490100801000101148010020008482341308080c0800900400120104000012300000000801010201a804008024a009005300a3081004002020088040a400100004010110000100020112100000a404a0004000000002040000000850007000a00c000800020404001001012040a0020084008001030000800003608008220000042400940402000a40020001400204002000302200808803000081000028880000810820000010020020000800200002001a540102101440c140820000006050000087000004058288032100081e000405001014068100060802200020000000001000500000410001200800018800202518004042000418000a000040a0440040020009804320004810440004002)) <<< 32512 ||| ((0x80010062000402202001004000044d828000200022020040800000001410000000004008084220222086400249080201204802004120020448001420113010108091088040710100201120009280080080020080002013800490a4000601000804840010468810c084000040000800010010021060800108020000020022100000002006100000808000000088000002020400800a010040000200051440a0102241804202010001118160021608c400090810c0804004400c448000200014010082004400180044201100100200a0002001000000440010000900000000600008040000840400080a000001414082a99002020240022008008800400808018c24800088000080000108001440200c00601000100084040001611000a000826084020410000000c0800000000080882011008602124c0442102aa888010c20400024400000004808060091000008224101800000220000020b04040850300080001c08000825000000c200100000400040002004900802000d000224006400082808008320041c000020002090084500088000810010b0202002442000c000082910120800098140080000821010068004840008080204c0000005210140001010100004100000084208000400084d021000890100002008400300e0052810400000812020000000000030242003210201420000404802128000502808c204022a0000000408000900801010012600000200280000006400000084802214000000000098209020013100020004000904802620048000204800000020200000c0004304280210041050008808020481101009014011000a0000000104000800081803000008000009002200000040206402009000000028200100000201008080000470e0000020d00a010830400400108000802a0000028000083c1000042402210000080000001700040001001200050084702c858008040050001040002210200180088080000c000048000100040c0000000400049800000800022400001401446800400208240005009012840c42180010002009000700080200010000000840020030524006802000343b04050808000098040018100080010810888000000400200000000104044202000304080124020205200112620a00400004000010040201000002000880000420206406000204a0802001808a4000c080020008062008020040000000282243010050100110808800000800004a00004c1040180c005000a0080000004400400148000061000040004080008000680602115420000040000380000020002400802000800400000608510080100010801160024000000802000400a2800081000000c0000066000780020020c0a004000000200210040000002000040108000002000002608041110006180280c1080003200100 <<< 8192 ||| 0xc000008000920010000000040432010200000000402000004200088425080201040910280004281014400000200901a02014028108024180000000800000000c08000000100008400401040272090020090000400018008000090400011080000022104020202000000000000000001420400408000013000004020020048012040000c40401a9a6000a002580050000002c00080180c0400003084020100a00080030008200000300208100000006200080200000010030000500400401010004002800c0200000040021800416810000008044020101212214308040009050020860c061002500680810108180008000003080400000200820000000008222800420800d02841a230092004042200240101504000080080000000000880008400304006100003000080000080044118421000c040010208000000104000820000021020800200090002000000000100500040060010240a21800081000080020894001000140080000888016013004081102002001410001040002003808000204000040a00010050013008440480621042143450019c00101800019040800083008040000801008000a008008000010144000000041800400602210140106401201900080d00112040002000000000004024000000402c000402050030322000000401402a500000000850000880284000824401000001090020040001000180000000000220606400080000024101000120004101000400a0080010011810821104010001300000200c04204000030082020008a400240800a00008408400010000040000458b00009c09030000020c1000200a0c000007c20004082000004008c0000400022004692110000a000100001100090408402c02740400080120510644018010610003082800404022022d0004400000040022100000500441000400001002000080220801a010084820044c00808009800043089302041524000c000240010850020000081188000400820005004001060002800820a0000002014800800001c0900100405c40480800081400002008102011105484400130000200405808200442844128001a000002004800000740000508002800000000404020040890080518428081000060a0000802800440402010c3429580100002000800000801000000220002009000003200008310d00004000424640000100008400200010000000002800410040090300910801041822200010100022400000201000020202300120b860051db002d0800000000c0308282a200d0300a000000100092080000000000000408521340000050c000400022040004a0240042000800400c04047000020034020a500200040000d0048a180049040010000008260080700000580000104001808180c00100400040400291010a005481001114101) <<< 16128 ||| (0x11304006250000c1900402200000000100044100180404004110010804000082000200100280401000002880110040000000000482000540480000800050081007006c40004400c00040000004004001000000400d10000300200100000905440004820000000032110080001101024000204040101000002042010008004824805400000000448b14004060c8d0023001000c4000100000080184480040800894804308008944020420900100008010000082030080000100404c00000000204020008010800000000160000800500120000c2002000408040a0804000400104010080010404000000404080004000002000000504000850045080020000400001054100940108400002220100200c000000002400008401042100c00080000028102310028080048804028001004000100008200120060000080203001045008800215000c00008020000208100803040200480080100083000090803008242000400404410600140010480000002000810102000400000000040001800840201400444041a08068200020110288220d203001100621a008c40080000088004000008820c80400049001400010200441000000800004401000004000a02204408004001000c010040800020001001408008400880a000001048004000624000900400850840010400000008e00000000000008081421000200204020000000c400004000838400101401080000300d00400080000000060100030092820000200400020501180280240004024904100001200c00010e03000400c28450000c4c8a00210218000a000300084e8008000000020040000866442000800120401012300020089a00020000000200050042c04000040045000400044000002c0b0100001001414100040800000124d4082100006008201000420090801200100004000100000d028080c00008200080002008080800004401042081c20000000004c0800164000600802008803481104400000000c00024220480040008108011090200804000a000080820400182010000001104000001700400000102062000c00208120421019081800040480001004000001800001c20014300141020100000200020002008208400000012020008230020200061000000e8f5008000408a0002280018040000c00c02400000800c00400100100022801088000002308008050081000240180010800020000000582000050000100000040001000044100400000000010008000ac4003111000002000001220000300800021040011010204000811400000000001000210808200007000910200000c0000c010802088200a4008404000080000518208000000120b120428200001005000003000005084404210048040300200844083004019483e82080447801000020000a68001901003 <<< 7936 ||| 0x84005000810000082060a5001a028002282800002100040004040122006400000004090440000001800a091402116240000200004a0050a20010601208c0040448000021014000c08010008040000020001140800090110108000102084424628060008010008480920013802001100020080a04c02908004a440c2000005000004000004085000328842000000808412001103000020000012480100004862110401402000048a580100008060d010840004080008212002000040004480000082810000021400004044000100018002000009000043090f021010000d20200000800030010020010009408200000001008a08011220040231140000010c050000403240402210005032964800000182000c0a180c08860404004822600080800000918000240800044150810b0001104000700040002200a01151000240422008200801001042000000222014040831108402000000002e4300000002a0014028200014080000000000000010820000a4000010900000040460241011800020008040014004801800002060200014040401a000008014000020000203203500500000a0001503000a830084080204001001b00102094280a2050000044080400202001101008120004014040020100340088208105001000000804000011014188000164000005488a0c019a10004000000000028a0010094a400004000048004800c1020008008400000045020000000a00011300840010400000301000030081200000441a81008000a4420040000c0228045a00401200a84200062004000000041000080004000810601018010444044014035604100401008000484400000005088004001a000810400010401002202230002200320000800011600080708100080000000145000840800001008220301012050100109020841115000040001a80000000180000800000c9004002011000000100000800441000030c00000204010020d08408a800008229100800800004880002840000800a002000406081820a00400001c048106101100400000022010000406010500000282218800440800800402020030410a180512088800000c01028980442412001000840c0003000a205100140000004300060400201404002044000880242004000101808800060004802910400004200cc018a0400484001008800000048a0012000014042224010880004000014000a110009b08000010a4110400082008000002410404000400000000000000040000002000183208480000000800400800010400090080100002000090430280041080400011000104400600000000004028031c08000004049190000d8024010105080000200080080000410001480240040100))),
(((0xc0621cf1a089660d2a84a1390002d818b9630d22ca0a8e890e11ca4280a06828d519824701b0a04789b002321097c0ca28002000a6a4ea548413410f498824815004a06a102462f130b158390385209c61902b9300608d03a11062e410588841014f701221023a10027240005280452228000089f604dafd0780080408417606a52106607009085f128a2102a3a00209aa8844064957c1228947967522c007618650405e0cd30a120d634a1142220e3163080530e2164e85018100d40014089545a5401010968086081725becc01a082d8c225446a8900010258001414a27c080929181d127018a0242620c000928a164a078430c5030815370008d82880426820bd1f102002004792021e990920b1a203122a30114081ca90c788020803b6003000a21485a24805222299c630c32b10988d17210a0409008208540192c22c81c0446000010a92148520ca478100a08a37a82e00220111288023026b9023d1023354b69603cca2c043430068049208436f478a1c50643264200e28b0410803c010060431420289650411a210705004010c0145b262515a000908a3200040011209118807249420212801402104a056018910293848421c08c6032491221960093034427906004103845001400882a00a00822272ec900800b860121247a328808201402121458c02002c000002c23094420a2a014100420181126123eaa2492324098b35007838484230ea2323341c0410c221845a0784a040c811624e470222ab28782a0984908668918a0a0ad33140201208492583bc500af102aac087100c536540010a1191a92038005c8e180240b0146210c0511b0842000043a8102090800b424101220b20bb06028f02ec4a0145190a1a8d0232a82848004b0000c10a01114000ac18230942010c504462108f10602000820000c2578250880185822930390800a00040020520060000180a099550811900435008410180920109000900030310308c022018c00be192c00c080c52400505c1004d09425008436b880009b8005000006481005044022150002180426b1000430b90800c80a50009800001028898000190010814aa20110a10800c1025688302202105008164c0406022880080060100963a90009200002a0000400c00d8c004850411834018007200200a60200100822836a2c04401020804130222840450d010ef3008e4004130108001e0294404080008048101029400031289800900e410404180010a1c4f6186102d0050200820800a25c4110004c7a13109120017805010000a00c600208000008b14404008b9020828804418350000885000210800004a04880410312240c0208089a2003440888201202aa2c00244380a08054490898210002008108380070228414408028199192809600802a840000922881589130a848148a89520008300 <<< 8192 ||| 0x6a23c421080a000a4004002400100841b004032004104802040ab0500e4000213042140300409c20800040aa0301092400e85022404282cc504084538100080910a80a31098ca04128001c098c020218c5003001208420080056040a4034010ba84250e82c008208e00184882001020080110106840050026e4220904412001200020e1905040802b6001221001080032b2101220027000001000002600284000a2601c8081a0001a104002500002101c10500b2060000909048601145022a01000000020014401008020422820400010188b04000080038d81440084de08201c004c904400a0460012044840004200921b1422880081208019001110382248419210842200850041018e0a8210d10800101090104044080108c68282448120c010000842800080801002884250000003290c200024580cb233208406010820024914882104020a42100004480040000119030f1100201034805788101690c1fc8001001858210822800c90c1200088f89400404b0080618852840304220cc000da2d0a0002b822ca40004006202aa1000140080608244c000809040c082430169140a80c08812380cb0c984826021e0002111cc840c6c10a448000004501a0001248202e16202001111108a184110000121303022a82080428224814a013a01412682210a0008203b000401810182103800488000270830b104a000004190e0210a204282c0e18220001182120014102a00603c846008202100206608632108240821041510280900820109500102020124631000882000410b028800281700c0680403090051e0801230840010206001004c000714a0828f260412080020e9c200000220020140a1800ae58c9e0a524026000000820408e2180c00042a1883000040308e0c200ad0280114220304080001200c80024480810080d0404ca801040022140940d10a899408704800020011208303c6661400000080001a4a4210288244008120400101c116d0204108001816082018000400c08a000100804e40a103614a4d0040000801088936c003840342a01020008081010140092aa000cc12a0068028d40d21000200415a25945900032c000040040088000000042028484243400684030842240400904080220044400c024a00005028102440042c8080312d08900241004080200608081400a80a12c04c0a02120200008c00230400323a01f00a02301012407c008ac40a0980420004401d00a0700800a08222080000078700f840002e04ac02148840120203c03400060001045320c07200000c2005282403118b502a000240a8402c0000004d8010882002411801e80041048028840142020102305b818089043c030e000c1042409020008608004241134005008715641028001104000a3810c0022c0480801a20122e200112ce08c5c0098021a3) <<< 16384 ||| ((0x4281200000d0000408018824411b46200b010094c8c1104098b08090118042a2e102004020115c092010a02882000010002228118882c1283110010680041880010a000b066920090718e10329054200006801100042200200010002122380201c0000a700220081901078040061008c002043000a84300801480011200000000003001980001b040610482780000408420140488002280480a804220009842001a13002027064900084000000060330200d003f80873802002180082001241000021a500002e485010810402000000900008007e05000100001500c08a400080000b403001422019509645c800022060320002308008240000804010700033004002280384324080086400000514384000c0000d82100881d81009000c200200806b01c8220100040820329184004a005000000000321a248002114031000210b8f29062c02038204000422051200010010809612120448080200223dc2020841a2004105003021260418020020680650214208280c000000400021820040004000000204400201836122000141800c301008000a0340258208e800200024000840800040110003311a0a84819100810384040b824200240000040882002031103808302089025083040404081191120022100245001840244901005280c0800b2010040045020201a040808000008228002030004104408011220200400200481080080354272e042a44801041000004044680790540000002009400800200 <<< 4096 ||| 0x4a030188020200408400000128900e041018000440a100000192013c00a0149008540800000502009c00400518800020184a460640a276000219020300708281450840c0e4a0000100844640981000008840001468428b824200081008002004001008042822000000841e010060d0800248800000810003226000210000140001420820320880884900013822850000212156010000004002402410100002140100441889028381902c104650000100008c80205004a00284000002102202400a008002801018012a302050c4848400100408006500220b30452200012804481004000002450001801000608604202032224110000220001031083ccd40008022000064200e24244402924008642010800a800028400084040c56e001240200508000204040a0124104900040000980802000424422000821020000408484818048442803e800240b08220010100022020206211010800811110014008260120085001080908401a8021031002020180120201140000101444001200c0000000002041101810002441012888000800104824000a100400000204c21420108a00908080810800a0002396001802800820004200200800801002049012280008000032440a0081402290060a408484204800800002412004001510331218b04002008210e200800180020001002405110014a284001240080410001232994080) <<< 7936 ||| 0x31620910821205050500080a9410901100141808120093000005000000028400121020c080110a0186100b522082320012041000c11800d08000010440801046211d00060880a205000000200020b008c40802a1a00008040000212c0080a28200400084000012201000204000840107408000020208000000040020901028000000000110d01e018000860000008018a0000f884040001001060808020806d1002000002400400000000000100000182023888108100008201400010410402004040a13004048000049400008004845000090300400008a814400060000080450000102008802415000001002040a2200e20410001208000001202904000580000000100400a800008a100400c06048204010820204400400160400000090801000000e80040501044600c01005800418410402c002001026030420020288a0040000141180022ca1041000448019304000200020100011000000004000018200c00004100048440c2920000000002a080002008002060000120420000000020480220228200900c840020800400008008000c000020000800004040040240006008080448124000000260b0204400002001800008000022000100800002020000000c81421400200c0880900428000860801010002020484480100400101002210000c000800000000000305c002000000400020c04800014100080c82220080128040004808710001000400401400000004400400061000040408000016624080000228000024300100a400801000000400001004682800030204200090000100080100882000090850210000000840010008034040108c19200808800c300180a400840001000100840c0000202000000610200020000010c1010800098800018000020010000000116000008000010000008208860884c0130c1000440214001088988800800020100000000081010000090200000401040000040880410082008008040100201080000180000400810800100000810402400005008048400004100280084062000804000420001020002000000000800a00401040600a007000000200408a0404c0801006060010404000881820444108200001004000800000200040020001010001030001087000008000108004140820300200000002041a81004080400006220200020c450000820d0400000004084000840200011026124400d1002a1500004000001048008014004a0415040488100004a4c00110420000214840a00000140c000624c8182220000000000422010141014000000584210800401200201010021090080900000804000000100440001000000002d00900000020d080004008080d05820402030001009010003200000080023)) <<< 32768 ||| (((0x1022110000004000506000080000000013000003400000240020080270030000004000942204104402106800c00200115200000010220000c80000000000000560001030a00280480080202000000002000000040001810008000000400022010010240000001100000a010800b01405208000d0088000024080118040400240002a000820a0374018030101002180020004829800000050408014001100000004d6000044250208852060200002000008000011000120000020002300060000000008600000c00808080441820880000000005c498009021000c60010b0e08c000000028310000e0000080010210204000820100005080200404a1b1080245008000040000182000a000002100004400800a0058809000044200004100012000001021181000400001488a180a2000800600200000084480008000800740000400188010008000b10000401000010000810000000002100000001000080080800800b100216453000000040401022000484000080024840000820010c4040810000288000a4920428000910000084000000480000400000828001400001044045884014000000414049c00100000000090008000002010001800801062000000401052080200001900040140000150210180204200220680040400614022000001081080000008000092006008080200002041001012518202000e2808100001000481041400401410003800002001000402c002000200004048080000120 <<< 4096 ||| 0xc000000040004c90020000401000a0814c0015000e0000200010036001029109c00210018002000008506004020000084a000000000000000003040000202020440001519488410200204000082000002c80083000128002100c00416090200000202000204000002008804000010000101000111120001200021080049020280061080012468a000004060408600220080500058000100208800000820a00000000101088ba0080000000100220a20040000400202180818c8020818180008c088c00100000228090000404a009482000800030080302200020dc240110210200000600010800401500a10228205000208082800004141000000818001486001000b040480c00800040588000800000200000220002078000001291400101000000c048708000000100004048000300820000000013040880a00000080240800408508001008013004011010202014200080048000802300100001500000022490a004008088400010008200053010000890000004481910210200300010002008a004400404110800010050800000008242080800000000c100000010c820000001008102600020000800002819830184c000000042000020900020210000000000204800100010002108084101682040100000180c00000440060ca80001800002080400000000033840020c0004001100000000002002808a08805400008) <<< 8192 ||| 0x8032400080004210008108040208600062200011070400008040000000000808000000020042500000a2408c000400200800042008422084309000080004000000000226400020020000001003a000006020400840002880202000000112082800020040004010000a000280048019203008094440000101240400000484000001000030404404c20034000000080010050420400062201002006004100602004020000850acc030044a2060020001800058010a294008200a200012000408000002104404a00208000024a000000a240008204004014400080018108000000501000883000400414008000092008481904013238005000900020801208090110100400802001001000001208c42804020040000020000868480300200000000000100429020a000100c80020908a01000020830083001204502000400200030000000002015d004000208080802540100004020009080004028021320084000000082300080401050422010404020200480000000003201000000440120000004448120040010040404c0084000008000010001800102c8045400000008082880000002840006000000040024d0080000000e01018400000000802005020b400a00c010a0000802109c0a0c00401082800010440010020000008001010000148102000004020c00004288040000000000108024000020040481a00024004001800014048008030080020082080800808840481000010006080410002000480004280c4240040202980090003020000840144a80100100002001000000003200208800002100200141000000082c0800060000002001280020140000043008000100808001400010000048000020240801008010000012400000400202100082401040104200000000845804900000801100210402004c1000020023000092030001844000200404008008800000000800c80010040e008022280000600001020020100020000804a0008002080390008080120540008800010200002012803014190000000800000204000920300003402082102302000000000002008000040004000404802011100000010a00002020144820200420000052010000030100054204220100e00000008000000060804400000000000d0005620840000400034008008020040000009000041000004006040404411000400803c402040000130004000040081041064123c04000400608000c040100a12808280000082024001006c50000180100406800003880109200004200820005002202010094881109980004000002204003010000800002000000000029000060000440010110200000110000008800000000240080510004012000008000022081881000e080000004000000400208100001080800004004080030e0002201000004800800000) <<< 16128 ||| (0xa001298000c00000402000040903028820000c000081000490000000003300600005010000002000140a802022808024c01102100880000020000d001200100a00900100220200000100800100010002220000040002210008000082413000215400000202890000c40012800004000cc211000600002800000004101440000040080100a00000000000a0040100400180100200140001000084021480821003020200a40000012c1000080024a001002400010000060404080000806001410000100001a0000410011000900404001804a00000000090002180200884088080046000840080100003004a5084008016a012804080010400040040000008002000000240060048000400000002408020810001002000c0002010014020004464010401000e132002240282120040226040020008014002112000084004406221420000800842043024100900204020148000240024000c220480080a44001411050704002010001002000002001440020200200002010444c200000000000403002086000400037000000202000000802000802080800002020805049400000014215240020402520300060124040880060c219000002000004026a00000000800001008002124206012004004c400000101008811000000044000400800008054000802082048010009020011041600002100410200408480200002000401000020821a0000008900000c024802000001804018004000c902000042004081021000100000000080114008080000a980002008210542005450123420400100a0000000020800000040b0184000009010040061c0010e240910032000860c120000000000000040000040040084000410248400100212444040000000001120001006800c0000000180101084420000801450001242802a80022000000442804a10c080c002e0300004804000000c0040020000010001400208002080501824000040801000002110c010020100800281003883000082980800100800000240220040282080410022001200001000005008204000000800000008100000100200202000c10a000020008828000200080000200000012088402000010004000822080008d001000020400000480044a0000900040000a0c00002082010008200000185100410000010010100004c012040320400004000000400004429000100000010100120010008404c8000708004061000040800880000018a4140000400000d00000485000080010000000060400001080120400020a8100a1000040001000012230aaa0080200000008002000c202a000112902400502090100504001040010000c80000102041c20c001600880000045001280000a000001201c0001000400300808000000400000012400000005001000000800000000006804000008 <<< 7936 ||| 0x1040000002480100220000104800040804024000804c0000b280080000128040000d4004000002840008008400190801008000401010800308400210400100008000a00000842000001083041500000000100008442d01220003900004801041084084200200007001440928001430a000132000000004c4208000000204a9020400180100040200800400400080010220003008448800540006000200c02030080030008010908602004029010000002400000200200424811c0020024821109200c126000c001002401100008220210080082008a000800000084089c008a002844008404008080282030000808000804005000404040400000000001040010002096080c0000080902006031122808208102000100100902000300058310001400410210081000022110020470060000114000000500040806840088100701008000002240000021016088020002000001080d301020848100c91f0000080200820008202320400c002024414b0080001000800000820940800009000000810c81240010000000a060d5810002000208b0005006100040000100200400000200010080100002081020241440008001800a700000112410020008000420002028080000600a401610100501000008091481000004808000000049080040800800200242000a400002000000000010008980832204004048000000012105000213200001208150080203050210009900008012882080a0000000009000000000001501100860001600070004080000880805000100010000082000101100000092882002429102c10804100000004600000008400040001a802001400000028040c08020010c0400000040001008500000100c0000001c2084200000400000000023008002000280020000208044010400010080500021000800c0023000000920000800044000001000c00300400030000100024a00288000260200900200200242041002240040080060208040008004006000000000002123000200004001504200020b4b1410a0000201040098005020100080180050000050884000000008800000238000c4028200000000080020203000a00000002200000288412040000082900c20000010062018840023200020120008020000028000a03a180040228000400202008100109044001c0111000200000a0042080c8820d4002402000040020800088008040408080000c400010008000000000000001040010002430000084800000000880440000040001285041402801010040098400006018040102201092400b00414900010041080062030880a0a09881c220080044208000200082010400000000200802000000014100000300612081140040000408004))),
((((0x334e2222656061293039863bfc8500033e714b019874a2aa724317807e35aa922af08049e3e143e3683adb9ada18162e02400bb001d122109e0464030d04a835a0b6aa3294030a60300661128a0022b06407a01021261268973d0c26c369a1a7724ca0994358603b8034e45ae53b2410300481563006012000b429918b80013c22558610080512d090150202002f0485026285270012441829cae32d1023218414d44732080b0b9820418280441063740afc401000970e97093282505cb000284da6c881020087ba624446011672ea40023401b42519d0286234880610c401244c68000735429cf22310e828170400bb163c48f2043920005522862217630814b09269a82a1230110110ae2f2060ac968407048006104c4234052360f62096405314023026b42605882cd7022b0167441a00a140de08c064c0e4bd54542009920320801b4e0016113a32474a0764c0660057401022000c60250c0064b8ede0b038aa28138b20680e201084a43c00c000013e72373c08600a6091054121640a0612c4218a208060b01805b7aadf1a00400881041168808330089c2114201110410e1601922431e42360602c1098024eaa14336938341a4054938c83c0492008216306a0308b5795061065801c40a0222800440547285128b09150403a452ba0b140ab40427930043665320c7e05b14c871631024a001302305a82a901400100880a1064a01d1a991a11b14694c6000402a2022212c808b01ad194ac000805a82 <<< 4096 ||| 0x30e044820298192521440e831b0016a12008461b128468884390038011540dc240025a00a52302b108209600928100228228c4340c09a247881028e416ea312040d1a0902661848305611b7890130501b2f1e01030431c06b1302f845858102622839c1c0844340e81631a02580a82219302681bca063a8011318b970812a88781a0611b00200003008180102002804200444280399ea10082ea8403071900a1160329e11980a1c84822580a841e8f8033908424403c200080281430844a22811723b003007480060aa0228080a2a81ec0c492237808002c05c048900322180c88014441900104390942027140e84a8903c8029a643e244a00c11012a516280801153036205080c000ec0205010002019100aa03012020008420129410a006000001388564900350600283112000000ac5080cc20cb0041001a00014308541301a0c1010213220c18120020888620005100082a1142a910215a23207339210838046089016028c14a122040941100c68001b10a4320e0224d42518040e8c08520001890120640c812603828000004020494a40a08992280a21084818469450121022200b8a0f9504185560001020c890232432010e924803005070ad0001c08b629810941028854004510102a101a219a24100026e1c1082543302480da4600b0110640a4061adf0616008100ca610c029a01010082a361879417c02c125ca00) <<< 8192 ||| 0x40a53a28100200cb222002230016201c80190104d489183502000804401a9a0f010000040000840101205c80420000312084049c011002803f031100100004b850859001001002d1015842a8c01a8536014090201010890060805580026880cc13083020029e800d800612286e100c1048103018c8487686029980200c640980239200228250823c088004440ce044611032c808002430016808004204384248b70ca9008080030001c122041010c0004061e939019d8c81109062a04a6a60401018202ab020901800034208040a71824a11f00c148140000962004884181a022210209002942898098008060200824048084468495ea48485908400801240000838420200160a00a35120e5900602030020a440e0001c2d000ae10902044003030102002c05900440048420445088882020014b0c12028412001820c08213840712980092512745a01602001121000400232220424148804002a4021481024908282011301000200639080441600081184b04420004220010032e000022002080d281011b518a010b000012304c26212005a2404a2000010282300a48932ea6100000800a0504088a85020440ef0a89164201805920120224001a14828849000899c4e0200cf41dd04800a5980040870092c0a21f2882060040011c4202a08011004260808200021e1438440672800009210c0a00a51600484f120120127a1003488028a002804186700a80a012174450401002911ac0610800c4200140800c00812880020000110b01142810410040002e02a0600a33201a0502ae31e81d03000b440114010040280452100400808006008040400020188120005000c038043004008c0000404074840aa5808148e0c1980a3280c0c07240131802049020480307d8005a0a800034000a00d80100018201040208c900832a4a6ea0e0901a1022519324400108ba00205900020004600888010203210000092806880258002400889480144ab0701483110c0420ac01003001030408280404110908a2410890011b01b184025008290a40a00040020006203280c0a000102092ec051850109072248832000041400111a90100042420082011011002a228a503040048430a181000b04004200800084242012314232020408220ccc0015581678004402820408010890200048a2238013020019080280082000b1080488024260601990810008000c60c1b18196100210420008448400802c410280063a01210004130a300315108f0260008101065a0022041211110228821080c908a100001658028000610408003a80000401010000100009004110183210080cc0ab9000d0c100000024882082e230008000154224080201001b8204430040410202400140200506402200c00468c01118009021010010940880280a200181a00070002401847ae400609) <<< 16384 ||| ((0x830c9010b0000d00408c82604420020018820a060a14802029208044a418200b00287068880892808390c030808130ca86148a4801001908097251080950620052202088002800640000010a08084044400000b11007e18000e0248c7418809000500210710e009028001200002283258000002d001000010280203a084a00080080400001900040100142683894cb0802900000004ea101d84250428400a0e01208a4248103132cd2062c00c804806d0109800808304082004402420900040d01a00438b808002080108080326082a4030000010004018e4400c000a20824c29422840211d057882002a52088020220131440440a902142006b2062100208312800620408600230608080208022018034402810fc0409228a884620800c88484040410200b01125800811004113878504210000ad15828000007015e2411000112401180204000840016108060098409020202100140104620002010080901008000000238088800230040b0210000560d44408c8b30124c0022080100101c000008228058804044120010140024004c0e0111808083132814000050400400002c1424034908448e100000180082064010000100c2231481130900c40100040108008001100400414002a222603002003c0cc42160a832002004041a900092400620404414a0461101001202006c00b80086028000084800253408021042210000086700a0110d401822008006621100a0808020006208408000a00104800 <<< 4096 ||| 0xa01008861408a0000421020403080530184000030186242718040000c812c00008000008000511006400048044040c251242801151024000060010200000043448a30684910805a1222000800000c500200c000a8289030c80c8000004202010014440000504070220c2200002a6c400600020e81c0120020010000008000202014000110390424001e00040000e003800040e1208202840019100020501209b1000182040a0982a0528000000b0000000001640005804a000888819410081400208120005102381024800008c8800990c4410000000100008004102023200b98104090a4312000100400010432888851852546800000000200200020000c042020c00000000080422440a2000716100020080004094802a0904000814001607880005009000290217008a8048c0040150008012024082a8000d2aa10402002014000008000500c0231000248300a408040022010008020023200462061c0008030810032002c010010843008211008400020181204042040c227009008000900a00000040842002800a39008000011a00001220010220208000011080000002070002c00c2c8081000800a00008800098602021140000000000c40600130c37000400000000442024a0080002a0482300450006000010000300080060d0785000880002071002220080a000c0202220048424200202040885cb1080017203) <<< 7936 ||| 0xa002210800021241203002b0010100008140031c02084000a05a0020080a0401005402c45000014002210900060080001003800002002000c100009004800102100100090aa01524122a00000000000600000d00008402001080281803088c00000c08011400440020000c013420180844050008002888280184c80140486080025280026688801000111220808a2ca480801c214002010410110000000bc8100008018080008a209000001900008000200388028000000329462200200000800000040c40000808201502000000084884808003002100005102040284001008028020200108000080001000812086011200068014e1e090001080188c5a02480c680001000082080000c024441200042020404241101001810208001880600402010000118100200014100040001040045010468088280400c085009000a100410b01000002006111001601012020080001405011000010301802f000042011000a02800102150008100100020c17040431000088004100002044000d020908008808080a080480000200200004420242002422408210000814000044e4240002401000040308100080044200008028001824202802080440080418e40200221302801000100000a83000201c000008280000a42400200008900228c2a1488490004121800010200424001000122000000140000480030008200a40000c00080508082100020020c104081202a004024489082c050c00c10404c0800200800012804202040101420320040100023005900840080660b2184000003011531c00080820012200c00c10401040100010000a0404a00000000b82016100024814c020001000024003028200080a18084018cc1204101108c00801001000b281d20220081308000420200301010040040858200008001200440ca010185800800184140024101860d0000209a004d90204000800000000c140182000401002000e0d00000401000c808080020200000000021080904204209920420200024220019020000002921014012048000810401108400008084004009030001204000043000000200000000804000880301000020000880052400622100000010c06a08840018802800241020803002000000204000001b20100004a0201001010040840200028004188348c20000a0010020401081320124802000048028000006808400000420109108800000002212010100002020800060424008821100064040004080480018024200508011c0420204400900080840000000b0000000000280401081000808d8804400810400000d1c2000460040118040000000204c700c2240004020802210008884000190101002210204805090000102040021040010808046)) <<< 32512 ||| (((0x80c080000413004111400002002000002a00280480200002800181a0220388000100b00010004100248000c8050802141000001020200000420010200020000480004012200842040a004080042006030400000204144008800018c088020000808010020010000000000801820800001062000012642e004308220828148044002082000a0000800000404200110018400310800040000001100000010008c8020000004000000c4008000800010428000060021106824802b40015002000a10041002080480204020d61048001465c80040400203200000641200802004000000a0000240d800000040062000200008304000000000102801001180043000624290610400180190300a4100001180930200418001080000800004104008080000102040010000300228419230148a02400080808050000110004600004010c00004400410000009122480098401081030007110640000140240020c810010000200010488020808116386020685000000400001408442500000ca31835280102000048330008400900003406200480704000084000090000000031420000040aa0000100000000208cc00008200422000062040000000016520102000000040508102800008110004220a0880002c00000000024000000004000000000030010a00800002001004a0020010100418800010401005044006100800300012080182048000740002040246004010040c10010016a08040102142000040002800 <<< 4096 ||| 0x280c20006000400c00400004800002000000219040100020440010001040100210000000042108800000004c05010400046200082214000000142000201c00004000800409220800090062601840101808400008004040040d02120820106103100200a04004100b0002040000200000028414000800c0405504109000000400611020400404000043080000001404002600040180004304001ca0204044120002040010a010502285580004004a002000a0000042020001052000000040a20000011422800c1088a020c00400000810444404182200808000000e0600018e28020010100000040480a00008051680000440400980000052b4000040000200006c848040402200610000400048c40040000001042002040014491101220082100200100940424000300260004119090000120100040c0000020420009402c80800000044100015000141000b42002a008006400001210004901120082000000000004801923148000804c000006490200008a0401000c00218082800c0008d1000082000050080cd000400040000105021210000280000180022a040c045002026c008006000a1001004010000900000008022808500800020188000001000000088410218410502000202005000104000800401010000011001000100010940004000024040002000030080000002184000400800803013824402242004888) <<< 7936 ||| 0x2100028000004008640081000000c008410001001200901420004874030220819381840001008080808c0082001000c00802a00000210304010b2008000024150908014018001810008080039200002800220003006381002090004000208902080100621000800130002400104220800100400e0000300c80208200009002000088080a001000000040000080072118002024000044000000000010020800248012000000000054000000002228002004204050088280890d000004208108000020100000880000012c080008100004022800030083200810020005448002804800100100204020010208840911004048080a1100a4800034a000018400004040400802050004441020004401000200600030060444082800000103200048490001002000002200140010000002200800400c12800040200c008a010420c8001004804400105402200000d08040004025401040a04080020b48200220800000201080082502020aa0010100005904900a00000002020240008420000006200090200800000b041080910080300000008100002020091050020000400040000012018000009008020000400001400200002800240000120415102600001440208500804002181441405004214084011190c280250a0100240084010000000002000000138031009082062044400020410068000003043480480008008000009600100100409000000102009011040000100200600000000000002200100009011002800180810408c4000700100012001700400004400000060a8020800440180010a00608400000410048021444024402240002080a0000008006060000c0031018801000012801041011020c0600008008000005a82810020018400000000160862000044110810200005a0010021000010048000410010004000001008002010064600a0242040200000200026000022818014000310080500020480480020400000002522000c102200048010a000840008100898200209201c000400000010000180000402000001848011100810008500888200001200101a8054040200084000100000001300210008480400001020800002400000000088c8012000300403041c2008048108042000084004000008008801020900000020425000a094000006980008105020002288210480001000000000000404005400600050104040100010000080080480004010040001000800002130108004005002028280000800000098441100422000002008a200020208100c42001018801000c840000400a0810004040100088000200002a0000028040008040104002280100008000010080005002220202010202000000800910000008000102010080201020) <<< 16128 ||| (0x80000088010400c000300c8c0041420004130012050101000000000000008000210000805001020022000000c010a481300002004140200000c2020000200000008008418008420001a508060200000811cee80c0080008904018008080000208a0010028049c000808000004028420008404000284400800300a0600008000000000040988020002100001240a010018a090300282a000344000210030044008000001a840320000000012004930400a0000000040000000220008006000000ac0840a06485003c0488129002088400a092205480900801a04010002010d23000804004300080004080080026072000408100005000010428820080000800040000080200004004076011080204100201116000400000880018080400000010c4800484080106003001c00000000108800a2000004000080500000003200000040240020009040000000000001018840a018000004a040000004000109000800209000000000c8404028004120100801128a80114080210012c124d4110000004040000000000400810405820000000001010040104440100008204041100400000802000001800001102840420010008006000101000a08301010010481902100200540c40000022001009302058082006010000046100a08490800100800a2100200000002401c8228000000a04006984130100004000c400004981280020042218008400a0200800054028000400004040000093800000404890000408840608000400000086000231000044200180090104000000008200000090400408001080c010202000200020080250402010000200041c0000090440800800008200145001041a0a12401122041001008020000202080080004a0290a0000002404200212801040001049800000000100800000201800052011006048402c040008320400a00400090800018802000080000573082d00002000400000008042282006000b42705402140600000409201080000000001800d20001004040040080108103000004800000080408000061000288082400300440800020189040b001000220000000481000010420204c0320005480082081001204004200c100024001021029c2100040800048000000000020800320820000d0000007000000000000000000001004001024006200009001040220280e0000013085000402142240502000009060010002010040000b0000020000268440634000000c800080002000200c404880082418800080100ca13020000000020003402000000249001000120000040040390802544030048130000090200002000000c0000060020020004400090100018102000c0200000000400428006a0002081000802010201108000600010840000400a00080a9a0005000000008005008881028040008a002420 <<< 7936 ||| 0x200008001900a001000000001000905008101004400002000000408000800082128200000110d410880010020820220000080090a00403000000200880000010430100088000800802002000020805940004080000000400204004402000800000000000000048000000a2400180400000000044082010018104002000000000404c8402e8100000000012048811a00580c2000203022080805802000404910080200600084000000028040020004040000043001000204006001c01c081024020520000140000055080a2049101118000108184060a6040440900000001000020000021340100106c00200862020002000240120840008106008400020200002901008000000850042800400000d000001300040800041108100401000044830080d0200002001012c0800200000180024082b0a209042088000000c0461001042408180000001201040110150084001004010008220420100840020600001500e00050402c4000000920048002009490003480420011004220000000000400a4008101400080001001220400c000000200800000002440301228016411801001200040002040020840018e00100101012400800024800040808800802882004801000040400202001040008a34040420000001101480c020018044006830880000055a06081a15020001000000000402042400d0a04002004200104040805000000090000000800018000a120010000840800020401040000001207a002220208004000331000004120008010012050950804080200002a0080000a0000a090052300208102000000090a001000002200200020088008004008242200020012000800002442000642922090049200000a84010c00000100418002c600002210400482450000051020025000010a02000008040028020000000000000040820008104000280080000004328cd0924800c00020040401820000100000020083050810000000104000001000903000002e30a300098200100000001048000000000890a00040004004015148180204211807400881018008002048020214708400800a020004180500000004200208452202100042580450080900040802000131880021200002408040000400000000088002008042801646000200030444000004002080180510400c8108189000260000800867010008800000000084024400b00000000400000050102001020120400002004002001040000000100850080800200000200401900001018042110220000882043022802060200009004029100110028000000001a0001800002000d00004006000000421c944000100008204821090000400300000020c02c8808408098800010844060002000080000001))),
((((0x3ab6811a821cbe102a83146c0002317601ec10646b32902bdfa2805411a590b2a8012786295cb692120209508ae34004a934e0047030c892332a9af0841164293b8442c0a4389034482a0c8c91796a000229448c099006810835c19a68d1492307002188ea31de063cc30a865e128a96010163c054cad0b22b0e21a60038c20089880344a6cb73260f088c608823811dc90026654e0108c32b0008a903b60561a20670a8330444d71439267268c24380516025088858a60454e683a8a21550438580a112b345c0510a80a0022020c860211bf2a06832aa4c8c52c4b011308a533824ea00d81a2004266b03f1f042b8c73294881062daca0a0a17c33c62131a71622d8630040c100c006231686b081222aa91446542402991978a0c55110513e688a9a2a4090892e41ba4210858d10ebb30000faa088506720c2296a20235220068916320a102f43241008330095222070319aed372c24192968329508d0080031634032022bb924059049b49a0bd239424474b10a0a004f0150c028ae21922000686c42093e30be0b0104e00297674070a678252f2b3409a13635e31288982c534bc9ca3433a1f14900213006309a2023d29020ed44331c1421064008c08a06808a9720a1e80e840a8984182a2200e20053b9ca8e620eb2360a109218382383a814c852401650100c00ae808b20060008514dd8c2139c800d514c84321382d7a1206404408801090e00c10294083863a1205842410c180b71153a9446326a01 <<< 4096 ||| 0x8806c2707201e460042b14a6a4880a4509004012493402c7b30a6014ec58c6ef290044a401e02511d4c018340782a439596000220148673226440138e9280a05233600b28870195a20c2541b69c2bc06210420c4302d014865920a1161805210e0ec0101c35b820267342615821803940a5894204127a60c20462012c038001a0a08b2841a1aadb800500880466037c0218184a3a220913c98c20061b0212a1c24d880280640a6354634a01446b10220010405dac2025a8137154092a8010123a0c002a2c019897484121841838282320b20028080b060d1ac00010080d0614e2602182001002860142a00512c60012710231c201a014001022500120989072c2400d2191043630223020582310440031840a0312417808a6081ae0416532008218070009022040189014003840118000407504d18006c0200761082c00202710204a00d11e28042183084742288c0a04348404412040320c21000c80010000850a8524510d9619134034880324007808080c860ab097b80011220284073006c042000c940d02000081008269c13a8c78101b208006295a901a067491025318e200208e080f8605882c281558a002900484248a1022289c02014800a001010a40863aa00435802b883408640440002804011622846e8004000a01000a41280b618a1402120a006b8811816526000840a0000a48b98000021a904420c108644c8) <<< 8192 ||| 0x1c3c4132d429a1c7182074040c1b920b060404002800200084004210ac8e01a08d15341000011032b9012121a020240436004342824b8006008846c08002a820480a021000a2bd04a8002a112601000034a8a000718c000900d18264028e60800020410e08809600081b041401280544800aa01532f28d02e842039e7240220a8040010910c06c8842606a02e20400ac800022040088a2000013c90002a00841124146202a3610a3a2c4e30a152105979a9100208040a000c30904400001092801008602009522018238250d22000426c48201d10402a82020410aca00001000b0042c20aa468309528006c118818c300e240084a800005ae0430804443150712045041483b8f0de008496100ed84e142080000100104002080501800992827c4002924026220092106082021208a0b189204a0052808008200200110d0450212006602110304090114002a0008002680288c08900110001a0c55489884021020011020013011800a0419139848e6554192010005240081215c001300008000b902074a30084b0c44023140b40931000463a003003f483002c010000020c0022089a61a000184902800081600114840400099b4900013546101e01204002220a96420808816128800133225822c012088021111988903406481c0060181808318030048218000f4821a94432000c100200950000200204000010020002a082030824050180a02054a2346070010d68b9081b08c00a4102029108401a90040010012000117a62000168600250ee0016080048802d0a840064200140000d9404308104302a00480022102800828015410900880022904000632010600242314044014886621043831400902002050a8216240544100015108040242200d60010104801200210416c040000844101802800084358e42002e24020d01932a1959020112308809204214002020001a036012802250001a0c87a0212406000400001104854221200a089824660388110080082418830c449200408822800a040000002045048036220000630057352048008202820422202146184060c50081024022ca08c28858292002200000066113b5060102408100021b02200c008002410c1e24000002b012451110a012010800010423b943800006ca060648a322a04249c20660a0001894660000000511608a100072c0101a4861a240052c1281048920c0987000820a00300480001020622081000b0800080012a480a050001c0418060800191a4496085401b80001088220220290160800212210002081084540814800120084814c2002401813c06103540528407301845000a08015989560240000000092008c8c2808820a1050e2a08021c017100000101408208800012162401008120409a0a420050a021004306040c01910205000220420ca1a080002854080848) <<< 16384 ||| ((0x100020000402021201600080011180001c000a1110001820004a16002088a0108054401510008e61000008000040284805114018008029c0003001943850221808205100204d8002004206c0601024810000942304420600201380a2090200b541042020000e016845210e8859840244603020230209018348063a0045a00000044008101402800108024a8032c00812318120420110005021006322865290810930810880585860112421209a244022006834080040048120448040815052030012008c02432003099008010a088020480880849013008081009a81820d0c802001480001200802148000429cc08800459422260810076021200200180047208312800140020022400049039320044020e228130d424240100042194000241221a152008b014844000004222200a40000080012004421042230108e80011c41100c48c054a56a02ca38440046009100140208120042812201108400d400000924418081da100806002a003190000050028c002294a02088c0201808040a620818102144180a03118b0400324023c808200010226000000a200ce006308940944e80200c0200422a08080b08427400298080000000a000860c02240000312041b284642290107820000108505100089840c00e10010120014008150002012080000608100002202022020901848480080002000004100e5042e10080204200296b602544000100a00600000b2d00010821000404812080c405c0158008010200 <<< 4096 ||| 0x22492c02004000407180005c0314000d84000a0070000100504000420800800100200003b104820800610600000008c00211004100000001008049021003716008a40208022a0690427c501c00b052002b0b5096e920400320010205a1504088a80ca10422c84000114008400c40002280018000040010801010043918001088302002000224208408c404698086000104200400008120241101420004800208000f00844416080000001988803005800c2960418500080100000210840a20900a214401027280002000000040002180008a006e0166484204a410244100804100d0211820080c00210124400008802200c000000400529000190080004408000a2000044000c140020004010202084081d1080060280a6501118030000010202042021060404810000020000732200022010421000518212698a01010e200401000020820004254040400008108612011082858e02803801210002080090231100016208850000800225210000100804804508830600001c00018000004408000402024240140008046000400348020002004000880000a000100684004801300084020150120180440400800825000020002a080a8a10e040046206080000000111004006040036208000580c10a000000100202a10e04501000000200000200401012080000c900060a040000020080420080034018400000242425040000) <<< 7936 ||| 0x28460200006810902510048010618002080080100002040500080840004a08a228000b0048500168a22800c909410420120040000144220080e2900049000101640324004a00000484400125046200009520000c40000084110244002000c020000080001001001400050041000240000202000000020008ea0200200001010008040020000c0084c0000200280110640880000000208042004208120020020800082006201103011660249030800000501004280810800000a1201808c010400400200506004000224010c100200001414448049800200410c01800002100010011018080a001009300000000008280a0000900000021100800000080052300008404804400400400020018e03a34940028200004005046084028004400000c084240a02a260481082308000a05041002080206010000a00f00240218020400000220101400000000200a8000004c0120162044308400028408020900088091101000401480a440203240040000210400120004008010c221318812a010828080902400010803410124409800008401d20804836000302020280012001140200040280200800120380c20180a005009004000400821280020002009088008801128610184000010098190a00002800021062000040012c4003c0024000400450300022200040000400048402009000000044008110090020021800120026018010118201c002800480040c80000009246014248044002025234680120906a000000a080222430c4048000418800000235202000010902062080410000405901820010000c100022044003028000400b320008220008000100802000226002049800000800010500a204e000000401002003000440010002100100000000080100000081000442200000008090010410008020009010400222420910000001004000800407000054000841240400010044060050008a000480200c108240001010021a423060280080490020080008400040ba10400081000100080040000000000420008000020020491428000000040500012000404080100180450000001224a0008005000030442045001018a20001000600004802010062400009020051052140000a3022040119000420000000000000000830400008a20010005001284088000248000a00001008001084100448480208018802201011020093208098828800050600000044800200241010200249004141052208001c100000292448000010931c20e08000800000080600a00100088844c08020020c0400c080212000000022200a00400181910420184000000625a03e010000800000640000010000400c10940108e000404808040c020008001c000010102005201a0020010)) <<< 32512 ||| (((0x40102004000089010288a8148b2020004400007c0441012100010040000942080200000304001000010020001082500800000000004480180012000020004000004022000480000000321070010002000880192101820001001910000012022000000805110001000800a41a80150010c06088200209200000052180610000200410008000010824400001004602a1001000000400001000905cc862400b4063000200011000402c222004002060010c400400050010020040000208880000024040400040000002800400c08404009101502001000040802802808024460198000040090088040104210600000414400001100020011040140000004102480101010200224e20000000c00000410004040000005820b100000002ac41c20117003c010008009002400400080003000000a000040002200004c01610240104802012102008000020800040000000080000002200c10a54040009a00000002002300024120010014000000800082800009cb41000281110800224040000000001028003000800002080000410040102006040401200004800000000004001d5040200400000060c0004020008000488000041a00090008100100010029000900c040260180420060220035010e001000084940028000810900100110108050009000524150080140900044400050080c060100000a000000c00a000024600000100100208010200008840000082000100008e80c80158010c5004000a08004000 <<< 4096 ||| 0x500000040800400081010010010020400000210800101400000804e4000111010400021442a40090200100002460000205408680c10000c003028042202600004800004001410c1004110002204102400084a020a00402020080008000140c00800140100040000b8500030000084004000000606010000200080404110b50000086000040a504201092080440480110080020004000000040000002000400000000410020010020802a01230010004005300000004020004000000408048008100100000041240204000040080200022042201002040788280171000000402084018020000092314010240080002001b010400400040440a40020000066840112012011c0300009010890010a01020000dc4200080251000048000010200a000a004002010080030481000080209d3100a044281100100000800008c41040050411110a400201040400800802000022000048201640094000100004002008201000000900021410002005000007010d00000040b015000080009408020025002200408000680020401222900020000204a300000000045440400000004004401200009120400760504205340000808001c80400400840000000010100800008010028c0a20a34400508c40002000140022004000000404020640408000010000000000012888020605c200000c004010108d000000aa0003000080411400) <<< 7936 ||| 0x52000010204a0002000010001400e80001a10800a018290406000042200020a0901a20100181400001001820043040800000100010008b04540010408000080118002012028a022802040004112000a04800284000000004280084088008300d00010000081800000080440001408a0c4a10080018000000000014a808804108112000026000000000833804006010880004400440002202248800100800440103004000000800404020040000615001001000010104a0000100002206c00c080004811804881014028220000000102002008010000480000000400412402000040000014014000008080000000000800384002000800240201000001300002204a00a8400003800480040002000000010001080400128004500024040b01400002440a02000080204080a01011010001044e22880a0109604001001000002000140a2000010a100288000100800000020a28001030e00000a68a00013000420010280000502008000000080000aa500024210a8002420040020100200110100004204402540228000a10000020400400280301a0200022002239004000000000a80002044100200000020000624981010009000408890800121000600042080008000800010080001008000000002300200020018008028c5001420900180008400508001001048000000400000000004000901180240a10200000040100a000448240200422000144000140100006000210691000000002400004841014604000002200d80200003000001000000200d1880812110000c3980800008090000000000054100e000400004400011000800230000040401008012800000401208000088010008000840000100000000000000023000ab00000004044620810000c20c060008010020000000c000200824240032001084000100800442400080000101041802085040010080344250018002544002428801000c400200800024100c0000000b020024008000a80008040411000010000c06001080020008018010400208181000053804008107000402404c3012110c002280000200400000a2800a1c0002300204001204000002286020202a9090901010480000000100411005000000004200001004852010100028401208000c30800481c12418001c400004008080804000000002008100400100080002501001000080400420281811045800421800041000000000080080000004248087200000018004040000c84010008002104201120000106000800040884040c80292d20008008000002000008001044030000500421812a0834410540003000600082602000208000000104060001558020930010044104020026001010221120028211001000810240442020006) <<< 16128 ||| (0x400806002060412004000120040210019088032400800e3000220a0900000111500680030208b44e0000004000000100820800a2000400004a08000208006200000000800084303008020300300001400000000008004302000800006060888214000a5410220002090240040201000200830a044018081040100a0000020810b01000814021044014401080000208040000081400c001641080080110008040011105050020000c200200400000000013140888d0900804114100012003000a00912240001a00000820200400204000004408021004002801004000000000820047001201500608890000041800000004102100008914a000006209802080488410002100120080008104508141a1302844000000100804200040104400200600244840100801000010044000c110830001014900040040405608403000000210840000000200040003010070880000000000001004001100112002204c002080003020808012000140100800008400000400000007200050810110248202042000010b10a00010004404040110600800c08080101100000002000020000202284010150112001004800100800050200020802006250000000010400021042061e80008800010401009810200820080008100104908003800020020008000100082040a001208202100540002048080040000080c1001221018e000040108000090020650c4000802850200400400060100000a9044300082000240004101000000ba0380e8000040940020000004201c60040088080000200010400020000000000808000250000080010010001002040100108000000280880003040000000002800002010000204200c0820000000020001c0080398020000800000044001010400220a08200300010008002004088014800020000000010084028010104300100a4000031000008415040020061480800200800810c4220004000090000c001000040008000a40044002000008000028248800010040a0d40008000004000004004100020081010060000a800144008001080208015202400521060000d801002000002142190013109010201e220200121002000000a0200010800111469000000c00000a3cb0000000800094104a004008023106000000289000209400000080c180500800001018004200020000d0408010008000400040c04800a004082034020008020020402084000010a44000910a0410980000803138000840104800903204700100000460020000000010141800c1100204008200000902020104c00000020002210000060008421801408c09000100000202000000008200a00090009000000000000051010840009000200000004204200880c800000291008812200081008001144400100800018820000400022202118000260000354 <<< 7936 ||| 0x4900a200200000000004050000a00004108001810c0021c8000000008101000c20400100400c016054122000010080801002000e06000000002004840c600062200000b000000100142c40130000000310010034010040c8041008004010001200041080502000004008048000000002d040022000000000020102010842000001822048022a408028012082344c00800000420400250c02000000440200024846060020002800200002000040801002008104a040004900000201801430008000001200488002000021400060004000a3000002401008060100009600082100910105000800c0001000000000052209400400000202c0501180000210a00020025020180012000408000400886a0110000448005048104201808180050002004020000040201000280c0008810004000402000855100a890010020024000380404220000c00080008214005401028000c80020800c8014000008000012091204000180004010002000088102080400000800010000242902100000400d801c0080140320a410a000040808040008004810000408018028009080054080c000400122800105014080004100002001088000000000800400002150004201000008008000420000020048000000400000a00008440022010000380000020000044602800000012004000040002140020400000c00d040010812b04808401a8228010000100005102000c01810500808040322050815000040a6480000004c10000147800001000212002200084000c010020220415030120144020000012284100a40000114004000002202040902220884200800020202040008100201090808010402288e102000001840000201040010044000100658408000000401a0000001180000022052480a800c010040008048011008000248004c008204200c800404824800000000130441800050020002022344000030084002410841880000000001a1010484000010a000024804010a0001000280001104500604840001900018802102000400820040800080080202010890000000400000140201310104122040209020000000000040000004400040140801a1002100230002408100a20200112040011300002000a0030000a000420500002010010011080019004102000000000010000080082002038000008000a02842800400002080400002000000c000101002000109840a001240080610041011000200000208005c01818080801000c5200002010060211000402804540022404100000820011000300210000000000480240000400000010180230001204cc8001030001000001008a20000604001404000080100600800000000000021001410804000000400a06101000010))),
((((0x2f100612157a986cd5324050105182234400b05b1e6004a3094608811c1ea4426400858406e08b60674ad7657e490a33a7378ea70062310252ce2800260131b0879e0892e4420c6e0d24456344026d06c0c95183a44e0dd362640c1742222525338936f73ac5c2095264b39682288f4401e3a42220a53420e57a142366a00ba000236e4a0cf00e4887002c7120052652100366a1b60e22ef2904419866cc14a8b1018484009d802685b887502023018ba02849a22da43406a06065402a82d2721320a76762a2aa042301c2080eb8c30126a46290202a4029794986e40ed81a4a8909f733002e8905f48149322699b600a53008b02190e605223921a8d0ca0500d9023000c05e99d921514031004f0a3fc03445813c812b01ad020448a289081a40050e441214344e2601328e060266c6020055a0020191e82b1001000dbc140e212bcbaaa00100a42a085c0b254a24200e4cc41241120c32760502006780206002504619b5118957802c6c034044212824a24810ca2820028643803300d28c27ccb9b4010c74e9408846c115b00812ab2a32c202597143a168820898693060010286f7e09984800102f26d14b10c18110c2040000114c650a258121cd8e1b199c98545863e1e8260812402820024b4447b64d3230038a15400b2b24030c08d5933a022b09098a13cd3680c6b1000c3530c6303036468292a3414014004903d60149880038d23626001d024800804e7063e938b382e33625a9676e551e118ad15 <<< 4096 ||| 0x100404cc20842e86999001142825c0be40a929850053003c8c109d34018318840083a4eb8c520cc2d16840920084310323031592a02205a1832846210481d92a2461100c70842211c11348a0082ca0fac2001513a320a681848da808062862910e10283b402204211c06c0a00a808c40e093402624910022b18428001704591038e50004690394d80906442d6184c689cb0b22200c28684765287a046426041081a85200012a0d93200f8444390121c6480ae8110acc0e00d14282008094a8f458000d1b22c30728630702b006010c4454092404079a910206a10081e8a664711868119474024a04670dc080c08410000526c000204103841790420002c09085132e4001000028016409683d8a9200b420384560322b1340004403456088198141160e3200619382142508e041453b21e1c00328a10c0b09538406708849e82984509023848434000052502831818c000435618220c1200008c20101e484eae88400a22fc30020a80a10925608801081a2046500000008194254297332000b22010a903ab1060e999281807342281302305a10405004bf810a0b0022098000002c7149144200220b840204d10185214000000202411c30065108420544a700501428006223104004388a400044030140400c1585000001288804c20e82031a20300a18401cd940018c808020b000333044686685a3580aaa0640022040000000) <<< 8192 ||| 0x903048003a40a2401d30810f00025005010000a83284c4188551686027120707200488f952248044482004210c892880087800c383809e8000000132bd11a040025840491ec48244ca0203011c005c0080049818aa06ea414200410890019601d0404001800429201018052108e2280140604a20580002011344449008a206040218012800f8d82a0ac18882223020e4b2a0000820d48a4022002341804c410c0a818304cc3e1444032082502280884242a10413482200900000815b00404b0800020a80001098148840802463008308008800202200291562061274801e10a0094102a1000088680617121c012001a2091181000c200200a1800c12b402000d6e6180054a101254019010201a041e04008508010892000044000031300400022002511100601119ec021550c21760046098404a1b82911412445ac1ab0a800202404b04a268049888818a940008680bec009221c22050230001304804318607400000a048c7081010006001001000164808910190200018030a0810e4cd1000000605805010400a447240140010000040440112008888440a50ca10820c000414010543c503c2750c0240600006033c0168020020048a8020518011104800000000c00084a030202400102061504014102250d204040a08103fa8080814c01020ca309652110081048a0214082ab10448224106210403514a088c200450480409348610a40420610091842064224048221a3254080110004c028d40e0188831a12422824953200000a4d000088010322940242283344010110000080400a026a83c891009094a40540a10913a1804011c21208c314070210409c30904103c14a02000060029400a541d801484030000b2221407808010924400022200a420002501b2102080020021b0021064200006418cc20092000408b20010104000509010800c72050ad2048080002048621906220d00940002130e5218840c300a8ab1320085082032a24a100202280110008ac004010d2150520681842200000f20083010a000260b103c0903494001860008082014836021c0050780352000302000401c1206a640028da201108b44082d90300c0501c080002c308c107928118260a000805c01802823100a1ae2001c2810001269c10020c822a001810904a080a008406180600000000120e71400800400309e0902064188182004245000424123840200204010420460628009822080020c00323401c901180000122c2300b002a200000028004404428a15b9110008420020a1420040d458040230ac2c3300910152001004186385900488a000100a0a0811000d220b540a40410a0140221202001c001a2241006c0c0881184804006168001212081100152100408805a0812003920a0a0020108004880102800000101104c4003292800005403e20a436890) <<< 16384 ||| ((0x202c010c4200804082a6401190830489618040400048220ac40000021240000404060000001040086002045142a01005022200600214560a0d004c820400c88400108050808042080a0c05020401251394036044020400004801215816a1880a0c04001021a12020000251000308a808800026204020808830000104004020c98800062aa8800b34b200801c008000804490228000e11000120515a00ce210000100242242420248022e08825803380002a000602602022a0bd10c8920009020b0000041002085244064a4c2110118001051682102100800002100460061a00910224008c000420060402010000014000240082111002891109c5442c0800044004022006050004ca412240000881082008030804000020000075202360911800002020240000029804980100014c01048001a4008000010500346084220080118002010024000080082001820008a3022441007c0012c04201108042a24100211844a13000024401d11020a741843004800200841140000081410401802101a26a19a020048006c4220006880200d32620a2310012033000c5001e44a400820204012908d0100008422a022b00840840901d100125004a00320402013050080006ba400048005207042000000084009142005000e20500090300a90002200a100820c0280208003800400004008100002400000100c13000650000108000000040104200ab01c09000210a40004811700045052000000106020ea0112808005 <<< 4096 ||| 0x1200a4420288009081a504000000100003000018800009a0003120041800100220492000003002c4500309800944181802040024001410181000e21084b8880002208201841620000000800041000014a040010828104d8c0141020400882920a48400298b021102617200c10150010198040848b20001902202c0420034011010003052008000000300080101024200204120080020101800a280400d030c06600842281021025a102449820828012d0048408404302c20603080000800800240d00880089a40a1544492202020814001110809c1810211810400010288d900202aa000000049088001a09c920114100c2008040000224020008001440121820001200924900440180b01080888004020002008011030200e4800010200000404160010800120401000000600402610845a00100000101002c00100480502cc00aa040024222290008909842500c0064e183020200008001001210184100004060440160c100434a80a40000000a00050000370201a0a620b040282400003000005c401010004a00084c0082484410403149611944d0c0c000a000002260240640480082800003200000440000200700040440480000800468081001222410400000021105210801d0180005000006002008208008800020204e0000143c010510400200300204000800081000101411080a12000000000020000200400d04) <<< 7936 ||| 0x2001400c02440082009490a00080810045404200084001713000900c21104100000000030000600022014048e4410000082205010005600951211054c0800000848002000000040410040114a80610100c0000a180101401011080002e400000020420400800c000180078040081700060130001210120001e21000a00100042000001008981220004020400000410204010000143881002800480915c000820007212110814a00000000808200074900120000080012200826000143a1001004309020400042130500808024006480000800000840000040804510000004884020380182022011450804046230200003010408400130310002001101000000002081001a000200028258184b020c4000494100000425982a0000804081000131045015b3005000110242040401000002428300002904800b4010820204040888088000100840080820a300040609040000060a38000060040000000112401304044008480001430012020c012010282042004c3d005210e0091600452808a840643003111000400808208009204808a00008060010102b02504105400000220110118410008022048c068204600418000240924000904090000000040011604044000000424324120044120c40500014148818104101001810a8008400002000201a080c0802010080140614208400004200028132020040800c11101610c880103010c00082104100807400104101440020300090322010000800000014080000002010108000082802082a08100420000084c0e004000180204000800000808060080008000b0008200d00e01a240400014040c54a0080100402127405018004a20611100000200a240000019200001000400100052450008b004001002d2004a04181040140114c0048011c02960000160209c00100b2194000020300166202080000291008562512200802c00b000018002006021884081800000100012020a080200000058213040081001818102024000048000000020001b09c8818088094030140212020500200020b82602001400000824000000004800032d700b40008050050828100400004020408414063008c0821080000804080830004011800108000102089009aa40004a85c80100092006020608088bc8044000230081096000108000020000060800014800003020320815020000001204009100081210409000640003220002018404102000005040000900022408020008a00060241b150000000008a000480024414004900021440404090000040410098401200c0010002000051100002120806000080308180400008802884940010000858048888002000000002830000a484409040941000c44000028000040001200040800)) <<< 32512 ||| (((0x8200010010008a880000035001002400080001110800000000262008040024100900804009a00104001410000420441405c80800001040204062d00888088104088002000800061840c000240440014219200400000008110e404020201004111000c00000420000401004404004003080500404000017201a080800000010804901080300d000005840831014040008400050c080c4100880100000040000188858800144021020021250080020100062212800000080200000000220081003000a10800040800100080400a000008024010800301006c4800004408010020210002410010000414201808002010021000008001082a440000c84220004400008000048304208440601020412000800800a002000404804080001000100100181200114580000008810106088014504112038050000022220000090100204040020008048801040800843a0020004044000800400088000b000412200020002001040330000002004006064100000000002a200020031000168000a100c40041020084002400010030000220480020002104401c100048a8402c008000260044000128000001c104000118100000081000050000010070000808448020080a8010060208a80040000048100002051000a24c04084404000400810100040044e205802013408601018000000c05801000080000600018040098000000000000001080080802040200001220001420080500000400108418208400000610440 <<< 4096 ||| 0x2000220104004000800040001642410010140002005c000988904a908a860c0004000208000000200800020088080042008000040004100020001090000104a000000e00094b060c0000011c08408040282300088041000a0d840140460005000201008028000300008000840020010492280000414010000502000c10ca00100440002400100809482208008010000c100200005002000108000400400000804200020008504000000001080080000005048020000090498001098801448008020001004402802008126d0150000800000004100041800340040004426100400100a0818022000000860100200021008060012030800a1010080080404095890004808201040000020010006008201040400000040080040000080018215240430402480140809404004010000000084040002100200004062000640000000000020000021280060200000800000000440a2101a0000000804084000280000000220a0000004c001800b824201005060840200a000206000005209020010820800002c0006010010100111002004040000081c0004610000000090000210400024001400000000090080000060004400000500000100224002002200405000012000500000e000000025018324888880508200800a10040000004801888000111200002008000805180012a04004000c84012000200000400000008360140) <<< 7936 ||| 0x170c24000000000890381804020000800020452048400402080001880020800000000000010948052020000004000002038201000000400008000801244620201000081000041420441400000042000008482000008848042801002500204000010441010000200031000000010201000020090003000000a000200012010010012804004200020140c0008008b01004240105088000188104001014000002008c00280200034241001881c000000041003081038201040082040002011400081200c000242c0011000024202400540000000420880690045020118008011040060043020004a04100200102120020080000010050040100200000800040a0018009108004440018200200214922004085888110800000200908810a80040480400041c00058200400241042004200808a00002000c04200101400000040010000000c04020024000400041a00000010100100a041010300001400000000002004000810010000020110010001100204008400400824001100000004200800805000200801008000108110008010084284b042018000016210401400000200900410400000508440198401001090224005104000200023d0c0028000108004008000000080400c00a000000520a104140c040000480218022090100000020104024080a200404000800200091000343802220000261000000100028022404405000000000888c2d009420000c208080060040000400a00000417183040200100000810120040100404000004000000e402400400a01100040000004270400d801214000048000000a0000080408081000100400600020004105501001000005000000a060828104000040020200415000002881041012100000080800040860080211000208508000004400200000004020001240020010410800008100080242008002118400811010054000004800800000008000000000944104000d00805088200214804000440a080000000022044830044010404004088800800e0400021000000f00108000086800000108208008008020801004000440046042480080000a0000080180000200200000011882100000008904002100800000006080a108860001803420480000000018c4100116110000104a2408000103010088c10000070080901860080218200080148004042000228004000822005000000820800040002800001000000002000814200008008012401000008090800200000000000010088004010203410100020006000241000104001000902000924100001011020002081000000008000220080001814094010004100100003001000105200094104800020040000020002004004000008040000004442080802c480e40) <<< 16128 ||| (0x5404002000020190004800400000080008030000002024000062086002308040008800000c00800800000004900100080200020004000380501020000040001008022020000800014420002088008000040201000200012404608600800406000001910108040018c002300468080098108020208a1200254010c004000011140000018c0022020000800000000051046020040088000160000002800080000302028000206148800209b41000002408280000020200048200000002500120000140428104034024800200c00014021000010100280000a000020900100206000000080080800028030211000100a0c401020002000200a2028000001007052000002002180ac0012000100824408000054200021010237010084021008008080803020002040000510000080b8020800000001002020b00002201408c0040908040081004191000e010000401020042018004110000000880050000400000000104000c100001800000140300c09240100201001002001800820088000020080050000aa029004009008800808c460401000024000280008000100420830000800420430002210200000808011009008202080094808008444008002c2490020000042c0030a02020800000040104200106000000000000c10901201c040004000c0008100000020810410002051012031021080602008080000408100080024008400000000004408000080102504000800184402a000108040180020300020030b000100004505000080600c020020440000000000400000008008200024000020401000000000900440021000002048210c0200900100000400640000200009401040c4000b00500a40100018c0801019d0080420a000101080040802100282c001c01800808a4000402210008200410a00000509500c0000102020000a000408422100010802021400004800090141000000c020244000000c298002001000012c8080008000000100082000104030801010000000010008000400600a000030001e201000002004208000100c240002018800048138240408c0000800340000080080400000000680014000c000480162a48c0010880042008802004000100006000040040000420420c900524040001083000802010100000040000049480065202a420222804005801210408408a000003008004240000000092010080200000004020020280012080820000000800840000000028a040000020061896080e2200002000000210002c1100000408088030000801000000448202080048c000090008400404809000000100080440600c40000282000000408604804001222403444660440021000008060100241010104016c2000110400000840804088000440280c8b2200020840004000020546200180001001040101100210800 <<< 7936 ||| 0x20400000540001220401208002000400241000250209250024928320c1800013001002200b2020001022040400000401009000101002040004480490000102209008001030040129628000060000688404102060120002200480040208122090001280200000c25000a0100000c000648208800804218820010008800111012a808010304008000500090081142000400020080208800002000008000401000001080810000004501080083160400200400040019000610002800a0022102000940040001801040002102000904400a00040d0050204082000800042040240009040a92120020000000480400000040440008020d1100000820106801a04504028400d20051000000600040000004002c000080080605280004012040388088040014230080010c2801000200040000022000600000400040100110080000800a81000000400082205000000000c001030020440100104000240200040000000002004408208004900210400000000000042000240024000e080180102020201241042000808801a240205000802007101834100018840018804105a010820800008804a0c08080040008040001a026420000104046000000010000010800101100044048100201000028000200880150480201000400000148320920020200000000400118000028301040a0000086000000000008000028043020008000080a000400020c0000620000080080180006800320140480c0200060040400020041000220046400800000040022081020304400000020008780000000080400140000050100000000004056000502c18300810109200840000000184080444805020b1241000001000800008022000002208010060400001024010050008108980c4000000000405b020410100082001642220000006000108024004208400080810112000000020488208000000080005000000064980e4000802000002014c0012400092020048008000000506009c04000040042000004001104002000444000000040011000008020000000080600404000405122820f0a88800804400080856001000004000c008940102054000001100064800020020548051090000081082400000000080004327001004000908804000014180208820000180080080460100420026000004020020200020020040040030002084240012000000005100200004080020004001018084a004c00000c0040000496480800001c028400004000108020084d84c07102002220000080800010020030101900a040600001000200200240040a40040080c000080402008800060000520004000080008008000110403020020000c10000930002010000280010a000028200290009000103020))),
((((0x384956a50b41205078114fa4e6a31ce00a216aa5248952103293b2a31ec1328095087421c00324049467634494132aa90342cb530092d226d910e1a0c217da222061ca1080b9b7502a829086a4288a6f2b06603469e4223c231c2629b94663a9488304226118289b8d006a580084c83210c97232107202038c40622a8f9451c8251c218e92222003ad2b83f186fb081603459b8108a102020483bb6020318a6064a68a241362242520906484b880a0468910a42fc250012002599101f46c27a9612315006249b04a6beabb17040410780100d81081503a5101a25201a22942c000489ad70e230062004282cd882b206882883a1c0e3000c24c7684102802300020110066126db6281e0c8844411898881dee2038e3d06023500c635960ce288212c84519dbc1be10f1010c54716e08024013e440e055601600881a564811a970c0103f1880308a0703b2b1005814021588030bd80043e3040950a85036290d880c8519657444402020d7b291252aae8681b000aa0013e72040744202062360df13c313e140430694402f0c01062209381161a90008060bc69274484625046e4a24320504c9290a8600701202614461720080671820b138220012002301004e06084a28104221aae6a2ba0a74011188010422261d12229203c47080300aa100246bca9c04306812e009916b130494d82da404e64a201a4214c242253131d10c0543467010e20cce120022595e4163020148062c8050c0080506a0100b20490008 <<< 4096 ||| 0x44138011886a81400281a80150a0682206568422048143211029480302205232ba8c02181a05d90226926401a0620b84818422881e11c00069e4520052448c4eb304a64a401a00046a3c0086000142c000a108284a40f46743a2058004230888a9004ab02381485b8288f06781f5483045010268330011ccc0a1142004e25a400402026184c08040165332059c822d1240023a264a050280241661080ac03707710cc50202310a0e830a461301029864a0c119430000a936288198160b21750c26175004bc83108200001d1b701701009a33083963049e043841360000520c81709844620279108a2090518003080452b000e64440840810bc0a2cc1222e005241e80428224004a70c52010014e49da8068000040b802229022800410808a42e22ba407a2a04bc8802482624625682800290081102058010c703008b020034c7302346a1420143e30c0428150621340ab1400000488a949c0c1cf0e0000060250220481008a0444010140203003c10005008a4004420a468208b1290806aa781206b23020200807210045c0081a54400a624ca008a19004454d0ba8414098265c0801c31102210004809db20270304051510c40800200400c281254020188c000182d03b04000200420200b1003a0842055020301062c2057300046108704c0004440110820621000001c1490220090d0b1881604405414102b08000a720338c) <<< 8192 ||| 0x84c880c402902210208c0a4018c8065220a24d800280008000a228885440000400a10102e253000a8214c09040044840082210a2c00056468400b828042a115205500820420004c105860d040032603a4a060651000580190801030a04102e2228c302d0012865204200480010244210200d0c8008010061008c21318001101018016a000d25100013104230018218022600000110c21142b524b12282c010a20013421030000408b50d485001caa228200006120c600a3422e49943221a600830a218140754401214c08270982282c011020423a270c140820480808063025140030404c93296038c0012041832208d3022121223211020102014d25002a6921283ca48420084022c400609000138098227211049020200e08120b4006330c48000a89008016108201f440021020041020202326205ac00042100442000c0e000e8020c200800000629d040e2563801000d14000d2830a401040840043400081054060409004cd3000060b72050880000100040086091016a0a0a02401106b861800000a2400400204000b005000a071340460a0843306a5002c112b403c0d0122266088001a0112c204cd100a00400682024430841002195006264240440d530007210668200728001704040022922a410020200002a8026a005904430010c480100302141ae0004c2c800e400028d500040859b40818f84282100c008004d910032405283959811016400a0a88002200004020724041d02d00900c29802a02105884400aaa116040182010106280ce030105001c0491004c264004222800804680510c16480191451000000402ca8625161510802288001c702840904c6100211c090aad000600a080000043001212800048908822008888c08082a21902251b08020a034021002042002111e00258208228800800828d00120040660290480cc001008208040220788314e0190001143261024080009320034020022000100008204a844400810108000088080180001422802a00004140008025008062008289058010302c893210200a000888200800010280008502023283008815401017000400001b21502d0ce0002220880381924a223d31901000400189000000000116400204b492a15034c410020004040204002001120098a0004400811018540882824108908ccad80000010045401899615034102c50e813041228160484020040011008600091008c0400444a3b147201c0876c1040060a800060c109640140200b02021028801d74022008c0620142140a1001210a274080808027a12a60220d8182d06000000628001da85226000040628040000901080a14c21982c04008022101012021a001025216110820008024c68000d25000001a020a1000408100608011944166470020541041220a03088a02000001310050a960000220000) <<< 16384 ||| ((0x78454070840291418020a440022890080090102420400c480842a340141002020005280840240800c64060a84028a800000628120250a344014b2288084008132054010473102050023422003b01000208000804008101212a40a0020001142a3502001020010018904b0008030000001440113408004260611229000040180120a4405000800624021040001118200c06401004e0020036230801181286404300001000284002000018010061284d00001a00a038c00021428020010002c8821244a10000002f0c020023040c20101020016020080051620882200000220441181040724e091c002001000400528a102a04012004402002202100c0e04340a448007002a250080012d081001080124021886010081b80080900001804008018010001890c009043a1668808504080030a8408022004805022120000014821680200a2600018202300002041080064109c102c004a04aa01a80706800832220a00600002045e9090a8445420003022038612c14217004101100408124005085210801112000400000a0140202040000801000400085004000000002000a1e01a6204401202008031000304204020a00003024ffa881800800100861200a413c25081244010c02500200e18900c1b060820c2082008001082580c08094005104904002a14a881450112108340902810400310802424100819000c80004392010400cc88002001060a0082100000200040c5002a0200083030902402001465082 <<< 4096 ||| 0x81000100b80814620200402022192404301008a00d3080101100107802271018911012000b42900221a8200202011025042a700896802024040005847280002000800000800996004c18002004000109440204004400000020001802620000012910224000208068080042400000800000101110002286220414202400ca10007a6700006400201200008102ce80120e1422880001494400aa404e359034000005040000210024600009202010d0221004222212b008508000045000280462c00903a40c8006354021080808120040060408221a2800000e14084540000203250005020012680011222c20116100514020007098021000288000100842100058594280121002c82084822c00180120250248040010000180028191220a0038100000008040002001042040020808c80c00010188050848802400040081041100681009240448000234002000c1090430804008000110400000049c80000c1c002088a8a04000900010000881400451b620101404000030c1041890c000104150012001a802030100120008300032940018230040020090400004984240122040190800120020304003621001404011014011b0b21004211020001001001000308422308051826d00423001048085020040900500d040023d9a1b010240209000820000840600002080044404900018004205000000007304602008018800010) <<< 7936 ||| 0x3808010281100001000846004c6224308a008850060208200045500020000a62003800020010a109040900000810a480008000204095200090040020000081420088050021ca28801048488408800a838204001000015094047402000000301092cd258244200400850122402c05122104884000400103000000100800100500400000400408904a180244907049021000100420404440300000120281200248041801028000000020180000c8026110a140a0140002524010010044000ca4200014180008040209000088806082085400419820020880600000a4002014201100000840400020040484099000319040400000000080008816000404000180020040040100809a028a00080210000020000100180400080080120000010064011000000420058000500008002140080090060a10050000808001888010c280004702840810090000840840048848091a000200030001840004004004283044908106104040000508005800c512100401000004000a00c0000009000c00500311301040000a02200304009804009800980051048200560088002902600194006408c024031c004b0010018000001008400000890142104013a000040022c1c802088051a100880040410641000aa1c004000220000100e0001020000401000401004000008190000028090808a00802010280800810060004450c0200003350080000000004023040820028c00081820281040802080a000c1000800408300019d5a00060019028300020200402182d000000800008004840000000840000020020044404000002041048440002002820400811010010640840208000894882000000850010100403141420482240000211000440230022324000c0040440200134000220048008c10420440626120110e600410804022000000000048002210100610440000018028c10022003200828100008001080102000204a1a808a01081186100280000000401a0249b0120840c000a04020620022420740101060205000000140024020800002030002d00008020a304050084080a00000300000000e4005000030804310b901018080024008402629000118420408a0008810000220840020100000400005000c008010800184000040211010100010006e9030180000110240000005944800886290358402490002000800188000000e40200080802081080800005210090040800000002000114810892400040088000902002000020400010400002480200088080201000421020320210600c30300082013000082080206008042908a0044002800008000008000041442a080108f61100110000408080050140000000001004000a08008000004044080c09200c00c0000a8)) <<< 32512 ||| (((0x400060849004040006002000000004900014c000000d8141214418440c080022024a040001408001000090000000502088210200811442201808001820102480002401088074000030401000000018200004458021400040000002250040d00220200000051000020044800048040480800001100509800020000001c0c200b33280040a0020001210000000040481420218a02041002064100051080801800010003000088140200000108001000002201c8000200110200000130014c40000021a1810100290910400000000100080280841a000800001000041000010040a4e310000010200430048008008828020004204402004001030000081001000008004800800001502ec1202000004010006e148003500202b000e050000800807000804220a440000020c100000060000002004040208284c801000000a021221341031063a00002000402100001c0808209100a000080012000039480028421400081840000582452001000008020400002040104200108804801008008a000800200300040834022083008089000841000ab20100005425410180480100810000180c008304021200130000020000800284100210508100688000800010142010800000041402018000040015200004b201000082282008010000a04522800200000008000a10020008048400400040c082f0008022000084222150011a0d01060407322000304002908850088005200000001002682020800180514000022 <<< 4096 ||| 0x34000840402808000620098800e0001010c10180400802848204201100004802008018044000802180802400050120a500100087008000a82000080000001c000200069109040000120100082210020008030420640082018000024a12000002088006000881000000420001001854023200021020200009c0000024310001000088250002000000200054806400001800080081400a40002002016818021003100014606010881000800008008200908200800840080144220000d0420a10001610002010002001005000000009200041002000405200000410100080090001048400060000041000802040000212100500020000010000800100602722080020200700000058100201000011001080009180018008120008000204a84004000100085820c8084020000028c0400008008408000400080210100002021000112001a408800020048081051000040c469000001068080020000000300188010440100010000002020e008102000004880003141840a410000242100000400004800c018104000040082200c004500000a1000100000008002800400000020008018014080008500008000002008000002000600010000551180a0001000a000000000800024000089004010180099220006004848421002800040102000006400420c8098000400010a0000040880000012001401044040001c0104110000030) <<< 7936 ||| 0x280400071800824020a0004b00100000000000200041001940288205040010024340002a00000018281c0240800000020400c1804b022000006020200c03004c4008040040040004000805310408040004104000400048000028090001100100508000080000001100440882000801018041a220a200180880f000001008a00200c1091411104400c04002009100400000000a0002104800480040082084b00000081104100080088200400000080c02488402088002000000000210100000000402000300010820816180000014020280c20004004006881001844020000040600003080208000080040c65041100400020a041e00a0400018502008450300502102023121000801002000400000a000082020000a040010000040410000004001090001610100000110010420105800200018110406000008000304488a04806000510088800a08000400000224030040c00a000800084008004158000010480281a24000002001080042230000080100180000200842000040800042256111005000200011060904060222100020800000201040080000000040008a28400002400020a0000226400102400102000200009822100000000c002c088000c008011600e61a00001000011022900040028202400200010500002004022800322000081100820480000055108408b002440800002400880408000321210880002010001000000000201001400004060010810800043001e01083880041860208010c00004100048000880220a00042011000000280000280000015000100010020004010000200281009128820200002085008441100184200020000030990c0030480200004010a010060000008010004002400008000000000a301040080200058008209004011021081001000402400000014080000202a00000011200208d2c000840800000240c0070002009240004010004012288130000200961000003004000252010a0000245120013201050600201a380000004600600200010202a8188220000048001808000486000108000404002000104000000801084050000200021010400400008100181e4500000040002010040c090000000802000080800000002040400020012c00004220100008000800002000800082080200a0222004410012202620650800004000040402000040600040011000001028000508008880010012884080540001020002008021528034180004080110004000004420040040c040c604800040204228401880010000000406000004800000888023000020024808000208000200100808244800000200000034004a08040008010820200084602282808001d41040010e0818a0070009084c080028000031000a000) <<< 16128 ||| (0xa0410480902202010c000148048404680004005000808208c00544800b100e02814e500420002000106100002150004000440012080128050021e0024c0042844802085012800b4000d0200061cc008c001090025880400840044180082008002240800000000000041200248600010408001000205209a0070084120041a0400040040440900c000108002008c00200c010200404008001000004401200000440400012000900044006010040021400000500000b110900100108c00845800000000010200a0000410000009022010420118104400054041004008c00044080200008028800400020023000001294880490420040000911080020201018a3020800c4000012011808c0001000400000000548a50000608000000123020000000800080044008000000010000800200204c604009040a41800101000000049032000a020040001041c20000004200201180819002031400286020188000800200200002a00007a82880801002018028440000a018001000810002080083008000300000000800004011000020000140020004200082000402121000080211001080008c0088000824680480a140419040000426800310800640012400400000010800200000888000620d080010200004084400200040202004300220c11000000010030080040040c015400800920000800001020260000600100001225828100005923021202240020101180100102a82015000800030004000000100000c8000048020000000020001d030000800080180803400088180400110a810100104a000140108700040002000526008000080141200020081400002400009850408001702040044000088801082082009200b80090010200040001000000000401808200000155000a200500120545000018a00004080014042050010000120000021101008446410231002200284008002001402028081000811402a210183010000000800020501807102000601224205000126000420310200938001005060000000120004810280001421401008800410400480008000a180204080000000008508002200044640008204000001000801010000402010090007082824808028800000801110000102810420040002004800004400001000480401100000000002000028000002082000810000308018088200045500022220800000000200028048000066001100011101400041010062000021082014000204802002048001010200510100000c0200040004440e06000080060400008000a0004404002008080014180011002296406000014000000000004a050110080080801500090000220008104080a00000840800000400000800120010418840482000060008101000010000005110600000082000140200018002240144424090410040000 <<< 7936 ||| 0xc80020128840204881540000206000001800084200300801104100002446c100008000002080008022001010020000008a2103400490024200112000121020800001014401e0800000000008800113000004000800050080402240004004402808012090820c18001002010002202880000009000910640100810015004a04000b01000a00100300404004000000000400000080000108000420018190828000000080882400408005041080080010008401010042d1000004000024000008000002004080121100084080830022000020000600001000001020042000200000000100044000e228001004001101001100401a040608010208000009c41080214002400000a0930001100101000000040004020120000000002020808000100003003000204c420024401084012a000054008000000000100032400a20208000008104020000a200900408860080e0200404000100004188300010200080100480801018408000920a400000010400302024402410c80200000822821080000040022000000220001800000200008488000000a802400010002200000000041e80040c2110000088004104000b00040102002082400c0040014000600120408c03052049388000800804002802000c82004006204c900000c804800030080010208843280800040008002001000000021912213000004200000001028280000008000002c0084201020400420040000090080040208002001080f000001080804000008800008000000480b50002000020000000208000808000546240000000000004868004280120108000000084000108010118100800800002801090602104000002004000b0100420000088408002a001800028048014020860300200050020c0081841000000088002000420108180849038000000a110500800002021c200021452d00220300441010001012040100000a000020420200000002000040090080020400120040024000040004010001090040024020008002084180010a001004144008000400000042000804002000840080004020100102800880100000700240000001000200890902020a00441c0040000800000000820042410000020080c4040049c0000480820330000000249a01804080000111840008020880041181000010000209208000243014004131001084061010261210001208080080080002090103022a000000440000a0004080001000200022082200006210000800281a4400000000480800104a801010000200040c00642800080c0280002802008001089190d2a0000464200010200020000800080018004000500154401a008a400e1000c8002008000d000064000040041449100004000030008034002))),
((((0x24ac214b4382810f045b5e9301be89c6489e4a912164e08040285618e24c801411f26829284b19921a050802c2208b1515087508f1c829c9004d1e18a126806c2124140965acca00a8590b4426cf88403331846a43114c908a22a9a050884fa28024dc81024221a4240984993d1220988ff28dc64ab314c438018ca4a66e6071364ad093a106a880045f4c075f5408a629a7a839ab908830b03228020121a808211aa810606b88da6a256022465228006a627a0957e18a020a3802a830d09285aa43a231844c0320044390e602c21245fb28044190100012b10221397162a605323724a480141371c10054084020919308802148121a1826c08b468d0755482722e26e002e206efe237a54217e8b32105203ca532aab982202b21fba86a0e6118b56688324702280821d072b0a00a00925b0a81171030a481273a00c02c17a020bc980473b6325d8580100303681814181303022c4970ac25c867c0294736336e0288040cb54101b2a78a2692211006590000844b40518b14db07e0b60e8294034102b84a0800903b5bab204438630e2679c04aee14084a88dc20002c0de82a1ab0808308a40f6bea38a52e602b32c0d7c2ecc0728ad032221c379e2260213e0632828000000a0091803406a17992f0c1828088101032035030d6969560c00620c410a238e2000a1c201d02c6a2b28218308588413a6100222008216c24a32805a7103c023020107b90f2224208b083940044411907220523803840e00a28052 <<< 4096 ||| 0x2c12901057100096702707080028412b7e132e0e268a00720e6214306c8e80110180812204022640b8361e3456d840a64d10b4342a6081c100bbc9b3097141088085e25919091e50088a204e23200085a4a8e04443648101053747082c10f661404e44010211c50388903002d00400228ac0d01688840130e19c34862a921a40902d41a005c232df929805a00a9002622394050c44006030a15012082c0d2e282202492a0031100a9d140806844e00bd62112303001a40a12a020e17480060a000604444104130098a94168081110252080604384404463433b845e020002a32105220f8080030402010d060011ae186a81008388e010aae80e58291ca0108102102d82c8b4080032b10c208201335a01030e08805048357242c5228d0112d4c448000d4f5c400401909dea90a840703150a082866370e6224048843c78040a638b085038149204728b6bc3498a2b19400a9c0922004c01226245020a2e001610170800201d18678201ad308621ea06362100ca000001811c60040c05115408e2c066845503d022c14801010040b4510000053623c00000a2018500a00228180304058209144701300800080028822ea0d79052084020e88c819a901a2e1921810424411046088241801c0e98c0102f90064f402001b0320e080002504800c1820803802110924416033b82d78be282c202080800e02114509400a110880002) <<< 8192 ||| 0x200e2048c1841000801a45123a04821e104a2512010401a612b6108300142408046806056882e0000d48344050301864850094046000501300900758445428030904c1e22020000126540430ce03a00a121242c02432200812a60092061000180b0e883f472080905d8e1828483002a02a00240320800012643300009b048e3040c1e1460200000041301011514201000d18eb2655006720c820888601831000912014911480ca10008101064053a001840448420044300290a82a40485104066634040aa0002042800104121410010200c2a10408b24a61008543409c400050842d311046900602216001202c0020382d204a890008d010000820588a509206110212320400450540a0130f020a0001500006ca66206900374120a080d1d010868402c404006420802388ac0c00306040700880021566e0a4a02003209025812084d420140000050812553802aa53001068054c3c438610202204c219240042088094042a02206588000020e3012ea8022662585984b244821403405200844082901263806200211802a602082dd48c91820220080118401502c3401403000860104030000c3c040004a01a01003002a804c049412021028a0400a0530002840500197003110c064848c0001208c484a25984064c01148022b4221242c060622b008010e120075c101010881210863a04c8380008028000ad700b91580c02064b21096483908202002820718840820c148403060321880a2301201058260611688752080400cca00800832822700941080640440000c03e048807146014004315002a40a244a080a18340040001024912111892021d0a40602400b0692002084b01002112020020112e458120400c000c45a02764002041aa3418101130425b02a44c104b121510023418606801cca40b410199314000200068283002300a306002910648a02078c10600c00008a07650020a6005282c500070135b8c5700c10201825001006028158405248023861d02a040004534240218030948116202a44046006100c20104600882826a2322501140804912b820c000082e0c3028502059212180918a4003802025428848109c08340858044000412b200be00022241a322870010103285008c101015c01c15000a04716000468800302183c0001200001004c171c1a140028802400200020850240a20400802004008082804619083002873418260e0001180000493810008071b201081200100015be011024e800280180044001204063a004005008000420045a003c048b4008203d0000420490008910482040e81422e123340042201020428004a3b914024203200008e8b984000d291100cc360c0008202000109000841650280580a0240112129110822404401400070842008038125000820a013400c006a01a00480021202601000949101) <<< 16384 ||| ((0xa108a0122013402c60900341c0430e600214484210140140c0248512812268b1030810001c21300088110840014040339000806505a84a5024000200522240081850e02320004d22130006c90008002010a0a08202288212412100000082000040a8d405802e011020020612e0150a2120e980c0a140a4004c8480942120053211ea2800045200e2b40024084004025000244103000012880022086181149400048400201040100020006000004030470045e2010007b004012212000200810406104800500400c020212010010855820ac1200404950885002412258804000a0001022000c042400190b08032200518800468000c0c006800a08310009c01040014c8004012451020890046410e0180800014422000014074808a8102602042070a52004018420422210451802086800400c48c14200200d944801400810a8a340c110231a0025010002a0890100008008b51913600058440b011c0881c9604b38117c20101122600000a0248404a9000002800002024627232087030000400042060086a0b080008200100a0030a6100248842402608282273a0900341106800a022010028408201300101182050c30040200014202010000020e4406840208000010e00aa0998a0008042a00000402800000902a0004080101290004ac5002292402980001000080800a06004222680b300c84a02822398c003a0302904091800821114002002046001100363000a20000101a16002c3000020420201030 <<< 4096 ||| 0x11024011d00122950601c09180a028904042c58800003011008024990250a004c0040050502072008180492a4602023022090024802094041a8830068214449180001810010000080111000149088202008182220406020400021410028708044520901144001630690080010100050005102a0a20414c0008890100c4204c448048810201000b0224281a02000050000a8121c168430011a4000018000818098081402110e04250440020217030100000000100808820934c21000760040102020020051040004040090649141010090401080020000d8c02404a0800811004010008849040010004980090202000801822002031020000309f00002120004a0040e1fa08900022c805000422252404850020380282400804045208c241080000301000100101040008631400013000448a4b046c284250006100000000088000210710900000820000080410842208020034210014736c48a984200520a00f8400010602064414801000006264042000128800248c981020000001c001014042010200620088062a1080000000002600488088401104010f3c00000810006021010290019050221404888003102048a2024002000208213010000080044821800a4089080000020801024a201000909a24001900400081000883e500000020028900490000000002c02102200604424281200a1c24c00400910009021a0000) <<< 7936 ||| 0x110050807022280a60a006102000000080202100224042020022000001020204001406000898025000200402002660003000005a80420884040200800121064400090040250010000000100100a020010000800c2401020a00a08801000070200d4010104082002200220200808204404020001404380024a010000101200922820a56970003100a9180609344800400200500000061080308004804054810000400000000080202018680400c24100200084a100420108500028080a0002020082040010a800001008290542000283201030000020466c9108282480101900b04012001808000410110830000a8400080011812028000a0448814822412580041a000a80411060404002801000008000028404180008440013800080460010000000800808040540000040803001620080042600400045b0062160802a0010003000100b20a946948010000000524822409000000a0801098d00810084b920026080004008004000a50000a00082009281c220803900200d000a0200001000000000400242020070060802100480110028004180040004810100000820000019880001150000100040410001815201009000012002041040000012002000021408444000a020024003880041000800008306410b90120084220442002002101002402210018400520021000101011282041030222000200820000008c0800001008600000100408200010120011a0000000482010040030410010005800001000000900000000000140010840400091a020202080100000800134010228002000000140007000682809020000105810820c028010090410428480404000002101144602ce41c2c804000b0100441886200c838b01000100040202024002000004003844002000200004010a000084020400011c22000a100000821048430000000214022408000008000100201083050400330428800042100400800400000000001188080c000101010000000a441008110000401014644c814000400050000016080c02100890401810400000000c0020a00b204302005000240d808001c022a000a580040128880024280224080001000020006e0800d3820000048501001042008242c94004120280091008000c102204c00c0804010404200a000000000400242223000008011002400004000a08000010021205030d0010000040410002000246000100016d8890000a048812010500040124800058040420022d180820108200000000800200028004920000a04202200003920024000004004200012c00260000580000420043000001040000a4880c2000000000048000100026000148004420a20102000e00020350100012402308102010080908082001081401)) <<< 32512 ||| (((0x122080900088000000000180003310102000c1028080040a4122000121020411888214042000410c003042030021001080300580b000000080050004000081043220016811002808840800800011040800040202040008d260000000000800808040d02880020c001123003002020a2404090148000004000900144004000700080000000400021004021810018800e8008240202048288906000000000001004404041000202900005400800203022014900012008200100080260004810104001c0428146006100080012321484a00100800806e800240010028210008020100000ad20122400000801800102040000400880090400000000011200020800090340000000000a000000000000000610000802c04020011020604000210000000004a040202241c04010402024402000804080100010910000041204240180000800884001421c004480004022004002802000400100130840010000040110400c140000042000181008000804018130200001142842804201010100000002201000c000080000804040000000008318000000040020000016020102200008290000c2045401080c0200104200830201802008502c860000012020000202000022404004104310000700000000400000040001024100c020088c4040000008290400200020002828802089002000020022500810900c80030000140010c080000043004180110205014a0082c00000001200200100000800020000000880204 <<< 4096 ||| 0xb480504080153b800018001300984000100c8200022802020100200000000000220828000210000064113001000000a81000000004801004000840009440093418001201200002000443880800018000140000400001080140040140020480004100001000000280500018800810108410014805818a0001200004200200008c060800200012420808000400008082220000100000031401020040020098c00071029000160002004222052000012404070280110d0400100000200102000002008a0800681100000800000800202108019011804008000800d21000aa0001801120c0004009120040100080000008050001040410c40000000a400081410020000100008008068a8680024a2000000080270281840400000006802058090080a80000002120000000880820984080004000001001600004089902000210200100000800611480a4800808442080000200011400400004e00240808202000412144800140042800000300008001020080000100000000a150250000000200000b410460000910010450080400042400008184482008006a00b00020c08980a13000812030c080400028220908002150139080002000000801005118012050042e6141201011410008800002000404000000900a01484410021000212805000028c21010596007014c0800200000121038008c000c8088140010a0080000a000) <<< 7936 ||| 0x20c80c51041080000001000001417140000040020000000001000100000010420404008000024000061110004050c92010429002140582010c014008004900000c2041800800080021a00421001400100111523300010004000200201028022442320a08040001000800802a0042000000000000001904000401144000400440804010040800008100010081408508421800a004400000100048692480892400104480104018000021221b08000d000000100000804001440004408000324408000000004000200000c01702040052020410085001000020020814d280010100b0002802001400001808880001000300800020000180250020004480040502004000000000044009084110301004040000542001800180003018002040190b0820840c1c00400010000ca0400484000021800010000001842a1000040010010260822100010010220120040080908c0000010480006081400100040050041680101000004886c000400000020120080200000184000000008203980c8000040002091520000000006040c04508030412008000148040080880881e0080800000000403060050800400400180200888180000498112800001a000000200000020002010000000020ac220000000100000400110002440000002000041004480300206490000000c1220c1002100808020440002080080209050400a04040382200880d28000000ca0002002008080201400008000400a4800404208000002884006458025000040020000420cb04000000081484080280000008a100102c0020402080100100101008002020040080200048820a60000018000821880040800000000000000800000030280000a00014080400e00448021040408180001102000080400110200608140124068070018001002024102100000050080c000430000c60800800200800810002800400040100310000000684000204000440804000000040406800009800001008012008800000001c60000000405005300000803004c00000202200000004200400000c10000000000001182910180a0800000b00c1801800840a004140c4040001004011400004022020020281000442300300444040000008008d31000203200412088021800200202002000100008000100870020806040001182000000800022000810800800820c04004080400042021001400808000c04802800201204240000000000048000484040000421800140000462022003041101008088000401040110500300d0028050a092280012420000840a084010000a10404440000000050880410a04110107021000322080420041840800080001080100080844005400220102c0000004000490008002000000008) <<< 16128 ||| (0xa000000011000800008083800202800060002020080002000004008020080000c004000000811040000401002800c200000c64000100100281201100049002041400100010000000808010044105022280002003212400080011206312000100002004000100000010044080820000010010000000808100000808001209c0000302262220011801000a20e1200000008004320042120000000005102020841804100a800000000410800028800000c08000c1804403000480088a202010c0a83010201000800080014000002921000068000804000b02150000000105102100092810060000200020000a00028010080000020010200400000020044410420000004210000108000aa004000208020080802a00810840010052848028084090a00001002000007008078210002804001005c00000e800800100800000088808200040040802009010a8a0401008410400140002208200000400281000040010000980000010680000002020000008010940804180c02000a00042208002450040882010008045000040228900408011002d000100040000561100001008460408900200000000008a00000020000000008101000101000210188080818000c01880000120010184010840080002000014482000240413900000000001001002400050424000214082020000000020001c8000406040800005000010046204c0101005800000000100501a00080008ab0800121200012002004932010080802048000605002000270001010002100100120004400120000800409000000008b010040100060a01000010004810008024490000008002010900200080100108402000282800000041080b0014120400001000000401000000381021021350000882000000000a4000004002c000008000a000000450000000084080a008900200020000804000000002140004081305218206000a00000120803140002054008401008400001090028000000001820880409400002500140000c4023202308a400850650800800615004001002082400801140220261000202005000000001050001d440100004020000100000092214809580044042000704801008600046900400004000002702010300a100100901000014800014100c20000200030a254402a05288400004880100108a050024010800000501014022280010031000000010a0040f000984104104800800000020804018100061108001201020020109800202040008000086100252480020831002804000440800400440442100028248b94020002141200204808008008146000090000200440000860000c1000020481008180002200022000001212800900200028004104080000846300004122021000040a00204320000028103000401000000189002080140080000000000a0000 <<< 7936 ||| 0x10229108200140044808182080005080000450002100008200043804000000a00800000900081200800408020804400040044c82000810084100580000080000018000a0000300841004004002800420804002002080000001000018200010000000100450d00100a14004004500900010c04051000000000000020804008040102000010100008091040010000005210140d0080004001010c204020a103080100000000050200000014004010780280022880000080008100c0000800000402018000c020000008001000820808800458421209000011000002800000100040404020000080050480241822804000802a00100000200102080400200c000908000800040000c18a0242808010000c022400020100200220000810004000004004000000000000800010008000080a008830094008a2801000400400003008000081118330c1548000822080000000942000a0000400200481000168001a44000104002010100048012201a00120040009008902b0408000000010080006022100100088240020140018000101000048040001004202802204808008000000008c00010000082000408000000009000404400000810a0120804041000100002001200100008c401000022028000200000081003000000212040420000101442012100000408101024000000082210892000100c00209015000800103000104250080b4402000c80512020280080224200000000000200000110032d200004492c800000a88000a04188004010201c00002000880000440000000111048c0007252800000018047c0a001000000000004002800004010003000601408002000008000004000281024000040041422001605008008090a000000842800008004800001040200808004100000c0100800800524040008010000004201100020600200084a00002840408021a0020242000000c12001000000151100100200c910800040408000100800215401000010020400a000812014088820018003042010e022000048010200001002a300040080000a0038040460300004000040020000000200001050021000141040040008200800001801004400000000000300004000000501000800003008000c0000040c00018800806001040004040001000001024002101082030020001444001000000080040000080100001000050280108290040084184436602100008001200280020224081000088213056000606000800204a1000021802b208424a30100100004000800001080040000001012400a25402444000400002020000000008480a0c010001120180406002108110108030000010000900020003803500000812213980426200002000800800000c262808c0)))]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checked20 : ok 27 4 16 pre20 tree20 perms20 = true := by decide +kernel
theorem base20 : AdmitsMonotoneEmbedding 20 27 := cert checked20

lemma small (d q : ℕ) (hq : 1 ≤ q) (hq' : q ≤ 14)
    (h : SatisfiesLeafCount d (d + q - 1)) : AdmitsMonotoneEmbedding d (d + q) := by
  interval_cases q
  · exact TreeBounds.subtree (TreeBounds.of_pass 1 0 d hq (by decide +kernel) h) base0
  · exact TreeBounds.subtree (TreeBounds.of_pass 2 2 d hq (by decide +kernel) h) (concat base1 base1)
  · exact TreeBounds.subtree (TreeBounds.of_pass 3 4 d hq (by decide +kernel) h) base4
  · exact TreeBounds.subtree (TreeBounds.of_pass 4 7 d hq (by decide +kernel) h) (pad base7 (by decide))
  · exact TreeBounds.subtree (TreeBounds.of_pass 5 10 d hq (by decide +kernel) h) (pad base10 (by decide))
  · exact TreeBounds.subtree (TreeBounds.of_pass 6 14 d hq (by decide +kernel) h) (concat base7 base7)
  · exact TreeBounds.subtree (TreeBounds.of_pass 7 17 d hq (by decide +kernel) h) (concat base7 base10)
  · exact TreeBounds.subtree (TreeBounds.of_pass 8 20 d hq (by decide +kernel) h) (pad base20 (by decide))
  · exact TreeBounds.subtree (TreeBounds.of_pass 9 23 d hq (by decide +kernel) h) (concat base13 base10)
  · exact TreeBounds.subtree (TreeBounds.of_pass 10 27 d hq (by decide +kernel) h) (concat base20 base7)
  · exact TreeBounds.subtree (TreeBounds.of_pass 11 30 d hq (by decide +kernel) h) (concat base20 base10)
  · exact TreeBounds.subtree (TreeBounds.of_pass 12 33 d hq (by decide +kernel) h) (concat base20 base13)
  · exact TreeBounds.subtree (TreeBounds.of_pass 13 36 d hq (by decide +kernel) h) (concat base20 base16)
  · exact TreeBounds.subtree (TreeBounds.of_pass 14 40 d hq (by decide +kernel) h) (concat base20 base20)
end TreeSmall

theorem OMA.solution : type_of% @OMA.S_mo_168099.main := by
  apply TreeBounds.enough
  intro d q hq h
  by_cases hs : q ≤ 14
  · exact TreeSmall.small d q hq hs h
  by_cases hd : d = 0
  · subst d
    exact TreeSmall.pad TreeSmall.base0 (by omega)
  by_cases he : q = 25 ∨ q = 27 ∨ q = 30 ∨ 32 ≤ q
  · have hb := TreeShift.medium q d he h
    rw [Nat.add_comm d q]
    exact TreeShift.embed q d (by omega) (TreeTail.depth_bound q d hq h) (by omega) hb
  · exact TreeMid.Fast.few q d (by omega) he h
