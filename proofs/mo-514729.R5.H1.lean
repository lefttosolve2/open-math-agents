import OMAReductions.R_mo_514729_R5

/-!
Two-path fibers of weighted Bernoulli sums.
The disjoint-cylinder and conditional variance idea is from @hrishikeshio,
root note #465670. Here the variance argument is pointwise on each pair,
so it needs no probability space or conditional expectation.
-/

open OMA.S_mo_514729 Finset
open scoped BigOperators

noncomputable section
namespace MaskEntropy

abbrev Mask := Finset ℕ
def step (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => a (i+1) - a i

def value (a : ℕ → ℕ) (X : Mask) : ℕ := ∑ i ∈ X, step a i
def wt (m : ℕ) (p : ℝ) (X : Mask) := p^(m - X.card) * (1-p)^X.card
def L (x : ℝ) := x * Real.log x
def M (x y : ℝ) := L (x+y) - L x - L y
def loss (u v : ℕ) (p : ℝ) := M (p^u*(1-p)^v) (p^v*(1-p)^u)
def fiber (a : ℕ → ℕ) (S : Mask) (i : ℕ) := S.powerset.filter fun X => value a X = i

variable {a : ℕ → ℕ} {p : ℝ} {S X Y : Mask}

lemma value_zero (ha : StrictMono a) (X : Mask) : value a X = 0 ↔ X = ∅ := by
  constructor
  · intro h
    by_contra hn
    have pos (i : ℕ) (_ : i ∈ X) : 0 < step a i := by
      cases i with
      | zero => exact Nat.zero_lt_one
      | succ i => exact Nat.sub_pos_of_lt (ha (Nat.lt_succ_self _))
    exact (sum_pos pos (nonempty_iff_ne_empty.mpr hn)).ne' h
  · rintro rfl; simp [value]

lemma value_lt (ha : StrictMono a) (ha0 : a 0 = 2) (n : ℕ)
    (hX : X ⊆ range (n+1)) : value a X < a n := by
  have all (k : ℕ) : value a (range (k+1)) + 1 = a k := by
    induction k with
    | zero => simp [value, step, ha0]
    | succ k ih =>
      rw [value, sum_range_succ, step]
      unfold value at ih
      have hk : a k < a (k+1) := ha (Nat.lt_succ_self k)
      omega
  have hle : value a X ≤ value a (range (n+1)) :=
    sum_le_sum_of_subset_of_nonneg hX fun _ _ _ => Nat.zero_le _
  exact lt_of_le_of_lt hle (Nat.lt_of_succ_le (all n).le)

lemma weights {i : ℕ} (hi : i ∉ S) (hX : X ∈ S.powerset) (p : ℝ) :
    wt (S.card+1) p X = p * wt S.card p X ∧
    wt (S.card+1) p (insert i X) = (1-p) * wt S.card p X := by
  have h := mem_powerset.mp hX
  have he : S.card+1-X.card = S.card-X.card+1 := by have := card_le_card h; omega
  simp only [wt, card_insert_of_notMem (notMem_mono h hi), he, Nat.add_sub_add_right, pow_succ]
  constructor <;> ring

lemma cond_sum (s : Finset Mask) (P : Prop) [Decidable P] (f : Mask → ℝ) :
    (if P then ∑ X ∈ s, f X else 0) = ∑ X ∈ s, if P then f X else 0 := by
  by_cases h : P <;> simp [h]

lemma mass_paths (ha : StrictMono a) (ha0 : a 0 = 2) (p : ℝ) (n i : ℕ) :
    mass a p n i = ∑ X ∈ fiber a (range (n+1)) i, wt (n+1) p X := by
  unfold fiber
  simp only [sum_filter]
  induction n generalizing i with
  | zero =>
    rw [mass, range_add_one, sum_powerset_insert notMem_range_self]
    simp [value, step, wt, eq_comm]
    split_ifs <;> first | rfl | omega | ring
  | succ n ih =>
    rw [mass, range_add_one, sum_powerset_insert notMem_range_self]
    simp_rw [ih]
    rw [cond_sum, cond_sum, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun X hX => ?_
      have w := (weights notMem_range_self hX p).1
      rw [card_range] at w
      rw [w]
      have hv := value_lt ha ha0 n (mem_powerset.mp hX)
      split_ifs <;> first | rfl | omega | ring
    · refine sum_congr rfl fun X hX => ?_
      have w := (weights notMem_range_self hX p).2
      rw [card_range] at w
      rw [w]
      have hv := value_lt ha ha0 n (mem_powerset.mp hX)
      have hval : value a (insert (n+1) X) = a (n+1) - a n + value a X := by
        rw [value, sum_insert (notMem_mono (mem_powerset.mp hX) notMem_range_self), step]
        rfl
      rw [hval]
      have hn : a n < a (n+1) := ha (Nat.lt_succ_self n)
      split_ifs <;> first | rfl | omega | ring


lemma wt_pos (hp : p ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) (X : Mask) : 0 < wt m p X :=
  mul_pos (pow_pos hp.1 _) (pow_pos (sub_pos.mpr hp.2) _)

lemma cube_total (p : ℝ) (S : Mask) :
    (∑ X ∈ S.powerset, wt S.card p X) = 1 := by
  induction S using Finset.induction with
  | empty => simp [wt]
  | @insert i S hi ih =>
    rw [sum_powerset_insert hi, card_insert_of_notMem hi, ← sum_add_distrib]
    refine Eq.trans (sum_congr rfl fun X (hX : X ∈ S.powerset) => ?_) ih
    rw [(weights hi hX p).1, (weights hi hX p).2]
    ring

lemma cube_log (hp : p ∈ Set.Ioo (0:ℝ) 1) (S : Mask) :
    (∑ X ∈ S.powerset, L (wt S.card p X)) = -(S.card:ℝ)*Real.binEntropy p := by
  induction S using Finset.induction with
  | empty => simp [wt, L]
  | @insert i S hi ih =>
    rw [sum_powerset_insert hi, card_insert_of_notMem hi, ← sum_add_distrib]
    have aux (X : Mask) (hX : X ∈ S.powerset) :
        L (wt (S.card+1) p X) + L (wt (S.card+1) p (insert i X)) =
          L (wt S.card p X) - wt S.card p X * Real.binEntropy p := by
      rw [(weights hi hX p).1, (weights hi hX p).2]
      have hx := (wt_pos hp S.card X).ne'
      unfold L Real.binEntropy
      rw [Real.log_mul hp.1.ne' hx, Real.log_mul (sub_pos.mpr hp.2).ne' hx,
        Real.log_inv, Real.log_inv]
      ring
    rw [sum_congr rfl aux, sum_sub_distrib, ← sum_mul, cube_total, ih]
    push_cast
    ring

lemma two_paths (ha : StrictMono a) (ha0 : a 0 = 2) (n : ℕ)
    (h : ∀ i < a n, (2:ℝ)^(n+1) * mass a (1/2) n i ≤ 2)
    (i : ℕ) (hi : i < a n) : (fiber a (range (n+1)) i).card ≤ 2 := by
  have ht := h i hi
  rw [mass_paths ha ha0, mul_sum] at ht
  have aux (X : Mask) (hx : X ∈ fiber a (range (n+1)) i) :
      (2:ℝ)^(n+1) * wt (n+1) (1/2) X = 1 := by
    have hle := card_le_card (mem_powerset.mp (mem_filter.mp hx).1)
    rw [card_range] at hle
    unfold wt
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num, ← pow_add, Nat.sub_add_cancel hle, ← mul_pow]
    norm_num
  rw [sum_congr rfl aux, sum_const, nsmul_eq_mul, mul_one] at ht
  exact_mod_cast ht


/- Each disjoint relation is oriented once by encoding its two sides. A code
also records the mask on the free coordinates, so it gives exactly one pair. -/
abbrev Rel := Mask × Mask
abbrev Code := Σ _ : Rel, Mask

def rels (a : ℕ → ℕ) (S : Mask) : Finset Rel :=
  (S.powerset ×ˢ S.powerset).filter fun r =>
    Disjoint r.1 r.2 ∧ value a r.1 = value a r.2 ∧ Encodable.encode r.1 < Encodable.encode r.2

def free (S : Mask) (r : Rel) := S \ (r.1 ∪ r.2)
def codes (a : ℕ → ℕ) (S : Mask) : Finset Code :=
  (rels a S).sigma fun r => (free S r).powerset

def fstM (c : Code) := c.1.1 ∪ c.2
def sndM (c : Code) := c.1.2 ∪ c.2
def splitM (X Y : Mask) : Code := ⟨(X \ Y, Y \ X), X ∩ Y⟩
def dest (a : ℕ → ℕ) (c : Code) := value a (fstM c)

variable {r : Rel} {c : Code} {i : ℕ}

lemma rel_info (h : r ∈ rels a S) :
    r.1 ⊆ S ∧ r.2 ⊆ S ∧ Disjoint r.1 r.2 ∧
    value a r.1 = value a r.2 ∧ Encodable.encode r.1 < Encodable.encode r.2 := by
  simpa only [rels, mem_filter, mem_product, mem_powerset, and_assoc] using h

lemma rel_pos (ha : StrictMono a) (h : r ∈ rels a S) :
    r.1.Nonempty ∧ r.2.Nonempty := by
  obtain ⟨_, _, _, eq, lt⟩ := rel_info h
  have h0 : r.1 = ∅ ↔ r.2 = ∅ := by rw [← value_zero ha, eq, value_zero ha]
  have hn : r.1 ≠ ∅ := fun he => lt.ne (congrArg Encodable.encode (he.trans (h0.mp he).symm))
  exact ⟨nonempty_iff_ne_empty.mpr hn, nonempty_iff_ne_empty.mpr (mt h0.mpr hn)⟩

lemma ctx_info (ht : X ⊆ free S r) :
    X ⊆ S ∧ Disjoint r.1 X ∧ Disjoint r.2 X := by
  refine ⟨fun i hi => (mem_sdiff.mp (ht hi)).1, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  · exact fun _ hu hx => (mem_sdiff.mp (ht hx)).2 (mem_union_left _ hu)
  · exact fun _ hv hx => (mem_sdiff.mp (ht hx)).2 (mem_union_right _ hv)

lemma decode (h : c ∈ codes a S) :
    splitM (fstM c) (sndM c) = c ∧
    Encodable.encode (fstM c \ sndM c) < Encodable.encode (sndM c \ fstM c) := by
  rcases c with ⟨⟨U,V⟩,T⟩
  obtain ⟨hr,ht⟩ := mem_sigma.mp h
  obtain ⟨_,_,huv,_,lt⟩ := rel_info hr
  obtain ⟨_,hut,hvt⟩ := ctx_info (mem_powerset.mp ht)
  have eq : (U ∪ T) \ (V ∪ T) = U := by
    ext i
    simp only [mem_sdiff, mem_union]
    have h1 : i ∈ U → i ∉ V := fun hi => disjoint_left.mp huv hi
    have h2 : i ∈ U → i ∉ T := fun hi => disjoint_left.mp hut hi
    tauto
  have eq' : (V ∪ T) \ (U ∪ T) = V := by
    ext i
    simp only [mem_sdiff, mem_union]
    have h1 : i ∈ V → i ∉ U := fun hi => disjoint_left.mp huv.symm hi
    have h2 : i ∈ V → i ∉ T := fun hi => disjoint_left.mp hvt hi
    tauto
  have both : (U ∪ T) ∩ (V ∪ T) = T := by
    ext i
    simp only [mem_inter, mem_union]
    have h1 : i ∈ U → i ∉ V := fun hi => disjoint_left.mp huv hi
    tauto
  simpa only [splitM, fstM, sndM, eq, eq', both, true_and, and_self] using
    And.intro (rfl : (⟨(U,V),T⟩ : Code) = ⟨(U,V),T⟩) lt

lemma endpoints (h : c ∈ codes a S) :
    fstM c ∈ fiber a S (dest a c) ∧ sndM c ∈ fiber a S (dest a c) ∧ fstM c ≠ sndM c := by
  obtain ⟨hr,ht⟩ := mem_sigma.mp h
  obtain ⟨hu,hv,_,eq,_⟩ := rel_info hr
  obtain ⟨hs,hut,hvt⟩ := ctx_info (mem_powerset.mp ht)
  refine ⟨mem_filter.mpr ⟨mem_powerset.mpr (union_subset hu hs), rfl⟩,
    mem_filter.mpr ⟨mem_powerset.mpr (union_subset hv hs), ?_⟩, ?_⟩
  · unfold dest fstM sndM value
    rw [sum_union hvt, sum_union hut, show (∑ j ∈ c.1.1, step a j) = ∑ j ∈ c.1.2, step a j from eq]
  · intro he
    have lt := (decode h).2
    rw [he] at lt
    exact (lt_irrefl _ lt)

lemma split_exists (hx : X ∈ fiber a S i) (hy : Y ∈ fiber a S i)
    (hlt : Encodable.encode (X \ Y) < Encodable.encode (Y \ X)) :
    ∃ c ∈ codes a S, dest a c = i := by
  obtain ⟨hs,ex⟩ := mem_filter.mp hx
  obtain ⟨ht,ey⟩ := mem_filter.mp hy
  have fx : (X \ Y) ∪ (X ∩ Y) = X := by ext; simp only [mem_sdiff, mem_union, mem_inter]; tauto
  have fy : (Y \ X) ∪ (X ∩ Y) = Y := by ext; simp only [mem_sdiff, mem_union, mem_inter]; tauto
  have dx : Disjoint (X \ Y) (X ∩ Y) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_inter.mp k).2
  have dy : Disjoint (Y \ X) (X ∩ Y) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_inter.mp k).1
  have hval : value a (X \ Y) = value a (Y \ X) := by
    apply Nat.add_right_cancel (m := value a (X ∩ Y))
    unfold value
    rw [← sum_union dx, ← sum_union dy, fx, fy]
    exact ex.trans ey.symm
  refine ⟨splitM X Y, mem_sigma.mpr ⟨?_, mem_powerset.mpr ?_⟩, ?_⟩
  · refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp hs)),
      mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp ht))⟩, ?_, hval, hlt⟩
    exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1
  · intro j hj
    exact mem_sdiff.mpr ⟨mem_powerset.mp hs (mem_inter.mp hj).1,
      fun bad => (mem_union.mp bad).elim (fun h => disjoint_left.mp dx h hj)
        (fun h => disjoint_left.mp dy h hj)⟩
  · simpa only [dest, fstM, splitM, fx] using ex


variable {N : ℕ}

structure Good (a : ℕ → ℕ) (S : Mask) (N : ℕ) : Prop where
  inc : StrictMono a
  bound : ∀ X ∈ S.powerset, value a X ∈ range N
  few : ∀ i ∈ range N, (fiber a S i).card ≤ 2

lemma Good.inside (g : Good a S N) (hc : c ∈ codes a S) : dest a c ∈ range N :=
  g.bound _ (mem_filter.mp (endpoints hc).1).1

lemma Good.pair (g : Good a S N) (h : c ∈ codes a S) :
    fiber a S (dest a c) = {fstM c, sndM c} := by
  obtain ⟨hx,hy,ne⟩ := endpoints h
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · intro X hX
    simp only [mem_insert, mem_singleton] at hX
    exact hX.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)
  · rw [card_pair_eq_two_iff.mpr ne]
    exact g.few _ (g.inside h)

lemma Good.unique (g : Good a S N) : Set.InjOn (dest a) ↑(codes a S) := by
  intro c hc d hd eq
  obtain ⟨hx,hy,ne⟩ := endpoints hc
  rw [eq, g.pair hd] at hx hy
  simp only [mem_insert,mem_singleton] at hx hy
  have hc' := decode hc
  have hd' := decode hd
  rcases hx with x|x <;> rcases hy with y|y
  · exact (ne (x.trans y.symm)).elim
  · rw [← hc'.1, x,y, hd'.1]
  · have lt := hc'.2
    rw [x,y] at lt
    exact (lt_asymm lt hd'.2).elim
  · exact (ne (x.trans y.symm)).elim

lemma singleton_off (hi : i ∉ (codes a S).image (dest a)) :
    (fiber a S i).card ≤ 1 := by
  apply card_le_one.mpr
  intro X hx Y hy
  have no : ¬ ∃ c ∈ codes a S, dest a c = i := fun h => hi (mem_image.mpr h)
  rcases lt_trichotomy (Encodable.encode (X \ Y)) (Encodable.encode (Y \ X)) with h|h|h
  · exact (no (split_exists hx hy h)).elim
  · have eq := Encodable.encode_injective h
    ext j
    have hj : j ∈ X \ Y ↔ j ∈ Y \ X := by rw [eq]
    simp only [mem_sdiff] at hj
    tauto
  · exact (no (split_exists hy hx h)).elim

lemma Good.sub (g : Good a S N) : (codes a S).image (dest a) ⊆ range N :=
  image_subset_iff.mpr (fun _ hc => g.inside hc)

lemma Good.collect (g : Good a S N) (f : ℕ → ℝ)
    (hz : ∀ i ∈ range N, (fiber a S i).card ≤ 1 → f i = 0) :
    (∑ i ∈ range N, f i) = ∑ c ∈ codes a S, f (dest a c) := by
  rw [← sum_image g.unique]
  exact (sum_subset g.sub
    (fun i hi hx => hz i hi (singleton_off hx))).symm

lemma Good.charge (g : Good a S N) (f : Mask → ℝ) (hf : ∀ X, 0 ≤ f X) :
    (∑ c ∈ codes a S, (f (fstM c) + f (sndM c))) ≤ ∑ X ∈ S.powerset, f X := by
  let b := fun i => ∑ X ∈ fiber a S i, f X
  have hb : ∑ i ∈ range N, b i = ∑ X ∈ S.powerset, f X :=
    sum_fiberwise_of_maps_to g.bound f
  rw [← hb]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    g.sub (fun i _ _ => show 0 ≤ b i from sum_nonneg fun X _ => hf X))
  rw [sum_image g.unique]
  refine le_of_eq (sum_congr rfl fun c hc => ?_)
  unfold b
  rw [g.pair hc, sum_pair (endpoints hc).2.2]

lemma Good.raw_loss (g : Good a S N) (f : Mask → ℝ) :
    (∑ i ∈ range N, L (∑ X ∈ fiber a S i, f X)) - (∑ X ∈ S.powerset, L (f X)) =
      ∑ c ∈ codes a S, M (f (fstM c)) (f (sndM c)) := by
  have hh : ∑ i ∈ range N, ∑ X ∈ fiber a S i, L (f X) = ∑ X ∈ S.powerset, L (f X) :=
    sum_fiberwise_of_maps_to g.bound (fun X => L (f X))
  rw [← hh, ← sum_sub_distrib, g.collect]
  · refine sum_congr rfl fun c hc => ?_
    rw [g.pair hc, sum_pair (endpoints hc).2.2, sum_pair (endpoints hc).2.2]
    unfold M
    ring
  · intro i _ h
    rcases Nat.eq_zero_or_pos (fiber a S i).card with z|pos
    · simp [card_eq_zero.mp z, L]
    · obtain ⟨X, hx⟩ := card_eq_one.mp (le_antisymm h pos)
      simp [hx]


def width (r : Rel) := r.1.card + r.2.card
def prob (r : Rel) := 2 / (2:ℝ)^width r
def gap (r : Rel) := ((r.1.card:ℝ) - r.2.card)^2

lemma span (hr : r ∈ rels a S) : (free S r).card + width r = S.card := by
  obtain ⟨hu,hv,hd,_,_⟩ := rel_info hr
  have sub := union_subset hu hv
  rw [free, width, ← card_union_of_disjoint hd, card_sdiff_of_subset sub]
  exact Nat.sub_add_cancel (card_le_card sub)

lemma common_weight {m u v t : ℕ} (hm : t + (u+v) = m)
    (T U : Mask) (ht : T.card ≤ t) (hu : U.card = u) (hd : Disjoint U T) (p : ℝ) :
    wt m p (U ∪ T) = wt t p T * (p^v*(1-p)^u) := by
  rw [wt, card_union_of_disjoint hd, hu, show m - (u + T.card) = (t - T.card) + v by omega,
    pow_add, pow_add, wt]
  ring

lemma context_loss (hr : r ∈ rels a S) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    (∑ T ∈ (free S r).powerset,
      M (wt S.card p (r.1 ∪ T)) (wt S.card p (r.2 ∪ T))) = loss r.1.card r.2.card p := by
  have hs : (free S r).card + (r.1.card + r.2.card) = S.card := span hr
  have hs' : (free S r).card + (r.2.card + r.1.card) = S.card := by rw [Nat.add_comm r.2.card, hs]
  calc
    _ = ∑ T ∈ (free S r).powerset, wt (free S r).card p T * loss r.1.card r.2.card p := by
      refine sum_congr rfl fun T hT => ?_
      have sub := mem_powerset.mp hT
      obtain ⟨_,hut,hvt⟩ := ctx_info sub
      rw [common_weight hs T _ (card_le_card sub) rfl hut,
        common_weight hs' T _ (card_le_card sub) rfl hvt]
      have h0 := hp.1
      have h1 := sub_pos.mpr hp.2
      have sc : M (wt (free S r).card p T * (p^r.2.card*(1-p)^r.1.card))
          (wt (free S r).card p T * (p^r.1.card*(1-p)^r.2.card)) =
          wt (free S r).card p T * M (p^r.2.card*(1-p)^r.1.card) (p^r.1.card*(1-p)^r.2.card) :=
        SolverBPair.M_scale (wt_pos hp _ _) (by positivity) (by positivity)
      rw [sc]
      unfold loss M
      rw [add_comm (p^r.2.card*(1-p)^r.1.card)]
      ring
    _ = _ := by rw [← sum_mul, cube_total, one_mul]

lemma code_loss (a : ℕ → ℕ) (S : Mask) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    (∑ c ∈ codes a S, M (wt S.card p (fstM c)) (wt S.card p (sndM c))) =
    ∑ r ∈ rels a S, loss r.1.card r.2.card p := by
  rw [codes, sum_sigma]
  exact sum_congr rfl fun _ hr => context_loss hr hp

lemma code_sum (a : ℕ → ℕ) (S : Mask) (F : Rel → ℝ) :
    (∑ r ∈ rels a S, prob r * F r) * 2^S.card =
    ∑ c ∈ codes a S, 2 * F c.1 := by
  rw [codes, sum_sigma, sum_mul]
  refine sum_congr rfl fun r hr => ?_
  change prob r * F r * 2^S.card = ∑ _T ∈ (free S r).powerset, 2 * F r
  rw [sum_const, nsmul_eq_mul, card_powerset]
  push_cast
  rw [prob, ← span hr, pow_add]
  have hn : (2:ℝ)^width r ≠ 0 := by positivity
  field_simp


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos578.erdos_578.lean#L1179-L1219 (via LTS Wiki)
theorem sum_powerset_doubled_deviation_sq
    {α : Type*} (U : Finset α) :
    (∑ S ∈ U.powerset,
        ((2 : ℝ) * S.card - U.card) ^ 2) =
      (U.card : ℝ) * 2 ^ U.card := by
  classical
  induction U using Finset.induction with
  | empty => simp
  | @insert a U ha ih =>
      rw [Finset.sum_powerset_insert ha]
      simp only [Finset.card_insert_of_notMem ha]
      have hcard (S : Finset α) (hS : S ∈ U.powerset) :
          (insert a S).card = S.card + 1 := by
        rw [Finset.card_insert_of_notMem]
        exact fun haS => ha ((Finset.mem_powerset.mp hS) haS)
      calc
        (∑ S ∈ U.powerset,
            ((2 : ℝ) * S.card - ((U.card + 1 : ℕ) : ℝ)) ^ 2) +
            ∑ S ∈ U.powerset,
              ((2 : ℝ) * (insert a S).card - ((U.card + 1 : ℕ) : ℝ)) ^ 2 =
          ∑ S ∈ U.powerset,
            (2 * ((2 : ℝ) * S.card - U.card) ^ 2 + 2) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro S hS
              rw [hcard S hS]
              push_cast
              ring
        _ = 2 * (∑ S ∈ U.powerset,
              ((2 : ℝ) * S.card - U.card) ^ 2) +
            2 * (U.powerset.card : ℝ) := by
              simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
              simp [mul_comm]
        _ = 2 * ((U.card : ℝ) * 2 ^ U.card) + 2 * 2 ^ U.card := by
              rw [ih, Finset.card_powerset]
              norm_cast
        _ = ((U.card + 1 : ℕ) : ℝ) * 2 ^ (U.card + 1) := by
              push_cast
              rw [pow_succ]
              norm_cast
              ring

lemma pair_charge (X Y : Mask) (m : ℝ) :
    2*((X.card:ℝ)-Y.card)^2 ≤ (2*(X.card:ℝ)-m)^2 + (2*(Y.card:ℝ)-m)^2 := by
  nlinarith [sq_nonneg ((X.card:ℝ) + Y.card - m)]

lemma Good.variance (g : Good a S N) :
    (∑ r ∈ rels a S, prob r * gap r) ≤ (S.card : ℝ) := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^S.card by positivity)
  rw [code_sum, ← sum_powerset_doubled_deviation_sq]
  refine le_trans ?_ (g.charge (fun X => (2 * (X.card:ℝ) - S.card)^2)
    (fun _ => sq_nonneg _))
  refine sum_le_sum fun c hc => ?_
  obtain ⟨_,hut,hvt⟩ := ctx_info (mem_powerset.mp (mem_sigma.mp hc).2)
  have h := pair_charge (fstM c) (sndM c) S.card
  rw [fstM, sndM, card_union_of_disjoint hut, card_union_of_disjoint hvt] at h ⊢
  unfold gap
  push_cast at h ⊢
  linarith

lemma Good.size (g : Good a S N) (hs : 0 < S.card) :
    (∑ r ∈ rels a S, prob r * (width r : ℝ)) < (S.card : ℝ) := by
  let f := fun X : Mask => if X = ∅ then (0 : ℝ) else (S.card:ℝ)
  apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ 2^S.card by positivity)
  rw [code_sum]
  have h : (∑ c ∈ codes a S, 2 * (width c.1 : ℝ)) ≤ ∑ X ∈ S.powerset, f X := by
    refine le_trans (sum_le_sum fun c hc => ?_) (g.charge f (fun X => by
      unfold f; split <;> positivity))
    obtain ⟨hu,hv⟩ := rel_pos g.inc (mem_sigma.mp hc).1
    have hx := (hu.mono (show c.1.1 ⊆ fstM c from subset_union_left)).ne_empty
    have hy := (hv.mono (show c.1.2 ⊆ sndM c from subset_union_left)).ne_empty
    have hw : width c.1 ≤ S.card := by have := span (mem_sigma.mp hc).1; omega
    simp only [f, if_neg hx, if_neg hy]
    linarith [show (width c.1:ℝ) ≤ S.card by exact_mod_cast hw]
  refine lt_of_le_of_lt h ?_
  calc
    _ < ∑ _X ∈ S.powerset, (S.card:ℝ) := by
      apply sum_lt_sum
      · intro X _
        unfold f
        split <;> simp
      · exact ⟨∅, by simp, by simp [f, hs]⟩
    _ = _ := by simp [mul_comm]


lemma entropy_eq (ha : StrictMono a) (ha0 : a 0 = 2) (n : ℕ)
    (g : Good a (range (n+1)) (a n)) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    entropy a n p = ((range (n+1)).card : ℝ) * Real.binEntropy p -
      ∑ r ∈ rels a (range (n+1)), loss r.1.card r.2.card p := by
  have h := g.raw_loss (wt (range (n+1)).card p)
  rw [code_loss a _ hp, cube_log hp, card_range] at h
  unfold entropy
  simp_rw [mass_paths ha ha0 p n]
  rw [card_range]
  unfold L at h
  linarith

lemma fin_sum (D : Finset Rel) (e : Fin D.card ≃ ↥D) (F : Rel → ℝ) :
    (∑ i, F (e i)) = ∑ r ∈ D, F r := by
  exact (Equiv.sum_comp e (fun x => F x.val)).trans (sum_attach D F)

end MaskEntropy

open MaskEntropy

theorem OMA.solution : OMA.R_mo_514729_R5.H1 := by
  intro a ha ha0 n hf
  let S := range (n+1)
  let D := rels a S
  have hs : S.card = n+1 := card_range _
  have g : Good a S (a n) :=
    ⟨ha, fun _ hx => mem_range.mpr (value_lt ha ha0 n (mem_powerset.mp hx)),
      fun i hi => two_paths ha ha0 n hf i (mem_range.mp hi)⟩
  let e : Fin D.card ≃ ↥D := (equivFin D).symm
  refine ⟨D.card, fun i => (e i).val.1.card, fun i => (e i).val.2.card, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hu,hv⟩ := rel_pos ha (e i).property
    exact Nat.add_le_add (card_pos.mpr hu) (card_pos.mpr hv)
  · change (∑ i, prob (e i).val * (width (e i).val : ℝ)) < ((n+1:ℕ):ℝ)
    rw [fin_sum D e (fun r => prob r * (width r : ℝ)), ← hs]
    exact g.size (by rw [hs]; omega)
  · change (∑ i, prob (e i).val * gap (e i).val) ≤ ((n+1:ℕ):ℝ)
    rw [fin_sum D e (fun r => prob r * gap r), ← hs]
    exact g.variance
  · intro p hp
    change entropy a n p = ((n+1:ℕ):ℝ) * Real.binEntropy p -
      ∑ i, loss (e i).val.1.card (e i).val.2.card p
    rw [fin_sum D e (fun r => loss r.1.card r.2.card p)]
    simpa only [card_range] using entropy_eq ha ha0 n g hp
