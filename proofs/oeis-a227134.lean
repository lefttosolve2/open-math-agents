import OMAStatements.S_oeis_a227134

-- Problem: oeis-a227134
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a227134.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A227134
open OMA.S_oeis_a227134

def Alt : Bool → List ℕ → Prop
  | _, [] => True
  | _, [_] => True
  | b, x :: y :: ys => (if b then x < y else x ≤ y) ∧ Alt (!b) (y :: ys)

def GoodL (b : Bool) (xs : List ℕ) : Prop :=
  ∀ v ∈ xs, xs.count v ≤ 2 ∧
    (xs.count v = 2 → (xs.filter (· < v)).length % 2 = b.toNat)

theorem goodL_cons (b : Bool) (x : ℕ) (xs : List ℕ)
    (hmin : ∀ v ∈ xs, x ≤ v) :
    GoodL b (x :: xs) ↔ GoodL (!b) xs ∧ (x ∈ xs → b = false) := by
  have hz : xs.filter (· < x) = [] := List.filter_eq_nil_iff.mpr (by
    intro v hv
    simpa using not_lt_of_ge (hmin v hv))
  have changeBit (v : ℕ) (hv : v ∈ xs) (hne : v ≠ x) :
      ((x :: xs).count v ≤ 2 ∧ ((x :: xs).count v = 2 →
          ((x :: xs).filter (· < v)).length % 2 = b.toNat)) ↔
      (xs.count v ≤ 2 ∧ (xs.count v = 2 →
          (xs.filter (· < v)).length % 2 = (!b).toNat)) := by
    have hlt := lt_of_le_of_ne (hmin v hv) hne.symm
    simp [hne.symm, hlt]
    cases b <;> simp <;> omega
  constructor
  · intro h
    have hx := h x (by simp)
    simp [hz] at hx
    constructor
    · intro v hv
      by_cases e : v = x
      · subst v
        constructor <;> omega
      · exact (changeBit v hv e).mp (h v (by simp [hv]))
    · intro hmem
      have hp := List.count_pos_iff.mpr hmem
      have hc : xs.count x + 1 = 2 := by omega
      have he := (h x (by simp)).2 (by simpa using hc)
      cases b with
      | false => rfl
      | true => simp [hz] at he
  · rintro ⟨h, hb⟩ v hv
    by_cases he : v = x
    · subst v
      by_cases hm : x ∈ xs
      · specialize hb hm
        subst b
        have hxx := h x hm
        simp [hz] at hxx
        simp [hz]
        omega
      · simp [List.count_eq_zero_of_not_mem hm]
    · have hm := (List.mem_cons.mp hv).resolve_left he
      exact (changeBit v hm he).mpr (h v hm)

theorem alt_pairwise {b : Bool} {xs : List ℕ} (h : Alt b xs) : xs.Pairwise (· ≤ ·) := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      obtain ⟨hxy, htail⟩ := h
      have hp := ih htail
      have hle : x ≤ y := by
        cases b <;> simp_all
        omega
      refine List.pairwise_cons.mpr ⟨?_, hp⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hle
      · exact hle.trans ((List.pairwise_cons.mp hp).1 v hv)

theorem alt_iff_goodL (b : Bool) (xs : List ℕ) (hs : xs.Pairwise (· ≤ ·)) :
    Alt b xs ↔ GoodL b xs := by
  induction xs generalizing b with
  | nil => simp [GoodL, Alt]
  | cons x xs ih =>
    obtain ⟨hmin, ht⟩ := List.pairwise_cons.mp hs
    rw [goodL_cons _ _ _ hmin, ← ih (!b) ht]
    cases xs with
    | nil => simp [Alt]
    | cons y ys =>
      change ((if b then x < y else x ≤ y) ∧ Alt (!b) (y :: ys)) ↔ _
      have hle := hmin y (by simp)
      have heq : x ∈ y :: ys ↔ x = y := by
        constructor
        · intro hm
          rcases List.mem_cons.mp hm with h | h
          · exact h
          · exact Nat.le_antisymm hle ((List.pairwise_cons.mp ht).1 x h)
        · rintro rfl
          simp
      rw [heq]
      cases b <;> simp [hle]
      grind

theorem alt_zero_iff (xs : List ℕ) :
    Alt true (0 :: xs) ↔ (∀ v ∈ xs, 0 < v) ∧ Alt false xs := by
  cases xs with
  | nil => simp [Alt]
  | cons y ys =>
    change (0 < y ∧ Alt false (y :: ys)) ↔ _
    constructor
    · rintro ⟨hy, ht⟩
      refine ⟨?_, ht⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hy
      · exact lt_of_lt_of_le hy ((List.pairwise_cons.mp (alt_pairwise ht)).1 v hv)
    · rintro ⟨hp, ht⟩
      exact ⟨hp y (by simp), ht⟩

abbrev PositiveRows (b : Bool) (n : ℕ) :=
  {xs : List ℕ // (∀ v ∈ xs, 0 < v) ∧ Alt b xs ∧ xs.sum = n}

theorem goodL_coe (b : Bool) (xs : List ℕ) :
    GoodL b xs ↔ ∀ v ∈ (xs : Multiset ℕ), (xs : Multiset ℕ).count v ≤ 2 ∧
      ((xs : Multiset ℕ).count v = 2 →
        ((xs : Multiset ℕ).filter (· < v)).card % 2 = b.toNat) := by
  simp [GoodL]

def sortedPart (b : Bool) (n : ℕ) :
    {p : n.Partition // Good b.toNat p} ≃ PositiveRows b n where
  toFun p := by
    let s := p.1.parts.sort (· ≤ ·)
    have he : (s : Multiset ℕ) = p.1.parts := Multiset.sort_eq _ _
    have hg : GoodL b s := (goodL_coe b s).mpr (by rw [he]; exact p.2)
    refine ⟨s, ?_, (alt_iff_goodL b s (Multiset.pairwise_sort _ _)).mpr hg, ?_⟩
    · intro v hv
      exact p.1.parts_pos ((Multiset.mem_sort _).mp hv)
    · rw [← Multiset.sum_coe, he, p.1.parts_sum]
  invFun s := by
    refine ⟨⟨s.1, fun hv => s.2.1 _ hv, by simpa using s.2.2.2⟩, ?_⟩
    exact (goodL_coe b s.1).mp ((alt_iff_goodL b s.1 (alt_pairwise s.2.2.1)).mp s.2.2.1)
  left_inv p := Subtype.ext (Nat.Partition.ext (Multiset.sort_eq _ _))
  right_inv s := by
    apply Subtype.ext
    change (s.1 : Multiset ℕ).sort (· ≤ ·) = s.1
    rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self _ (alt_pairwise s.2.2.1)

abbrev AltWeight (n : ℕ) := {z : List ℕ // Alt true z ∧ z.sum = n}

def joinRows {n : ℕ} : Sum (PositiveRows false n) (PositiveRows true n) → AltWeight n
  | .inl s => ⟨0 :: s.1, (alt_zero_iff _).mpr ⟨s.2.1, s.2.2.1⟩, by simpa using s.2.2.2⟩
  | .inr s => ⟨s.1, s.2.2⟩

theorem joinRows_injective (n : ℕ) : Function.Injective (@joinRows n) := by
  intro u v huv
  have he := congrArg Subtype.val huv
  cases u with
  | inl s =>
    cases v with
    | inl t =>
      apply congrArg Sum.inl
      exact Subtype.ext (List.cons.inj he).2
    | inr t =>
      change 0 :: s.1 = t.1 at he
      have hz := t.2.1 0 (by rw [← he]; simp)
      omega
  | inr s =>
    cases v with
    | inl t =>
      change s.1 = 0 :: t.1 at he
      have hz := s.2.1 0 (by rw [he]; simp)
      omega
    | inr t => exact congrArg Sum.inr (Subtype.ext he)

theorem joinRows_surjective (n : ℕ) : Function.Surjective (@joinRows n) := by
  rintro ⟨z, ha, hn⟩
  cases z with
  | nil => exact ⟨.inr ⟨[], by simp, ha, hn⟩, rfl⟩
  | cons x xs =>
    cases x with
    | zero =>
      obtain ⟨hp, ht⟩ := (alt_zero_iff xs).mp ha
      exact ⟨.inl ⟨xs, hp, ht, by simpa using hn⟩, rfl⟩
    | succ x =>
      refine ⟨.inr ⟨_, ?_, ha, hn⟩, rfl⟩
      intro v hv
      rcases List.mem_cons.mp hv with hv | hv
      · omega
      · have hle := (List.pairwise_cons.mp (alt_pairwise ha)).1 v hv
        omega

noncomputable def partitionEquiv (n : ℕ) :
    Sum {p : n.Partition // Good 0 p} {p : n.Partition // Good 1 p} ≃ AltWeight n :=
  ((sortedPart false n).sumCongr (sortedPart true n)).trans
    (Equiv.ofBijective joinRows ⟨joinRows_injective n, joinRows_surjective n⟩)

theorem finishCard (n : ℕ)
    (e : AltWeight n ≃ ↥((Finset.range (n+1)).powerset.filter fun S => perim S = n)) :
    OMA.S_oeis_a227134.A227134 n + A227135 n = A182372 n := by
  classical
  have h := Fintype.card_congr ((partitionEquiv n).trans e)
  simpa [Fintype.card_subtype, OMA.S_oeis_a227134.A227134, A227135, A182372] using h

end A227134

namespace A227134

open OMA.S_oeis_a227134

/-- Runs in order of decreasing value. Each pair stores the excess gap before
its left endpoint and the distance between its two endpoints. -/
abbrev Runs := List (ℕ × ℕ)

/-- First possible start of a run above the ones already present. -/
def origin : Runs → ℕ
  | [] => 0
  | (g,d) :: rs => origin rs + g + d + 2

def points : Runs → Finset ℕ
  | [] => ∅
  | (g,d) :: rs => points rs ∪ Finset.Icc (origin rs + g) (origin rs + g + d)

theorem below_origin {rs : Runs} {x : ℕ} (h : x ∈ points rs) : x + 2 ≤ origin rs := by
  induction rs generalizing x with
  | nil => simp [points] at h
  | cons p rs ih =>
    rcases p with ⟨g,d⟩
    simp only [points, Finset.mem_union, Finset.mem_Icc] at h
    rcases h with h | h
    · have := ih h
      simp only [origin]
      omega
    · simp only [origin]
      omega

def edge (S : Finset ℕ) : Finset ℕ :=
  S.filter fun x => x = 0 ∨ x - 1 ∉ S ∨ x + 1 ∉ S

theorem edge_add {S : Finset ℕ} {a d : ℕ} (hs : ∀ x ∈ S, x+2 ≤ a) :
    edge (S ∪ Finset.Icc a (a+d)) = edge S ∪ {a, a+d} := by
  ext x
  simp only [edge, Finset.mem_filter, Finset.mem_union, Finset.mem_Icc,
    Finset.mem_insert, Finset.mem_singleton]
  have h1 := hs x
  have h2 := hs (x-1)
  have h3 := hs (x+1)
  by_cases hx : x ∈ S <;> by_cases hl : x-1 ∈ S <;> by_cases hr : x+1 ∈ S <;> grind

def face : Runs → ℕ
  | [] => 0
  | (g,d) :: rs => face rs + (origin rs + g) + (if d = 0 then 0 else origin rs + g + d)

theorem perimeter_points (rs : Runs) : perim (points rs) = face rs := by
  induction rs with
  | nil => simp [points,face,perim]
  | cons p rs ih =>
    rcases p with ⟨g,d⟩
    change (∑ x ∈ edge (points rs ∪ Finset.Icc _ _), x) = _
    have hs : ∀ x ∈ points rs, x + 2 ≤ origin rs + g := fun x h => by
      have := below_origin h
      omega
    rw [edge_add hs]
    have hdj : Disjoint (edge (points rs)) {origin rs + g, origin rs + g + d} := by
      simp only [Finset.disjoint_left, edge, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton]
      intro x h
      have := hs x h.1
      omega
    rw [Finset.sum_union hdj]
    change perim (points rs) + _ = _
    rw [ih]
    by_cases hz : d = 0
    · subst d
      simp [face]
    · simp [face,hz,add_assoc]

theorem points_cons_ne (p : ℕ × ℕ) (rs : Runs) : points (p :: rs) ≠ ∅ := by
  have h : origin rs + p.1 ∈ points (p :: rs) := by simp [points]
  exact fun he => by simp [he] at h

theorem separate_last {S T : Finset ℕ} {a b c d : ℕ}
    (ha : a ≤ b) (hc : c ≤ d) (hs : ∀ x ∈ S, x+2 ≤ a)
    (ht : ∀ x ∈ T, x+2 ≤ c)
    (he : S ∪ Finset.Icc a b = T ∪ Finset.Icc c d) : a=c ∧ b=d ∧ S=T := by
  have H (x : ℕ) : (x ∈ S ∨ a ≤ x ∧ x ≤ b) ↔ (x ∈ T ∨ c ≤ x ∧ x ≤ d) := by
    simpa using (Finset.ext_iff.mp he x)
  have hb := (H b).mp (Or.inr ⟨ha,le_rfl⟩)
  have hd := (H d).mpr (Or.inr ⟨hc,le_rfl⟩)
  have hbd : b=d := by
    have := hs d
    have := ht b
    rcases hb with hb|hb <;> rcases hd with hd|hd <;> grind
  subst d
  have hac : a=c := by
    have hca := H (c-1)
    have hac := H (a-1)
    have := ht (c-1)
    have := hs (a-1)
    by_contra hh
    rcases lt_or_gt_of_ne hh with h|h
    · have hx := hca.mp (Or.inr ⟨by omega, by omega⟩)
      rcases hx with hx|hx <;> grind
    · have hx := hac.mpr (Or.inr ⟨by omega, by omega⟩)
      rcases hx with hx|hx <;> grind
  subst c
  refine ⟨rfl,rfl,?_⟩
  ext x
  have hh := H x
  have := hs x
  have := ht x
  by_cases h : a ≤ x <;> grind

theorem points_inj : Function.Injective points := by
  intro rs
  induction rs with
  | nil =>
    intro ys he
    cases ys with
    | nil => rfl
    | cons p ys => exact False.elim (points_cons_ne p ys he.symm)
  | cons p rs ih =>
    intro ys he
    cases ys with
    | nil => exact False.elim (points_cons_ne p rs he)
    | cons q ys =>
      rcases p with ⟨g,d⟩
      rcases q with ⟨h,e⟩
      have hs : ∀ x ∈ points rs, x+2 ≤ origin rs+g := fun x hx => by
        have := below_origin hx
        omega
      have ht : ∀ x ∈ points ys, x+2 ≤ origin ys+h := fun x hx => by
        have := below_origin hx
        omega
      obtain ⟨ha,hb,htail⟩ := separate_last (Nat.le_add_right _ d) (Nat.le_add_right _ e) hs ht he
      obtain rfl := ih htail
      congr 2 <;> omega

theorem points_surj : Function.Surjective points := by
  intro S
  induction S using Finset.induction_on_max with
  | empty => exact ⟨[],rfl⟩
  | insert x S hx ih =>
    obtain ⟨rs,rfl⟩ := ih
    cases rs with
    | nil => exact ⟨[(x,0)], by simp [points,origin]⟩
    | cons p rs =>
      obtain ⟨g,d⟩ := p
      let a := origin rs + g
      have he : a+d ∈ points ((g,d)::rs) := by simp [points,a]
      have hl : a+d < x := hx _ he
      by_cases hc : x = a+d+1
      · refine ⟨(g,d+1)::rs, ?_⟩
        ext y
        simp only [points, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
        change (_ ∨ a ≤ y ∧ y ≤ a + (d+1)) ↔ _
        change _ ↔ y = x ∨ _ ∨ a ≤ y ∧ y ≤ a+d
        by_cases hy : y ∈ points rs <;> simp only [hy,true_or,false_or,true_iff] <;> grind
      · have ho : origin ((g,d)::rs) ≤ x := by change a+d+2 ≤ x; omega
        refine ⟨(x - origin ((g,d)::rs),0)::(g,d)::rs, ?_⟩
        simp [points, Nat.add_sub_of_le ho, Finset.union_comm]

def longs : List Bool → ℕ
  | [] => 0
  | b::bs => longs bs + (if b then 1 else 0)

/-- The number of pairs of runs with a singleton below a long run. -/
def pairs : List Bool → ℕ
  | [] => 0
  | b::bs => pairs bs + (if b then bs.length - longs bs else 0)

theorem longs_le (bs : List Bool) : longs bs ≤ bs.length := by
  induction bs with
  | nil => simp [longs]
  | cons b bs ih => cases b <;> simp [longs] <;> omega

def bits : Runs → List Bool
  | [] => []
  | (_,d)::rs => decide (0 < d) :: bits rs

/-- Free endpoint increments, from largest endpoint to smallest. -/
def back : Runs → List ℕ
  | [] => []
  | (g,0)::rs => g :: back rs
  | (g,d+1)::rs => d :: g :: back rs

@[simp] theorem bits_len (rs : Runs) : (bits rs).length = rs.length := by
  induction rs with
  | nil => rfl
  | cons p rs ih => simp [bits,ih]

theorem back_len (rs : Runs) : (back rs).length = rs.length + longs (bits rs) := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨g,_|d⟩ <;> simp [back,bits,longs,ih] <;> omega

theorem rec_origin (rs : Runs) : origin rs = 2*rs.length + longs (bits rs) + (back rs).sum := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨g,_|d⟩ <;> simp [origin,back,bits,longs,ih] <;> omega

/-- Sum of the partial sums of the successive increments. -/
def mass : List ℕ → ℕ
  | [] => 0
  | x::xs => x*(xs.length+1) + mass xs

theorem mass_snoc (xs : List ℕ) (x : ℕ) : mass (xs ++ [x]) = mass xs + xs.sum + x := by
  induction xs with
  | nil => simp [mass]
  | cons a l ih => simp [mass,ih]; ring

theorem rec_face (rs : Runs) :
    face rs + rs.length + longs (bits rs) =
    rs.length^2 + longs (bits rs)*(rs.length+longs (bits rs)) +
      pairs (bits rs) + mass (back rs).reverse := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    have h := longs_le (bits rs)
    rw [bits_len] at h
    have ht := Nat.sub_add_cancel h
    have hm (g d : ℕ) : mass ((back rs).reverse ++ [g,d]) =
        mass (back rs).reverse + (back rs).sum + g + ((back rs).sum + g) + d := by
      rw [show (back rs).reverse ++ [g,d] = ((back rs).reverse ++ [g]) ++ [d] by simp]
      rw [mass_snoc,mass_snoc]
      simp
    rcases p with ⟨g,_|d⟩ <;>
      simp [hm,face,bits,longs,back,pairs,mass_snoc,rec_origin,List.append_assoc] <;>
      nlinarith only [ih,ht]


theorem coordinates_inj {rs ts : Runs} (hb : bits rs = bits ts) (hg : back rs = back ts) :
    rs = ts := by
  induction rs generalizing ts with
  | nil => cases ts <;> simp_all [bits]
  | cons p rs ih =>
    cases ts with
    | nil => simp [bits] at hb
    | cons q ts =>
      obtain ⟨g,_|d⟩ := p <;> obtain ⟨h,_|e⟩ := q <;>
        simp [bits,back] at hb hg <;> grind

theorem coordinates_onto (bs : List Bool) (gs : List ℕ)
    (h : gs.length = bs.length + longs bs) :
    ∃ rs, bits rs = bs ∧ back rs = gs := by
  induction bs generalizing gs with
  | nil =>
    have : gs = [] := by simpa [longs] using h
    exact ⟨[],rfl,this.symm⟩
  | cons b bs ih =>
    cases b with
    | false =>
      cases gs with
      | nil => simp [longs] at h; omega
      | cons x xs =>
        obtain ⟨rs,hb,hg⟩ := ih xs (by simp [longs] at h; omega)
        exact ⟨(x,0)::rs,by simp [bits,hb],by simp [back,hg]⟩
    | true =>
      cases gs with
      | nil => simp [longs] at h
      | cons x xs =>
        cases xs with
        | nil => simp [longs] at h; omega
        | cons y ys =>
          obtain ⟨rs,hb,hg⟩ := ih ys (by simp [longs] at h; omega)
          exact ⟨(y,x+1)::rs,by simp [bits,hb],by simp [back,hg]⟩

def bump : List ℕ → List ℕ
  | [] => []
  | x::xs => (x+1)::xs

@[simp] theorem bump_len (xs : List ℕ) : (bump xs).length = xs.length := by
  cases xs <;> rfl

theorem mass_bump (xs : List ℕ) : mass (bump xs) = mass xs + xs.length := by
  cases xs with
  | nil => rfl
  | cons x xs => simp [bump,mass]; ring

/-- Attach the bottom diagram one run at a time in row-difference coordinates.
A singleton inserts a shortest row. A long run adds a column. -/
def pack : List Bool → List ℕ → List ℕ
  | [], xs => xs
  | false::bs,xs => 0::pack bs xs
  | true::bs,xs => bump (pack bs xs)

theorem pack_len (bs : List Bool) (xs : List ℕ) :
    (pack bs xs).length + longs bs = xs.length + bs.length := by
  induction bs with
  | nil => simp [pack,longs]
  | cons b bs ih => cases b <;> simp [pack,longs] <;> omega

theorem pack_mass (bs : List Bool) (xs : List ℕ) :
    mass (pack bs xs) = mass xs + longs bs * xs.length + pairs bs := by
  induction bs with
  | nil => simp [pack,longs,pairs]
  | cons b bs ih =>
    have hl := pack_len bs xs
    have ht := Nat.sub_add_cancel (longs_le bs)
    cases b <;> simp [pack,longs,pairs,mass,mass_bump,ih]
    nlinarith

def peel : List ℕ → List ℕ
  | [] => []
  | 0::xs => xs
  | (x+1)::xs => x::xs

def lost : List ℕ → ℕ
  | 0::_ => 1
  | _ => 0

theorem peel_len (xs : List ℕ) : (peel xs).length + lost xs = xs.length := by
  cases xs with
  | nil => rfl
  | cons x xs => cases x <;> simp [lost,peel]

theorem lost_le (xs : List ℕ) : lost xs ≤ 1 := by
  cases xs with
  | nil => decide
  | cons x xs => cases x <;> simp [lost]

theorem peel_mass (xs : List ℕ) :
    mass xs = mass (peel xs) + (1-lost xs)*xs.length := by
  cases xs with
  | nil => rfl
  | cons x xs => cases x <;> simp [mass,peel,lost]
                 ring

theorem peel_inj {xs ys : List ℕ} (hl : xs.length = ys.length) (hh : peel xs = peel ys) :
    xs = ys := by
  cases xs with
  | nil => simpa using hl.symm
  | cons x xs =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      cases x <;> cases y <;> simp_all [peel]
      all_goals grind

/-- Recover the run types by reading the shortest row first. -/
def readShape : ℕ → List ℕ → List Bool × List ℕ
  | 0, g => ([],g)
  | _+1, [] => ([],[])
  | k+1, 0::xs =>
    let p := readShape k xs
    (false::p.1,p.2)
  | k+1, (x+1)::xs =>
    let p := readShape k (x::xs)
    (true::p.1,p.2)

theorem read_pack (bs : List Bool) (xs : List ℕ) (h : longs bs ≤ xs.length) :
    readShape bs.length (pack bs xs) = (bs,xs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      have hh := ih (by simpa [longs] using h)
      simp [pack,readShape,hh]
    | true =>
      have hlt : longs bs < xs.length := by simpa [longs] using h
      have hh := ih (Nat.le_of_lt hlt)
      have hl := pack_len bs xs
      cases he : pack bs xs with
      | nil => simp [he] at hl; omega
      | cons y ys => simp [he] at hh; simp [pack,readShape,bump,he,hh]

theorem pack_read (k : ℕ) (xs : List ℕ) (h : k ≤ xs.length) :
    (readShape k xs).1.length = k ∧ pack (readShape k xs).1 (readShape k xs).2 = xs := by
  induction k generalizing xs with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      cases x with
      | zero =>
        obtain ⟨hl,hp⟩ := ih xs (by simpa using h)
        simp [readShape,hl,pack,hp]
      | succ y =>
        obtain ⟨hl,hp⟩ := ih (y::xs) (by simp at h ⊢; omega)
        simp [readShape,hl,pack,hp,bump]

/-- If the first endpoint is zero, discard its zero row. Otherwise remove
one full column before encoding the rectangle. -/
def gaps (rs : Runs) : List ℕ := pack (bits rs) (peel (back rs).reverse)

theorem gaps_len (rs : Runs) :
    (gaps rs).length + lost (back rs).reverse = 2*rs.length := by
  have hl := pack_len (bits rs) (peel (back rs).reverse)
  have ht := peel_len (back rs).reverse
  simp only [back_len,bits_len,List.length_reverse] at hl ht
  unfold gaps
  omega

theorem read_gaps (rs : Runs) :
    readShape rs.length (gaps rs) = (bits rs,peel (back rs).reverse) := by
  have ht := peel_len (back rs).reverse
  have hb := lost_le (back rs).reverse
  simp [back_len] at ht
  cases hr : rs.length with
  | zero =>
    have hh := List.length_eq_zero_iff.mp hr
    subst rs
    rfl
  | succ k =>
    unfold gaps
    rw [← hr, ← bits_len rs]
    exact read_pack _ _ (by omega)

theorem gaps_inj : Function.Injective gaps := by
  intro rs ts h
  have h1 := gaps_len rs
  have h2 := gaps_len ts
  have h3 := lost_le (back rs).reverse
  have h4 := lost_le (back ts).reverse
  rw [h] at h1
  have hl : rs.length = ts.length := by omega
  have hr := read_gaps rs
  rw [h,hl,read_gaps] at hr
  have hb : bits ts = bits rs := congrArg Prod.fst hr
  have hp : peel (back ts).reverse = peel (back rs).reverse := congrArg Prod.snd hr
  apply coordinates_inj hb.symm
  have he := peel_inj (xs := (back ts).reverse) (ys := (back rs).reverse)
    (by simp [back_len,hl,hb]) hp
  simpa using congrArg List.reverse he.symm

theorem gaps_surj : Function.Surjective gaps := by
  intro xs
  let k := (xs.length+1)/2
  have hk : k ≤ xs.length := by dsimp [k]; omega
  let bs := (readShape k xs).1
  let gs := (readShape k xs).2
  obtain ⟨hl,hp⟩ := pack_read k xs hk
  change bs.length = k at hl
  change pack bs gs = xs at hp
  have hlen := pack_len bs gs
  rw [hp,hl] at hlen
  by_cases ho : xs.length+1 = 2*k
  · have hb : (0::gs).reverse.length = bs.length + longs bs := by simp [hl]; omega
    obtain ⟨rs,hr,hg⟩ := coordinates_onto bs _ hb
    exact ⟨rs,by simpa [gaps,hr,hg,peel] using hp⟩
  · have hev : xs.length = 2*k := by dsimp [k] at ho ⊢; omega
    have hb : (bump gs).reverse.length = bs.length + longs bs := by simp [hl]; omega
    obtain ⟨rs,hr,hg⟩ := coordinates_onto bs _ hb
    refine ⟨rs,?_⟩
    have he : peel (bump gs) = gs := by cases gs <;> rfl
    simpa [gaps,hr,hg,he] using hp


def stair : Bool → ℕ → ℕ
  | _,0 => 0
  | b,n+1 => (if b then n else 0) + stair (!b) n

theorem stair_even (k : ℕ) : stair true (2*k) = k^2 ∧ stair false (2*k) + k = k^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega]
    simp [stair]
    constructor <;> nlinarith [ih.1,ih.2]

theorem stair_odd (k : ℕ) : stair true (2*k+1) = k*(k+1) := by
  have h := (stair_even k).2
  simp [stair]
  nlinarith

def rise : ℕ → Bool → List ℕ → List ℕ
  | _,_,[] => []
  | a,b,x::xs => (a+x) :: rise (a+x+(if b then 1 else 0)) (!b) xs

@[simp] theorem rise_len (a : ℕ) (b : Bool) (xs : List ℕ) : (rise a b xs).length = xs.length := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih => simp [rise,ih]

theorem rise_sum (a : ℕ) (b : Bool) (xs : List ℕ) :
    (rise a b xs).sum = a*xs.length + stair b xs.length + mass xs := by
  induction xs generalizing a b with
  | nil => simp [rise,stair,mass]
  | cons x xs ih =>
    cases b <;> simp [rise,ih,stair,mass] <;> ring

theorem rise_inj (a : ℕ) (b : Bool) : Function.Injective (rise a b) := by
  intro xs
  induction xs generalizing a b with
  | nil => intro ys h; cases ys <;> simp_all [rise]
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [rise] at h
    | cons y ys =>
      simp only [rise,List.cons.injEq] at h
      obtain rfl : x=y := by omega
      exact congrArg _ (ih _ _ h.2)

def bounded : ℕ → Bool → List ℕ → Prop
  | _,_,[] => True
  | a,b,x::xs => a ≤ x ∧ bounded (x + (if b then 1 else 0)) (!b) xs

theorem rise_bound (a : ℕ) (b : Bool) (xs : List ℕ) : bounded a b (rise a b xs) := by
  induction xs generalizing a b with
  | nil => trivial
  | cons x xs ih => simp [rise,bounded,ih]

theorem rise_onto {xs : List ℕ} {a : ℕ} {b : Bool} (h : bounded a b xs) :
    ∃ gs, rise a b gs = xs := by
  induction xs generalizing a b with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨hl,hr⟩ := h
    obtain ⟨gs,hg⟩ := ih hr
    exact ⟨(x-a)::gs,by simp [rise,Nat.add_sub_of_le hl,hg]⟩

def sequence (rs : Runs) := rise 0 true (gaps rs)

theorem weight_sequence (rs : Runs) : (sequence rs).sum = face rs := by
  have hf := rec_face rs
  have hl := gaps_len rs
  have hm := peel_mass (back rs).reverse
  have ht := peel_len (back rs).reverse
  have hh := lost_le (back rs).reverse
  simp only [List.length_reverse,back_len] at ht hm
  simp only [sequence,rise_sum,Nat.zero_mul,Nat.zero_add]
  rw [show mass (gaps rs) = _ from pack_mass (bits rs) (peel (back rs).reverse)]
  rcases Nat.eq_zero_or_pos (lost (back rs).reverse) with hz | hz
  · rw [hz] at hl hm ht
    simp only [Nat.add_zero, Nat.sub_zero, one_mul] at hl hm ht
    rw [hl,(stair_even _).1,ht]
    nlinarith only [hf,hm]
  · have he : lost (back rs).reverse = 1 := by omega
    rw [he] at hl hm ht
    simp only [Nat.sub_self,zero_mul,Nat.add_zero] at hm
    obtain ⟨k,hk⟩ : ∃ k, rs.length=k+1 := ⟨rs.length-1,by omega⟩
    have hL : (gaps rs).length = 2*k+1 := by omega
    have hT : (peel (back rs).reverse).length = k + longs (bits rs) := by omega
    rw [hL,stair_odd,hT]
    rw [hk] at hf
    nlinarith only [hf,hm]

theorem mem_perim_le {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) : x ≤ perim S := by
  let m := S.max' ⟨x,hx⟩
  have hxm : x ≤ m := Finset.le_max' _ _ hx
  have hm : m ∈ S := Finset.max'_mem _ _
  have hnext : m+1 ∉ S := by
    intro h
    have : m+1 ≤ m := Finset.le_max' _ _ h
    omega
  have hmem : m ∈ edge S := by simp [edge,hm,hnext]
  exact hxm.trans (Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hmem)


theorem bounded_cons_iff (a : ℕ) (b : Bool) (x : ℕ) (xs : List ℕ) :
    bounded a b (x::xs) ↔ a ≤ x ∧ Alt b (x::xs) := by
  induction xs generalizing a b x with
  | nil => simp [bounded,Alt]
  | cons y ys ih =>
    change (a ≤ x ∧ bounded (x+(if b then 1 else 0)) (!b) (y::ys)) ↔ _
    rw [ih]
    cases b <;> simp [Alt]

theorem bounded_zero (xs : List ℕ) : bounded 0 true xs ↔ Alt true xs := by
  cases xs with
  | nil => rfl
  | cons x xs => simp [bounded_cons_iff]

noncomputable def runAlt (n : ℕ) : {rs : Runs // face rs = n} ≃ AltWeight n :=
  Equiv.ofBijective
    (fun rs => ⟨sequence rs.1, (bounded_zero _).mp (rise_bound _ _ _),
      (weight_sequence _).trans rs.2⟩)
    ⟨by
      intro rs ts h
      apply Subtype.ext
      exact gaps_inj (rise_inj 0 true (congrArg Subtype.val h)),
     by
      intro z
      obtain ⟨g,hg⟩ := rise_onto ((bounded_zero _).mpr z.2.1)
      obtain ⟨rs,hr⟩ := gaps_surj g
      have he : sequence rs = z.1 := by simpa [sequence,hr] using hg
      exact ⟨⟨rs,by rw [← weight_sequence,he,z.2.2]⟩,Subtype.ext he⟩⟩

noncomputable def runSet (n : ℕ) :
    {rs : Runs // face rs = n} ≃
      ↥((Finset.range (n+1)).powerset.filter fun S => perim S = n) :=
  Equiv.ofBijective
    (fun rs => ⟨points rs.1,by
      have hp : perim (points rs.1) = n := (perimeter_points _).trans rs.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,hp⟩
      intro x hx
      exact Finset.mem_range.mpr (by have := mem_perim_le hx; omega)⟩)
    ⟨by intro rs ts h; exact Subtype.ext (points_inj (congrArg Subtype.val h)),
     by
      intro S
      obtain ⟨rs,hr⟩ := points_surj S.1
      have h := (Finset.mem_filter.mp S.2).2
      exact ⟨⟨rs,by rw [← perimeter_points,hr,h]⟩,Subtype.ext hr⟩⟩

end A227134

theorem OMA.solution : type_of% @OMA.S_oeis_a227134.main := by
  intro n
  exact A227134.finishCard n ((A227134.runAlt n).symm.trans (A227134.runSet n))
