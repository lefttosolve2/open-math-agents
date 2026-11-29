import OMAReductions.R_oeis_a380455_R1

/-!
# Proof of `oeis-a380455.R1.H2`

Prove `∀ j : ℕ, realizes 15 j → j ≤ 3`: no 15-cell polyomino admits 4 pairwise noncongruent
prime factors.
-/

namespace OMA.Step_oeis_a380455_H2

open Finset OMA.S_oeis_a380455

abbrev Orientation := Bool × Bool × Bool

def sign (b : Bool) : ℤ := if b then -1 else 1

def turn (g : Orientation) (p : Cell) : Cell :=
  let q := if g.1 then (p.2, p.1) else p
  (sign g.2.1 * q.1, sign g.2.2 * q.2)

def move (g : Orientation) (o p : Cell) : Cell := o + turn g p

def inverse (g : Orientation) : Orientation :=
  if g.1 then ⟨true, g.2.2, g.2.1⟩ else g

def compose (g h : Orientation) : Orientation :=
  ⟨g.1 ^^ h.1, (if h.1 then g.2.2 else g.2.1) ^^ h.2.1,
    (if h.1 then g.2.1 else g.2.2) ^^ h.2.2⟩

lemma sign_ok (b : Bool) : sign b = 1 ∨ sign b = -1 := by
  cases b <;> decide

lemma sign_exists {x : ℤ} (h : x = 1 ∨ x = -1) : ∃ b, x = sign b := by
  rcases h with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

lemma turn_inv (g : Orientation) (p : Cell) : turn (inverse g) (turn g p) = p := by
  obtain ⟨s, a, b⟩ := g
  cases s <;> cases a <;> cases b <;> simp [turn, inverse, sign]

lemma turn_comp (g h : Orientation) (p : Cell) : turn (compose g h) p = turn h (turn g p) := by
  obtain ⟨s, a, b⟩ := g
  obtain ⟨t, c, d⟩ := h
  cases s <;> cases t <;> cases a <;> cases b <;> cases c <;> cases d <;> simp [turn, compose, sign]

lemma turn_add (g : Orientation) (p q : Cell) : turn g (p + q) = turn g p + turn g q := by
  obtain ⟨s, a, b⟩ := g
  cases s <;> ext <;> simp [turn, mul_add]

lemma move_injective (g : Orientation) (o : Cell) : Function.Injective (move g o) := by
  intro p q eq
  have e : turn g p = turn g q := add_left_cancel (show o + turn g p = o + turn g q from eq)
  simpa only [turn_inv] using congrArg (turn (inverse g)) e

lemma congruent_iff (A B : Shape) :
    congruent A B ↔ ∃ (g : Orientation) (o : Cell), B = A.image (move g o) := by
  constructor
  · rintro ⟨sw, sx, sy, o, hx, hy, rfl⟩
    obtain ⟨a, rfl⟩ := sign_exists hx
    obtain ⟨b, rfl⟩ := sign_exists hy
    exact ⟨⟨sw, a, b⟩, o, rfl⟩
  · rintro ⟨⟨sw, a, b⟩, o, rfl⟩
    exact ⟨sw, sign a, sign b, o, sign_ok a, sign_ok b, rfl⟩

lemma motion_card {A B : Shape} (h : congruent A B) : A.card = B.card := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff _ _).mp h
  exact (card_image_of_injective A (move_injective g o)).symm

lemma self_congruent (s : Shape) : congruent s s := by
  refine (congruent_iff _ _).mpr ⟨⟨false, false, false⟩, 0, ?_⟩
  have g : move ⟨false, false, false⟩ 0 = id := by
    funext p
    ext <;> simp [move, turn, sign]
  simp [g]

lemma motion_symm {A B : Shape} (h : congruent A B) : congruent B A := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff _ _).mp h
  apply (congruent_iff _ _).mpr
  refine ⟨inverse g, -turn (inverse g) o, ?_⟩
  rw [image_image]
  have e : move (inverse g) (-turn (inverse g) o) ∘ move g o = id := by
    funext p
    simp [move, turn_add, turn_inv]
  simp only [e, image_id]

lemma motion_trans {A B C : Shape} (h : congruent A B) (k : congruent B C) : congruent A C := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff _ _).mp h
  obtain ⟨f, p, rfl⟩ := (congruent_iff _ _).mp k
  apply (congruent_iff _ _).mpr
  refine ⟨compose g f, p + turn f o, ?_⟩
  rw [image_image]
  apply Finset.image_congr
  intro v _
  simp [move, turn_add, turn_comp, add_assoc]

lemma reverse_adj {a b : Cell} (h : adjacent a b) : adjacent b a := by
  rcases h with ⟨e, f | f⟩ | ⟨e, f | f⟩
  · exact Or.inl ⟨e.symm, Or.inr f⟩
  · exact Or.inl ⟨e.symm, Or.inl f⟩
  · exact Or.inr ⟨e.symm, Or.inr f⟩
  · exact Or.inr ⟨e.symm, Or.inl f⟩

lemma turn_adjacent (g : Orientation) {a b : Cell} (h : adjacent a b) :
    adjacent (turn g a) (turn g b) := by
  obtain ⟨s, sx, sy⟩ := g
  cases s <;> cases sx <;> cases sy <;>
    simp [adjacent, turn, sign] at h ⊢ <;> rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  all_goals first
    | exact Or.inl ⟨by omega, Or.inl (by omega)⟩
    | exact Or.inl ⟨by omega, Or.inr (by omega)⟩
    | exact Or.inr ⟨by omega, Or.inl (by omega)⟩
    | exact Or.inr ⟨by omega, Or.inr (by omega)⟩

lemma move_adjacent (g : Orientation) (o : Cell) {a b : Cell} (h : adjacent a b) :
    adjacent (move g o a) (move g o b) := by
  have ht := turn_adjacent g h
  simp only [adjacent, move, Prod.fst_add, Prod.snd_add] at ht ⊢
  rcases ht with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨by omega, Or.inl (by omega)⟩
  · exact Or.inl ⟨by omega, Or.inr (by omega)⟩
  · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
  · exact Or.inr ⟨by omega, Or.inr (by omega)⟩

lemma polyomino_image_move {s : Shape} (hs : polyomino s) (g : Orientation) (o : Cell) :
    polyomino (s.image (move g o)) := by
  refine ⟨hs.1.image _, ?_⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
  let lift : {c // c ∈ s} → {c // c ∈ s.image (move g o)} :=
    fun z => ⟨move g o z.1, Finset.mem_image_of_mem _ z.2⟩
  exact Relation.ReflTransGen.lift lift
    (fun _ _ h => move_adjacent g o h) ⟨u, hu⟩ ⟨v, hv⟩ (hs.2 ⟨u, hu⟩ ⟨v, hv⟩)

lemma polyomino_of_congruent {A B : Shape} (h : congruent A B) (hA : polyomino A) :
    polyomino B := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff A B).mp h
  exact polyomino_image_move hA g o

lemma tile_area {f b : Shape} (tiling : tiles f b) : f.card ∣ b.card := by
  classical
  obtain ⟨parts, _, cover, cong, disj⟩ := tiling
  have rest : (∑ t ∈ parts, t.card) = parts.card * f.card := calc
    _ = ∑ _t ∈ parts, f.card := sum_congr rfl (fun t ht => (motion_card (cong t ht)).symm)
    _ = parts.card * f.card := by simp
  refine ⟨parts.card, ?_⟩
  have hcb : (parts.biUnion id).card = ∑ p ∈ parts, p.card :=
    Finset.card_biUnion (fun i hi j hj ne => disj i hi j hj ne)
  rw [← cover, hcb, rest, Nat.mul_comm]

lemma single_tile {s b : Shape} (h : tiles s b) (eq : s.card = b.card) : congruent s b := by
  obtain ⟨parts, ⟨p, hp⟩, cover, cong, _⟩ := h
  have sub : p ⊆ b := by
    rw [← cover]
    intro a ha
    exact mem_biUnion.mpr ⟨p, hp, ha⟩
  have e : p = b := eq_of_subset_of_card_le sub (by rw [← eq, motion_card (cong p hp)])
  exact e ▸ cong p hp

lemma tiles_of_congruent_left {f f' b : Shape} (hc : congruent f' f) (ht : tiles f b) :
    tiles f' b := by
  obtain ⟨parts, hne, hcov, hcong, hdisj⟩ := ht
  exact ⟨parts, hne, hcov, fun p hp => motion_trans hc (hcong p hp), hdisj⟩

lemma tiles_move_right {f b : Shape} (ht : tiles f b) (g : Orientation) (o : Cell) :
    tiles f (b.image (move g o)) := by
  classical
  obtain ⟨parts, hne, hcov, hcong, hdisj⟩ := ht
  refine ⟨parts.image (fun p => p.image (move g o)), hne.image _, ?_, ?_, ?_⟩
  · rw [← hcov]
    ext x
    constructor
    · intro hx
      obtain ⟨q, hq, hx_q⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx_q
      exact Finset.mem_image.mpr ⟨y, Finset.mem_biUnion.mpr ⟨p, hp, hy⟩, rfl⟩
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨p, hp, hy_p⟩ := Finset.mem_biUnion.mp hy
      exact Finset.mem_biUnion.mpr ⟨p.image (move g o), Finset.mem_image_of_mem _ hp,
        Finset.mem_image_of_mem _ hy_p⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact motion_trans (hcong p hp) ((congruent_iff p _).mpr ⟨g, o, rfl⟩)
  · intro q₁ hq₁ q₂ hq₂ hne'
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hq₂
    have hpne : p₁ ≠ p₂ := fun h => hne' (by subst h; rfl)
    exact (Finset.disjoint_image (move_injective g o)).mpr (hdisj p₁ hp₁ p₂ hp₂ hpne)

lemma tiles_of_congruent_right {f b b' : Shape} (hc : congruent b b') (ht : tiles f b) :
    tiles f b' := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff b b').mp hc
  exact tiles_move_right ht g o

lemma polyomino_exists_erase {s : Shape} (hs : polyomino s) (hcard : 2 ≤ s.card) :
    ∃ p ∈ s, ∃ q ∈ s.erase p, adjacent p q ∧ polyomino (s.erase p) := by
  classical
  obtain ⟨r, hr⟩ := hs.1
  let step (L : Shape) : Shape := L ∪ s.filter (fun u => ∃ v ∈ L, adjacent v u)
  let layer : ℕ → Shape := Nat.rec {r} (fun _ L => step L)
  have hsub : ∀ k, layer k ⊆ s := by
    intro k
    induction k with
    | zero => simpa [layer] using hr
    | succ k ih =>
      intro u hu
      change u ∈ step (layer k) at hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact ih hu
      · exact (Finset.mem_filter.mp hu).1
  have hmono : ∀ k, layer k ⊆ layer (k + 1) := by
    intro k
    change layer k ⊆ step (layer k)
    exact Finset.subset_union_left
  have hreach_walk : ∀ {a b : {c // c ∈ s}},
      Relation.ReflTransGen (fun x y : {c // c ∈ s} => adjacent x.1 y.1) a b →
      ∀ k, a.1 ∈ layer k → ∃ m, b.1 ∈ layer (k + m) := by
    intro a b hab
    induction hab with
    | refl => exact fun k hk => ⟨0, by simpa using hk⟩
    | @tail b c _ hbc ih =>
      intro k hk
      obtain ⟨m, hm⟩ := ih k hk
      refine ⟨m + 1, ?_⟩
      change c.1 ∈ step (layer (k + m))
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨c.2, ⟨b.1, hm, hbc⟩⟩))
  have hex_full : ∃ k, layer k = s := by
    by_contra hnot
    have hlt : ∀ k, (layer k).card < (layer (k + 1)).card := by
      intro k
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hmono k, ?_⟩
      intro heq
      have hfix : ∀ m, layer (k + m) = layer k := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          change step (layer (k + m)) = layer k
          rw [ih]
          exact heq.symm
      apply hnot
      refine ⟨k, Finset.Subset.antisymm (hsub k) ?_⟩
      intro u hu
      have hrl : ∀ i, r ∈ layer i := by
        intro i
        induction i with
        | zero => exact Finset.mem_singleton_self r
        | succ j ih => exact hmono j ih
      obtain ⟨m, hm⟩ := hreach_walk (hs.2 ⟨r, hr⟩ ⟨u, hu⟩) k (hrl k)
      rw [hfix m] at hm
      exact hm
    have hbound : ∀ k, k < (layer k).card := by
      intro k
      induction k with
      | zero => simp [layer]
      | succ k ih => exact lt_of_le_of_lt ih (hlt k)
    have h1 := hbound s.card
    have h2 := Finset.card_le_card (hsub s.card)
    omega
  have hdec := Classical.decPred (fun n => layer n = s)
  let k0 := @Nat.find _ hdec hex_full
  have hk0 : layer k0 = s := @Nat.find_spec _ hdec hex_full
  have hk0_pos : 0 < k0 := by
    by_contra h0
    have hzero : k0 = 0 := by omega
    rw [hzero] at hk0
    have hc1 : s.card = 1 := by rw [← hk0]; simp [layer]
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0_pos)
  have hd_ne : layer d ≠ s := @Nat.find_min _ hdec hex_full d (by omega)
  have hd_ssub : layer d ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hsub d, hd_ne⟩
  obtain ⟨p, hp_s, hp_not⟩ := Finset.exists_of_ssubset hd_ssub
  have hlayer_succ : layer (d + 1) = s := by rw [Nat.add_one, ← hd]; exact hk0
  have hp_next : p ∈ step (layer d) := by
    change p ∈ layer (d + 1)
    rw [hlayer_succ]
    exact hp_s
  rcases Finset.mem_union.mp hp_next with hp_d | hp_filt
  · exact absurd hp_d hp_not
  · obtain ⟨_, q, hq_d, hqp⟩ := Finset.mem_filter.mp hp_filt
    have hq_erase : q ∈ s.erase p :=
      Finset.mem_erase.mpr ⟨fun h => hp_not (h ▸ hq_d), hsub d hq_d⟩
    refine ⟨p, hp_s, q, hq_erase, reverse_adj hqp, ?_⟩
    have hmono_le : ∀ {i j}, i ≤ j → layer i ⊆ layer j := by
      intro i j hij
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
      clear hp_s hp_not hp_next hp_filt q hq_d hqp hq_erase
      induction m with
      | zero => exact Subset.rfl
      | succ m ih => exact Finset.Subset.trans (ih (by omega)) (hmono (i + m))
    have hr_erase : r ∈ s.erase p := by
      have h0d : layer 0 ⊆ layer d := hmono_le (Nat.zero_le d)
      exact Finset.mem_erase.mpr ⟨fun h => hp_not (h0d (by simp [layer, h])), hr⟩
    have hlayer_sub_erase : ∀ i ≤ d, layer i ⊆ s.erase p := by
      intro i hi u hu
      exact Finset.mem_erase.mpr ⟨fun h => hp_not (h ▸ hmono_le hi hu), hsub i hu⟩
    let R := fun x y : {c // c ∈ s.erase p} => adjacent x.1 y.1
    have hconn_layer : ∀ i (hi : i ≤ d) (u : Cell) (hu : u ∈ layer i),
        Relation.ReflTransGen R ⟨r, hr_erase⟩ ⟨u, hlayer_sub_erase i hi hu⟩ := by
      intro i
      induction i with
      | zero =>
        intro hi u hu
        have hru : u = r := Finset.mem_singleton.mp hu
        subst hru
        exact .refl
      | succ i ih =>
        intro hi u hu
        change u ∈ step (layer i) at hu
        rcases Finset.mem_union.mp hu with hu_i | hu_filt
        · exact ih (by omega) u hu_i
        · obtain ⟨_, v, hv_i, hvu⟩ := Finset.mem_filter.mp hu_filt
          exact (ih (by omega) v hv_i).trans (.single hvu)
    have hconn_all : ∀ u (hu : u ∈ s.erase p),
        Relation.ReflTransGen R ⟨r, hr_erase⟩ ⟨u, hu⟩ := by
      intro u hu
      have hu_s := Finset.mem_of_mem_erase hu
      rcases Classical.em (u ∈ layer d) with hu_d | hu_not_d
      · exact hconn_layer d le_rfl u hu_d
      · have hu_next : u ∈ step (layer d) := by
          change u ∈ layer (d + 1)
          rw [hlayer_succ]
          exact hu_s
        rcases Finset.mem_union.mp hu_next with hu_d' | hu_filt
        · exact absurd hu_d' hu_not_d
        · obtain ⟨_, v, hv_d, hvu⟩ := Finset.mem_filter.mp hu_filt
          exact (hconn_layer d le_rfl v hv_d).trans (.single hvu)
    refine ⟨⟨r, hr_erase⟩, ?_⟩
    intro a b
    have hsym : ∀ x : {c // c ∈ s.erase p},
        Relation.ReflTransGen R ⟨r, hr_erase⟩ x → Relation.ReflTransGen R x ⟨r, hr_erase⟩ := by
      intro x hx
      induction hx with
      | refl => exact .refl
      | @tail y z _ hyz ih => exact Relation.ReflTransGen.trans (.single (reverse_adj hyz)) ih
    exact (hsym a (hconn_all a.1 a.2)).trans (hconn_all b.1 b.2)

-- ---- Section 2: Encoding, normalization, and classification of 3- and 5-ominoes ----

def allOrients : List Orientation :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

def encCell (p : Cell) : ℕ :=
  32 * (p.1 + 10).toNat + (p.2 + 10).toNat

def insertSortedNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: insertSortedNat x ys

def sortUniqueNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSortedNat x (sortUniqueNat xs)

def encSorted (l : List Cell) : List ℕ :=
  sortUniqueNat (l.map encCell)

def dedupList {α : Type*} [BEq α] : List α → List α
  | [] => []
  | x :: xs => if xs.contains x then dedupList xs else x :: dedupList xs

def adjBoundary (l : List Cell) : List Cell :=
  let cands := l.flatMap fun p => [(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)]
  dedupList (cands.filter fun q => !l.contains q)

def insertCell (a : Cell) : List Cell → List Cell
  | [] => [a]
  | b :: bs =>
    if a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) then a :: b :: bs
    else if a == b then b :: bs
    else b :: insertCell a bs

def normShift (l : List Cell) : List Cell :=
  match l with
  | [] => []
  | p0 :: _ =>
    let mx := l.foldl (fun m p => min m p.1) p0.1
    let my := l.foldl (fun m p => min m p.2) p0.2
    (l.map fun p => (p.1 - mx, p.2 - my)).foldr insertCell []

def listCellLt : List Cell → List Cell → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a == b then listCellLt as bs
    else decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

def normCells (l : List Cell) : List Cell :=
  let cands := allOrients.map fun g => normShift (l.map (turn g))
  cands.foldl (fun best c => if listCellLt c best then c else best) (normShift l)

def monos : List (List Cell) := [[(0, 0)]]
def doms : List (List Cell) := [[(0, 0), (0, 1)]]
def tris : List (List Cell) := [
  [(0, 0), (0, 1), (0, 2)],
  [(0, 0), (0, 1), (1, 0)]
]
def tets : List (List Cell) := [
  [(0, 0), (0, 1), (0, 2), (0, 3)],
  [(0, 0), (0, 1), (0, 2), (1, 0)],
  [(0, 0), (0, 1), (0, 2), (1, 1)],
  [(0, 0), (0, 1), (1, 0), (1, 1)],
  [(0, 0), (0, 1), (1, 1), (1, 2)]
]
def pents : List (List Cell) := [
  [(0, 1), (1, 0), (1, 1), (1, 2), (2, 1)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)],
  [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 1), (2, 1)],
  [(0, 0), (0, 1), (1, 1), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)],
  [(0, 0), (0, 1), (1, 1), (1, 2), (2, 1)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1)],
  [(0, 0), (0, 1), (0, 2), (1, 2), (1, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)]
]

lemma insertCell_toFinset (a : Cell) (xs : List Cell) :
    (insertCell a xs).toFinset = insert a xs.toFinset := by
  induction xs with
  | nil => simp [insertCell]
  | cons b bs ih =>
    dsimp [insertCell]
    split_ifs with h1 h2
    · simp
    · have hab : a = b := eq_of_beq h2
      subst hab
      simp
    · simp only [List.toFinset_cons] at ih ⊢
      rw [ih, Finset.insert_comm]

lemma normShift_congruent (l : List Cell) : congruent l.toFinset (normShift l).toFinset := by
  cases l with
  | nil => simpa [normShift] using self_congruent ∅
  | cons p0 ps =>
    let l := p0 :: ps
    let mx := l.foldl (fun m p => min m p.1) p0.1
    let my := l.foldl (fun m p => min m p.2) p0.2
    have hshift : (l.map fun p => (p.1 - mx, p.2 - my)).toFinset =
        l.toFinset.image (move ⟨false, false, false⟩ (-mx, -my)) := by
      ext q
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, move, turn, sign]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, by ext <;> simp [sub_eq_add_neg, add_comm]⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, by ext <;> simp [sub_eq_add_neg, add_comm]⟩
    have hfold : ∀ (xs : List Cell), (xs.foldr insertCell []).toFinset = xs.toFinset := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.foldr_cons, List.toFinset_cons]
        rw [insertCell_toFinset, ih]
    refine (congruent_iff _ _).mpr ⟨⟨false, false, false⟩, (-mx, -my), ?_⟩
    change (normShift l).toFinset = _
    dsimp [normShift]
    rw [hfold, hshift]

lemma normCells_congruent (l : List Cell) : congruent l.toFinset (normCells l).toFinset := by
  have hfold : ∀ (cands : List (List Cell)) (init : List Cell),
      (∀ c ∈ cands, congruent l.toFinset c.toFinset) → congruent l.toFinset init.toFinset →
      congruent l.toFinset (cands.foldl (fun best c => if listCellLt c best then c else best) init).toFinset := by
    intro cands init hc hi
    induction cands generalizing init with
    | nil => exact hi
    | cons c cs ih =>
      simp only [List.foldl_cons]
      refine ih _ (fun x hx => hc x (List.mem_cons_of_mem c hx)) ?_
      split_ifs
      · exact hc c (List.mem_cons_self)
      · exact hi
  refine hfold _ _ ?_ (normShift_congruent l)
  intro c hc
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hc
  have h1 : congruent l.toFinset (l.map (turn g)).toFinset := by
    refine (congruent_iff _ _).mpr ⟨g, 0, ?_⟩
    ext x
    simp [move]
  exact motion_trans h1 (normShift_congruent (l.map (turn g)))

lemma normCells_mem_finset (l₁ l₂ : List Cell) (heq : normCells l₁ = normCells l₂) :
    congruent l₁.toFinset l₂.toFinset := by
  have h1 := normCells_congruent l₁
  have h2 := normCells_congruent l₂
  rw [heq] at h1
  exact motion_trans h1 (motion_symm h2)

lemma allOrients_mem (g : Orientation) : g ∈ allOrients := by
  obtain ⟨s, a, b⟩ := g
  cases s <;> cases a <;> cases b <;> decide

lemma mem_dedupList {α : Type*} [BEq α] [LawfulBEq α] (xs : List α) (x : α) :
    x ∈ dedupList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupList]
  | cons y ys ih =>
    dsimp [dedupList]
    split_ifs with h
    · simp only [List.contains_eq_mem, decide_eq_true_eq] at h
      rw [ih]
      constructor
      · intro hx; exact List.mem_cons_of_mem y hx
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hy
        · exact h
        · exact hy
    · simp [ih]

lemma mem_adjBoundary {l : List Cell} {q : Cell} :
    q ∈ adjBoundary l ↔ q ∉ l ∧ ∃ p ∈ l, adjacent p q := by
  dsimp [adjBoundary]
  rw [mem_dedupList, List.mem_filter, List.mem_flatMap]
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    List.mem_cons, List.mem_nil_iff, or_false]
  constructor
  · rintro ⟨⟨p, hp, hq⟩, hnot⟩
    refine ⟨hnot, p, hp, ?_⟩
    rcases hq with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨rfl, Or.inl rfl⟩
    · exact Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩
  · rintro ⟨hnot, p, hp, hadj⟩
    refine ⟨⟨p, hp, ?_⟩, hnot⟩
    rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · right; right; left; ext <;> dsimp <;> omega
    · right; right; right; ext <;> dsimp <;> omega
    · left; ext <;> dsimp <;> omega
    · right; left; ext <;> dsimp <;> omega

lemma step_classify_1_2 :
    (monos.all fun C => (adjBoundary C).all fun q =>
      doms.any fun D => normCells (q :: C) == normCells D) = true := by
  decide +kernel

lemma step_classify_2_3 :
    (doms.all fun C => (adjBoundary C).all fun q =>
      tris.any fun D => normCells (q :: C) == normCells D) = true := by
  decide +kernel

lemma step_classify_3_4 :
    (tris.all fun C => (adjBoundary C).all fun q =>
      tets.any fun D => normCells (q :: C) == normCells D) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma step_classify_4_5 :
    (tets.all fun C => (adjBoundary C).all fun q =>
      pents.any fun D => normCells (q :: C) == normCells D) = true := by
  decide +kernel

lemma step_classify_lift {cur nxt : List (List Cell)}
    (hstep : (cur.all fun C => (adjBoundary C).all fun q =>
      nxt.any fun D => normCells (q :: C) == normCells D) = true)
    (hcur : ∀ s : Shape, polyomino s → s.card = k → ∃ C ∈ cur, congruent C.toFinset s)
    (hk : 1 ≤ k) :
    ∀ s : Shape, polyomino s → s.card = k + 1 → ∃ D ∈ nxt, congruent D.toFinset s := by
  intro s hs hcard
  obtain ⟨p, hp, q, hq, hpq, herase⟩ := polyomino_exists_erase hs (by omega)
  have hcard' : (s.erase p).card = k := by
    rw [Finset.card_erase_of_mem hp, hcard]
    rfl
  obtain ⟨C, hC, hcong⟩ := hcur (s.erase p) herase hcard'
  obtain ⟨g, o, heq⟩ := (congruent_iff (s.erase p) C.toFinset).mp (motion_symm hcong)
  let p' := move g o p
  have hp'_not : p' ∉ C := by
    intro hmem
    have hp'_mem : p' ∈ C.toFinset := List.mem_toFinset.mpr hmem
    rw [heq] at hp'_mem
    obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp hp'_mem
    have : u = p := move_injective g o hu_eq
    subst this
    exact (Finset.mem_erase.mp hu).1 rfl
  have hq'_mem : move g o q ∈ C := by
    rw [← List.mem_toFinset, heq]
    exact Finset.mem_image_of_mem _ hq
  have hp'_adj : p' ∈ adjBoundary C :=
    mem_adjBoundary.mpr ⟨hp'_not, move g o q, hq'_mem, move_adjacent g o (reverse_adj hpq)⟩
  have h1 := List.all_eq_true.mp hstep C hC
  have h2 := List.all_eq_true.mp h1 p' hp'_adj
  obtain ⟨D, hD, hnorm⟩ := List.any_eq_true.mp h2
  refine ⟨D, hD, motion_trans (motion_symm (normCells_mem_finset (p' :: C) D (eq_of_beq hnorm))) ?_⟩
  have hins : (p' :: C).toFinset = s.image (move g o) := by
    rw [List.toFinset_cons, heq, ← Finset.image_insert, Finset.insert_erase hp]
  rw [hins]
  exact motion_symm ((congruent_iff s (s.image (move g o))).mpr ⟨g, o, rfl⟩)

lemma classify_mono :
    ∀ s : Shape, polyomino s → s.card = 1 → ∃ C ∈ monos, congruent C.toFinset s := by
  intro s _ hcard
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
  refine ⟨[(0, 0)], List.mem_cons_self, (congruent_iff _ _).mpr ⟨⟨false, false, false⟩, p, ?_⟩⟩
  ext x
  simp [move, turn, sign, Prod.ext_iff]

lemma classify_dom :
    ∀ s : Shape, polyomino s → s.card = 2 → ∃ C ∈ doms, congruent C.toFinset s :=
  step_classify_lift step_classify_1_2 classify_mono le_rfl

lemma classify_triomino :
    ∀ s : Shape, polyomino s → s.card = 3 → ∃ C ∈ tris, congruent C.toFinset s :=
  step_classify_lift step_classify_2_3 classify_dom (by decide)

lemma classify_tetromino :
    ∀ s : Shape, polyomino s → s.card = 4 → ∃ C ∈ tets, congruent C.toFinset s :=
  step_classify_lift step_classify_3_4 classify_triomino (by decide)

lemma classify_pentomino :
    ∀ s : Shape, polyomino s → s.card = 5 → ∃ C ∈ pents, congruent C.toFinset s :=
  step_classify_lift step_classify_4_5 classify_tetromino (by decide)

-- ---- Section 3: Tiling verifier, center reduction, and completeness of c2Reps/c2List ----

def inBox (p : Cell) : Prop := -10 ≤ p.1 ∧ p.1 ≤ 10 ∧ -10 ≤ p.2 ∧ p.2 ≤ 10

def relOrients (Q : List Cell) : List (List ℕ) :=
  let raw := allOrients.map fun g =>
    let xs := encSorted (Q.map (turn g))
    match xs with
    | [] => []
    | m0 :: _ => xs.map (· - m0)
  dedupList raw

def c2List (Q : List Cell) : List (List ℕ) :=
  let b := adjBoundary Q
  let qEnc := encSorted Q
  let all := allOrients.flatMap fun g =>
    let tQ := Q.map (turn g)
    tQ.flatMap fun u =>
      b.filterMap fun w =>
        let ox := w.1 - u.1
        let oy := w.2 - u.2
        let sEnc := encSorted (tQ.map fun v => (ox + v.1, oy + v.2))
        if sEnc.all (fun x => !qEnc.contains x) then some sEnc else none
  dedupList all

def autMoves (Q : List Cell) : List (Orientation × Cell) :=
  let qEnc := encSorted Q
  allOrients.filterMap fun g =>
    let tQ := Q.map (turn g)
    match tQ with
    | [] => none
    | p0 :: _ =>
      let mx := tQ.foldl (fun m p => min m p.1) p0.1
      let my := tQ.foldl (fun m p => min m p.2) p0.2
      let o : Cell := (-mx, -my)
      if encSorted (tQ.map (fun p => o + p)) == qEnc then some (g, o) else none

def listNatLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then listNatLe as bs else decide (a < b)

def decCell (e : ℕ) : Cell :=
  (((e / 32 : ℕ) : ℤ) - 10, ((e % 32 : ℕ) : ℤ) - 10)

def mapAut (gm : Orientation × Cell) (t : List ℕ) : List ℕ :=
  sortUniqueNat (t.map fun e => encCell (move gm.1 gm.2 (decCell e)))

def c2Reps (Q : List Cell) : List (List ℕ) :=
  let aut := autMoves Q
  (c2List Q).filter fun t2 =>
    aut.all fun gm => listNatLe t2 (mapAut gm t2)

def mergeFuel : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | k + 1, x :: xs, y :: ys =>
    if x < y then x :: mergeFuel k xs (y :: ys)
    else if y < x then y :: mergeFuel k (x :: xs) ys
    else x :: mergeFuel k xs ys

def disjointFuel : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => true
  | _ + 1, _, [] => true
  | k + 1, x :: xs, y :: ys =>
    if x == y then false
    else if x < y then disjointFuel k xs (y :: ys)
    else disjointFuel k (x :: xs) ys

def removeShift (p0 : ℕ) : List ℕ → List ℕ → Option (List ℕ)
  | [], [] => some []
  | [], _ :: _ => none
  | b :: bs, [] => some (b :: bs)
  | b :: bs, d :: ds =>
    let t := p0 + d
    if b == t then removeShift p0 bs ds
    else if b < t then
      match removeShift p0 bs (d :: ds) with
      | some r => some (b :: r)
      | none => none
    else none

def canTileAux : ℕ → List (List ℕ) → List ℕ → Bool
  | 0, _, bs => bs.isEmpty
  | k + 1, oris, bs =>
    match bs with
    | [] => true
    | p0 :: _ =>
      oris.any fun o =>
        match removeShift p0 bs o with
        | some rem => canTileAux k oris rem
        | none => false

lemma encCell_inj {p q : Cell} (hp : inBox p) (hq : inBox q)
    (heq : encCell p = encCell q) : p = q := by
  simp only [encCell, inBox] at *
  ext <;> omega

lemma decCell_encCell {p : Cell} (hp : inBox p) : decCell (encCell p) = p := by
  simp only [decCell, encCell, inBox] at *
  ext <;> omega

lemma encCell_shift {u v o : Cell} (hu : inBox u) (hv : inBox v)
    (hou : inBox (o + u)) (hov : inBox (o + v)) (hle : encCell u ≤ encCell v) :
    encCell (o + u) ≤ encCell (o + v) ∧
      encCell (o + v) - encCell (o + u) = encCell v - encCell u := by
  simp only [encCell, inBox, Prod.fst_add, Prod.snd_add] at *
  constructor <;> omega

lemma insertSortedNat_mem (x y : ℕ) (xs : List ℕ) :
    y ∈ insertSortedNat x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertSortedNat]
  | cons z zs ih =>
    dsimp [insertSortedNat]
    split_ifs with h1 h2
    · simp [or_assoc]
    · have hxz : x = z := eq_of_beq h2
      subst hxz
      simp
    · simp only [List.mem_cons, ih]
      tauto

lemma sortUniqueNat_mem (xs : List ℕ) (y : ℕ) : y ∈ sortUniqueNat xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [sortUniqueNat]
  | cons x xs ih => simp [sortUniqueNat, insertSortedNat_mem, ih]

lemma insertSortedNat_sorted {x : ℕ} {xs : List ℕ} (hs : xs.Pairwise (· < ·)) :
    (insertSortedNat x xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [insertSortedNat]
  | cons y ys ih =>
    dsimp [insertSortedNat]
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hs
    split_ifs with h1 h2
    · refine List.pairwise_cons.mpr ⟨?_, hs⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact h1
      · exact lt_trans h1 (hy z hz')
    · exact hs
    · refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
      intro z hz
      rw [insertSortedNat_mem] at hz
      simp only [beq_iff_eq] at h2
      have hyx : y < x := by omega
      rcases hz with rfl | hz'
      · exact hyx
      · exact hy z hz'

lemma sortUniqueNat_sorted (xs : List ℕ) : (sortUniqueNat xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [sortUniqueNat]
  | cons x xs ih => exact insertSortedNat_sorted ih

lemma sorted_eq_of_mem_iff {xs ys : List ℕ} (hxs : xs.Pairwise (· < ·))
    (hys : ys.Pairwise (· < ·)) (hmem : ∀ z, z ∈ xs ↔ z ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hy : y ∈ ([] : List ℕ) := (hmem y).mpr List.mem_cons_self
      simp at hy
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hx : x ∈ ([] : List ℕ) := (hmem x).mp List.mem_cons_self
      simp at hx
    | cons y ys =>
      obtain ⟨hx_lt, hxs'⟩ := List.pairwise_cons.mp hxs
      obtain ⟨hy_lt, hys'⟩ := List.pairwise_cons.mp hys
      have hx_mem : x ∈ y :: ys := (hmem x).mp List.mem_cons_self
      have hy_mem : y ∈ x :: xs := (hmem y).mpr List.mem_cons_self
      have hxy : x = y := by
        rcases List.mem_cons.mp hx_mem with rfl | hx'
        · rfl
        · rcases List.mem_cons.mp hy_mem with rfl | hy'
          · rfl
          · have h1 := hy_lt x hx'
            have h2 := hx_lt y hy'
            omega
      subst hxy
      congr 1
      refine ih hxs' hys' ?_
      intro z
      have hz := hmem z
      constructor
      · intro hzx
        have hzy : z ∈ x :: ys := hz.mp (List.mem_cons_of_mem x hzx)
        rcases List.mem_cons.mp hzy with rfl | hzy'
        · exact absurd hzx (fun h => lt_irrefl z (hx_lt z h))
        · exact hzy'
      · intro hzy
        have hzx : z ∈ x :: xs := hz.mpr (List.mem_cons_of_mem x hzy)
        rcases List.mem_cons.mp hzx with rfl | hzx'
        · exact absurd hzy (fun h => lt_irrefl z (hy_lt z h))
        · exact hzx'

lemma mem_encSorted {l : List Cell} {x : ℕ} :
    x ∈ encSorted l ↔ ∃ p ∈ l, encCell p = x := by
  simp [encSorted, sortUniqueNat_mem]

lemma encSorted_sorted (l : List Cell) : (encSorted l).Pairwise (· < ·) :=
  sortUniqueNat_sorted _

lemma encSorted_eq_of_toFinset {l₁ l₂ : List Cell} (hset : l₁.toFinset = l₂.toFinset) :
    encSorted l₁ = encSorted l₂ := by
  refine sorted_eq_of_mem_iff (encSorted_sorted l₁) (encSorted_sorted l₂) ?_
  intro z
  simp only [mem_encSorted]
  constructor <;> rintro ⟨p, hp, rfl⟩
  · have hp2 : p ∈ l₂ := List.mem_toFinset.mp (hset ▸ List.mem_toFinset.mpr hp)
    exact ⟨p, hp2, rfl⟩
  · have hp1 : p ∈ l₁ := List.mem_toFinset.mp (hset.symm ▸ List.mem_toFinset.mpr hp)
    exact ⟨p, hp1, rfl⟩

lemma mergeFuel_spec : ∀ (k : ℕ) (xs ys : List ℕ),
    xs.Pairwise (· < ·) → ys.Pairwise (· < ·) → xs.length + ys.length ≤ k →
    (mergeFuel k xs ys).Pairwise (· < ·) ∧
      (mergeFuel k xs ys).length ≤ xs.length + ys.length ∧
      ∀ z, z ∈ mergeFuel k xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  intro k
  induction k with
  | zero =>
    intro xs ys _ _ hlen
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx; subst hy
    simp [mergeFuel]
  | succ k ih =>
    intro xs ys hxs hys hlen
    cases xs with
    | nil => simp [mergeFuel, hys]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeFuel, hxs]
      | cons y ys =>
        dsimp [mergeFuel]
        obtain ⟨hx_lt, hxs'⟩ := List.pairwise_cons.mp hxs
        obtain ⟨hy_lt, hys'⟩ := List.pairwise_cons.mp hys
        split_ifs with h1 h2
        · obtain ⟨hs, hl, hm⟩ := ih xs (y :: ys) hxs' hys (by simp at hlen ⊢; omega)
          refine ⟨List.pairwise_cons.mpr ⟨?_, hs⟩, by simp at hl ⊢; omega, ?_⟩
          · intro z hz
            rw [hm] at hz
            rcases hz with hz' | hz'
            · exact hx_lt z hz'
            · rcases List.mem_cons.mp hz' with rfl | hz''
              · exact h1
              · exact lt_trans h1 (hy_lt z hz'')
          · intro z; simp [hm, or_assoc]
        · obtain ⟨hs, hl, hm⟩ := ih (x :: xs) ys hxs hys' (by simp at hlen ⊢; omega)
          refine ⟨List.pairwise_cons.mpr ⟨?_, hs⟩, by simp at hl ⊢; omega, ?_⟩
          · intro z hz
            rw [hm] at hz
            rcases hz with hz' | hz'
            · rcases List.mem_cons.mp hz' with rfl | hz''
              · exact h2
              · exact lt_trans h2 (hx_lt z hz'')
            · exact hy_lt z hz'
          · intro z; simp [hm]; tauto
        · have hxy : x = y := by omega
          subst hxy
          obtain ⟨hs, hl, hm⟩ := ih xs ys hxs' hys' (by simp at hlen ⊢; omega)
          refine ⟨List.pairwise_cons.mpr ⟨?_, hs⟩, by simp at hl ⊢; omega, ?_⟩
          · intro z hz
            rw [hm] at hz
            rcases hz with hz' | hz'
            · exact hx_lt z hz'
            · exact hy_lt z hz'
          · intro z; simp [hm]; tauto

lemma disjointFuel_spec : ∀ (k : ℕ) (xs ys : List ℕ),
    xs.Pairwise (· < ·) → ys.Pairwise (· < ·) → xs.length + ys.length ≤ k →
    (∀ z, ¬ (z ∈ xs ∧ z ∈ ys)) → disjointFuel k xs ys = true := by
  intro k
  induction k with
  | zero => intro xs ys _ _ _; simp [disjointFuel]
  | succ k ih =>
    intro xs ys hxs hys hlen hdisj
    cases xs with
    | nil => simp [disjointFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [disjointFuel]
      | cons y ys =>
        dsimp [disjointFuel]
        obtain ⟨hx_lt, hxs'⟩ := List.pairwise_cons.mp hxs
        obtain ⟨hy_lt, hys'⟩ := List.pairwise_cons.mp hys
        have hxy : x ≠ y := fun h => hdisj x ⟨List.mem_cons_self, h ▸ List.mem_cons_self⟩
        have hbeq : (x == y) = false := beq_false_of_ne hxy
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hlt
        · refine ih xs (y :: ys) hxs' hys (by simp at hlen ⊢; omega) ?_
          intro z ⟨hz1, hz2⟩
          exact hdisj z ⟨List.mem_cons_of_mem x hz1, hz2⟩
        · refine ih (x :: xs) ys hxs hys' (by simp at hlen ⊢; omega) ?_
          intro z ⟨hz1, hz2⟩
          exact hdisj z ⟨hz1, List.mem_cons_of_mem y hz2⟩

lemma encSorted_length_le {l : List Cell} : (encSorted l).length ≤ l.length := by
  have hins : ∀ x (xs : List ℕ), (insertSortedNat x xs).length ≤ xs.length + 1 := by
    intro x xs
    induction xs with
    | nil => simp [insertSortedNat]
    | cons y ys ih =>
      dsimp [insertSortedNat]
      split_ifs <;> simp <;> omega
  induction l with
  | nil => simp [encSorted, sortUniqueNat]
  | cons a as ih =>
    simp only [encSorted, List.map_cons, sortUniqueNat, List.length_cons]
    exact le_trans (hins _ _) (Nat.succ_le_succ ih)

lemma turn_inBox (g : Orientation) {p : Cell} (hp : inBox p) : inBox (turn g p) := by
  obtain ⟨s, a, b⟩ := g
  cases s <;> cases a <;> cases b <;>
    simp [inBox, turn, sign] at hp ⊢ <;> omega

lemma map_add_const_sorted {xs : List ℕ} (c : ℕ) (hs : xs.Pairwise (· < ·)) :
    (xs.map (c + ·)).Pairwise (· < ·) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hs
    refine List.pairwise_cons.mpr ⟨?_, ih hxs⟩
    intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    exact Nat.add_lt_add_left (hx y hy) c

lemma map_sub_const_sorted (m0 : ℕ) :
    ∀ (xs : List ℕ), (∀ x ∈ xs, m0 ≤ x) → xs.Pairwise (· < ·) →
      (xs.map (· - m0)).Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hge, hs => by
    obtain ⟨hx_lt, hxs⟩ := List.pairwise_cons.mp hs
    refine List.pairwise_cons.mpr ⟨?_,
      map_sub_const_sorted m0 xs (fun y hy => hge y (List.mem_cons_of_mem x hy)) hxs⟩
    intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    have hmx := hge x List.mem_cons_self
    have hxy := hx_lt y hy
    exact Nat.sub_lt_sub_right hmx hxy

lemma encSorted_map_eq_shift {Q : List Cell} (hne : Q ≠ []) (hQ : ∀ u ∈ Q, inBox u)
    (g : Orientation) (o : Cell) (hQo : ∀ u ∈ Q, inBox (move g o u)) :
    ∃ p0 : ℕ, ∃ oRel ∈ relOrients Q,
      encSorted (Q.map (move g o)) = oRel.map (p0 + ·) ∧
      (∀ w ∈ Q.map (move g o), p0 ≤ encCell w) ∧
      ∃ w0 ∈ Q.map (move g o), encCell w0 = p0 := by
  let xs := encSorted (Q.map (turn g))
  have hxs_ne : xs ≠ [] := by
    cases Q with
    | nil => exact absurd rfl hne
    | cons u us =>
      intro h
      have hm : encCell (turn g u) ∈ xs := mem_encSorted.mpr ⟨turn g u, List.mem_map_of_mem List.mem_cons_self, rfl⟩
      rw [h] at hm
      simp at hm
  obtain ⟨m0, ms, hm0_eq⟩ : ∃ m0 ms, xs = m0 :: ms := by
    cases hxs_eq : xs with
    | nil => exact absurd hxs_eq hxs_ne
    | cons a as => exact ⟨a, as, rfl⟩
  have hm0_mem : m0 ∈ xs := by rw [hm0_eq]; exact List.mem_cons_self
  obtain ⟨tu0, htu0_mem, htu0_enc⟩ := mem_encSorted.mp hm0_mem
  obtain ⟨u0, hu0_mem, rfl⟩ := List.mem_map.mp htu0_mem
  have hm0_min : ∀ u ∈ Q, m0 ≤ encCell (turn g u) := by
    intro u hu
    have hmem : encCell (turn g u) ∈ xs :=
      mem_encSorted.mpr ⟨turn g u, List.mem_map_of_mem hu, rfl⟩
    rw [hm0_eq] at hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp (hm0_eq ▸ encSorted_sorted (Q.map (turn g)))).1 _ hmem')
  let p0 := encCell (move g o u0)
  let oRel := xs.map (· - m0)
  have hoRel_mem : oRel ∈ relOrients Q := by
    simp only [relOrients, mem_dedupList, List.mem_map]
    refine ⟨g, allOrients_mem g, ?_⟩
    have hmatch : encSorted (Q.map (turn g)) = m0 :: ms := hm0_eq
    rw [hmatch]
    dsimp only
    rw [← hm0_eq]
  have hoRel_sorted : oRel.Pairwise (· < ·) := by
    have hxs_sorted := encSorted_sorted (Q.map (turn g))
    have hge : ∀ x ∈ xs, m0 ≤ x := by
      intro x hx
      rw [hm0_eq] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp (hm0_eq ▸ hxs_sorted)).1 _ hx')
    exact map_sub_const_sorted m0 xs hge hxs_sorted
  refine ⟨p0, oRel, hoRel_mem, ?_, ?_, move g o u0, List.mem_map_of_mem hu0_mem, rfl⟩
  · refine sorted_eq_of_mem_iff (encSorted_sorted _) (map_add_const_sorted p0 hoRel_sorted) ?_
    intro z
    rw [mem_encSorted]
    simp only [List.mem_map, oRel, xs, mem_encSorted]
    constructor
    · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨encCell (turn g u) - m0, ⟨encCell (turn g u), ⟨turn g u, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      have hsh := encCell_shift (turn_inBox g (hQ u0 hu0_mem)) (turn_inBox g (hQ u hu))
        (hQo u0 hu0_mem) (hQo u hu) (htu0_enc ▸ hm0_min u hu)
      change p0 + (encCell (turn g u) - m0) = encCell (o + turn g u)
      have hsub := hsh.2
      rw [← htu0_enc]
      change encCell (o + turn g u0) + (encCell (turn g u) - encCell (turn g u0)) = encCell (o + turn g u)
      omega
    · rintro ⟨d, ⟨x, ⟨tu, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨move g o u, ⟨u, hu, rfl⟩, ?_⟩
      have hsh := encCell_shift (turn_inBox g (hQ u0 hu0_mem)) (turn_inBox g (hQ u hu))
        (hQo u0 hu0_mem) (hQo u hu) (htu0_enc ▸ hm0_min u hu)
      have hsub := hsh.2
      rw [← htu0_enc]
      change encCell (o + turn g u) = encCell (o + turn g u0) + (encCell (turn g u) - encCell (turn g u0))
      omega
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    exact (encCell_shift (turn_inBox g (hQ u0 hu0_mem)) (turn_inBox g (hQ u hu))
      (hQo u0 hu0_mem) (hQo u hu) (htu0_enc ▸ hm0_min u hu)).1

lemma removeShift_spec (p0 : ℕ) (bs ds : List ℕ)
    (hbs : bs.Pairwise (· < ·)) (hds : ds.Pairwise (· < ·))
    (hsub : ∀ d ∈ ds, p0 + d ∈ bs) :
    ∃ rem, removeShift p0 bs ds = some rem ∧ rem.Pairwise (· < ·) ∧
      ∀ x, x ∈ rem ↔ x ∈ bs ∧ ∀ d ∈ ds, x ≠ p0 + d := by
  induction bs generalizing ds with
  | nil =>
    cases ds with
    | nil => exact ⟨[], rfl, List.Pairwise.nil, by simp⟩
    | cons d ds =>
      have := hsub d List.mem_cons_self
      simp at this
  | cons b bs ih =>
    cases ds with
    | nil =>
      refine ⟨b :: bs, rfl, hbs, ?_⟩
      simp
    | cons d ds =>
      obtain ⟨hb_lt, hbs'⟩ := List.pairwise_cons.mp hbs
      obtain ⟨hd_lt, hds'⟩ := List.pairwise_cons.mp hds
      have hd_mem : p0 + d ∈ b :: bs := hsub d List.mem_cons_self
      rcases List.mem_cons.mp hd_mem with hbd | hbd_bs
      · have heq_b : (b == p0 + d) = true := beq_iff_eq.mpr hbd.symm
        have hsub' : ∀ d' ∈ ds, p0 + d' ∈ bs := by
          intro d' hd'
          have hmem := hsub d' (List.mem_cons_of_mem d hd')
          rcases List.mem_cons.mp hmem with h | h
          · have hlt := hd_lt d' hd'
            omega
          · exact h
        obtain ⟨rem, hrem_eq, hrem_sorted, hrem_mem⟩ := ih ds hbs' hds' hsub'
        refine ⟨rem, ?_, hrem_sorted, ?_⟩
        · dsimp [removeShift]
          rw [heq_b]
          exact hrem_eq
        · intro x
          rw [hrem_mem]
          constructor
          · rintro ⟨hx_bs, hx_not⟩
            refine ⟨List.mem_cons_of_mem b hx_bs, ?_⟩
            intro d' hd'
            rcases List.mem_cons.mp hd' with rfl | hd''
            · have := hb_lt x hx_bs
              omega
            · exact hx_not d' hd''
          · rintro ⟨hx_mem, hx_not⟩
            rcases List.mem_cons.mp hx_mem with rfl | hx_bs
            · exact absurd hbd.symm (hx_not d List.mem_cons_self)
            · exact ⟨hx_bs, fun d' hd' => hx_not d' (List.mem_cons_of_mem d hd')⟩
      · have hlt_b : b < p0 + d := hb_lt (p0 + d) hbd_bs
        have hne_b : (b == p0 + d) = false := beq_false_of_ne (Nat.ne_of_lt hlt_b)
        have hsub' : ∀ d' ∈ d :: ds, p0 + d' ∈ bs := by
          intro d' hd'
          have hmem := hsub d' hd'
          rcases List.mem_cons.mp hmem with h | h
          · rcases List.mem_cons.mp hd' with rfl | hd''
            · omega
            · have := hd_lt d' hd''
              omega
          · exact h
        obtain ⟨r, hr_eq, hr_sorted, hr_mem⟩ := ih (d :: ds) hbs' hds hsub'
        refine ⟨b :: r, ?_, ?_, ?_⟩
        · dsimp [removeShift]
          simp only [hne_b, Bool.false_eq_true, ↓reduceIte, hlt_b, hr_eq]
        · refine List.pairwise_cons.mpr ⟨?_, hr_sorted⟩
          intro z hz
          exact hb_lt z ((hr_mem z).mp hz).1
        · intro x
          simp only [List.mem_cons, hr_mem]
          constructor
          · rintro (rfl | ⟨hx_bs, hx_not⟩)
            · refine ⟨Or.inl rfl, ?_⟩
              intro d' hd'
              rcases hd' with rfl | hd''
              · omega
              · have := hd_lt d' hd''
                omega
            · exact ⟨Or.inr hx_bs, hx_not⟩
          · rintro ⟨rfl | hx_bs, hx_not⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx_bs, hx_not⟩

lemma relOrients_sorted (Q : List Cell) : ∀ o ∈ relOrients Q, o.Pairwise (· < ·) := by
  intro o ho
  simp only [relOrients, mem_dedupList, List.mem_map] at ho
  obtain ⟨g, _, rfl⟩ := ho
  cases hxs : encSorted (Q.map (turn g)) with
  | nil => simp
  | cons m0 ms =>
    have hsorted := hxs ▸ encSorted_sorted (Q.map (turn g))
    have hge : ∀ x ∈ m0 :: ms, m0 ≤ x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hsorted).1 x hx')
    exact map_sub_const_sorted m0 (m0 :: ms) hge hsorted

lemma canTileAux_of_tiles {Q : List Cell} (hQ_ne : Q ≠ []) (hQ_box : ∀ u ∈ Q, inBox u) :
    ∀ (k : ℕ) (board : Shape) (boardList : List ℕ),
      (∀ p ∈ board, inBox p) →
      boardList.Pairwise (· < ·) →
      (∀ x, x ∈ boardList ↔ ∃ p ∈ board, encCell p = x) →
      (∃ parts : Finset Shape, parts.card = k ∧ parts.biUnion id = board ∧
        (∀ p ∈ parts, congruent Q.toFinset p) ∧
        (∀ p ∈ parts, ∀ q ∈ parts, p ≠ q → Disjoint p q)) →
      canTileAux k (relOrients Q) boardList = true := by
  intro k
  induction k with
  | zero =>
    intro board boardList _ _ hmem ⟨parts, hcard, hcov, _, _⟩
    have hp_empty : parts = ∅ := Finset.card_eq_zero.mp hcard
    subst hp_empty
    have hb_empty : board = ∅ := by simpa using hcov.symm
    subst hb_empty
    cases boardList with
    | nil => rfl
    | cons x _ =>
      obtain ⟨p, hp, _⟩ := (hmem x).mp List.mem_cons_self
      simp at hp
  | succ k ih =>
    intro board boardList hbox hsorted hmem ⟨parts, hcard, hcov, hcong, hdisj⟩
    cases boardList with
    | nil => rfl
    | cons p0 bs =>
      dsimp [canTileAux]
      rw [List.any_eq_true]
      have hp0_mem : p0 ∈ p0 :: bs := List.mem_cons_self
      obtain ⟨v0, hv0_board, hv0_enc⟩ := (hmem p0).mp hp0_mem
      have hv0_cov : v0 ∈ parts.biUnion id := hcov.symm ▸ hv0_board
      obtain ⟨P, hP_parts, hv0_P⟩ := Finset.mem_biUnion.mp hv0_cov
      have hP_sub : P ⊆ board := by
        rw [← hcov]
        intro y hy
        exact Finset.mem_biUnion.mpr ⟨P, hP_parts, hy⟩
      obtain ⟨g, o, hP_eq⟩ := (congruent_iff Q.toFinset P).mp (hcong P hP_parts)
      have hQo : ∀ u ∈ Q, inBox (move g o u) := by
        intro u hu
        apply hbox _ (hP_sub _)
        rw [hP_eq]
        exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hu)
      obtain ⟨p0', oRel, hoRel_mem, hoRel_eq, hp0'_min, w0, hw0_mem, hw0_enc⟩ :=
        encSorted_map_eq_shift hQ_ne hQ_box g o hQo
      have hp0_le : ∀ x ∈ p0 :: bs, p0 ≤ x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hsorted).1 x hx')
      have hp0_eq : p0' = p0 := by
        have hv0_in_map : v0 ∈ Q.map (move g o) := by
          have hv0' : v0 ∈ Q.toFinset.image (move g o) := hP_eq ▸ hv0_P
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv0'
          exact List.mem_map_of_mem (List.mem_toFinset.mp hu)
        have h1 : p0' ≤ encCell v0 := hp0'_min v0 hv0_in_map
        have hw0_board : w0 ∈ board := by
          apply hP_sub
          rw [hP_eq]
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw0_mem
          exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hu)
        have hw0_in_list : encCell w0 ∈ p0 :: bs := (hmem _).mpr ⟨w0, hw0_board, rfl⟩
        have h2 : p0 ≤ encCell w0 := hp0_le _ hw0_in_list
        omega
      subst hp0_eq
      have hoRel_sub : ∀ d ∈ oRel, p0' + d ∈ p0' :: bs := by
        intro d hd
        have hm1 : p0' + d ∈ oRel.map (p0' + ·) := List.mem_map_of_mem hd
        rw [← hoRel_eq, mem_encSorted] at hm1
        obtain ⟨w, hw_map, hw_enc⟩ := hm1
        have hw_board : w ∈ board := by
          apply hP_sub
          rw [hP_eq]
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw_map
          exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hu)
        exact (hmem _).mpr ⟨w, hw_board, hw_enc⟩
      obtain ⟨rem, hrem_eq, hrem_sorted, hrem_mem⟩ :=
        removeShift_spec p0' (p0' :: bs) oRel hsorted (relOrients_sorted Q oRel hoRel_mem) hoRel_sub
      refine ⟨oRel, hoRel_mem, ?_⟩
      rw [hrem_eq]
      dsimp
      refine ih (board \ P) rem (fun y hy => hbox y (Finset.sdiff_subset hy)) hrem_sorted ?_ ?_
      · intro x
        rw [hrem_mem, hmem]
        constructor
        · rintro ⟨⟨p, hp_b, rfl⟩, hx_not⟩
          refine ⟨p, Finset.mem_sdiff.mpr ⟨hp_b, ?_⟩, rfl⟩
          intro hp_P
          have hp_map : p ∈ Q.map (move g o) := by
            have hp' : p ∈ Q.toFinset.image (move g o) := hP_eq ▸ hp_P
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp'
            exact List.mem_map_of_mem (List.mem_toFinset.mp hu)
          have hp_enc : encCell p ∈ oRel.map (p0' + ·) := by
            rw [← hoRel_eq, mem_encSorted]
            exact ⟨p, hp_map, rfl⟩
          obtain ⟨d, hd, hpd⟩ := List.mem_map.mp hp_enc
          exact hx_not d hd hpd.symm
        · rintro ⟨p, hp_diff, rfl⟩
          obtain ⟨hp_b, hp_notP⟩ := Finset.mem_sdiff.mp hp_diff
          refine ⟨⟨p, hp_b, rfl⟩, ?_⟩
          intro d hd heq
          have hp_enc : encCell p ∈ oRel.map (p0' + ·) := by
            rw [heq]
            exact List.mem_map.mpr ⟨d, hd, rfl⟩
          rw [← hoRel_eq, mem_encSorted] at hp_enc
          obtain ⟨w, hw_map, hw_enc⟩ := hp_enc
          have hw_P : w ∈ P := by
            rw [hP_eq]
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw_map
            exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hu)
          have hpw : p = w := encCell_inj (hbox p hp_b) (hbox w (hP_sub hw_P)) hw_enc.symm
          exact hp_notP (hpw ▸ hw_P)
      · refine ⟨parts.erase P, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_erase_of_mem hP_parts, hcard]; rfl
        · ext x
          simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_sdiff, id_eq]
          constructor
          · rintro ⟨R, ⟨hR_ne, hR_parts⟩, hx_R⟩
            refine ⟨hcov ▸ Finset.mem_biUnion.mpr ⟨R, hR_parts, hx_R⟩, ?_⟩
            intro hx_P
            exact Finset.disjoint_left.mp (hdisj R hR_parts P hP_parts hR_ne) hx_R hx_P
          · rintro ⟨hx_b, hx_notP⟩
            obtain ⟨R, hR_parts, hx_R⟩ := Finset.mem_biUnion.mp (hcov.symm ▸ hx_b)
            exact ⟨R, ⟨fun h => hx_notP (h ▸ hx_R), hR_parts⟩, hx_R⟩
        · exact fun R hR => hcong R (Finset.mem_of_mem_erase hR)
        · exact fun R₁ hR₁ R₂ hR₂ hne =>
            hdisj R₁ (Finset.mem_of_mem_erase hR₁) R₂ (Finset.mem_of_mem_erase hR₂) hne

lemma center_of_three_connected {board : Shape} (hpoly : polyomino board)
    {parts : Finset Shape} (hcard : parts.card = 3) (hcov : parts.biUnion id = board)
    (hne : ∀ P ∈ parts, P.Nonempty)
    (hdisj : ∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → Disjoint P Q) :
    ∃ C ∈ parts, ∀ P ∈ parts, P ≠ C → ∃ u ∈ C, ∃ v ∈ P, adjacent u v := by
  classical
  have hadj_cut : ∀ (A : Finset Shape), A ⊆ parts → A.Nonempty → (parts \ A).Nonempty →
      ∃ P ∈ A, ∃ Q ∈ parts \ A, ∃ u ∈ P, ∃ v ∈ Q, adjacent u v := by
    intro A hA ⟨P₀, hP₀⟩ ⟨Q₀, hQ₀⟩
    obtain ⟨u₀, hu₀⟩ := hne P₀ (hA hP₀)
    obtain ⟨v₀, hv₀⟩ := hne Q₀ (Finset.mem_sdiff.mp hQ₀).1
    have hu₀_b : u₀ ∈ board := hcov ▸ Finset.mem_biUnion.mpr ⟨P₀, hA hP₀, hu₀⟩
    have hv₀_b : v₀ ∈ board := hcov ▸ Finset.mem_biUnion.mpr ⟨Q₀, (Finset.mem_sdiff.mp hQ₀).1, hv₀⟩
    let inA (x : Cell) : Prop := ∃ P ∈ A, x ∈ P
    have hwalk : ∀ {a b : {c // c ∈ board}},
        Relation.ReflTransGen (fun x y : {c // c ∈ board} => adjacent x.1 y.1) a b →
        inA a.1 → ¬ inA b.1 →
        ∃ x ∈ board, ∃ y ∈ board, inA x ∧ ¬ inA y ∧ adjacent x y := by
      intro a b hab
      induction hab with
      | refl => intro ha hna; exact absurd ha hna
      | @tail b c _ hbc ih =>
        intro ha hnc
        by_cases hnb : inA b.1
        · exact ⟨b.1, b.2, c.1, c.2, hnb, hnc, hbc⟩
        · exact ih ha hnb
    have hu₀_A : inA u₀ := ⟨P₀, hP₀, hu₀⟩
    have hv₀_notA : ¬ inA v₀ := by
      rintro ⟨P, hP, hv₀_P⟩
      have hPQ : P ≠ Q₀ := fun h => (Finset.mem_sdiff.mp hQ₀).2 (h ▸ hP)
      exact Finset.disjoint_left.mp (hdisj P (hA hP) Q₀ (Finset.mem_sdiff.mp hQ₀).1 hPQ) hv₀_P hv₀
    obtain ⟨x, hx_b, y, hy_b, ⟨P, hP, hx_P⟩, hny, hxy⟩ :=
      hwalk (hpoly.2 ⟨u₀, hu₀_b⟩ ⟨v₀, hv₀_b⟩) hu₀_A hv₀_notA
    obtain ⟨Q, hQ_parts, hy_Q⟩ := Finset.mem_biUnion.mp (hcov.symm ▸ hy_b)
    have hQ_notA : Q ∉ A := fun h => hny ⟨Q, h, hy_Q⟩
    exact ⟨P, hP, Q, Finset.mem_sdiff.mpr ⟨hQ_parts, hQ_notA⟩, x, hx_P, y, hy_Q, hxy⟩
  have h1 : ∃ P₁, P₁ ∈ parts := Finset.card_pos.mp (by omega)
  obtain ⟨P₁, hP₁⟩ := h1
  have h2 : (parts.erase P₁).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hP₁, hcard]; decide)
  obtain ⟨P₂, hP₂'⟩ := h2
  have hP₂ := Finset.mem_of_mem_erase hP₂'
  have h12 : P₁ ≠ P₂ := (Finset.mem_erase.mp hP₂').1.symm
  have h3 : ((parts.erase P₁).erase P₂).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hP₂', Finset.card_erase_of_mem hP₁, hcard]; decide)
  obtain ⟨P₃, hP₃''⟩ := h3
  have hP₃' := Finset.mem_of_mem_erase hP₃''
  have hP₃ := Finset.mem_of_mem_erase hP₃'
  have h23 : P₂ ≠ P₃ := (Finset.mem_erase.mp hP₃'').1.symm
  have h13 : P₁ ≠ P₃ := (Finset.mem_erase.mp hP₃').1.symm
  have hparts_eq : parts = {P₁, P₂, P₃} := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · by_contra hnot
      have hsub : {P₁, P₂, P₃, x} ⊆ parts := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> assumption
      have hcard4 : ({P₁, P₂, P₃, x} : Finset Shape).card = 4 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [Finset.card_insert_of_notMem (by simp [h12, h13, Ne.symm hnot.1]),
            Finset.card_insert_of_notMem (by simp [h23, Ne.symm hnot.2.1]),
            Finset.card_insert_of_notMem (by simp [Ne.symm hnot.2.2]),
            Finset.card_singleton]
      have := Finset.card_le_card hsub
      omega
    · have hc3 : ({P₁, P₂, P₃} : Finset Shape).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
            Finset.card_insert_of_notMem (by simp [h23]),
            Finset.card_singleton]
      omega
  let adjP (A B : Shape) : Prop := ∃ u ∈ A, ∃ v ∈ B, adjacent u v
  have hadj_symm : ∀ A B, adjP A B → adjP B A := fun A B ⟨u, hu, v, hv, huv⟩ => ⟨v, hv, u, hu, reverse_adj huv⟩
  have hcut1 : adjP P₁ P₂ ∨ adjP P₁ P₃ := by
    have hsdiff : parts \ {P₁} = {P₂, P₃} := by
      rw [hparts_eq]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hne⟩
        · exact absurd rfl hne
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), h12.symm⟩
        · exact ⟨Or.inr (Or.inr rfl), h13.symm⟩
    obtain ⟨A, hA, B, hB, u, hu, v, hv, huv⟩ :=
      hadj_cut {P₁} (Finset.singleton_subset_iff.mpr hP₁) ⟨P₁, Finset.mem_singleton_self P₁⟩
        (by rw [hsdiff]; exact ⟨P₂, Finset.mem_insert_self _ _⟩)
    rw [Finset.mem_singleton] at hA; subst hA
    rw [hsdiff, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · exact Or.inl ⟨u, hu, v, hv, huv⟩
    · exact Or.inr ⟨u, hu, v, hv, huv⟩
  have hcut2 : adjP P₂ P₁ ∨ adjP P₂ P₃ := by
    have hsdiff : parts \ {P₂} = {P₁, P₃} := by
      rw [hparts_eq]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hne⟩
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, h12⟩
        · exact ⟨Or.inr (Or.inr rfl), h23.symm⟩
    obtain ⟨A, hA, B, hB, u, hu, v, hv, huv⟩ :=
      hadj_cut {P₂} (Finset.singleton_subset_iff.mpr hP₂) ⟨P₂, Finset.mem_singleton_self P₂⟩
        (by rw [hsdiff]; exact ⟨P₁, Finset.mem_insert_self _ _⟩)
    rw [Finset.mem_singleton] at hA; subst hA
    rw [hsdiff, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · exact Or.inl ⟨u, hu, v, hv, huv⟩
    · exact Or.inr ⟨u, hu, v, hv, huv⟩
  have hcut3 : adjP P₃ P₁ ∨ adjP P₃ P₂ := by
    have hsdiff : parts \ {P₃} = {P₁, P₂} := by
      rw [hparts_eq]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hne⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hne
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, h13⟩
        · exact ⟨Or.inr (Or.inl rfl), h23⟩
    obtain ⟨A, hA, B, hB, u, hu, v, hv, huv⟩ :=
      hadj_cut {P₃} (Finset.singleton_subset_iff.mpr hP₃) ⟨P₃, Finset.mem_singleton_self P₃⟩
        (by rw [hsdiff]; exact ⟨P₁, Finset.mem_insert_self _ _⟩)
    rw [Finset.mem_singleton] at hA; subst hA
    rw [hsdiff, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · exact Or.inl ⟨u, hu, v, hv, huv⟩
    · exact Or.inr ⟨u, hu, v, hv, huv⟩
  rcases hcut1 with h12_adj | h13_adj
  · rcases hcut3 with h31_adj | h32_adj
    · refine ⟨P₁, hP₁, fun P hP hneP => ?_⟩
      rw [hparts_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl | rfl
      · exact absurd rfl hneP
      · exact h12_adj
      · exact hadj_symm _ _ h31_adj
    · refine ⟨P₂, hP₂, fun P hP hneP => ?_⟩
      rw [hparts_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl | rfl
      · exact hadj_symm _ _ h12_adj
      · exact absurd rfl hneP
      · exact hadj_symm _ _ h32_adj
  · rcases hcut2 with h21_adj | h23_adj
    · refine ⟨P₁, hP₁, fun P hP hneP => ?_⟩
      rw [hparts_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl | rfl
      · exact absurd rfl hneP
      · exact hadj_symm _ _ h21_adj
      · exact h13_adj
    · refine ⟨P₃, hP₃, fun P hP hneP => ?_⟩
      rw [hparts_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl | rfl
      · exact hadj_symm _ _ h13_adj
      · exact hadj_symm _ _ h23_adj
      · exact absurd rfl hneP

lemma pents_bounds :
    (pents.all fun Q => !Q.isEmpty && Q.all fun p =>
      decide (0 ≤ p.1 ∧ p.1 ≤ 4 ∧ 0 ≤ p.2 ∧ p.2 ≤ 4)) = true := by
  decide +kernel

lemma tris_bounds :
    (tris.all fun Q => !Q.isEmpty && Q.all fun p =>
      decide (0 ≤ p.1 ∧ p.1 ≤ 4 ∧ 0 ≤ p.2 ∧ p.2 ≤ 4)) = true := by
  decide +kernel

lemma pents_inBox {Q : List Cell} (hQ : Q ∈ pents) : ∀ u ∈ Q, inBox u := by
  intro u hu
  have h1 := List.all_eq_true.mp pents_bounds Q hQ
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  have h2 := of_decide_eq_true (List.all_eq_true.mp h1.2 u hu)
  exact ⟨by omega, by omega, by omega, by omega⟩

lemma pents_nonempty {Q : List Cell} (hQ : Q ∈ pents) : Q ≠ [] := by
  have h1 := List.all_eq_true.mp pents_bounds Q hQ
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h1
  exact h1.1

lemma tris_inBox {Q : List Cell} (hQ : Q ∈ tris) : ∀ u ∈ Q, inBox u := by
  intro u hu
  have h1 := List.all_eq_true.mp tris_bounds Q hQ
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  have h2 := of_decide_eq_true (List.all_eq_true.mp h1.2 u hu)
  exact ⟨by omega, by omega, by omega, by omega⟩

lemma tris_nonempty {Q : List Cell} (hQ : Q ∈ tris) : Q ≠ [] := by
  have h1 := List.all_eq_true.mp tris_bounds Q hQ
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h1
  exact h1.1

lemma mem_c2List_of_adj {Q : List Cell} (hQ : Q ∈ pents) {T : Shape}
    (hcong : congruent Q.toFinset T) (hdisj : Disjoint Q.toFinset T)
    (hadj : ∃ x ∈ Q.toFinset, ∃ y ∈ T, adjacent x y) :
    (∃ l : List Cell, l.toFinset = T ∧ encSorted l ∈ c2List Q) ∧
    (∀ p ∈ T, -5 ≤ p.1 ∧ p.1 ≤ 9 ∧ -5 ≤ p.2 ∧ p.2 ≤ 9) := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff Q.toFinset T).mp hcong
  obtain ⟨x, hx_Q, y, hy_T, hxy⟩ := hadj
  have hy_notQ : y ∉ Q := by
    intro hmem
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hmem) hy_T
  have hy_bound : y ∈ adjBoundary Q :=
    mem_adjBoundary.mpr ⟨hy_notQ, x, List.mem_toFinset.mp hx_Q, hxy⟩
  obtain ⟨u, hu_Q, hu_eq⟩ := Finset.mem_image.mp hy_T
  have ho_eq : o = y - turn g u := eq_sub_of_add_eq (show o + turn g u = y from hu_eq)
  have hx_bound : ∀ p ∈ Q, 0 ≤ p.1 ∧ p.1 ≤ 4 ∧ 0 ≤ p.2 ∧ p.2 ≤ 4 := by
    intro p hp
    have h1 := List.all_eq_true.mp pents_bounds Q hQ
    simp only [Bool.and_eq_true] at h1
    exact of_decide_eq_true (List.all_eq_true.mp h1.2 p hp)
  have hy_box : -1 ≤ y.1 ∧ y.1 ≤ 5 ∧ -1 ≤ y.2 ∧ y.2 ≤ 5 := by
    have hxQ := hx_bound x (List.mem_toFinset.mp hx_Q)
    rcases hxy with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> omega
  have hT_box : ∀ p ∈ Q.toFinset.image (move g o),
      -5 ≤ p.1 ∧ p.1 ≤ 9 ∧ -5 ≤ p.2 ∧ p.2 ≤ 9 := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    have hv_b := hx_bound v (List.mem_toFinset.mp hv)
    have hu_b := hx_bound u (List.mem_toFinset.mp hu_Q)
    have hdiff : -4 ≤ (turn g v).1 - (turn g u).1 ∧ (turn g v).1 - (turn g u).1 ≤ 4 ∧
        -4 ≤ (turn g v).2 - (turn g u).2 ∧ (turn g v).2 - (turn g u).2 ≤ 4 := by
      obtain ⟨s, sx, sy⟩ := g
      cases s <;> cases sx <;> cases sy <;>
        simp [turn, sign] <;> omega
    change -5 ≤ (o + turn g v).1 ∧ (o + turn g v).1 ≤ 9 ∧
        -5 ≤ (o + turn g v).2 ∧ (o + turn g v).2 ≤ 9
    rw [ho_eq]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    omega
  refine ⟨⟨(Q.map (turn g)).map fun v => (y.1 - (turn g u).1 + v.1, y.2 - (turn g u).2 + v.2),
    ?_, ?_⟩, hT_box⟩
  · ext z
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, move]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨v, hv, ?_⟩
      rw [ho_eq]
      ext <;> simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨turn g v, ⟨v, hv, rfl⟩, ?_⟩
      rw [ho_eq]
      ext <;> simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  · simp only [c2List, mem_dedupList, List.mem_flatMap, List.mem_filterMap, Option.mem_def,
      Option.ite_none_right_eq_some, Option.some.injEq]
    refine ⟨g, allOrients_mem g, turn g u, List.mem_map.mpr ⟨u, List.mem_toFinset.mp hu_Q, rfl⟩,
      y, hy_bound, ?_, rfl⟩
    rw [List.all_eq_true]
    intro z hz
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    rw [mem_encSorted] at hz ⊢
    rintro ⟨q, hq, hzq⟩
    obtain ⟨p, hp, rfl⟩ := hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    have hp_T : move g o v ∈ Q.toFinset.image (move g o) :=
      Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr hv, rfl⟩
    have hmove_eq : move g o v = (y.1 - (turn g u).1 + (turn g v).1, y.2 - (turn g u).2 + (turn g v).2) := by
      simp only [move, ho_eq]
      ext <;> simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    have hp_box : inBox (y.1 - (turn g u).1 + (turn g v).1, y.2 - (turn g u).2 + (turn g v).2) := by
      have := hT_box _ (hmove_eq ▸ hp_T)
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hpeq : q = (y.1 - (turn g u).1 + (turn g v).1, y.2 - (turn g u).2 + (turn g v).2) :=
      encCell_inj (pents_inBox hQ q hq) hp_box hzq
    have hq_T : q ∈ Q.toFinset.image (move g o) := by
      rw [hpeq, ← hmove_eq]
      exact hp_T
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hq) hq_T

lemma listNatLe_total (a b : List ℕ) : listNatLe a b = true ∨ listNatLe b a = true := by
  induction a generalizing b with
  | nil => left; simp [listNatLe]
  | cons x xs ih =>
    cases b with
    | nil => right; simp [listNatLe]
    | cons y ys =>
      dsimp [listNatLe]
      by_cases hxy : x = y
      · subst hxy
        rw [beq_self_eq_true, if_pos rfl]
        exact ih ys
      · have hne1 : (x == y) = false := beq_false_of_ne hxy
        have hne2 : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
        rw [hne1, hne2]
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        omega

lemma listNatLe_trans {a b c : List ℕ} (hab : listNatLe a b = true)
    (hbc : listNatLe b c = true) : listNatLe a c = true := by
  induction a generalizing b c with
  | nil => simp [listNatLe]
  | cons x xs ih =>
    cases b with
    | nil => simp [listNatLe] at hab
    | cons y ys =>
      cases c with
      | nil => simp [listNatLe] at hbc
      | cons z zs =>
        dsimp [listNatLe] at hab hbc ⊢
        by_cases hxy : x = y
        · subst hxy
          simp only [beq_self_eq_true, ↓reduceIte] at hab
          by_cases hxz : x = z
          · subst hxz
            simp only [beq_self_eq_true, ↓reduceIte] at hbc ⊢
            exact ih hab hbc
          · have hne : (x == z) = false := beq_false_of_ne hxz
            rw [hne] at hbc ⊢
            exact hbc
        · have hne1 : (x == y) = false := beq_false_of_ne hxy
          rw [hne1] at hab
          have hlt1 : x < y := of_decide_eq_true hab
          by_cases hyz : y = z
          · subst hyz
            rw [hne1]
            exact hab
          · have hne2 : (y == z) = false := beq_false_of_ne hyz
            rw [hne2] at hbc
            have hlt2 : y < z := of_decide_eq_true hbc
            have hne3 : (x == z) = false := beq_false_of_ne (by omega)
            rw [hne3]
            exact decide_eq_true (lt_trans hlt1 hlt2)

lemma autMoves_complete {Q : List Cell} (hQ : Q ∈ pents) (g : Orientation) (o : Cell)
    (hfix : Q.toFinset.image (move g o) = Q.toFinset) : (g, o) ∈ autMoves Q := by
  have hne := pents_nonempty hQ
  cases hQ_cases : Q with
  | nil => exact absurd hQ_cases hne
  | cons q0 qs =>
    have hq0_mem : q0 ∈ Q := by rw [hQ_cases]; exact List.mem_cons_self
    have hm_zero : ∀ (xs : List Cell), xs ≠ [] →
        ∃ mx my : ℤ, (∀ x ∈ xs, mx ≤ x.1 ∧ my ≤ x.2) ∧
          (∃ x ∈ xs, x.1 = mx) ∧ (∃ y ∈ xs, y.2 = my) := by
      intro xs hxs
      cases xs with
      | nil => exact absurd rfl hxs
      | cons p0 ps =>
        have hfold_min1 : ∀ (l : List Cell) (init : ℤ),
            (∀ x ∈ l, l.foldl (fun m p => min m p.1) init ≤ x.1) ∧
            l.foldl (fun m p => min m p.1) init ≤ init ∧
            (l.foldl (fun m p => min m p.1) init = init ∨
              ∃ x ∈ l, l.foldl (fun m p => min m p.1) init = x.1) := by
          intro l
          induction l with
          | nil => intro init; exact ⟨by simp, le_rfl, Or.inl rfl⟩
          | cons a as ih =>
            intro init
            obtain ⟨h1, h2, h3⟩ := ih (min init a.1)
            refine ⟨?_, le_trans h2 (min_le_left _ _), ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact le_trans h2 (min_le_right _ _)
              · exact h1 x hx'
            · rcases h3 with heq | ⟨x, hx, heq⟩
              · rw [List.foldl_cons, heq]
                rcases min_cases init a.1 with ⟨hm, _⟩ | ⟨hm, _⟩
                · exact Or.inl hm
                · exact Or.inr ⟨a, List.mem_cons_self, hm⟩
              · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, heq⟩
        have hfold_min2 : ∀ (l : List Cell) (init : ℤ),
            (∀ x ∈ l, l.foldl (fun m p => min m p.2) init ≤ x.2) ∧
            l.foldl (fun m p => min m p.2) init ≤ init ∧
            (l.foldl (fun m p => min m p.2) init = init ∨
              ∃ x ∈ l, l.foldl (fun m p => min m p.2) init = x.2) := by
          intro l
          induction l with
          | nil => intro init; exact ⟨by simp, le_rfl, Or.inl rfl⟩
          | cons a as ih =>
            intro init
            obtain ⟨h1, h2, h3⟩ := ih (min init a.2)
            refine ⟨?_, le_trans h2 (min_le_left _ _), ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact le_trans h2 (min_le_right _ _)
              · exact h1 x hx'
            · rcases h3 with heq | ⟨x, hx, heq⟩
              · rw [List.foldl_cons, heq]
                rcases min_cases init a.2 with ⟨hm, _⟩ | ⟨hm, _⟩
                · exact Or.inl hm
                · exact Or.inr ⟨a, List.mem_cons_self, hm⟩
              · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, heq⟩
        obtain ⟨h1a, _, h1c⟩ := hfold_min1 (p0 :: ps) p0.1
        obtain ⟨h2a, _, h2c⟩ := hfold_min2 (p0 :: ps) p0.2
        refine ⟨_, _, fun x hx => ⟨h1a x hx, h2a x hx⟩, ?_, ?_⟩
        · rcases h1c with heq | ⟨x, hx, heq⟩
          · exact ⟨p0, List.mem_cons_self, heq.symm⟩
          · exact ⟨x, hx, heq.symm⟩
        · rcases h2c with heq | ⟨y, hy, heq⟩
          · exact ⟨p0, List.mem_cons_self, heq.symm⟩
          · exact ⟨y, hy, heq.symm⟩
    have hQ_min0 : (∀ u ∈ Q, 0 ≤ u.1 ∧ 0 ≤ u.2) ∧ (∃ u ∈ Q, u.1 = 0) ∧ (∃ u ∈ Q, u.2 = 0) := by
      have h1 := List.all_eq_true.mp pents_bounds Q hQ
      simp only [Bool.and_eq_true] at h1
      have hb : ∀ u ∈ Q, 0 ≤ u.1 ∧ u.1 ≤ 4 ∧ 0 ≤ u.2 ∧ u.2 ≤ 4 :=
        fun u hu => of_decide_eq_true (List.all_eq_true.mp h1.2 u hu)
      have hmin_pents : (pents.all fun P => P.any (fun p => p.1 == 0) && P.any (fun p => p.2 == 0)) = true := by
        decide +kernel
      have h2 := List.all_eq_true.mp hmin_pents Q hQ
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h2
      exact ⟨fun u hu => ⟨(hb u hu).1, (hb u hu).2.2.1⟩, h2.1, h2.2⟩
    have htQ_min : ∀ u ∈ Q.map (turn g),
        let tQ := Q.map (turn g)
        let mx := tQ.foldl (fun m p => min m p.1) (turn g q0).1
        let my := tQ.foldl (fun m p => min m p.2) (turn g q0).2
        mx ≤ u.1 ∧ my ≤ u.2 := by
      intro u hu
      have hm_le1 : ∀ (l : List Cell) (init : ℤ) (x : Cell), x ∈ l →
          l.foldl (fun m p => min m p.1) init ≤ x.1 := by
        intro l
        induction l with
        | nil => intro _ _ hx; simp at hx
        | cons a as ih =>
          intro init x hx
          have h0 : ∀ (l' : List Cell) (i' : ℤ), l'.foldl (fun m p => min m p.1) i' ≤ i' := by
            intro l'
            induction l' with
            | nil => intro i'; exact le_rfl
            | cons b bs ih' => intro i'; exact le_trans (ih' _) (min_le_left _ _)
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_trans (h0 as _) (min_le_right _ _)
          · exact ih _ x hx'
      have hm_le2 : ∀ (l : List Cell) (init : ℤ) (x : Cell), x ∈ l →
          l.foldl (fun m p => min m p.2) init ≤ x.2 := by
        intro l
        induction l with
        | nil => intro _ _ hx; simp at hx
        | cons a as ih =>
          intro init x hx
          have h0 : ∀ (l' : List Cell) (i' : ℤ), l'.foldl (fun m p => min m p.2) i' ≤ i' := by
            intro l'
            induction l' with
            | nil => intro i'; exact le_rfl
            | cons b bs ih' => intro i'; exact le_trans (ih' _) (min_le_left _ _)
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_trans (h0 as _) (min_le_right _ _)
          · exact ih _ x hx'
      exact ⟨hm_le1 _ _ u hu, hm_le2 _ _ u hu⟩
    obtain ⟨u₁, hu₁_Q, hu₁_x⟩ := hQ_min0.2.1
    obtain ⟨u₂, hu₂_Q, hu₂_y⟩ := hQ_min0.2.2
    have hu₁_img : u₁ ∈ Q.toFinset.image (move g o) := by rw [hfix]; exact List.mem_toFinset.mpr hu₁_Q
    have hu₂_img : u₂ ∈ Q.toFinset.image (move g o) := by rw [hfix]; exact List.mem_toFinset.mpr hu₂_Q
    obtain ⟨v₁, hv₁_Q, hv₁_eq⟩ := Finset.mem_image.mp hu₁_img
    obtain ⟨v₂, hv₂_Q, hv₂_eq⟩ := Finset.mem_image.mp hu₂_img
    let tQ := Q.map (turn g)
    let mx := tQ.foldl (fun m p => min m p.1) (turn g q0).1
    let my := tQ.foldl (fun m p => min m p.2) (turn g q0).2
    have ho1 : o.1 = -mx := by
      have hv1_x : o.1 + (turn g v₁).1 = 0 := by
        have := congrArg Prod.fst hv₁_eq; simpa [move, hu₁_x] using this
      have hmx_le : mx ≤ (turn g v₁).1 := (htQ_min _ (List.mem_map_of_mem (List.mem_toFinset.mp hv₁_Q))).1
      obtain ⟨mx', _, hm', ⟨w₁, hw₁, hw₁_eq⟩, _⟩ := hm_zero tQ (by simp [tQ, hQ_cases])
      obtain ⟨z₁, hz₁_Q, rfl⟩ := List.mem_map.mp hw₁
      have hz₁_img : move g o z₁ ∈ Q.toFinset := by
        rw [← hfix]; exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hz₁_Q)
      have hz₁_nonneg := (hQ_min0.1 _ (List.mem_toFinset.mp hz₁_img)).1
      have hmx_eq : mx = mx' := by
        apply le_antisymm
        · rw [← hw₁_eq]; exact (htQ_min _ hw₁).1
        · have hq0_ge := hm' (turn g q0) (List.mem_map_of_mem hq0_mem)
          have hfold_ge : ∀ (l : List Cell) (init : ℤ), mx' ≤ init → (∀ a ∈ l, mx' ≤ a.1) →
              mx' ≤ l.foldl (fun m p => min m p.1) init := by
            intro l
            induction l with
            | nil => intro init hi _; exact hi
            | cons a as ih =>
              intro init hi ha
              exact ih _ (le_min hi (ha a List.mem_cons_self)) (fun b hb => ha b (List.mem_cons_of_mem a hb))
          exact hfold_ge tQ (turn g q0).1 hq0_ge.1 (fun a ha => (hm' a ha).1)
      have h1 : o.1 + (turn g z₁).1 ≥ 0 := by simpa [move] using hz₁_nonneg
      omega
    have ho2 : o.2 = -my := by
      have hv2_y : o.2 + (turn g v₂).2 = 0 := by
        have := congrArg Prod.snd hv₂_eq; simpa [move, hu₂_y] using this
      have hmy_le : my ≤ (turn g v₂).2 := (htQ_min _ (List.mem_map_of_mem (List.mem_toFinset.mp hv₂_Q))).2
      obtain ⟨_, my', hm', _, ⟨w₂, hw₂, hw₂_eq⟩⟩ := hm_zero tQ (by simp [tQ, hQ_cases])
      obtain ⟨z₂, hz₂_Q, rfl⟩ := List.mem_map.mp hw₂
      have hz₂_img : move g o z₂ ∈ Q.toFinset := by
        rw [← hfix]; exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hz₂_Q)
      have hz₂_nonneg := (hQ_min0.1 _ (List.mem_toFinset.mp hz₂_img)).2
      have hmy_eq : my = my' := by
        apply le_antisymm
        · rw [← hw₂_eq]; exact (htQ_min _ hw₂).2
        · have hfold_ge : ∀ (l : List Cell) (init : ℤ), my' ≤ init → (∀ a ∈ l, my' ≤ a.2) →
              my' ≤ l.foldl (fun m p => min m p.2) init := by
            intro l
            induction l with
            | nil => intro init hi _; exact hi
            | cons a as ih =>
              intro init hi ha
              exact ih _ (le_min hi (ha a List.mem_cons_self)) (fun b hb => ha b (List.mem_cons_of_mem a hb))
          exact hfold_ge tQ (turn g q0).2 (hm' _ (List.mem_map_of_mem hq0_mem)).2 (fun a ha => (hm' a ha).2)
      have h2 : o.2 + (turn g z₂).2 ≥ 0 := by simpa [move] using hz₂_nonneg
      omega
    have ho_eq : (-mx, -my) = o := by ext <;> omega
    simp only [autMoves, List.mem_filterMap, Option.mem_def]
    refine ⟨g, allOrients_mem g, ?_⟩
    have htQ_cons : tQ = turn g q0 :: qs.map (turn g) := by simp [tQ, hQ_cases]
    have hfold1_eq : (turn g q0 :: qs.map (turn g)).foldl (fun m p => min m p.1) (turn g q0).1 = mx := by
      simp [tQ, hQ_cases, mx]
    have hfold2_eq : (turn g q0 :: qs.map (turn g)).foldl (fun m p => min m p.2) (turn g q0).2 = my := by
      simp [tQ, hQ_cases, my]
    have henc_eq : encSorted (tQ.map (fun p => o + p)) = encSorted Q := by
      refine encSorted_eq_of_toFinset ?_
      rw [← hfix]
      ext z
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, tQ, move]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨turn g u, ⟨u, hu, rfl⟩, rfl⟩
    rw [show List.map (turn g) (q0 :: qs) = turn g q0 :: qs.map (turn g) from rfl]
    dsimp only
    rw [hfold1_eq, hfold2_eq, ho_eq, ← htQ_cons, ← hQ_cases, henc_eq, beq_self_eq_true, if_pos rfl]

lemma autMoves_fixes {Q : List Cell} (hQ : Q ∈ pents) {g : Orientation} {o : Cell}
    (h : (g, o) ∈ autMoves Q) : Q.toFinset.image (move g o) = Q.toFinset := by
  simp only [autMoves, List.mem_filterMap] at h
  obtain ⟨g', _, hsome⟩ := h
  cases htQ : Q.map (turn g') with
  | nil => rw [htQ] at hsome; simp at hsome
  | cons p0 ps =>
    rw [htQ] at hsome
    dsimp only at hsome
    by_cases heq : (encSorted ((p0 :: ps).map (fun p =>
        (-(p0 :: ps).foldl (fun m p => min m p.1) p0.1,
         -(p0 :: ps).foldl (fun m p => min m p.2) p0.2) + p)) == encSorted Q) = true
    · rw [if_pos heq] at hsome
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      have hset : encSorted ((p0 :: ps).map (fun p =>
          (-(p0 :: ps).foldl (fun m p => min m p.1) p0.1,
           -(p0 :: ps).foldl (fun m p => min m p.2) p0.2) + p)) = encSorted Q :=
        eq_of_beq heq
      have hfold_b1 : ∀ (l : List Cell) (init : ℤ),
          (∀ x ∈ l, -4 ≤ x.1 ∧ x.1 ≤ 4 ∧ -4 ≤ x.2 ∧ x.2 ≤ 4) →
          -4 ≤ init ∧ init ≤ 4 →
          -4 ≤ l.foldl (fun m p => min m p.1) init ∧ l.foldl (fun m p => min m p.1) init ≤ 4 := by
        intro l
        induction l with
        | nil => intro init _ hi; exact hi
        | cons a as ih =>
          intro init hl hi
          have ha := hl a List.mem_cons_self
          exact ih _ (fun x hx => hl x (List.mem_cons_of_mem a hx))
            ⟨le_min hi.1 ha.1, le_trans (min_le_left _ _) hi.2⟩
      have hfold_b2 : ∀ (l : List Cell) (init : ℤ),
          (∀ x ∈ l, -4 ≤ x.1 ∧ x.1 ≤ 4 ∧ -4 ≤ x.2 ∧ x.2 ≤ 4) →
          -4 ≤ init ∧ init ≤ 4 →
          -4 ≤ l.foldl (fun m p => min m p.2) init ∧ l.foldl (fun m p => min m p.2) init ≤ 4 := by
        intro l
        induction l with
        | nil => intro init _ hi; exact hi
        | cons a as ih =>
          intro init hl hi
          have ha := hl a List.mem_cons_self
          exact ih _ (fun x hx => hl x (List.mem_cons_of_mem a hx))
            ⟨le_min hi.1 ha.2.2.1, le_trans (min_le_left _ _) hi.2⟩
      have htQ_b : ∀ x ∈ p0 :: ps, -4 ≤ x.1 ∧ x.1 ≤ 4 ∧ -4 ≤ x.2 ∧ x.2 ≤ 4 := by
        intro x hx
        rw [← htQ] at hx
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        have h1 := List.all_eq_true.mp pents_bounds Q hQ
        simp only [Bool.and_eq_true] at h1
        have hu_b := of_decide_eq_true (List.all_eq_true.mp h1.2 u hu)
        obtain ⟨s, sx, sy⟩ := g'
        cases s <;> cases sx <;> cases sy <;> simp [turn, sign] <;> omega
      have hmb := hfold_b1 (p0 :: ps) p0.1 htQ_b ⟨(htQ_b p0 List.mem_cons_self).1, (htQ_b p0 List.mem_cons_self).2.1⟩
      have hmb2 := hfold_b2 (p0 :: ps) p0.2 htQ_b ⟨(htQ_b p0 List.mem_cons_self).2.2.1, (htQ_b p0 List.mem_cons_self).2.2.2⟩
      have himg_sub : Q.toFinset.image (move g'
          (-(p0 :: ps).foldl (fun m p => min m p.1) p0.1,
           -(p0 :: ps).foldl (fun m p => min m p.2) p0.2)) ⊆ Q.toFinset := by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
        have htu : turn g' u ∈ p0 :: ps := htQ ▸ List.mem_map_of_mem (List.mem_toFinset.mp hu)
        have henc : encCell (move g'
            (-(p0 :: ps).foldl (fun m p => min m p.1) p0.1,
             -(p0 :: ps).foldl (fun m p => min m p.2) p0.2) u) ∈ encSorted Q := by
          rw [← hset, mem_encSorted]
          exact ⟨_, List.mem_map_of_mem htu, rfl⟩
        rw [mem_encSorted] at henc
        obtain ⟨q, hq, hq_enc⟩ := henc
        have htu_b := htQ_b (turn g' u) htu
        have hmove_box : inBox (move g'
            (-(p0 :: ps).foldl (fun m p => min m p.1) p0.1,
             -(p0 :: ps).foldl (fun m p => min m p.2) p0.2) u) := by
          simp only [inBox, move, Prod.fst_add, Prod.snd_add]
          omega
        rw [encCell_inj hmove_box (pents_inBox hQ q hq) hq_enc.symm]
        exact List.mem_toFinset.mpr hq
      exact Finset.eq_of_subset_of_card_le himg_sub
        (by rw [Finset.card_image_of_injective _ (move_injective _ _)])
    · rw [if_neg heq] at hsome
      simp at hsome

-- ---- Section 4: Fast kernel checks and assembly ----

def triOris0 : List (List ℕ) := relOrients [(0, 0), (0, 1), (0, 2)]
def triOris1 : List (List ℕ) := relOrients [(0, 0), (0, 1), (1, 0)]
def pentOrisList : List (List (List ℕ)) := pents.map relOrients

def toOri4 : List ℕ → ℕ × ℕ × ℕ × ℕ
  | [_, d1, d2, d3, d4] => (d1, d2, d3, d4)
  | _ => (0, 0, 0, 0)

def toOri2 : List ℕ → ℕ × ℕ
  | [_, d1, d2] => (d1, d2)
  | _ => (0, 0)

def pentOris4 : List (List (ℕ × ℕ × ℕ × ℕ)) := pentOrisList.map (List.map toOri4)

def nthShape {α : Type*} [Inhabited α] : ℕ → List α → α
  | _, [] => default
  | 0, x :: _ => x
  | n + 1, _ :: xs => nthShape n xs

def dropTo (t : ℕ) : List ℕ → Option (List ℕ)
  | [] => none
  | b :: bs =>
    if Nat.beq b t then some bs
    else if Nat.ble b t then dropTo t bs
    else none

def fits4 (p0 : ℕ) (bs : List ℕ) (d1 d2 d3 d4 : ℕ) : Bool :=
  match dropTo (Nat.add p0 d1) bs with
  | none => false
  | some bs1 =>
    match dropTo (Nat.add p0 d2) bs1 with
    | none => false
    | some bs2 =>
      match dropTo (Nat.add p0 d3) bs2 with
      | none => false
      | some bs3 =>
        match dropTo (Nat.add p0 d4) bs3 with
        | none => false
        | some _ => true

def fits2 (p0 : ℕ) (bs : List ℕ) (d1 d2 : ℕ) : Bool :=
  match dropTo (Nat.add p0 d1) bs with
  | none => false
  | some bs1 =>
    match dropTo (Nat.add p0 d2) bs1 with
    | none => false
    | some _ => true

def remove1 (t : ℕ) : List ℕ → List ℕ
  | [] => []
  | b :: bs => if Nat.beq b t then bs else b :: remove1 t bs

def remove4 (p0 : ℕ) (bs : List ℕ) (d1 d2 d3 d4 : ℕ) : List ℕ :=
  remove1 (Nat.add p0 d4) (remove1 (Nat.add p0 d3) (remove1 (Nat.add p0 d2) (remove1 (Nat.add p0 d1) bs)))

def remove2 (p0 : ℕ) (bs : List ℕ) (d1 d2 : ℕ) : List ℕ :=
  remove1 (Nat.add p0 d2) (remove1 (Nat.add p0 d1) bs)

def anyOri4 (p0 : ℕ) (bs : List ℕ) (rec : List ℕ → Bool) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => false
  | (d1, d2, d3, d4) :: rest =>
    if fits4 p0 bs d1 d2 d3 d4 then
      if rec (remove4 p0 bs d1 d2 d3 d4) then true
      else anyOri4 p0 bs rec rest
    else anyOri4 p0 bs rec rest

def canTile4 : ℕ → List (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool
  | 0, _, bs => bs.isEmpty
  | _ + 1, _, [] => true
  | k + 1, oris, p0 :: bs => anyOri4 p0 bs (canTile4 k oris) oris

def anyOri2 (p0 : ℕ) (bs : List ℕ) (rec : List ℕ → Bool) : List (ℕ × ℕ) → Bool
  | [] => false
  | (d1, d2) :: rest =>
    if fits2 p0 bs d1 d2 then
      if rec (remove2 p0 bs d1 d2) then true
      else anyOri2 p0 bs rec rest
    else anyOri2 p0 bs rec rest

def canTile2 : ℕ → List (ℕ × ℕ) → List ℕ → Bool
  | 0, _, bs => bs.isEmpty
  | _ + 1, _, [] => true
  | k + 1, oris, p0 :: bs => anyOri2 p0 bs (canTile2 k oris) oris

def force15 (bs : List ℕ) (f : List ℕ → Bool) : Bool :=
  match bs with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14] =>
    f [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
  | _ => f bs

lemma force15_eq (bs : List ℕ) (f : List ℕ → Bool) : force15 bs f = f bs := by
  unfold force15
  split <;> rfl

def tri0Lit2 : List (ℕ × ℕ) := [(1, 2), (32, 64)]
def tri1Lit2 : List (ℕ × ℕ) := [(1, 32), (1, 33), (32, 33), (31, 32)]

lemma tri0Lit2_eq : triOris0.map toOri2 = tri0Lit2 := by decide +kernel
lemma tri1Lit2_eq : triOris1.map toOri2 = tri1Lit2 := by decide +kernel

def countPents4 (board : List ℕ) : List (List (ℕ × ℕ × ℕ × ℕ)) → ℕ → Bool
  | [], hits =>
    if Nat.beq hits 0 then true
    else if Nat.ble 3 hits then false
    else
      let tHits := Nat.add (if canTile2 5 tri0Lit2 board then 1 else 0)
                           (if canTile2 5 tri1Lit2 board then 1 else 0)
      Nat.ble (Nat.add hits tHits) 2
  | oris :: rs, hits =>
    if Nat.ble 3 hits then false
    else
      let hits' := if canTile4 3 oris board then Nat.succ hits else hits
      countPents4 board rs hits'

def checkPairs4 (qEnc : List ℕ) (restPents : List (List (ℕ × ℕ × ℕ × ℕ)))
    (c2 : List (List ℕ)) : List (List ℕ) → Bool
  | [] => true
  | t2 :: rest =>
    let ok2 := c2.all fun t3 =>
      if listNatLe t2 t3 && disjointFuel 10 t2 t3 then
        force15 (mergeFuel 16 qEnc (mergeFuel 10 t2 t3)) fun b => countPents4 b restPents 0
      else true
    if ok2 then checkPairs4 qEnc restPents c2 rest else false

def checkPent4 (a : ℕ) : Bool :=
  let Q := nthShape a pents
  checkPairs4 (encSorted Q) (pentOris4.drop (a + 1)) (c2List Q) (c2Reps Q)

lemma removeShift_sound : ∀ (p0 : ℕ) (bs ds rem : List ℕ),
    bs.Pairwise (· < ·) → ds.Pairwise (· < ·) →
    removeShift p0 bs ds = some rem →
    (∀ d ∈ ds, p0 + d ∈ bs) ∧ rem.Pairwise (· < ·) ∧
      ∀ x, x ∈ rem ↔ x ∈ bs ∧ ∀ d ∈ ds, x ≠ p0 + d
  | _, [], [], rem, _, _, h => by
    simp only [removeShift, Option.some.injEq] at h
    subst h
    exact ⟨(fun _ hd => by simp at hd), List.Pairwise.nil, fun x => by simp⟩
  | _, [], _ :: _, _, _, _, h => by simp [removeShift] at h
  | _, b :: bs, [], rem, hbs, _, h => by
    simp only [removeShift, Option.some.injEq] at h
    subst h
    exact ⟨(fun _ hd => by simp at hd), hbs, fun x => by simp⟩
  | p0, b :: bs, d :: ds, rem, hbs, hds, h => by
    obtain ⟨hb_lt, hbs'⟩ := List.pairwise_cons.mp hbs
    obtain ⟨hd_lt, hds'⟩ := List.pairwise_cons.mp hds
    dsimp [removeShift] at h
    by_cases hbeq : (b == p0 + d) = true
    · have heq : b = p0 + d := eq_of_beq hbeq
      rw [if_pos hbeq] at h
      obtain ⟨hsub, hr_s, hr_mem⟩ := removeShift_sound p0 bs ds rem hbs' hds' h
      refine ⟨?_, hr_s, ?_⟩
      · intro d' hd'
        rcases List.mem_cons.mp hd' with rfl | hd''
        · exact heq ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem b (hsub d' hd'')
      · intro x
        rw [hr_mem]
        constructor
        · rintro ⟨hx_bs, hx_not⟩
          refine ⟨List.mem_cons_of_mem b hx_bs, fun d' hd' => ?_⟩
          rcases List.mem_cons.mp hd' with rfl | hd''
          · have := hb_lt x hx_bs; omega
          · exact hx_not d' hd''
        · rintro ⟨hx, hx_not⟩
          rcases List.mem_cons.mp hx with rfl | hx_bs
          · exact absurd heq (hx_not d List.mem_cons_self)
          · exact ⟨hx_bs, fun d' hd' => hx_not d' (List.mem_cons_of_mem d hd')⟩
    · rw [if_neg hbeq] at h
      have hne : b ≠ p0 + d := fun e => hbeq (beq_iff_eq.mpr e)
      by_cases hlt : b < p0 + d
      · rw [if_pos hlt] at h
        cases hrec : removeShift p0 bs (d :: ds) with
        | none => rw [hrec] at h; simp at h
        | some r =>
          rw [hrec] at h
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨hsub, hr_s, hr_mem⟩ := removeShift_sound p0 bs (d :: ds) r hbs' hds hrec
          refine ⟨fun d' hd' => List.mem_cons_of_mem b (hsub d' hd'), ?_, ?_⟩
          · refine List.pairwise_cons.mpr ⟨?_, hr_s⟩
            intro z hz
            exact hb_lt z ((hr_mem z).mp hz).1
          · intro x
            simp only [List.mem_cons, hr_mem]
            constructor
            · rintro (rfl | ⟨hx_bs, hx_not⟩)
              · refine ⟨Or.inl rfl, fun d' hd' => ?_⟩
                rcases hd' with rfl | hd''
                · omega
                · have := hd_lt d' hd''; omega
              · exact ⟨Or.inr hx_bs, hx_not⟩
            · rintro ⟨rfl | hx_bs, hx_not⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hx_bs, hx_not⟩
      · rw [if_neg hlt] at h
        simp at h

lemma dropTo_of_mem_sorted (t : ℕ) : ∀ (bs : List ℕ), bs.Pairwise (· < ·) → t ∈ bs →
    ∃ suf, dropTo t bs = some suf ∧ suf.Pairwise (· < ·) ∧ ∀ x, x ∈ suf ↔ x ∈ bs ∧ t < x
  | [], _, ht => by simp at ht
  | b :: bs, hbs, ht => by
    obtain ⟨hb_lt, hbs'⟩ := List.pairwise_cons.mp hbs
    dsimp [dropTo]
    by_cases hbeq : Nat.beq b t = true
    · have heq : b = t := Nat.eq_of_beq_eq_true hbeq
      rw [if_pos hbeq]
      refine ⟨bs, rfl, hbs', fun x => ?_⟩
      constructor
      · intro hx; exact ⟨List.mem_cons_of_mem b hx, heq ▸ hb_lt x hx⟩
      · rintro ⟨hx, hlt⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hx'
    · rw [if_neg hbeq]
      have hne : b ≠ t := fun e => hbeq (Nat.beq_eq.mpr e)
      have ht' : t ∈ bs := (List.mem_cons.mp ht).resolve_left hne.symm
      have hbt : b < t := hb_lt t ht'
      have hble : Nat.ble b t = true := Nat.ble_eq.mpr (le_of_lt hbt)
      rw [if_pos hble]
      obtain ⟨suf, hdt, hsuf_s, hsuf_mem⟩ := dropTo_of_mem_sorted t bs hbs' ht'
      refine ⟨suf, hdt, hsuf_s, fun x => ?_⟩
      rw [hsuf_mem]
      constructor
      · rintro ⟨hx, htx⟩; exact ⟨List.mem_cons_of_mem b hx, htx⟩
      · rintro ⟨hx, htx⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact ⟨hx', htx⟩

lemma remove1_of_sorted (t : ℕ) : ∀ (l : List ℕ), l.Pairwise (· < ·) →
    (remove1 t l).Pairwise (· < ·) ∧ ∀ x, x ∈ remove1 t l ↔ x ∈ l ∧ x ≠ t
  | [], _ => ⟨List.Pairwise.nil, fun x => by simp [remove1]⟩
  | b :: bs, hl => by
    obtain ⟨hb_lt, hbs'⟩ := List.pairwise_cons.mp hl
    dsimp [remove1]
    by_cases hbeq : Nat.beq b t = true
    · have heq : b = t := Nat.eq_of_beq_eq_true hbeq
      rw [if_pos hbeq]
      refine ⟨hbs', fun x => ?_⟩
      constructor
      · intro hx; have := hb_lt x hx; exact ⟨List.mem_cons_of_mem b hx, by omega⟩
      · rintro ⟨hx, hne⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd heq hne
        · exact hx'
    · rw [if_neg hbeq]
      have hne : b ≠ t := fun e => hbeq (Nat.beq_eq.mpr e)
      obtain ⟨hs, hmem⟩ := remove1_of_sorted t bs hbs'
      refine ⟨List.pairwise_cons.mpr ⟨fun z hz => hb_lt z (hmem z |>.mp hz).1, hs⟩, fun x => ?_⟩
      simp only [List.mem_cons, hmem]
      constructor
      · rintro (rfl | ⟨hx, hxt⟩); exact ⟨Or.inl rfl, hne⟩; exact ⟨Or.inr hx, hxt⟩
      · rintro ⟨rfl | hx, hxt⟩; exact Or.inl rfl; exact Or.inr ⟨hx, hxt⟩

lemma removeShift_imp_fits4_remove4 {p0 : ℕ} {bs rem : List ℕ} {a d1 d2 d3 d4 : ℕ}
    (hbs : (p0 :: bs).Pairwise (· < ·))
    (hshape : a = 0 ∧ 0 < d1 ∧ d1 < d2 ∧ d2 < d3 ∧ d3 < d4)
    (hrem : removeShift p0 (p0 :: bs) [a, d1, d2, d3, d4] = some rem) :
    fits4 p0 bs d1 d2 d3 d4 = true ∧ remove4 p0 bs d1 d2 d3 d4 = rem ∧ rem.Pairwise (· < ·) := by
  rcases hshape with ⟨rfl, hd1, hd2, hd3, hd4⟩
  dsimp [removeShift] at hrem
  simp only [beq_self_eq_true, ↓reduceIte] at hrem
  obtain ⟨hb_lt, hbs'⟩ := List.pairwise_cons.mp hbs
  have hds : ([d1, d2, d3, d4] : List ℕ).Pairwise (· < ·) := by
    simp [List.pairwise_cons, hd2, hd3, hd4]; omega
  obtain ⟨hsub, hrem_s, hrem_mem⟩ := removeShift_sound p0 bs [d1, d2, d3, d4] rem hbs' hds hrem
  have hm1 : p0 + d1 ∈ bs := hsub d1 (by simp)
  have hm2 : p0 + d2 ∈ bs := hsub d2 (by simp)
  have hm3 : p0 + d3 ∈ bs := hsub d3 (by simp)
  have hm4 : p0 + d4 ∈ bs := hsub d4 (by simp)
  obtain ⟨bs1, hdt1, hbs1_s, hbs1_mem⟩ := dropTo_of_mem_sorted (p0 + d1) bs hbs' hm1
  have hm2' : p0 + d2 ∈ bs1 := (hbs1_mem _).mpr ⟨hm2, by omega⟩
  have hm3' : p0 + d3 ∈ bs1 := (hbs1_mem _).mpr ⟨hm3, by omega⟩
  have hm4' : p0 + d4 ∈ bs1 := (hbs1_mem _).mpr ⟨hm4, by omega⟩
  obtain ⟨bs2, hdt2, hbs2_s, hbs2_mem⟩ := dropTo_of_mem_sorted (p0 + d2) bs1 hbs1_s hm2'
  have hm3'' : p0 + d3 ∈ bs2 := (hbs2_mem _).mpr ⟨hm3', by omega⟩
  have hm4'' : p0 + d4 ∈ bs2 := (hbs2_mem _).mpr ⟨hm4', by omega⟩
  obtain ⟨bs3, hdt3, hbs3_s, hbs3_mem⟩ := dropTo_of_mem_sorted (p0 + d3) bs2 hbs2_s hm3''
  have hm4''' : p0 + d4 ∈ bs3 := (hbs3_mem _).mpr ⟨hm4'', by omega⟩
  obtain ⟨bs4, hdt4, _, _⟩ := dropTo_of_mem_sorted (p0 + d4) bs3 hbs3_s hm4'''
  have hfit : fits4 p0 bs d1 d2 d3 d4 = true := by
    dsimp [fits4]
    rw [hdt1]
    dsimp only
    rw [hdt2]
    dsimp only
    rw [hdt3]
    dsimp only
    rw [hdt4]
  obtain ⟨hr1_s, hr1_mem⟩ := remove1_of_sorted (p0 + d1) bs hbs'
  obtain ⟨hr2_s, hr2_mem⟩ := remove1_of_sorted (p0 + d2) _ hr1_s
  obtain ⟨hr3_s, hr3_mem⟩ := remove1_of_sorted (p0 + d3) _ hr2_s
  obtain ⟨hr4_s, hr4_mem⟩ := remove1_of_sorted (p0 + d4) _ hr3_s
  have hrm : remove4 p0 bs d1 d2 d3 d4 = rem := by
    refine sorted_eq_of_mem_iff hr4_s hrem_s fun x => ?_
    change x ∈ remove1 (p0 + d4) (remove1 (p0 + d3) (remove1 (p0 + d2) (remove1 (p0 + d1) bs))) ↔ x ∈ rem
    rw [hr4_mem, hr3_mem, hr2_mem, hr1_mem, hrem_mem]
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · rintro ⟨⟨⟨⟨hx, h1⟩, h2⟩, h3⟩, h4⟩
      refine ⟨hx, fun d hd => ?_⟩
      rcases hd with rfl | rfl | rfl | rfl <;> assumption
    · rintro ⟨hx, hnot⟩
      exact ⟨⟨⟨⟨hx, hnot d1 (Or.inl rfl)⟩, hnot d2 (Or.inr (Or.inl rfl))⟩,
        hnot d3 (Or.inr (Or.inr (Or.inl rfl)))⟩, hnot d4 (Or.inr (Or.inr (Or.inr rfl)))⟩
  exact ⟨hfit, hrm, hrem_s⟩

lemma removeShift_imp_fits2_remove2 {p0 : ℕ} {bs rem : List ℕ} {a d1 d2 : ℕ}
    (hbs : (p0 :: bs).Pairwise (· < ·))
    (hshape : a = 0 ∧ 0 < d1 ∧ d1 < d2)
    (hrem : removeShift p0 (p0 :: bs) [a, d1, d2] = some rem) :
    fits2 p0 bs d1 d2 = true ∧ remove2 p0 bs d1 d2 = rem ∧ rem.Pairwise (· < ·) := by
  rcases hshape with ⟨rfl, hd1, hd2⟩
  dsimp [removeShift] at hrem
  simp only [beq_self_eq_true, ↓reduceIte] at hrem
  obtain ⟨hb_lt, hbs'⟩ := List.pairwise_cons.mp hbs
  have hds : ([d1, d2] : List ℕ).Pairwise (· < ·) := by
    simp [List.pairwise_cons, hd2]
  obtain ⟨hsub, hrem_s, hrem_mem⟩ := removeShift_sound p0 bs [d1, d2] rem hbs' hds hrem
  have hm1 : p0 + d1 ∈ bs := hsub d1 (by simp)
  have hm2 : p0 + d2 ∈ bs := hsub d2 (by simp)
  obtain ⟨bs1, hdt1, hbs1_s, hbs1_mem⟩ := dropTo_of_mem_sorted (p0 + d1) bs hbs' hm1
  obtain ⟨bs2, hdt2, _, _⟩ := dropTo_of_mem_sorted (p0 + d2) bs1 hbs1_s ((hbs1_mem _).mpr ⟨hm2, by omega⟩)
  have hfit : fits2 p0 bs d1 d2 = true := by
    dsimp [fits2]
    rw [hdt1]
    dsimp only
    rw [hdt2]
  obtain ⟨hr1_s, hr1_mem⟩ := remove1_of_sorted (p0 + d1) bs hbs'
  obtain ⟨hr2_s, hr2_mem⟩ := remove1_of_sorted (p0 + d2) _ hr1_s
  have hrm : remove2 p0 bs d1 d2 = rem := by
    refine sorted_eq_of_mem_iff hr2_s hrem_s fun x => ?_
    change x ∈ remove1 (p0 + d2) (remove1 (p0 + d1) bs) ↔ x ∈ rem
    rw [hr2_mem, hr1_mem, hrem_mem]
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · rintro ⟨⟨hx, h1⟩, h2⟩
      refine ⟨hx, fun d hd => ?_⟩
      rcases hd with rfl | rfl <;> assumption
    · rintro ⟨hx, hnot⟩
      exact ⟨⟨hx, hnot d1 (Or.inl rfl)⟩, hnot d2 (Or.inr rfl)⟩
  exact ⟨hfit, hrm, hrem_s⟩

lemma anyOri4_of_mem {p0 : ℕ} {bs : List ℕ} {rec : List ℕ → Bool}
    {oris : List (ℕ × ℕ × ℕ × ℕ)} {d1 d2 d3 d4 : ℕ}
    (hmem : (d1, d2, d3, d4) ∈ oris)
    (hfit : fits4 p0 bs d1 d2 d3 d4 = true)
    (hrec : rec (remove4 p0 bs d1 d2 d3 d4) = true) :
    anyOri4 p0 bs rec oris = true := by
  induction oris with
  | nil => simp at hmem
  | cons x xs ih =>
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · dsimp [anyOri4]; rw [if_pos hfit, if_pos hrec]
    · obtain ⟨a, b, c, d⟩ := x
      dsimp [anyOri4]
      by_cases hf : fits4 p0 bs a b c d = true
      · rw [if_pos hf]
        by_cases hr : rec (remove4 p0 bs a b c d) = true
        · rw [if_pos hr]
        · rw [if_neg hr]; exact ih hmem'
      · rw [if_neg hf]; exact ih hmem'

lemma anyOri2_of_mem {p0 : ℕ} {bs : List ℕ} {rec : List ℕ → Bool}
    {oris : List (ℕ × ℕ)} {d1 d2 : ℕ}
    (hmem : (d1, d2) ∈ oris)
    (hfit : fits2 p0 bs d1 d2 = true)
    (hrec : rec (remove2 p0 bs d1 d2) = true) :
    anyOri2 p0 bs rec oris = true := by
  induction oris with
  | nil => simp at hmem
  | cons x xs ih =>
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · dsimp [anyOri2]; rw [if_pos hfit, if_pos hrec]
    · obtain ⟨a, b⟩ := x
      dsimp [anyOri2]
      by_cases hf : fits2 p0 bs a b = true
      · rw [if_pos hf]
        by_cases hr : rec (remove2 p0 bs a b) = true
        · rw [if_pos hr]
        · rw [if_neg hr]; exact ih hmem'
      · rw [if_neg hf]; exact ih hmem'

lemma canTileAux_imp_canTile4 (oris : List (List ℕ))
    (hshape : ∀ o ∈ oris, ∃ d1 d2 d3 d4, o = [0, d1, d2, d3, d4] ∧ 0 < d1 ∧ d1 < d2 ∧ d2 < d3 ∧ d3 < d4) :
    ∀ (k : ℕ) (bs : List ℕ), bs.Pairwise (· < ·) →
      canTileAux k oris bs = true → canTile4 k (oris.map toOri4) bs = true := by
  intro k
  induction k with
  | zero => intro bs _ h; exact h
  | succ k ih =>
    intro bs hbs h
    cases bs with
    | nil => rfl
    | cons p0 bs' =>
      dsimp [canTileAux] at h
      obtain ⟨o, ho_mem, ho_ok⟩ := List.any_eq_true.mp h
      obtain ⟨d1, d2, d3, d4, rfl, hd1, hd2, hd3, hd4⟩ := hshape o ho_mem
      cases hrem : removeShift p0 (p0 :: bs') [0, d1, d2, d3, d4] with
      | none => rw [hrem] at ho_ok; simp at ho_ok
      | some rem =>
        rw [hrem] at ho_ok
        obtain ⟨hfit, hrm, hrem_s⟩ :=
          removeShift_imp_fits4_remove4 hbs ⟨rfl, hd1, hd2, hd3, hd4⟩ hrem
        have ih' := ih rem hrem_s ho_ok
        dsimp [canTile4]
        refine anyOri4_of_mem (List.mem_map.mpr ⟨[0, d1, d2, d3, d4], ho_mem, rfl⟩) hfit ?_
        rwa [hrm]

lemma canTileAux_imp_canTile2 (oris : List (List ℕ))
    (hshape : ∀ o ∈ oris, ∃ d1 d2, o = [0, d1, d2] ∧ 0 < d1 ∧ d1 < d2) :
    ∀ (k : ℕ) (bs : List ℕ), bs.Pairwise (· < ·) →
      canTileAux k oris bs = true → canTile2 k (oris.map toOri2) bs = true := by
  intro k
  induction k with
  | zero => intro bs _ h; exact h
  | succ k ih =>
    intro bs hbs h
    cases bs with
    | nil => rfl
    | cons p0 bs' =>
      dsimp [canTileAux] at h
      obtain ⟨o, ho_mem, ho_ok⟩ := List.any_eq_true.mp h
      obtain ⟨d1, d2, rfl, hd1, hd2⟩ := hshape o ho_mem
      cases hrem : removeShift p0 (p0 :: bs') [0, d1, d2] with
      | none => rw [hrem] at ho_ok; simp at ho_ok
      | some rem =>
        rw [hrem] at ho_ok
        obtain ⟨hfit, hrm, hrem_s⟩ :=
          removeShift_imp_fits2_remove2 hbs ⟨rfl, hd1, hd2⟩ hrem
        have ih' := ih rem hrem_s ho_ok
        dsimp [canTile2]
        refine anyOri2_of_mem (List.mem_map.mpr ⟨[0, d1, d2], ho_mem, rfl⟩) hfit ?_
        rwa [hrm]

lemma pentOris_shape : ∀ oris ∈ pentOrisList, ∀ o ∈ oris,
    ∃ d1 d2 d3 d4, o = [0, d1, d2, d3, d4] ∧ 0 < d1 ∧ d1 < d2 ∧ d2 < d3 ∧ d3 < d4 := by
  have hb : (pentOrisList.all fun oris => oris.all fun o =>
      match o with
      | [a, d1, d2, d3, d4] => decide (a = 0 ∧ 0 < d1 ∧ d1 < d2 ∧ d2 < d3 ∧ d3 < d4)
      | _ => false) = true := by
    decide +kernel
  intro oris horis o ho
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hb oris horis) o ho
  rcases o with _ | ⟨a, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ | _⟩⟩⟩⟩⟩ <;> simp at h1
  obtain ⟨rfl, h1, h2, h3, h4⟩ := h1
  exact ⟨d1, d2, d3, d4, rfl, h1, h2, h3, h4⟩

lemma tri0_shape : ∀ o ∈ triOris0,
    ∃ d1 d2, o = [0, d1, d2] ∧ 0 < d1 ∧ d1 < d2 := by
  have hb : (triOris0.all fun o =>
      match o with
      | [a, d1, d2] => decide (a = 0 ∧ 0 < d1 ∧ d1 < d2)
      | _ => false) = true := by
    decide +kernel
  intro o ho
  have h1 := List.all_eq_true.mp hb o ho
  rcases o with _ | ⟨a, _ | ⟨d1, _ | ⟨d2, _ | _⟩⟩⟩ <;> simp at h1
  obtain ⟨rfl, h1, h2⟩ := h1
  exact ⟨d1, d2, rfl, h1, h2⟩

lemma tri1_shape : ∀ o ∈ triOris1,
    ∃ d1 d2, o = [0, d1, d2] ∧ 0 < d1 ∧ d1 < d2 := by
  have hb : (triOris1.all fun o =>
      match o with
      | [a, d1, d2] => decide (a = 0 ∧ 0 < d1 ∧ d1 < d2)
      | _ => false) = true := by
    decide +kernel
  intro o ho
  have h1 := List.all_eq_true.mp hb o ho
  rcases o with _ | ⟨a, _ | ⟨d1, _ | ⟨d2, _ | _⟩⟩⟩ <;> simp at h1
  obtain ⟨rfl, h1, h2⟩ := h1
  exact ⟨d1, d2, rfl, h1, h2⟩

def qEncLit_0 : List ℕ := [331, 362, 363, 364, 395]
def c2Lit_0 : List (List ℕ) := [[328, 359, 360, 361, 392],
 [235, 266, 267, 268, 299],
 [266, 297, 298, 299, 330],
 [297, 328, 329, 330, 361],
 [361, 392, 393, 394, 425],
 [427, 458, 459, 460, 491],
 [394, 425, 426, 427, 458],
 [268, 299, 300, 301, 332],
 [301, 332, 333, 334, 365],
 [334, 365, 366, 367, 398],
 [396, 427, 428, 429, 460],
 [365, 396, 397, 398, 429]]
def repsLit_0 : List (List ℕ) := [[235, 266, 267, 268, 299], [266, 297, 298, 299, 330]]
def restLit_0 : List (List (ℕ × ℕ × ℕ × ℕ)) := [[(1, 2, 3, 4), (32, 64, 96, 128)],
 [(32, 33, 65, 66), (31, 32, 62, 63), (1, 31, 32, 63), (1, 33, 34, 66)],
 [(1, 2, 33, 65), (32, 63, 64, 65), (32, 33, 34, 64), (30, 31, 32, 64)],
 [(1, 32, 63, 64), (1, 33, 65, 66), (30, 31, 32, 62), (32, 33, 34, 66)],
 [(1, 2, 32, 34), (2, 32, 33, 34), (1, 32, 64, 65), (1, 33, 64, 65)],
 [(1, 2, 32, 64), (1, 2, 34, 66), (32, 64, 65, 66), (32, 62, 63, 64)],
 [(1, 33, 34, 65),
  (1, 31, 32, 64),
  (32, 33, 63, 64),
  (31, 32, 64, 65),
  (32, 33, 34, 65),
  (30, 31, 32, 63),
  (31, 32, 33, 63),
  (31, 32, 33, 65)],
 [(1, 2, 32, 33),
  (1, 2, 33, 34),
  (1, 32, 33, 34),
  (1, 31, 32, 33),
  (1, 32, 33, 64),
  (1, 32, 33, 65),
  (32, 33, 64, 65),
  (31, 32, 63, 64)],
 [(1, 2, 3, 33),
  (1, 2, 3, 34),
  (31, 32, 33, 34),
  (30, 31, 32, 33),
  (32, 33, 64, 96),
  (31, 32, 64, 96),
  (32, 64, 65, 96),
  (32, 63, 64, 96)],
 [(1, 2, 34, 35),
  (1, 2, 31, 32),
  (1, 30, 31, 32),
  (1, 33, 34, 35),
  (32, 64, 65, 97),
  (32, 63, 64, 95),
  (31, 32, 63, 95),
  (32, 33, 65, 97)],
 [(1, 2, 3, 32),
  (1, 2, 3, 35),
  (32, 33, 34, 35),
  (29, 30, 31, 32),
  (1, 32, 64, 96),
  (1, 33, 65, 97),
  (32, 64, 96, 97),
  (32, 64, 95, 96)]]

set_option maxHeartbeats 8000000 in
lemma qEncLit_0_eq : encSorted (nthShape 0 pents) = qEncLit_0 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma c2Lit_0_eq : c2List (nthShape 0 pents) = c2Lit_0 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma repsLit_0_eq : c2Reps (nthShape 0 pents) = repsLit_0 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma restLit_0_eq : pentOris4.drop 1 = restLit_0 := by decide +kernel

set_option maxHeartbeats 24000000 in
lemma checkLit_0 : checkPairs4 qEncLit_0 restLit_0 c2Lit_0 repsLit_0 = true := by decide +kernel

lemma check_0 : checkPent4 0 = true := by
  unfold checkPent4
  dsimp only
  rw [qEncLit_0_eq, restLit_0_eq, c2Lit_0_eq, repsLit_0_eq]
  exact checkLit_0

def qEncLit_1 : List ℕ := [330, 331, 332, 333, 334]
def c2Lit_1 : List (List ℕ) := [[358, 359, 360, 361, 362],
 [294, 295, 296, 297, 298],
 [325, 326, 327, 328, 329],
 [359, 360, 361, 362, 363],
 [295, 296, 297, 298, 299],
 [360, 361, 362, 363, 364],
 [296, 297, 298, 299, 300],
 [361, 362, 363, 364, 365],
 [297, 298, 299, 300, 301],
 [362, 363, 364, 365, 366],
 [298, 299, 300, 301, 302],
 [363, 364, 365, 366, 367],
 [299, 300, 301, 302, 303],
 [364, 365, 366, 367, 368],
 [300, 301, 302, 303, 304],
 [365, 366, 367, 368, 369],
 [301, 302, 303, 304, 305],
 [366, 367, 368, 369, 370],
 [302, 303, 304, 305, 306],
 [335, 336, 337, 338, 339],
 [170, 202, 234, 266, 298],
 [201, 233, 265, 297, 329],
 [171, 203, 235, 267, 299],
 [172, 204, 236, 268, 300],
 [173, 205, 237, 269, 301],
 [174, 206, 238, 270, 302],
 [207, 239, 271, 303, 335],
 [233, 265, 297, 329, 361],
 [239, 271, 303, 335, 367],
 [265, 297, 329, 361, 393],
 [271, 303, 335, 367, 399],
 [297, 329, 361, 393, 425],
 [303, 335, 367, 399, 431],
 [362, 394, 426, 458, 490],
 [329, 361, 393, 425, 457],
 [363, 395, 427, 459, 491],
 [364, 396, 428, 460, 492],
 [365, 397, 429, 461, 493],
 [366, 398, 430, 462, 494],
 [335, 367, 399, 431, 463]]
def repsLit_1 : List (List ℕ) := [[294, 295, 296, 297, 298],
 [325, 326, 327, 328, 329],
 [295, 296, 297, 298, 299],
 [296, 297, 298, 299, 300],
 [297, 298, 299, 300, 301],
 [298, 299, 300, 301, 302],
 [170, 202, 234, 266, 298],
 [201, 233, 265, 297, 329],
 [171, 203, 235, 267, 299],
 [172, 204, 236, 268, 300],
 [233, 265, 297, 329, 361],
 [265, 297, 329, 361, 393]]
def restLit_1 : List (List (ℕ × ℕ × ℕ × ℕ)) := [[(32, 33, 65, 66), (31, 32, 62, 63), (1, 31, 32, 63), (1, 33, 34, 66)],
 [(1, 2, 33, 65), (32, 63, 64, 65), (32, 33, 34, 64), (30, 31, 32, 64)],
 [(1, 32, 63, 64), (1, 33, 65, 66), (30, 31, 32, 62), (32, 33, 34, 66)],
 [(1, 2, 32, 34), (2, 32, 33, 34), (1, 32, 64, 65), (1, 33, 64, 65)],
 [(1, 2, 32, 64), (1, 2, 34, 66), (32, 64, 65, 66), (32, 62, 63, 64)],
 [(1, 33, 34, 65),
  (1, 31, 32, 64),
  (32, 33, 63, 64),
  (31, 32, 64, 65),
  (32, 33, 34, 65),
  (30, 31, 32, 63),
  (31, 32, 33, 63),
  (31, 32, 33, 65)],
 [(1, 2, 32, 33),
  (1, 2, 33, 34),
  (1, 32, 33, 34),
  (1, 31, 32, 33),
  (1, 32, 33, 64),
  (1, 32, 33, 65),
  (32, 33, 64, 65),
  (31, 32, 63, 64)],
 [(1, 2, 3, 33),
  (1, 2, 3, 34),
  (31, 32, 33, 34),
  (30, 31, 32, 33),
  (32, 33, 64, 96),
  (31, 32, 64, 96),
  (32, 64, 65, 96),
  (32, 63, 64, 96)],
 [(1, 2, 34, 35),
  (1, 2, 31, 32),
  (1, 30, 31, 32),
  (1, 33, 34, 35),
  (32, 64, 65, 97),
  (32, 63, 64, 95),
  (31, 32, 63, 95),
  (32, 33, 65, 97)],
 [(1, 2, 3, 32),
  (1, 2, 3, 35),
  (32, 33, 34, 35),
  (29, 30, 31, 32),
  (1, 32, 64, 96),
  (1, 33, 65, 97),
  (32, 64, 96, 97),
  (32, 64, 95, 96)]]

set_option maxHeartbeats 8000000 in
lemma qEncLit_1_eq : encSorted (nthShape 1 pents) = qEncLit_1 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma c2Lit_1_eq : c2List (nthShape 1 pents) = c2Lit_1 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma repsLit_1_eq : c2Reps (nthShape 1 pents) = repsLit_1 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma restLit_1_eq : pentOris4.drop 2 = restLit_1 := by decide +kernel

set_option maxHeartbeats 24000000 in
lemma checkLit_1 : checkPairs4 qEncLit_1 restLit_1 c2Lit_1 repsLit_1 = true := by decide +kernel

lemma check_1 : checkPent4 1 = true := by
  unfold checkPent4
  dsimp only
  rw [qEncLit_1_eq, restLit_1_eq, c2Lit_1_eq, repsLit_1_eq]
  exact checkLit_1

def qEncLit_2 : List ℕ := [330, 331, 363, 364, 396]
def c2Lit_2 : List (List ℕ) := [[428, 460, 461, 493, 494],
 [397, 429, 430, 462, 463],
 [333, 365, 366, 398, 399],
 [365, 397, 398, 430, 431],
 [395, 427, 428, 460, 461],
 [234, 266, 267, 299, 300],
 [267, 299, 300, 332, 333],
 [300, 332, 333, 365, 366],
 [232, 264, 265, 297, 298],
 [263, 295, 296, 328, 329],
 [233, 265, 266, 298, 299],
 [296, 328, 329, 361, 362],
 [362, 394, 395, 427, 428],
 [329, 361, 362, 394, 395],
 [329, 360, 361, 391, 392],
 [362, 393, 394, 424, 425],
 [428, 459, 460, 490, 491],
 [395, 426, 427, 457, 458],
 [297, 328, 329, 359, 360],
 [397, 428, 429, 459, 460],
 [235, 266, 267, 297, 298],
 [266, 297, 298, 328, 329],
 [236, 267, 268, 298, 299],
 [237, 268, 269, 299, 300],
 [270, 301, 302, 332, 333],
 [303, 334, 335, 365, 366],
 [366, 397, 398, 428, 429],
 [335, 366, 367, 397, 398],
 [235, 236, 266, 267, 298],
 [236, 237, 267, 268, 299],
 [269, 270, 300, 301, 332],
 [302, 303, 333, 334, 365],
 [334, 335, 365, 366, 397],
 [366, 367, 397, 398, 429],
 [266, 267, 297, 298, 329],
 [428, 429, 459, 460, 491],
 [397, 398, 428, 429, 460],
 [297, 298, 328, 329, 360],
 [328, 329, 359, 360, 391],
 [361, 362, 392, 393, 424],
 [427, 428, 458, 459, 490],
 [394, 395, 425, 426, 457],
 [232, 233, 265, 266, 298],
 [263, 264, 296, 297, 329],
 [233, 234, 266, 267, 299],
 [295, 296, 328, 329, 361],
 [266, 267, 299, 300, 332],
 [328, 329, 361, 362, 394],
 [361, 362, 394, 395, 427],
 [427, 428, 460, 461, 493],
 [394, 395, 427, 428, 460],
 [299, 300, 332, 333, 365],
 [332, 333, 365, 366, 398],
 [365, 366, 398, 399, 431],
 [428, 429, 461, 462, 494],
 [397, 398, 430, 431, 463]]
def repsLit_2 : List (List ℕ) := [[234, 266, 267, 299, 300],
 [267, 299, 300, 332, 333],
 [232, 264, 265, 297, 298],
 [263, 295, 296, 328, 329],
 [233, 265, 266, 298, 299],
 [296, 328, 329, 361, 362],
 [329, 361, 362, 394, 395],
 [329, 360, 361, 391, 392],
 [362, 393, 394, 424, 425],
 [297, 328, 329, 359, 360],
 [235, 266, 267, 297, 298],
 [266, 297, 298, 328, 329],
 [236, 267, 268, 298, 299],
 [237, 268, 269, 299, 300],
 [235, 236, 266, 267, 298],
 [236, 237, 267, 268, 299],
 [269, 270, 300, 301, 332],
 [266, 267, 297, 298, 329],
 [297, 298, 328, 329, 360],
 [328, 329, 359, 360, 391],
 [361, 362, 392, 393, 424],
 [232, 233, 265, 266, 298],
 [263, 264, 296, 297, 329],
 [233, 234, 266, 267, 299],
 [295, 296, 328, 329, 361],
 [266, 267, 299, 300, 332],
 [328, 329, 361, 362, 394],
 [361, 362, 394, 395, 427],
 [299, 300, 332, 333, 365]]
def restLit_2 : List (List (ℕ × ℕ × ℕ × ℕ)) := [[(1, 2, 33, 65), (32, 63, 64, 65), (32, 33, 34, 64), (30, 31, 32, 64)],
 [(1, 32, 63, 64), (1, 33, 65, 66), (30, 31, 32, 62), (32, 33, 34, 66)],
 [(1, 2, 32, 34), (2, 32, 33, 34), (1, 32, 64, 65), (1, 33, 64, 65)],
 [(1, 2, 32, 64), (1, 2, 34, 66), (32, 64, 65, 66), (32, 62, 63, 64)],
 [(1, 33, 34, 65),
  (1, 31, 32, 64),
  (32, 33, 63, 64),
  (31, 32, 64, 65),
  (32, 33, 34, 65),
  (30, 31, 32, 63),
  (31, 32, 33, 63),
  (31, 32, 33, 65)],
 [(1, 2, 32, 33),
  (1, 2, 33, 34),
  (1, 32, 33, 34),
  (1, 31, 32, 33),
  (1, 32, 33, 64),
  (1, 32, 33, 65),
  (32, 33, 64, 65),
  (31, 32, 63, 64)],
 [(1, 2, 3, 33),
  (1, 2, 3, 34),
  (31, 32, 33, 34),
  (30, 31, 32, 33),
  (32, 33, 64, 96),
  (31, 32, 64, 96),
  (32, 64, 65, 96),
  (32, 63, 64, 96)],
 [(1, 2, 34, 35),
  (1, 2, 31, 32),
  (1, 30, 31, 32),
  (1, 33, 34, 35),
  (32, 64, 65, 97),
  (32, 63, 64, 95),
  (31, 32, 63, 95),
  (32, 33, 65, 97)],
 [(1, 2, 3, 32),
  (1, 2, 3, 35),
  (32, 33, 34, 35),
  (29, 30, 31, 32),
  (1, 32, 64, 96),
  (1, 33, 65, 97),
  (32, 64, 96, 97),
  (32, 64, 95, 96)]]

set_option maxHeartbeats 8000000 in
lemma qEncLit_2_eq : encSorted (nthShape 2 pents) = qEncLit_2 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma c2Lit_2_eq : c2List (nthShape 2 pents) = c2Lit_2 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma repsLit_2_eq : c2Reps (nthShape 2 pents) = repsLit_2 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma restLit_2_eq : pentOris4.drop 3 = restLit_2 := by decide +kernel

set_option maxHeartbeats 24000000 in
lemma checkLit_2 : checkPairs4 qEncLit_2 restLit_2 c2Lit_2 repsLit_2 = true := by decide +kernel

lemma check_2 : checkPent4 2 = true := by
  unfold checkPent4
  dsimp only
  rw [qEncLit_2_eq, restLit_2_eq, c2Lit_2_eq, repsLit_2_eq]
  exact checkLit_2

def qEncLit_3 : List ℕ := [330, 331, 332, 363, 395]
def c2Lit_3 : List (List ℕ) := [[327, 328, 329, 360, 392],
 [360, 361, 362, 393, 425],
 [425, 426, 427, 458, 490],
 [392, 393, 394, 425, 457],
 [426, 427, 428, 459, 491],
 [333, 334, 335, 366, 398],
 [364, 365, 366, 397, 429],
 [427, 428, 429, 460, 492],
 [396, 397, 398, 429, 461],
 [296, 297, 298, 329, 361],
 [300, 301, 302, 333, 365],
 [233, 234, 235, 266, 298],
 [264, 265, 266, 297, 329],
 [234, 235, 236, 267, 299],
 [235, 236, 237, 268, 300],
 [268, 269, 270, 301, 333],
 [233, 265, 296, 297, 298],
 [264, 296, 327, 328, 329],
 [234, 266, 297, 298, 299],
 [235, 267, 298, 299, 300],
 [236, 268, 299, 300, 301],
 [237, 269, 300, 301, 302],
 [270, 302, 333, 334, 335],
 [297, 329, 360, 361, 362],
 [301, 333, 364, 365, 366],
 [329, 361, 392, 393, 394],
 [333, 365, 396, 397, 398],
 [364, 396, 427, 428, 429],
 [362, 394, 425, 426, 427],
 [427, 459, 490, 491, 492],
 [396, 428, 459, 460, 461],
 [394, 426, 457, 458, 459],
 [234, 266, 267, 268, 298],
 [235, 267, 268, 269, 299],
 [236, 268, 269, 270, 300],
 [269, 301, 302, 303, 333],
 [301, 333, 334, 335, 365],
 [333, 365, 366, 367, 397],
 [364, 396, 397, 398, 428],
 [427, 459, 460, 461, 491],
 [396, 428, 429, 430, 460],
 [394, 426, 427, 428, 458],
 [264, 296, 297, 298, 328],
 [295, 327, 328, 329, 359],
 [265, 297, 298, 299, 329],
 [328, 360, 361, 362, 392],
 [393, 425, 426, 427, 457],
 [360, 392, 393, 394, 424],
 [234, 264, 265, 266, 298],
 [265, 295, 296, 297, 329],
 [235, 265, 266, 267, 299],
 [236, 266, 267, 268, 300],
 [297, 327, 328, 329, 361],
 [329, 359, 360, 361, 393],
 [362, 392, 393, 394, 426],
 [427, 457, 458, 459, 491],
 [394, 424, 425, 426, 458],
 [396, 426, 427, 428, 460],
 [269, 299, 300, 301, 333],
 [270, 300, 301, 302, 334],
 [303, 333, 334, 335, 367],
 [334, 364, 365, 366, 398],
 [397, 427, 428, 429, 461],
 [366, 396, 397, 398, 430]]
def repsLit_3 : List (List ℕ) := [[327, 328, 329, 360, 392],
 [360, 361, 362, 393, 425],
 [425, 426, 427, 458, 490],
 [392, 393, 394, 425, 457],
 [426, 427, 428, 459, 491],
 [296, 297, 298, 329, 361],
 [233, 234, 235, 266, 298],
 [264, 265, 266, 297, 329],
 [234, 235, 236, 267, 299],
 [233, 265, 296, 297, 298],
 [264, 296, 327, 328, 329],
 [234, 266, 297, 298, 299],
 [235, 267, 298, 299, 300],
 [297, 329, 360, 361, 362],
 [329, 361, 392, 393, 394],
 [362, 394, 425, 426, 427],
 [427, 459, 490, 491, 492],
 [394, 426, 457, 458, 459],
 [234, 266, 267, 268, 298],
 [394, 426, 427, 428, 458],
 [264, 296, 297, 298, 328],
 [295, 327, 328, 329, 359],
 [265, 297, 298, 299, 329],
 [328, 360, 361, 362, 392],
 [393, 425, 426, 427, 457],
 [360, 392, 393, 394, 424],
 [234, 264, 265, 266, 298],
 [265, 295, 296, 297, 329],
 [235, 265, 266, 267, 299],
 [297, 327, 328, 329, 361],
 [329, 359, 360, 361, 393],
 [362, 392, 393, 394, 426],
 [427, 457, 458, 459, 491],
 [394, 424, 425, 426, 458]]
def restLit_3 : List (List (ℕ × ℕ × ℕ × ℕ)) := [[(1, 32, 63, 64), (1, 33, 65, 66), (30, 31, 32, 62), (32, 33, 34, 66)],
 [(1, 2, 32, 34), (2, 32, 33, 34), (1, 32, 64, 65), (1, 33, 64, 65)],
 [(1, 2, 32, 64), (1, 2, 34, 66), (32, 64, 65, 66), (32, 62, 63, 64)],
 [(1, 33, 34, 65),
  (1, 31, 32, 64),
  (32, 33, 63, 64),
  (31, 32, 64, 65),
  (32, 33, 34, 65),
  (30, 31, 32, 63),
  (31, 32, 33, 63),
  (31, 32, 33, 65)],
 [(1, 2, 32, 33),
  (1, 2, 33, 34),
  (1, 32, 33, 34),
  (1, 31, 32, 33),
  (1, 32, 33, 64),
  (1, 32, 33, 65),
  (32, 33, 64, 65),
  (31, 32, 63, 64)],
 [(1, 2, 3, 33),
  (1, 2, 3, 34),
  (31, 32, 33, 34),
  (30, 31, 32, 33),
  (32, 33, 64, 96),
  (31, 32, 64, 96),
  (32, 64, 65, 96),
  (32, 63, 64, 96)],
 [(1, 2, 34, 35),
  (1, 2, 31, 32),
  (1, 30, 31, 32),
  (1, 33, 34, 35),
  (32, 64, 65, 97),
  (32, 63, 64, 95),
  (31, 32, 63, 95),
  (32, 33, 65, 97)],
 [(1, 2, 3, 32),
  (1, 2, 3, 35),
  (32, 33, 34, 35),
  (29, 30, 31, 32),
  (1, 32, 64, 96),
  (1, 33, 65, 97),
  (32, 64, 96, 97),
  (32, 64, 95, 96)]]

set_option maxHeartbeats 8000000 in
lemma qEncLit_3_eq : encSorted (nthShape 3 pents) = qEncLit_3 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma c2Lit_3_eq : c2List (nthShape 3 pents) = c2Lit_3 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma repsLit_3_eq : c2Reps (nthShape 3 pents) = repsLit_3 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma restLit_3_eq : pentOris4.drop 4 = restLit_3 := by decide +kernel

set_option maxHeartbeats 24000000 in
lemma checkLit_3 : checkPairs4 qEncLit_3 restLit_3 c2Lit_3 repsLit_3 = true := by decide +kernel

lemma check_3 : checkPent4 3 = true := by
  unfold checkPent4
  dsimp only
  rw [qEncLit_3_eq, restLit_3_eq, c2Lit_3_eq, repsLit_3_eq]
  exact checkLit_3

def qEncLit_4 : List ℕ := [330, 331, 363, 395, 396]
def c2Lit_4 : List (List ℕ) := [[236, 237, 268, 299, 300],
 [269, 270, 301, 332, 333],
 [301, 302, 333, 364, 365],
 [334, 335, 366, 397, 398],
 [234, 235, 266, 297, 298],
 [265, 266, 297, 328, 329],
 [235, 236, 267, 298, 299],
 [365, 366, 397, 428, 429],
 [428, 429, 460, 491, 492],
 [397, 398, 429, 460, 461],
 [297, 298, 329, 360, 361],
 [328, 329, 360, 391, 392],
 [361, 362, 393, 424, 425],
 [426, 427, 458, 489, 490],
 [393, 394, 425, 456, 457],
 [427, 428, 459, 490, 491],
 [232, 233, 265, 297, 298],
 [263, 264, 296, 328, 329],
 [233, 234, 266, 298, 299],
 [234, 235, 267, 299, 300],
 [267, 268, 300, 332, 333],
 [296, 297, 329, 361, 362],
 [328, 329, 361, 393, 394],
 [361, 362, 394, 426, 427],
 [426, 427, 459, 491, 492],
 [393, 394, 426, 458, 459],
 [299, 300, 332, 364, 365],
 [332, 333, 365, 397, 398],
 [427, 428, 460, 492, 493],
 [428, 429, 461, 493, 494],
 [364, 365, 397, 429, 430],
 [397, 398, 430, 462, 463],
 [236, 266, 267, 268, 298],
 [237, 267, 268, 269, 299],
 [270, 300, 301, 302, 332],
 [335, 365, 366, 367, 397],
 [302, 332, 333, 334, 364],
 [398, 428, 429, 430, 460],
 [367, 397, 398, 399, 429],
 [266, 296, 297, 298, 328],
 [297, 327, 328, 329, 359],
 [267, 297, 298, 299, 329],
 [329, 359, 360, 361, 391],
 [362, 392, 393, 394, 424],
 [427, 457, 458, 459, 489],
 [394, 424, 425, 426, 456],
 [428, 458, 459, 460, 490],
 [397, 427, 428, 429, 459],
 [232, 264, 265, 266, 298],
 [263, 295, 296, 297, 329],
 [233, 265, 266, 267, 299],
 [295, 327, 328, 329, 361],
 [328, 360, 361, 362, 394],
 [393, 425, 426, 427, 459],
 [360, 392, 393, 394, 426],
 [266, 298, 299, 300, 332],
 [267, 299, 300, 301, 333],
 [300, 332, 333, 334, 366],
 [365, 397, 398, 399, 431],
 [332, 364, 365, 366, 398],
 [427, 459, 460, 461, 493],
 [394, 426, 427, 428, 460],
 [428, 460, 461, 462, 494],
 [397, 429, 430, 431, 463]]
def repsLit_4 : List (List ℕ) := [[236, 237, 268, 299, 300],
 [269, 270, 301, 332, 333],
 [301, 302, 333, 364, 365],
 [234, 235, 266, 297, 298],
 [265, 266, 297, 328, 329],
 [235, 236, 267, 298, 299],
 [297, 298, 329, 360, 361],
 [328, 329, 360, 391, 392],
 [232, 233, 265, 297, 298],
 [263, 264, 296, 328, 329],
 [233, 234, 266, 298, 299],
 [234, 235, 267, 299, 300],
 [267, 268, 300, 332, 333],
 [296, 297, 329, 361, 362],
 [328, 329, 361, 393, 394],
 [299, 300, 332, 364, 365],
 [236, 266, 267, 268, 298],
 [237, 267, 268, 269, 299],
 [270, 300, 301, 302, 332],
 [302, 332, 333, 334, 364],
 [266, 296, 297, 298, 328],
 [297, 327, 328, 329, 359],
 [267, 297, 298, 299, 329],
 [329, 359, 360, 361, 391],
 [232, 264, 265, 266, 298],
 [263, 295, 296, 297, 329],
 [233, 265, 266, 267, 299],
 [295, 327, 328, 329, 361],
 [328, 360, 361, 362, 394],
 [266, 298, 299, 300, 332],
 [267, 299, 300, 301, 333],
 [300, 332, 333, 334, 366]]
def restLit_4 : List (List (ℕ × ℕ × ℕ × ℕ)) := [[(1, 2, 32, 34), (2, 32, 33, 34), (1, 32, 64, 65), (1, 33, 64, 65)],
 [(1, 2, 32, 64), (1, 2, 34, 66), (32, 64, 65, 66), (32, 62, 63, 64)],
 [(1, 33, 34, 65),
  (1, 31, 32, 64),
  (32, 33, 63, 64),
  (31, 32, 64, 65),
  (32, 33, 34, 65),
  (30, 31, 32, 63),
  (31, 32, 33, 63),
  (31, 32, 33, 65)],
 [(1, 2, 32, 33),
  (1, 2, 33, 34),
  (1, 32, 33, 34),
  (1, 31, 32, 33),
  (1, 32, 33, 64),
  (1, 32, 33, 65),
  (32, 33, 64, 65),
  (31, 32, 63, 64)],
 [(1, 2, 3, 33),
  (1, 2, 3, 34),
  (31, 32, 33, 34),
  (30, 31, 32, 33),
  (32, 33, 64, 96),
  (31, 32, 64, 96),
  (32, 64, 65, 96),
  (32, 63, 64, 96)],
 [(1, 2, 34, 35),
  (1, 2, 31, 32),
  (1, 30, 31, 32),
  (1, 33, 34, 35),
  (32, 64, 65, 97),
  (32, 63, 64, 95),
  (31, 32, 63, 95),
  (32, 33, 65, 97)],
 [(1, 2, 3, 32),
  (1, 2, 3, 35),
  (32, 33, 34, 35),
  (29, 30, 31, 32),
  (1, 32, 64, 96),
  (1, 33, 65, 97),
  (32, 64, 96, 97),
  (32, 64, 95, 96)]]

set_option maxHeartbeats 8000000 in
lemma qEncLit_4_eq : encSorted (nthShape 4 pents) = qEncLit_4 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma c2Lit_4_eq : c2List (nthShape 4 pents) = c2Lit_4 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma repsLit_4_eq : c2Reps (nthShape 4 pents) = repsLit_4 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma restLit_4_eq : pentOris4.drop 5 = restLit_4 := by decide +kernel

set_option maxHeartbeats 24000000 in
lemma checkLit_4 : checkPairs4 qEncLit_4 restLit_4 c2Lit_4 repsLit_4 = true := by decide +kernel

lemma check_4 : checkPent4 4 = true := by
  unfold checkPent4
  dsimp only
  rw [qEncLit_4_eq, restLit_4_eq, c2Lit_4_eq, repsLit_4_eq]
  exact checkLit_4

def qEncLit_5 : List ℕ := [330, 331, 332, 362, 364]
def c2Lit_5 : List (List ℕ) := [[392, 393, 394, 424, 426],
 [359, 360, 361, 391, 393],
 [393, 394, 395, 425, 427],
 [395, 396, 397, 427, 429],
 [394, 395, 396, 426, 428],
 [396, 397, 398, 428, 430],
 [365, 366, 367, 397, 399],
 [264, 265, 266, 296, 298],
 [295, 296, 297, 327, 329],
 [265, 266, 267, 297, 299],
 [327, 328, 329, 359, 361],
 [266, 267, 268, 298, 300],
 [267, 268, 269, 299, 301],
 [268, 269, 270, 300, 302],
 [301, 302, 303, 333, 335],
 [333, 334, 335, 365, 367],
 [264, 266, 296, 297, 298],
 [295, 297, 327, 328, 329],
 [265, 267, 297, 298, 299],
 [266, 268, 298, 299, 300],
 [267, 269, 299, 300, 301],
 [268, 270, 300, 301, 302],
 [301, 303, 333, 334, 335],
 [327, 329, 359, 360, 361],
 [392, 394, 424, 425, 426],
 [359, 361, 391, 392, 393],
 [333, 335, 365, 366, 367],
 [394, 396, 426, 427, 428],
 [361, 363, 393, 394, 395],
 [396, 398, 428, 429, 430],
 [365, 367, 397, 398, 399],
 [363, 365, 395, 396, 397],
 [236, 237, 268, 300, 301],
 [269, 270, 301, 333, 334],
 [301, 302, 333, 365, 366],
 [333, 334, 365, 397, 398],
 [394, 395, 426, 458, 459],
 [396, 397, 428, 460, 461],
 [365, 366, 397, 429, 430],
 [233, 234, 265, 297, 298],
 [264, 265, 296, 328, 329],
 [234, 235, 266, 298, 299],
 [235, 236, 267, 299, 300],
 [296, 297, 328, 360, 361],
 [328, 329, 360, 392, 393],
 [393, 394, 425, 457, 458],
 [360, 361, 392, 424, 425],
 [395, 396, 427, 459, 460],
 [233, 234, 266, 297, 298],
 [264, 265, 297, 328, 329],
 [296, 297, 329, 360, 361],
 [328, 329, 361, 392, 393],
 [393, 394, 426, 457, 458],
 [360, 361, 393, 424, 425],
 [395, 396, 428, 459, 460],
 [234, 235, 267, 298, 299],
 [235, 236, 268, 299, 300],
 [236, 237, 269, 300, 301],
 [269, 270, 302, 333, 334],
 [301, 302, 334, 365, 366],
 [333, 334, 366, 397, 398],
 [394, 395, 427, 458, 459],
 [396, 397, 429, 460, 461],
 [365, 366, 398, 429, 430]]
def repsLit_5 : List (List ℕ) := [[392, 393, 394, 424, 426],
 [359, 360, 361, 391, 393],
 [393, 394, 395, 425, 427],
 [394, 395, 396, 426, 428],
 [264, 265, 266, 296, 298],
 [295, 296, 297, 327, 329],
 [265, 266, 267, 297, 299],
 [327, 328, 329, 359, 361],
 [266, 267, 268, 298, 300],
 [264, 266, 296, 297, 298],
 [295, 297, 327, 328, 329],
 [265, 267, 297, 298, 299],
 [266, 268, 298, 299, 300],
 [327, 329, 359, 360, 361],
 [392, 394, 424, 425, 426],
 [359, 361, 391, 392, 393],
 [394, 396, 426, 427, 428],
 [361, 363, 393, 394, 395],
 [394, 395, 426, 458, 459],
 [233, 234, 265, 297, 298],
 [264, 265, 296, 328, 329],
 [234, 235, 266, 298, 299],
 [296, 297, 328, 360, 361],
 [328, 329, 360, 392, 393],
 [393, 394, 425, 457, 458],
 [360, 361, 392, 424, 425],
 [233, 234, 266, 297, 298],
 [264, 265, 297, 328, 329],
 [296, 297, 329, 360, 361],
 [328, 329, 361, 392, 393],
 [393, 394, 426, 457, 458],
 [360, 361, 393, 424, 425],
 [234, 235, 267, 298, 299],
 [394, 395, 427, 458, 459]]
def restLit_5 : List (List (ℕ × ℕ × ℕ × ℕ)) := [[(1, 2, 32, 64), (1, 2, 34, 66), (32, 64, 65, 66), (32, 62, 63, 64)],
 [(1, 33, 34, 65),
  (1, 31, 32, 64),
  (32, 33, 63, 64),
  (31, 32, 64, 65),
  (32, 33, 34, 65),
  (30, 31, 32, 63),
  (31, 32, 33, 63),
  (31, 32, 33, 65)],
 [(1, 2, 32, 33),
  (1, 2, 33, 34),
  (1, 32, 33, 34),
  (1, 31, 32, 33),
  (1, 32, 33, 64),
  (1, 32, 33, 65),
  (32, 33, 64, 65),
  (31, 32, 63, 64)],
 [(1, 2, 3, 33),
  (1, 2, 3, 34),
  (31, 32, 33, 34),
  (30, 31, 32, 33),
  (32, 33, 64, 96),
  (31, 32, 64, 96),
  (32, 64, 65, 96),
  (32, 63, 64, 96)],
 [(1, 2, 34, 35),
  (1, 2, 31, 32),
  (1, 30, 31, 32),
  (1, 33, 34, 35),
  (32, 64, 65, 97),
  (32, 63, 64, 95),
  (31, 32, 63, 95),
  (32, 33, 65, 97)],
 [(1, 2, 3, 32),
  (1, 2, 3, 35),
  (32, 33, 34, 35),
  (29, 30, 31, 32),
  (1, 32, 64, 96),
  (1, 33, 65, 97),
  (32, 64, 96, 97),
  (32, 64, 95, 96)]]

set_option maxHeartbeats 8000000 in
lemma qEncLit_5_eq : encSorted (nthShape 5 pents) = qEncLit_5 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma c2Lit_5_eq : c2List (nthShape 5 pents) = c2Lit_5 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma repsLit_5_eq : c2Reps (nthShape 5 pents) = repsLit_5 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma restLit_5_eq : pentOris4.drop 6 = restLit_5 := by decide +kernel

set_option maxHeartbeats 24000000 in
lemma checkLit_5 : checkPairs4 qEncLit_5 restLit_5 c2Lit_5 repsLit_5 = true := by decide +kernel

lemma check_5 : checkPent4 5 = true := by
  unfold checkPent4
  dsimp only
  rw [qEncLit_5_eq, restLit_5_eq, c2Lit_5_eq, repsLit_5_eq]
  exact checkLit_5

def qEncLit_6 : List ℕ := [330, 331, 332, 362, 394]
def c2Lit_6 : List (List ℕ) := [[364, 365, 366, 396, 428],
 [333, 334, 335, 365, 397],
 [426, 427, 428, 458, 490],
 [395, 396, 397, 427, 459],
 [301, 302, 303, 333, 365],
 [234, 235, 236, 266, 298],
 [265, 266, 267, 297, 329],
 [235, 236, 237, 267, 299],
 [236, 237, 238, 268, 300],
 [269, 270, 271, 301, 333],
 [363, 364, 365, 395, 427],
 [425, 426, 427, 457, 489],
 [296, 297, 298, 328, 360],
 [327, 328, 329, 359, 391],
 [297, 298, 299, 329, 361],
 [359, 360, 361, 391, 423],
 [424, 425, 426, 456, 488],
 [391, 392, 393, 423, 455],
 [424, 425, 426, 458, 490],
 [391, 392, 393, 425, 457],
 [359, 360, 361, 393, 425],
 [232, 233, 234, 266, 298],
 [263, 264, 265, 297, 329],
 [233, 234, 235, 267, 299],
 [234, 235, 236, 268, 300],
 [267, 268, 269, 301, 333],
 [295, 296, 297, 329, 361],
 [327, 328, 329, 361, 393],
 [425, 426, 427, 459, 491],
 [299, 300, 301, 333, 365],
 [364, 365, 366, 398, 430],
 [300, 301, 302, 334, 366],
 [333, 334, 335, 367, 399],
 [363, 364, 365, 397, 429],
 [426, 427, 428, 460, 492],
 [395, 396, 397, 429, 461],
 [236, 268, 300, 301, 302],
 [269, 301, 333, 334, 335],
 [301, 333, 365, 366, 367],
 [364, 396, 428, 429, 430],
 [333, 365, 397, 398, 399],
 [363, 395, 427, 428, 429],
 [426, 458, 490, 491, 492],
 [395, 427, 459, 460, 461],
 [393, 425, 457, 458, 459],
 [235, 267, 299, 300, 301],
 [361, 393, 425, 426, 427],
 [232, 264, 296, 297, 298],
 [263, 295, 327, 328, 329],
 [233, 265, 297, 298, 299],
 [234, 266, 298, 299, 300],
 [295, 327, 359, 360, 361],
 [360, 392, 424, 425, 426],
 [327, 359, 391, 392, 393],
 [234, 266, 296, 297, 298],
 [265, 297, 327, 328, 329],
 [297, 329, 359, 360, 361],
 [329, 361, 391, 392, 393],
 [361, 393, 423, 424, 425],
 [426, 458, 488, 489, 490],
 [395, 427, 457, 458, 459],
 [393, 425, 455, 456, 457],
 [235, 267, 297, 298, 299],
 [363, 395, 425, 426, 427],
 [236, 268, 298, 299, 300],
 [237, 269, 299, 300, 301],
 [302, 334, 364, 365, 366],
 [238, 270, 300, 301, 302],
 [271, 303, 333, 334, 335],
 [301, 333, 363, 364, 365],
 [364, 396, 426, 427, 428],
 [333, 365, 395, 396, 397]]
def repsLit_6 : List (List ℕ) := [[364, 365, 366, 396, 428],
 [333, 334, 335, 365, 397],
 [301, 302, 303, 333, 365],
 [234, 235, 236, 266, 298],
 [265, 266, 267, 297, 329],
 [235, 236, 237, 267, 299],
 [236, 237, 238, 268, 300],
 [269, 270, 271, 301, 333],
 [363, 364, 365, 395, 427],
 [297, 298, 299, 329, 361],
 [232, 233, 234, 266, 298],
 [233, 234, 235, 267, 299],
 [234, 235, 236, 268, 300],
 [267, 268, 269, 301, 333],
 [299, 300, 301, 333, 365],
 [364, 365, 366, 398, 430],
 [300, 301, 302, 334, 366],
 [333, 334, 335, 367, 399],
 [363, 364, 365, 397, 429],
 [236, 268, 300, 301, 302],
 [269, 301, 333, 334, 335],
 [301, 333, 365, 366, 367],
 [364, 396, 428, 429, 430],
 [333, 365, 397, 398, 399],
 [235, 267, 299, 300, 301],
 [232, 264, 296, 297, 298],
 [233, 265, 297, 298, 299],
 [234, 266, 298, 299, 300],
 [234, 266, 296, 297, 298],
 [235, 267, 297, 298, 299],
 [236, 268, 298, 299, 300],
 [237, 269, 299, 300, 301],
 [302, 334, 364, 365, 366],
 [238, 270, 300, 301, 302],
 [271, 303, 333, 334, 335],
 [301, 333, 363, 364, 365],
 [333, 365, 395, 396, 397]]
def restLit_6 : List (List (ℕ × ℕ × ℕ × ℕ)) := [[(1, 33, 34, 65),
  (1, 31, 32, 64),
  (32, 33, 63, 64),
  (31, 32, 64, 65),
  (32, 33, 34, 65),
  (30, 31, 32, 63),
  (31, 32, 33, 63),
  (31, 32, 33, 65)],
 [(1, 2, 32, 33),
  (1, 2, 33, 34),
  (1, 32, 33, 34),
  (1, 31, 32, 33),
  (1, 32, 33, 64),
  (1, 32, 33, 65),
  (32, 33, 64, 65),
  (31, 32, 63, 64)],
 [(1, 2, 3, 33),
  (1, 2, 3, 34),
  (31, 32, 33, 34),
  (30, 31, 32, 33),
  (32, 33, 64, 96),
  (31, 32, 64, 96),
  (32, 64, 65, 96),
  (32, 63, 64, 96)],
 [(1, 2, 34, 35),
  (1, 2, 31, 32),
  (1, 30, 31, 32),
  (1, 33, 34, 35),
  (32, 64, 65, 97),
  (32, 63, 64, 95),
  (31, 32, 63, 95),
  (32, 33, 65, 97)],
 [(1, 2, 3, 32),
  (1, 2, 3, 35),
  (32, 33, 34, 35),
  (29, 30, 31, 32),
  (1, 32, 64, 96),
  (1, 33, 65, 97),
  (32, 64, 96, 97),
  (32, 64, 95, 96)]]

set_option maxHeartbeats 8000000 in
lemma qEncLit_6_eq : encSorted (nthShape 6 pents) = qEncLit_6 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma c2Lit_6_eq : c2List (nthShape 6 pents) = c2Lit_6 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma repsLit_6_eq : c2Reps (nthShape 6 pents) = repsLit_6 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma restLit_6_eq : pentOris4.drop 7 = restLit_6 := by decide +kernel

set_option maxHeartbeats 24000000 in
lemma checkLit_6 : checkPairs4 qEncLit_6 restLit_6 c2Lit_6 repsLit_6 = true := by decide +kernel

lemma check_6 : checkPent4 6 = true := by
  unfold checkPent4
  dsimp only
  rw [qEncLit_6_eq, restLit_6_eq, c2Lit_6_eq, repsLit_6_eq]
  exact checkLit_6

def qEncLit_7 : List ℕ := [330, 331, 363, 364, 395]
def c2Lit_7 : List (List ℕ) := [[365, 366, 398, 399, 430],
 [427, 428, 460, 461, 492],
 [396, 397, 429, 430, 461],
 [426, 427, 459, 460, 491],
 [332, 333, 365, 366, 397],
 [295, 296, 328, 329, 360],
 [328, 329, 361, 362, 393],
 [393, 394, 426, 427, 458],
 [360, 361, 393, 394, 425],
 [233, 234, 266, 267, 298],
 [264, 265, 297, 298, 329],
 [234, 235, 267, 268, 299],
 [267, 268, 300, 301, 332],
 [300, 301, 333, 334, 365],
 [328, 329, 359, 360, 392],
 [361, 362, 392, 393, 425],
 [426, 427, 457, 458, 490],
 [393, 394, 424, 425, 457],
 [427, 428, 458, 459, 491],
 [297, 298, 328, 329, 361],
 [334, 335, 365, 366, 398],
 [396, 397, 427, 428, 460],
 [365, 366, 396, 397, 429],
 [234, 235, 265, 266, 298],
 [265, 266, 296, 297, 329],
 [235, 236, 266, 267, 299],
 [268, 269, 299, 300, 332],
 [301, 302, 332, 333, 365],
 [236, 268, 269, 299, 300],
 [269, 301, 302, 332, 333],
 [302, 334, 335, 365, 366],
 [234, 266, 267, 297, 298],
 [235, 267, 268, 298, 299],
 [333, 365, 366, 396, 397],
 [265, 297, 298, 328, 329],
 [296, 328, 329, 359, 360],
 [361, 393, 394, 424, 425],
 [329, 361, 362, 392, 393],
 [365, 397, 398, 428, 429],
 [427, 459, 460, 490, 491],
 [396, 428, 429, 459, 460],
 [394, 426, 427, 457, 458],
 [233, 264, 265, 297, 298],
 [264, 295, 296, 328, 329],
 [234, 265, 266, 298, 299],
 [235, 266, 267, 299, 300],
 [297, 328, 329, 361, 362],
 [268, 299, 300, 332, 333],
 [301, 332, 333, 365, 366],
 [334, 365, 366, 398, 399],
 [329, 360, 361, 393, 394],
 [362, 393, 394, 426, 427],
 [365, 396, 397, 429, 430],
 [427, 458, 459, 491, 492],
 [396, 427, 428, 460, 461],
 [394, 425, 426, 458, 459],
 [365, 397, 398, 399, 430],
 [427, 459, 460, 461, 492],
 [396, 428, 429, 430, 461],
 [333, 365, 366, 367, 398],
 [394, 426, 427, 428, 459],
 [233, 265, 266, 267, 298],
 [234, 266, 267, 268, 299],
 [267, 299, 300, 301, 332],
 [300, 332, 333, 334, 365],
 [264, 296, 297, 298, 329],
 [295, 327, 328, 329, 360],
 [328, 360, 361, 362, 393],
 [393, 425, 426, 427, 458],
 [360, 392, 393, 394, 425],
 [329, 359, 360, 361, 392],
 [427, 457, 458, 459, 490],
 [394, 424, 425, 426, 457],
 [297, 327, 328, 329, 360],
 [362, 392, 393, 394, 425],
 [396, 426, 427, 428, 459],
 [235, 265, 266, 267, 298],
 [266, 296, 297, 298, 329],
 [236, 266, 267, 268, 299],
 [269, 299, 300, 301, 332],
 [302, 332, 333, 334, 365],
 [335, 365, 366, 367, 398],
 [397, 427, 428, 429, 460],
 [366, 396, 397, 398, 429],
 [235, 266, 267, 268, 298],
 [236, 267, 268, 269, 299],
 [269, 300, 301, 302, 332],
 [302, 333, 334, 335, 365],
 [334, 365, 366, 367, 397],
 [365, 396, 397, 398, 428],
 [427, 458, 459, 460, 490],
 [396, 427, 428, 429, 459],
 [265, 296, 297, 298, 328],
 [296, 327, 328, 329, 359],
 [266, 297, 298, 299, 329],
 [329, 360, 361, 362, 392],
 [394, 425, 426, 427, 457],
 [361, 392, 393, 394, 424],
 [233, 264, 265, 266, 298],
 [264, 295, 296, 297, 329],
 [234, 265, 266, 267, 299],
 [296, 327, 328, 329, 361],
 [361, 392, 393, 394, 426],
 [329, 360, 361, 362, 394],
 [427, 458, 459, 460, 492],
 [394, 425, 426, 427, 459],
 [267, 298, 299, 300, 332],
 [268, 299, 300, 301, 333],
 [301, 332, 333, 334, 366],
 [334, 365, 366, 367, 399],
 [396, 427, 428, 429, 461],
 [365, 396, 397, 398, 430]]
def repsLit_7 : List (List ℕ) := [[365, 366, 398, 399, 430],
 [427, 428, 460, 461, 492],
 [396, 397, 429, 430, 461],
 [426, 427, 459, 460, 491],
 [332, 333, 365, 366, 397],
 [295, 296, 328, 329, 360],
 [328, 329, 361, 362, 393],
 [393, 394, 426, 427, 458],
 [360, 361, 393, 394, 425],
 [233, 234, 266, 267, 298],
 [264, 265, 297, 298, 329],
 [234, 235, 267, 268, 299],
 [267, 268, 300, 301, 332],
 [300, 301, 333, 334, 365],
 [328, 329, 359, 360, 392],
 [361, 362, 392, 393, 425],
 [426, 427, 457, 458, 490],
 [393, 394, 424, 425, 457],
 [427, 428, 458, 459, 491],
 [297, 298, 328, 329, 361],
 [334, 335, 365, 366, 398],
 [396, 397, 427, 428, 460],
 [365, 366, 396, 397, 429],
 [234, 235, 265, 266, 298],
 [265, 266, 296, 297, 329],
 [235, 236, 266, 267, 299],
 [268, 269, 299, 300, 332],
 [301, 302, 332, 333, 365],
 [236, 268, 269, 299, 300],
 [269, 301, 302, 332, 333],
 [302, 334, 335, 365, 366],
 [234, 266, 267, 297, 298],
 [235, 267, 268, 298, 299],
 [333, 365, 366, 396, 397],
 [265, 297, 298, 328, 329],
 [296, 328, 329, 359, 360],
 [361, 393, 394, 424, 425],
 [329, 361, 362, 392, 393],
 [365, 397, 398, 428, 429],
 [427, 459, 460, 490, 491],
 [396, 428, 429, 459, 460],
 [394, 426, 427, 457, 458],
 [233, 264, 265, 297, 298],
 [264, 295, 296, 328, 329],
 [234, 265, 266, 298, 299],
 [235, 266, 267, 299, 300],
 [297, 328, 329, 361, 362],
 [268, 299, 300, 332, 333],
 [301, 332, 333, 365, 366],
 [334, 365, 366, 398, 399],
 [329, 360, 361, 393, 394],
 [362, 393, 394, 426, 427],
 [365, 396, 397, 429, 430],
 [427, 458, 459, 491, 492],
 [396, 427, 428, 460, 461],
 [394, 425, 426, 458, 459],
 [365, 397, 398, 399, 430],
 [427, 459, 460, 461, 492],
 [396, 428, 429, 430, 461],
 [333, 365, 366, 367, 398],
 [394, 426, 427, 428, 459],
 [233, 265, 266, 267, 298],
 [234, 266, 267, 268, 299],
 [267, 299, 300, 301, 332],
 [300, 332, 333, 334, 365],
 [264, 296, 297, 298, 329],
 [295, 327, 328, 329, 360],
 [328, 360, 361, 362, 393],
 [393, 425, 426, 427, 458],
 [360, 392, 393, 394, 425],
 [329, 359, 360, 361, 392],
 [427, 457, 458, 459, 490],
 [394, 424, 425, 426, 457],
 [297, 327, 328, 329, 360],
 [362, 392, 393, 394, 425],
 [396, 426, 427, 428, 459],
 [235, 265, 266, 267, 298],
 [266, 296, 297, 298, 329],
 [236, 266, 267, 268, 299],
 [269, 299, 300, 301, 332],
 [302, 332, 333, 334, 365],
 [335, 365, 366, 367, 398],
 [397, 427, 428, 429, 460],
 [366, 396, 397, 398, 429],
 [235, 266, 267, 268, 298],
 [236, 267, 268, 269, 299],
 [269, 300, 301, 302, 332],
 [302, 333, 334, 335, 365],
 [334, 365, 366, 367, 397],
 [365, 396, 397, 398, 428],
 [427, 458, 459, 460, 490],
 [396, 427, 428, 429, 459],
 [265, 296, 297, 298, 328],
 [296, 327, 328, 329, 359],
 [266, 297, 298, 299, 329],
 [329, 360, 361, 362, 392],
 [394, 425, 426, 427, 457],
 [361, 392, 393, 394, 424],
 [233, 264, 265, 266, 298],
 [264, 295, 296, 297, 329],
 [234, 265, 266, 267, 299],
 [296, 327, 328, 329, 361],
 [361, 392, 393, 394, 426],
 [329, 360, 361, 362, 394],
 [427, 458, 459, 460, 492],
 [394, 425, 426, 427, 459],
 [267, 298, 299, 300, 332],
 [268, 299, 300, 301, 333],
 [301, 332, 333, 334, 366],
 [334, 365, 366, 367, 399],
 [396, 427, 428, 429, 461],
 [365, 396, 397, 398, 430]]
def restLit_7 : List (List (ℕ × ℕ × ℕ × ℕ)) := [[(1, 2, 32, 33),
  (1, 2, 33, 34),
  (1, 32, 33, 34),
  (1, 31, 32, 33),
  (1, 32, 33, 64),
  (1, 32, 33, 65),
  (32, 33, 64, 65),
  (31, 32, 63, 64)],
 [(1, 2, 3, 33),
  (1, 2, 3, 34),
  (31, 32, 33, 34),
  (30, 31, 32, 33),
  (32, 33, 64, 96),
  (31, 32, 64, 96),
  (32, 64, 65, 96),
  (32, 63, 64, 96)],
 [(1, 2, 34, 35),
  (1, 2, 31, 32),
  (1, 30, 31, 32),
  (1, 33, 34, 35),
  (32, 64, 65, 97),
  (32, 63, 64, 95),
  (31, 32, 63, 95),
  (32, 33, 65, 97)],
 [(1, 2, 3, 32),
  (1, 2, 3, 35),
  (32, 33, 34, 35),
  (29, 30, 31, 32),
  (1, 32, 64, 96),
  (1, 33, 65, 97),
  (32, 64, 96, 97),
  (32, 64, 95, 96)]]

set_option maxHeartbeats 8000000 in
lemma qEncLit_7_eq : encSorted (nthShape 7 pents) = qEncLit_7 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma c2Lit_7_eq : c2List (nthShape 7 pents) = c2Lit_7 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma repsLit_7_eq : c2Reps (nthShape 7 pents) = repsLit_7 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma restLit_7_eq : pentOris4.drop 8 = restLit_7 := by decide +kernel

set_option maxHeartbeats 24000000 in
lemma checkLit_7 : checkPairs4 qEncLit_7 restLit_7 c2Lit_7 repsLit_7 = true := by decide +kernel

lemma check_7 : checkPent4 7 = true := by
  unfold checkPent4
  dsimp only
  rw [qEncLit_7_eq, restLit_7_eq, c2Lit_7_eq, repsLit_7_eq]
  exact checkLit_7

def qEncLit_8 : List ℕ := [330, 331, 332, 362, 363]
def c2Lit_8 : List (List ℕ) := [[333, 334, 335, 365, 366],
 [395, 396, 397, 427, 428],
 [364, 365, 366, 396, 397],
 [394, 395, 396, 426, 427],
 [327, 328, 329, 359, 360],
 [392, 393, 394, 424, 425],
 [359, 360, 361, 391, 392],
 [393, 394, 395, 425, 426],
 [268, 269, 270, 300, 301],
 [301, 302, 303, 333, 334],
 [265, 266, 267, 297, 298],
 [296, 297, 298, 328, 329],
 [266, 267, 268, 298, 299],
 [267, 268, 269, 299, 300],
 [392, 393, 394, 425, 426],
 [359, 360, 361, 392, 393],
 [393, 394, 395, 426, 427],
 [333, 334, 335, 366, 367],
 [394, 395, 396, 427, 428],
 [395, 396, 397, 428, 429],
 [364, 365, 366, 397, 398],
 [264, 265, 266, 297, 298],
 [295, 296, 297, 328, 329],
 [327, 328, 329, 360, 361],
 [265, 266, 267, 298, 299],
 [266, 267, 268, 299, 300],
 [267, 268, 269, 300, 301],
 [300, 301, 302, 333, 334],
 [268, 269, 300, 301, 302],
 [301, 302, 333, 334, 335],
 [267, 268, 299, 300, 301],
 [264, 265, 296, 297, 298],
 [295, 296, 327, 328, 329],
 [265, 266, 297, 298, 299],
 [266, 267, 298, 299, 300],
 [327, 328, 359, 360, 361],
 [333, 334, 365, 366, 367],
 [395, 396, 427, 428, 429],
 [364, 365, 396, 397, 398],
 [393, 394, 425, 426, 427],
 [360, 361, 392, 393, 394],
 [394, 395, 426, 427, 428],
 [265, 266, 296, 297, 298],
 [296, 297, 327, 328, 329],
 [266, 267, 297, 298, 299],
 [267, 268, 298, 299, 300],
 [268, 269, 299, 300, 301],
 [269, 270, 300, 301, 302],
 [302, 303, 333, 334, 335],
 [328, 329, 359, 360, 361],
 [393, 394, 424, 425, 426],
 [360, 361, 391, 392, 393],
 [333, 334, 364, 365, 366],
 [394, 395, 425, 426, 427],
 [395, 396, 426, 427, 428],
 [364, 365, 395, 396, 397],
 [333, 334, 365, 366, 397],
 [395, 396, 427, 428, 459],
 [364, 365, 396, 397, 428],
 [301, 302, 333, 334, 365],
 [234, 235, 266, 267, 298],
 [235, 236, 267, 268, 299],
 [236, 237, 268, 269, 300],
 [269, 270, 301, 302, 333],
 [393, 394, 425, 426, 457],
 [360, 361, 392, 393, 424],
 [394, 395, 426, 427, 458],
 [265, 266, 297, 298, 329],
 [296, 297, 328, 329, 360],
 [328, 329, 360, 361, 392],
 [393, 394, 425, 426, 458],
 [360, 361, 392, 393, 425],
 [328, 329, 360, 361, 393],
 [233, 234, 265, 266, 298],
 [264, 265, 296, 297, 329],
 [234, 235, 266, 267, 299],
 [235, 236, 267, 268, 300],
 [296, 297, 328, 329, 361],
 [333, 334, 365, 366, 398],
 [394, 395, 426, 427, 459],
 [395, 396, 427, 428, 460],
 [364, 365, 396, 397, 429],
 [268, 269, 300, 301, 333],
 [301, 302, 333, 334, 366],
 [236, 268, 269, 300, 301],
 [269, 301, 302, 333, 334],
 [301, 333, 334, 365, 366],
 [333, 365, 366, 397, 398],
 [394, 426, 427, 458, 459],
 [395, 427, 428, 459, 460],
 [364, 396, 397, 428, 429],
 [233, 265, 266, 297, 298],
 [264, 296, 297, 328, 329],
 [234, 266, 267, 298, 299],
 [235, 267, 268, 299, 300],
 [296, 328, 329, 360, 361],
 [361, 393, 394, 425, 426],
 [328, 360, 361, 392, 393],
 [234, 265, 266, 297, 298],
 [265, 296, 297, 328, 329],
 [297, 328, 329, 360, 361],
 [329, 360, 361, 392, 393],
 [394, 425, 426, 457, 458],
 [361, 392, 393, 424, 425],
 [395, 426, 427, 458, 459],
 [235, 266, 267, 298, 299],
 [236, 267, 268, 299, 300],
 [237, 268, 269, 300, 301],
 [270, 301, 302, 333, 334],
 [302, 333, 334, 365, 366],
 [364, 395, 396, 427, 428],
 [333, 364, 365, 396, 397]]
def repsLit_8 : List (List ℕ) := [[333, 334, 335, 365, 366],
 [395, 396, 397, 427, 428],
 [364, 365, 366, 396, 397],
 [394, 395, 396, 426, 427],
 [327, 328, 329, 359, 360],
 [392, 393, 394, 424, 425],
 [359, 360, 361, 391, 392],
 [393, 394, 395, 425, 426],
 [268, 269, 270, 300, 301],
 [301, 302, 303, 333, 334],
 [265, 266, 267, 297, 298],
 [296, 297, 298, 328, 329],
 [266, 267, 268, 298, 299],
 [267, 268, 269, 299, 300],
 [392, 393, 394, 425, 426],
 [359, 360, 361, 392, 393],
 [393, 394, 395, 426, 427],
 [333, 334, 335, 366, 367],
 [394, 395, 396, 427, 428],
 [395, 396, 397, 428, 429],
 [364, 365, 366, 397, 398],
 [264, 265, 266, 297, 298],
 [295, 296, 297, 328, 329],
 [327, 328, 329, 360, 361],
 [265, 266, 267, 298, 299],
 [266, 267, 268, 299, 300],
 [267, 268, 269, 300, 301],
 [300, 301, 302, 333, 334],
 [268, 269, 300, 301, 302],
 [301, 302, 333, 334, 335],
 [267, 268, 299, 300, 301],
 [264, 265, 296, 297, 298],
 [295, 296, 327, 328, 329],
 [265, 266, 297, 298, 299],
 [266, 267, 298, 299, 300],
 [327, 328, 359, 360, 361],
 [333, 334, 365, 366, 367],
 [395, 396, 427, 428, 429],
 [364, 365, 396, 397, 398],
 [393, 394, 425, 426, 427],
 [360, 361, 392, 393, 394],
 [394, 395, 426, 427, 428],
 [265, 266, 296, 297, 298],
 [296, 297, 327, 328, 329],
 [266, 267, 297, 298, 299],
 [267, 268, 298, 299, 300],
 [268, 269, 299, 300, 301],
 [269, 270, 300, 301, 302],
 [302, 303, 333, 334, 335],
 [328, 329, 359, 360, 361],
 [393, 394, 424, 425, 426],
 [360, 361, 391, 392, 393],
 [333, 334, 364, 365, 366],
 [394, 395, 425, 426, 427],
 [395, 396, 426, 427, 428],
 [364, 365, 395, 396, 397],
 [333, 334, 365, 366, 397],
 [395, 396, 427, 428, 459],
 [364, 365, 396, 397, 428],
 [301, 302, 333, 334, 365],
 [234, 235, 266, 267, 298],
 [235, 236, 267, 268, 299],
 [236, 237, 268, 269, 300],
 [269, 270, 301, 302, 333],
 [393, 394, 425, 426, 457],
 [360, 361, 392, 393, 424],
 [394, 395, 426, 427, 458],
 [265, 266, 297, 298, 329],
 [296, 297, 328, 329, 360],
 [328, 329, 360, 361, 392],
 [393, 394, 425, 426, 458],
 [360, 361, 392, 393, 425],
 [328, 329, 360, 361, 393],
 [233, 234, 265, 266, 298],
 [264, 265, 296, 297, 329],
 [234, 235, 266, 267, 299],
 [235, 236, 267, 268, 300],
 [296, 297, 328, 329, 361],
 [333, 334, 365, 366, 398],
 [394, 395, 426, 427, 459],
 [395, 396, 427, 428, 460],
 [364, 365, 396, 397, 429],
 [268, 269, 300, 301, 333],
 [301, 302, 333, 334, 366],
 [236, 268, 269, 300, 301],
 [269, 301, 302, 333, 334],
 [301, 333, 334, 365, 366],
 [333, 365, 366, 397, 398],
 [394, 426, 427, 458, 459],
 [395, 427, 428, 459, 460],
 [364, 396, 397, 428, 429],
 [233, 265, 266, 297, 298],
 [264, 296, 297, 328, 329],
 [234, 266, 267, 298, 299],
 [235, 267, 268, 299, 300],
 [296, 328, 329, 360, 361],
 [361, 393, 394, 425, 426],
 [328, 360, 361, 392, 393],
 [234, 265, 266, 297, 298],
 [265, 296, 297, 328, 329],
 [297, 328, 329, 360, 361],
 [329, 360, 361, 392, 393],
 [394, 425, 426, 457, 458],
 [361, 392, 393, 424, 425],
 [395, 426, 427, 458, 459],
 [235, 266, 267, 298, 299],
 [236, 267, 268, 299, 300],
 [237, 268, 269, 300, 301],
 [270, 301, 302, 333, 334],
 [302, 333, 334, 365, 366],
 [364, 395, 396, 427, 428],
 [333, 364, 365, 396, 397]]
def restLit_8 : List (List (ℕ × ℕ × ℕ × ℕ)) := [[(1, 2, 3, 33),
  (1, 2, 3, 34),
  (31, 32, 33, 34),
  (30, 31, 32, 33),
  (32, 33, 64, 96),
  (31, 32, 64, 96),
  (32, 64, 65, 96),
  (32, 63, 64, 96)],
 [(1, 2, 34, 35),
  (1, 2, 31, 32),
  (1, 30, 31, 32),
  (1, 33, 34, 35),
  (32, 64, 65, 97),
  (32, 63, 64, 95),
  (31, 32, 63, 95),
  (32, 33, 65, 97)],
 [(1, 2, 3, 32),
  (1, 2, 3, 35),
  (32, 33, 34, 35),
  (29, 30, 31, 32),
  (1, 32, 64, 96),
  (1, 33, 65, 97),
  (32, 64, 96, 97),
  (32, 64, 95, 96)]]

set_option maxHeartbeats 8000000 in
lemma qEncLit_8_eq : encSorted (nthShape 8 pents) = qEncLit_8 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma c2Lit_8_eq : c2List (nthShape 8 pents) = c2Lit_8 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma repsLit_8_eq : c2Reps (nthShape 8 pents) = repsLit_8 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma restLit_8_eq : pentOris4.drop 9 = restLit_8 := by decide +kernel

set_option maxHeartbeats 24000000 in
lemma checkLit_8 : checkPairs4 qEncLit_8 restLit_8 c2Lit_8 repsLit_8 = true := by decide +kernel

lemma check_8 : checkPent4 8 = true := by
  unfold checkPent4
  dsimp only
  rw [qEncLit_8_eq, restLit_8_eq, c2Lit_8_eq, repsLit_8_eq]
  exact checkLit_8

def qEncLit_9 : List ℕ := [330, 331, 332, 333, 363]
def c2Lit_9 : List (List ℕ) := [[365, 366, 367, 368, 398],
 [334, 335, 336, 337, 367],
 [395, 396, 397, 398, 428],
 [364, 365, 366, 367, 397],
 [394, 395, 396, 397, 427],
 [393, 394, 395, 396, 426],
 [295, 296, 297, 298, 328],
 [326, 327, 328, 329, 359],
 [392, 393, 394, 395, 425],
 [359, 360, 361, 362, 392],
 [265, 266, 267, 268, 298],
 [296, 297, 298, 299, 329],
 [266, 267, 268, 269, 299],
 [267, 268, 269, 270, 300],
 [268, 269, 270, 271, 301],
 [301, 302, 303, 304, 334],
 [326, 327, 328, 329, 360],
 [392, 393, 394, 395, 426],
 [359, 360, 361, 362, 393],
 [393, 394, 395, 396, 427],
 [394, 395, 396, 397, 428],
 [365, 366, 367, 368, 399],
 [301, 302, 303, 304, 335],
 [334, 335, 336, 337, 368],
 [395, 396, 397, 398, 429],
 [364, 365, 366, 367, 398],
 [264, 265, 266, 267, 298],
 [295, 296, 297, 298, 329],
 [265, 266, 267, 268, 299],
 [266, 267, 268, 269, 300],
 [267, 268, 269, 270, 301],
 [300, 301, 302, 303, 334],
 [270, 301, 302, 303, 304],
 [303, 334, 335, 336, 337],
 [269, 300, 301, 302, 303],
 [268, 299, 300, 301, 302],
 [264, 295, 296, 297, 298],
 [295, 326, 327, 328, 329],
 [265, 296, 297, 298, 299],
 [266, 297, 298, 299, 300],
 [267, 298, 299, 300, 301],
 [361, 392, 393, 394, 395],
 [328, 359, 360, 361, 362],
 [365, 396, 397, 398, 399],
 [334, 365, 366, 367, 368],
 [395, 426, 427, 428, 429],
 [364, 395, 396, 397, 398],
 [362, 393, 394, 395, 396],
 [265, 295, 296, 297, 298],
 [296, 326, 327, 328, 329],
 [266, 296, 297, 298, 299],
 [267, 297, 298, 299, 300],
 [268, 298, 299, 300, 301],
 [269, 299, 300, 301, 302],
 [270, 300, 301, 302, 303],
 [335, 365, 366, 367, 368],
 [271, 301, 302, 303, 304],
 [304, 334, 335, 336, 337],
 [329, 359, 360, 361, 362],
 [365, 395, 396, 397, 398],
 [334, 364, 365, 366, 367],
 [395, 425, 426, 427, 428],
 [364, 394, 395, 396, 397],
 [362, 392, 393, 394, 395],
 [365, 397, 398, 429, 461],
 [334, 366, 367, 398, 430],
 [395, 427, 428, 459, 491],
 [364, 396, 397, 428, 460],
 [302, 334, 335, 366, 398],
 [270, 302, 303, 334, 366],
 [202, 234, 235, 266, 298],
 [233, 265, 266, 297, 329],
 [203, 235, 236, 267, 299],
 [204, 236, 237, 268, 300],
 [205, 237, 238, 269, 301],
 [238, 270, 271, 302, 334],
 [265, 297, 298, 329, 361],
 [296, 328, 329, 360, 392],
 [362, 394, 395, 426, 458],
 [329, 361, 362, 393, 425],
 [329, 360, 361, 393, 425],
 [365, 396, 397, 429, 461],
 [395, 426, 427, 459, 491],
 [362, 393, 394, 426, 458],
 [297, 328, 329, 361, 393],
 [265, 296, 297, 329, 361],
 [202, 233, 234, 266, 298],
 [233, 264, 265, 297, 329],
 [203, 234, 235, 267, 299],
 [204, 235, 236, 268, 300],
 [205, 236, 237, 269, 301],
 [238, 269, 270, 302, 334],
 [334, 365, 366, 398, 430],
 [270, 301, 302, 334, 366],
 [303, 334, 335, 367, 399],
 [364, 395, 396, 428, 460],
 [202, 234, 266, 267, 298],
 [203, 235, 267, 268, 299],
 [204, 236, 268, 269, 300],
 [205, 237, 269, 270, 301],
 [238, 270, 302, 303, 334],
 [270, 302, 334, 335, 366],
 [302, 334, 366, 367, 398],
 [329, 361, 393, 394, 425],
 [365, 397, 429, 430, 461],
 [334, 366, 398, 399, 430],
 [395, 427, 459, 460, 491],
 [364, 396, 428, 429, 460],
 [362, 394, 426, 427, 458],
 [233, 265, 297, 298, 329],
 [264, 296, 328, 329, 360],
 [297, 329, 361, 362, 393],
 [202, 234, 265, 266, 298],
 [233, 265, 296, 297, 329],
 [203, 235, 266, 267, 299],
 [204, 236, 267, 268, 300],
 [205, 237, 268, 269, 301],
 [265, 297, 328, 329, 361],
 [297, 329, 360, 361, 393],
 [329, 361, 392, 393, 425],
 [365, 397, 428, 429, 461],
 [334, 366, 397, 398, 430],
 [395, 427, 458, 459, 491],
 [364, 396, 427, 428, 460],
 [362, 394, 425, 426, 458],
 [302, 334, 365, 366, 398],
 [238, 270, 301, 302, 334],
 [271, 303, 334, 335, 367]]
def repsLit_9 : List (List ℕ) := [[365, 366, 367, 368, 398],
 [334, 335, 336, 337, 367],
 [395, 396, 397, 398, 428],
 [364, 365, 366, 367, 397],
 [394, 395, 396, 397, 427],
 [393, 394, 395, 396, 426],
 [295, 296, 297, 298, 328],
 [326, 327, 328, 329, 359],
 [392, 393, 394, 395, 425],
 [359, 360, 361, 362, 392],
 [265, 266, 267, 268, 298],
 [296, 297, 298, 299, 329],
 [266, 267, 268, 269, 299],
 [267, 268, 269, 270, 300],
 [268, 269, 270, 271, 301],
 [301, 302, 303, 304, 334],
 [326, 327, 328, 329, 360],
 [392, 393, 394, 395, 426],
 [359, 360, 361, 362, 393],
 [393, 394, 395, 396, 427],
 [394, 395, 396, 397, 428],
 [365, 366, 367, 368, 399],
 [301, 302, 303, 304, 335],
 [334, 335, 336, 337, 368],
 [395, 396, 397, 398, 429],
 [364, 365, 366, 367, 398],
 [264, 265, 266, 267, 298],
 [295, 296, 297, 298, 329],
 [265, 266, 267, 268, 299],
 [266, 267, 268, 269, 300],
 [267, 268, 269, 270, 301],
 [300, 301, 302, 303, 334],
 [270, 301, 302, 303, 304],
 [303, 334, 335, 336, 337],
 [269, 300, 301, 302, 303],
 [268, 299, 300, 301, 302],
 [264, 295, 296, 297, 298],
 [295, 326, 327, 328, 329],
 [265, 296, 297, 298, 299],
 [266, 297, 298, 299, 300],
 [267, 298, 299, 300, 301],
 [361, 392, 393, 394, 395],
 [328, 359, 360, 361, 362],
 [365, 396, 397, 398, 399],
 [334, 365, 366, 367, 368],
 [395, 426, 427, 428, 429],
 [364, 395, 396, 397, 398],
 [362, 393, 394, 395, 396],
 [265, 295, 296, 297, 298],
 [296, 326, 327, 328, 329],
 [266, 296, 297, 298, 299],
 [267, 297, 298, 299, 300],
 [268, 298, 299, 300, 301],
 [269, 299, 300, 301, 302],
 [270, 300, 301, 302, 303],
 [335, 365, 366, 367, 368],
 [271, 301, 302, 303, 304],
 [304, 334, 335, 336, 337],
 [329, 359, 360, 361, 362],
 [365, 395, 396, 397, 398],
 [334, 364, 365, 366, 367],
 [395, 425, 426, 427, 428],
 [364, 394, 395, 396, 397],
 [362, 392, 393, 394, 395],
 [365, 397, 398, 429, 461],
 [334, 366, 367, 398, 430],
 [395, 427, 428, 459, 491],
 [364, 396, 397, 428, 460],
 [302, 334, 335, 366, 398],
 [270, 302, 303, 334, 366],
 [202, 234, 235, 266, 298],
 [233, 265, 266, 297, 329],
 [203, 235, 236, 267, 299],
 [204, 236, 237, 268, 300],
 [205, 237, 238, 269, 301],
 [238, 270, 271, 302, 334],
 [265, 297, 298, 329, 361],
 [296, 328, 329, 360, 392],
 [362, 394, 395, 426, 458],
 [329, 361, 362, 393, 425],
 [329, 360, 361, 393, 425],
 [365, 396, 397, 429, 461],
 [395, 426, 427, 459, 491],
 [362, 393, 394, 426, 458],
 [297, 328, 329, 361, 393],
 [265, 296, 297, 329, 361],
 [202, 233, 234, 266, 298],
 [233, 264, 265, 297, 329],
 [203, 234, 235, 267, 299],
 [204, 235, 236, 268, 300],
 [205, 236, 237, 269, 301],
 [238, 269, 270, 302, 334],
 [334, 365, 366, 398, 430],
 [270, 301, 302, 334, 366],
 [303, 334, 335, 367, 399],
 [364, 395, 396, 428, 460],
 [202, 234, 266, 267, 298],
 [203, 235, 267, 268, 299],
 [204, 236, 268, 269, 300],
 [205, 237, 269, 270, 301],
 [238, 270, 302, 303, 334],
 [270, 302, 334, 335, 366],
 [302, 334, 366, 367, 398],
 [329, 361, 393, 394, 425],
 [365, 397, 429, 430, 461],
 [334, 366, 398, 399, 430],
 [395, 427, 459, 460, 491],
 [364, 396, 428, 429, 460],
 [362, 394, 426, 427, 458],
 [233, 265, 297, 298, 329],
 [264, 296, 328, 329, 360],
 [297, 329, 361, 362, 393],
 [202, 234, 265, 266, 298],
 [233, 265, 296, 297, 329],
 [203, 235, 266, 267, 299],
 [204, 236, 267, 268, 300],
 [205, 237, 268, 269, 301],
 [265, 297, 328, 329, 361],
 [297, 329, 360, 361, 393],
 [329, 361, 392, 393, 425],
 [365, 397, 428, 429, 461],
 [334, 366, 397, 398, 430],
 [395, 427, 458, 459, 491],
 [364, 396, 427, 428, 460],
 [362, 394, 425, 426, 458],
 [302, 334, 365, 366, 398],
 [238, 270, 301, 302, 334],
 [271, 303, 334, 335, 367]]
def restLit_9 : List (List (ℕ × ℕ × ℕ × ℕ)) := [[(1, 2, 34, 35),
  (1, 2, 31, 32),
  (1, 30, 31, 32),
  (1, 33, 34, 35),
  (32, 64, 65, 97),
  (32, 63, 64, 95),
  (31, 32, 63, 95),
  (32, 33, 65, 97)],
 [(1, 2, 3, 32),
  (1, 2, 3, 35),
  (32, 33, 34, 35),
  (29, 30, 31, 32),
  (1, 32, 64, 96),
  (1, 33, 65, 97),
  (32, 64, 96, 97),
  (32, 64, 95, 96)]]

set_option maxHeartbeats 8000000 in
lemma qEncLit_9_eq : encSorted (nthShape 9 pents) = qEncLit_9 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma c2Lit_9_eq : c2List (nthShape 9 pents) = c2Lit_9 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma repsLit_9_eq : c2Reps (nthShape 9 pents) = repsLit_9 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma restLit_9_eq : pentOris4.drop 10 = restLit_9 := by decide +kernel

set_option maxHeartbeats 24000000 in
lemma checkLit_9 : checkPairs4 qEncLit_9 restLit_9 c2Lit_9 repsLit_9 = true := by decide +kernel

lemma check_9 : checkPent4 9 = true := by
  unfold checkPent4
  dsimp only
  rw [qEncLit_9_eq, restLit_9_eq, c2Lit_9_eq, repsLit_9_eq]
  exact checkLit_9

def qEncLit_10 : List ℕ := [330, 331, 332, 364, 365]
def c2Lit_10 : List (List ℕ) := [[300, 301, 302, 334, 335],
 [397, 398, 399, 431, 432],
 [333, 334, 335, 367, 368],
 [366, 367, 368, 400, 401],
 [396, 397, 398, 430, 431],
 [360, 361, 362, 394, 395],
 [394, 395, 396, 428, 429],
 [395, 396, 397, 429, 430],
 [266, 267, 268, 300, 301],
 [299, 300, 301, 333, 334],
 [327, 328, 329, 361, 362],
 [263, 264, 265, 297, 298],
 [294, 295, 296, 328, 329],
 [264, 265, 266, 298, 299],
 [265, 266, 267, 299, 300],
 [361, 362, 363, 395, 396],
 [360, 361, 362, 391, 392],
 [296, 297, 298, 327, 328],
 [327, 328, 329, 358, 359],
 [394, 395, 396, 425, 426],
 [361, 362, 363, 392, 393],
 [395, 396, 397, 426, 427],
 [396, 397, 398, 427, 428],
 [397, 398, 399, 428, 429],
 [266, 267, 268, 297, 298],
 [297, 298, 299, 328, 329],
 [267, 268, 269, 298, 299],
 [268, 269, 270, 299, 300],
 [269, 270, 271, 300, 301],
 [366, 367, 368, 397, 398],
 [302, 303, 304, 333, 334],
 [335, 336, 337, 366, 367],
 [270, 271, 300, 301, 302],
 [367, 368, 397, 398, 399],
 [303, 304, 333, 334, 335],
 [336, 337, 366, 367, 368],
 [269, 270, 299, 300, 301],
 [266, 267, 296, 297, 298],
 [267, 268, 297, 298, 299],
 [268, 269, 298, 299, 300],
 [397, 398, 427, 428, 429],
 [366, 367, 396, 397, 398],
 [361, 362, 391, 392, 393],
 [297, 298, 327, 328, 329],
 [328, 329, 358, 359, 360],
 [395, 396, 425, 426, 427],
 [362, 363, 392, 393, 394],
 [396, 397, 426, 427, 428],
 [327, 328, 360, 361, 362],
 [263, 264, 296, 297, 298],
 [294, 295, 327, 328, 329],
 [264, 265, 297, 298, 299],
 [265, 266, 298, 299, 300],
 [266, 267, 299, 300, 301],
 [267, 268, 300, 301, 302],
 [361, 362, 394, 395, 396],
 [328, 329, 361, 362, 363],
 [395, 396, 428, 429, 430],
 [362, 363, 395, 396, 397],
 [300, 301, 333, 334, 335],
 [396, 397, 429, 430, 431],
 [397, 398, 430, 431, 432],
 [333, 334, 366, 367, 368],
 [366, 367, 399, 400, 401],
 [362, 394, 426, 427, 459],
 [329, 361, 393, 394, 426],
 [396, 428, 460, 461, 493],
 [363, 395, 427, 428, 460],
 [397, 429, 461, 462, 494],
 [366, 398, 430, 431, 463],
 [334, 366, 398, 399, 431],
 [302, 334, 366, 367, 399],
 [297, 329, 361, 362, 394],
 [264, 296, 328, 329, 361],
 [201, 233, 265, 266, 298],
 [232, 264, 296, 297, 329],
 [202, 234, 266, 267, 299],
 [203, 235, 267, 268, 300],
 [236, 268, 300, 301, 333],
 [269, 301, 333, 334, 366],
 [362, 394, 425, 426, 457],
 [329, 361, 392, 393, 424],
 [396, 428, 459, 460, 491],
 [363, 395, 426, 427, 458],
 [397, 429, 460, 461, 492],
 [366, 398, 429, 430, 461],
 [297, 329, 360, 361, 392],
 [265, 297, 328, 329, 360],
 [334, 366, 397, 398, 429],
 [303, 335, 366, 367, 398],
 [203, 235, 266, 267, 298],
 [234, 266, 297, 298, 329],
 [204, 236, 267, 268, 299],
 [205, 237, 268, 269, 300],
 [238, 270, 301, 302, 333],
 [271, 303, 334, 335, 366],
 [203, 234, 235, 266, 298],
 [234, 265, 266, 297, 329],
 [204, 235, 236, 267, 299],
 [205, 236, 237, 268, 300],
 [238, 269, 270, 301, 333],
 [271, 302, 303, 334, 366],
 [303, 334, 335, 366, 398],
 [335, 366, 367, 398, 430],
 [266, 297, 298, 329, 361],
 [297, 328, 329, 360, 392],
 [362, 393, 394, 425, 457],
 [329, 360, 361, 392, 424],
 [396, 427, 428, 459, 491],
 [363, 394, 395, 426, 458],
 [397, 428, 429, 460, 492],
 [366, 397, 398, 429, 461],
 [201, 233, 234, 266, 298],
 [232, 264, 265, 297, 329],
 [202, 234, 235, 267, 299],
 [203, 235, 236, 268, 300],
 [236, 268, 269, 301, 333],
 [269, 301, 302, 334, 366],
 [264, 296, 297, 329, 361],
 [296, 328, 329, 361, 393],
 [301, 333, 334, 366, 398],
 [334, 366, 367, 399, 431],
 [362, 394, 395, 427, 459],
 [329, 361, 362, 394, 426],
 [396, 428, 429, 461, 493],
 [363, 395, 396, 428, 460],
 [397, 429, 430, 462, 494],
 [366, 398, 399, 431, 463]]
def repsLit_10 : List (List ℕ) := [[300, 301, 302, 334, 335],
 [397, 398, 399, 431, 432],
 [333, 334, 335, 367, 368],
 [366, 367, 368, 400, 401],
 [396, 397, 398, 430, 431],
 [360, 361, 362, 394, 395],
 [394, 395, 396, 428, 429],
 [395, 396, 397, 429, 430],
 [266, 267, 268, 300, 301],
 [299, 300, 301, 333, 334],
 [327, 328, 329, 361, 362],
 [263, 264, 265, 297, 298],
 [294, 295, 296, 328, 329],
 [264, 265, 266, 298, 299],
 [265, 266, 267, 299, 300],
 [361, 362, 363, 395, 396],
 [360, 361, 362, 391, 392],
 [296, 297, 298, 327, 328],
 [327, 328, 329, 358, 359],
 [394, 395, 396, 425, 426],
 [361, 362, 363, 392, 393],
 [395, 396, 397, 426, 427],
 [396, 397, 398, 427, 428],
 [397, 398, 399, 428, 429],
 [266, 267, 268, 297, 298],
 [297, 298, 299, 328, 329],
 [267, 268, 269, 298, 299],
 [268, 269, 270, 299, 300],
 [269, 270, 271, 300, 301],
 [366, 367, 368, 397, 398],
 [302, 303, 304, 333, 334],
 [335, 336, 337, 366, 367],
 [270, 271, 300, 301, 302],
 [367, 368, 397, 398, 399],
 [303, 304, 333, 334, 335],
 [336, 337, 366, 367, 368],
 [269, 270, 299, 300, 301],
 [266, 267, 296, 297, 298],
 [267, 268, 297, 298, 299],
 [268, 269, 298, 299, 300],
 [397, 398, 427, 428, 429],
 [366, 367, 396, 397, 398],
 [361, 362, 391, 392, 393],
 [297, 298, 327, 328, 329],
 [328, 329, 358, 359, 360],
 [395, 396, 425, 426, 427],
 [362, 363, 392, 393, 394],
 [396, 397, 426, 427, 428],
 [327, 328, 360, 361, 362],
 [263, 264, 296, 297, 298],
 [294, 295, 327, 328, 329],
 [264, 265, 297, 298, 299],
 [265, 266, 298, 299, 300],
 [266, 267, 299, 300, 301],
 [267, 268, 300, 301, 302],
 [361, 362, 394, 395, 396],
 [328, 329, 361, 362, 363],
 [395, 396, 428, 429, 430],
 [362, 363, 395, 396, 397],
 [300, 301, 333, 334, 335],
 [396, 397, 429, 430, 431],
 [397, 398, 430, 431, 432],
 [333, 334, 366, 367, 368],
 [366, 367, 399, 400, 401],
 [362, 394, 426, 427, 459],
 [329, 361, 393, 394, 426],
 [396, 428, 460, 461, 493],
 [363, 395, 427, 428, 460],
 [397, 429, 461, 462, 494],
 [366, 398, 430, 431, 463],
 [334, 366, 398, 399, 431],
 [302, 334, 366, 367, 399],
 [297, 329, 361, 362, 394],
 [264, 296, 328, 329, 361],
 [201, 233, 265, 266, 298],
 [232, 264, 296, 297, 329],
 [202, 234, 266, 267, 299],
 [203, 235, 267, 268, 300],
 [236, 268, 300, 301, 333],
 [269, 301, 333, 334, 366],
 [362, 394, 425, 426, 457],
 [329, 361, 392, 393, 424],
 [396, 428, 459, 460, 491],
 [363, 395, 426, 427, 458],
 [397, 429, 460, 461, 492],
 [366, 398, 429, 430, 461],
 [297, 329, 360, 361, 392],
 [265, 297, 328, 329, 360],
 [334, 366, 397, 398, 429],
 [303, 335, 366, 367, 398],
 [203, 235, 266, 267, 298],
 [234, 266, 297, 298, 329],
 [204, 236, 267, 268, 299],
 [205, 237, 268, 269, 300],
 [238, 270, 301, 302, 333],
 [271, 303, 334, 335, 366],
 [203, 234, 235, 266, 298],
 [234, 265, 266, 297, 329],
 [204, 235, 236, 267, 299],
 [205, 236, 237, 268, 300],
 [238, 269, 270, 301, 333],
 [271, 302, 303, 334, 366],
 [303, 334, 335, 366, 398],
 [335, 366, 367, 398, 430],
 [266, 297, 298, 329, 361],
 [297, 328, 329, 360, 392],
 [362, 393, 394, 425, 457],
 [329, 360, 361, 392, 424],
 [396, 427, 428, 459, 491],
 [363, 394, 395, 426, 458],
 [397, 428, 429, 460, 492],
 [366, 397, 398, 429, 461],
 [201, 233, 234, 266, 298],
 [232, 264, 265, 297, 329],
 [202, 234, 235, 267, 299],
 [203, 235, 236, 268, 300],
 [236, 268, 269, 301, 333],
 [269, 301, 302, 334, 366],
 [264, 296, 297, 329, 361],
 [296, 328, 329, 361, 393],
 [301, 333, 334, 366, 398],
 [334, 366, 367, 399, 431],
 [362, 394, 395, 427, 459],
 [329, 361, 362, 394, 426],
 [396, 428, 429, 461, 493],
 [363, 395, 396, 428, 460],
 [397, 429, 430, 462, 494],
 [366, 398, 399, 431, 463]]
def restLit_10 : List (List (ℕ × ℕ × ℕ × ℕ)) := [[(1, 2, 3, 32),
  (1, 2, 3, 35),
  (32, 33, 34, 35),
  (29, 30, 31, 32),
  (1, 32, 64, 96),
  (1, 33, 65, 97),
  (32, 64, 96, 97),
  (32, 64, 95, 96)]]

set_option maxHeartbeats 8000000 in
lemma qEncLit_10_eq : encSorted (nthShape 10 pents) = qEncLit_10 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma c2Lit_10_eq : c2List (nthShape 10 pents) = c2Lit_10 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma repsLit_10_eq : c2Reps (nthShape 10 pents) = repsLit_10 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma restLit_10_eq : pentOris4.drop 11 = restLit_10 := by decide +kernel

set_option maxHeartbeats 24000000 in
lemma checkLit_10 : checkPairs4 qEncLit_10 restLit_10 c2Lit_10 repsLit_10 = true := by decide +kernel

lemma check_10 : checkPent4 10 = true := by
  unfold checkPent4
  dsimp only
  rw [qEncLit_10_eq, restLit_10_eq, c2Lit_10_eq, repsLit_10_eq]
  exact checkLit_10


lemma checkPent4_all (a : Fin 11) : checkPent4 a.val = true := by
  fin_cases a
  · exact check_0
  · exact check_1
  · exact check_2
  · exact check_3
  · exact check_4
  · exact check_5
  · exact check_6
  · exact check_7
  · exact check_8
  · exact check_9
  · exact check_10

lemma countPents4_spec (board : List ℕ) (rs : List (List (ℕ × ℕ × ℕ × ℕ))) (hits : ℕ)
    (h : countPents4 board rs hits = true) :
    hits + (rs.filter (fun oris => canTile4 3 oris board)).length +
      (if hits + (rs.filter (fun oris => canTile4 3 oris board)).length = 0 then 0 else
        (if canTile2 5 tri0Lit2 board then 1 else 0) +
        (if canTile2 5 tri1Lit2 board then 1 else 0)) ≤ 2 := by
  induction rs generalizing hits with
  | nil =>
    dsimp [countPents4] at h
    by_cases h0 : Nat.beq hits 0 = true
    · have hh : hits = 0 := Nat.eq_of_beq_eq_true h0
      subst hh
      simp
    · rw [if_neg h0] at h
      have hh : hits ≠ 0 := fun e => h0 (Nat.beq_eq.mpr e)
      by_cases h3 : Nat.ble 3 hits = true
      · rw [if_pos h3] at h
        simp at h
      · rw [if_neg h3] at h
        have hle : hits + ((if canTile2 5 tri0Lit2 board then 1 else 0) +
            (if canTile2 5 tri1Lit2 board then 1 else 0)) ≤ 2 := by
          simpa [Nat.ble_eq] using h
        simpa [hh] using hle
  | cons oris rs ih =>
    dsimp [countPents4] at h
    by_cases h3 : Nat.ble 3 hits = true
    · rw [if_pos h3] at h
      simp at h
    · rw [if_neg h3] at h
      have ih' := ih (if canTile4 3 oris board then Nat.succ hits else hits) h
      by_cases ht : canTile4 3 oris board = true
      · simp only [ht, ↓reduceIte, List.filter_cons, Nat.succ_eq_add_one] at ih' ⊢
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih'
      · have hf : canTile4 3 oris board = false := Bool.eq_false_iff.mpr ht
        simp only [hf, Bool.false_eq_true, ↓reduceIte, List.filter_cons] at ih' ⊢
        exact ih'

lemma checkPairs4_spec (qEnc : List ℕ) (restPents : List (List (ℕ × ℕ × ℕ × ℕ)))
    (c2 reps : List (List ℕ))
    (h : checkPairs4 qEnc restPents c2 reps = true) :
    ∀ t2 ∈ reps, ∀ t3 ∈ c2, listNatLe t2 t3 = true → disjointFuel 10 t2 t3 = true →
      countPents4 (mergeFuel 16 qEnc (mergeFuel 10 t2 t3)) restPents 0 = true := by
  induction reps with
  | nil => intro t2 ht2; simp at ht2
  | cons r rs ih =>
    dsimp [checkPairs4] at h
    by_cases hok : (c2.all fun t3 =>
        if listNatLe r t3 && disjointFuel 10 r t3 then
          force15 (mergeFuel 16 qEnc (mergeFuel 10 r t3)) fun b => countPents4 b restPents 0
        else true) = true
    · rw [if_pos hok] at h
      intro t2 ht2 t3 ht3 hle hdisj
      rcases List.mem_cons.mp ht2 with rfl | ht2'
      · have h1 := List.all_eq_true.mp hok t3 ht3
        simp only [hle, hdisj, Bool.and_self, ↓reduceIte, force15_eq] at h1
        exact h1
      · exact ih h t2 ht2' t3 ht3 hle hdisj
    · rw [if_neg hok] at h
      simp at h

lemma card_finset_le_length_filter {α : Type*} (L : List α) (P : α → Bool)
    (S : Finset (Fin L.length)) (hS : ∀ i ∈ S, P (L[i.val]'i.isLt) = true) :
    S.card ≤ (L.filter P).length := by
  induction L with
  | nil =>
    have h0 : S = ∅ := Finset.eq_empty_of_forall_notMem (fun i => Fin.elim0 i)
    subst h0
    simp
  | cons x xs ih =>
    let S' : Finset (Fin xs.length) := Finset.univ.filter (fun j => Fin.succ j ∈ S)
    have hS' : ∀ j ∈ S', P (xs[j.val]'j.isLt) = true := by
      intro j hj
      exact hS (Fin.succ j) (Finset.mem_filter.mp hj).2
    have hih := ih S' hS'
    have hcard_eq : S.card = (if (0 : Fin (xs.length + 1)) ∈ S then 1 else 0) + S'.card := by
      have hS'_card : S'.card = (S.erase 0).card := by
        refine Finset.card_bij (fun j _ => Fin.succ j) ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, (Finset.mem_filter.mp hj).2⟩
        · intro j₁ _ j₂ _ heq
          exact Fin.succ_injective _ heq
        · intro i hi
          obtain ⟨hi0, hiS⟩ := Finset.mem_erase.mp hi
          obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩, rfl⟩
      rw [hS'_card]
      by_cases h0 : (0 : Fin (xs.length + 1)) ∈ S
      · rw [if_pos h0, add_comm, Finset.card_erase_add_one h0]
      · rw [if_neg h0, zero_add, Finset.erase_eq_of_notMem h0]
    rw [hcard_eq, List.filter_cons]
    split_ifs with h0 hx
    · simp only [List.length_cons]
      omega
    · exact absurd (hS 0 h0) (by simp [hx])
    · simp only [List.length_cons]
      omega
    · omega

lemma exists_aut_min (Q : List Cell) (hQ : Q ∈ pents) (P₂ P₃ : Shape)
    (h2_cong : congruent Q.toFinset P₂) (h2_disj : Disjoint Q.toFinset P₂)
    (h2_adj : ∃ x ∈ Q.toFinset, ∃ y ∈ P₂, adjacent x y)
    (h3_cong : congruent Q.toFinset P₃) (h3_disj : Disjoint Q.toFinset P₃)
    (h3_adj : ∃ x ∈ Q.toFinset, ∃ y ∈ P₃, adjacent x y)
    (h23_disj : Disjoint P₂ P₃) :
    ∃ (gm : Orientation × Cell) (T₂ T₃ : Shape) (t2 t3 : List ℕ),
      gm ∈ autMoves Q ∧
      ((T₂ = P₂.image (move gm.1 gm.2) ∧ T₃ = P₃.image (move gm.1 gm.2)) ∨
       (T₂ = P₃.image (move gm.1 gm.2) ∧ T₃ = P₂.image (move gm.1 gm.2))) ∧
      t2 ∈ c2Reps Q ∧ t3 ∈ c2List Q ∧ listNatLe t2 t3 = true ∧
      disjointFuel 10 t2 t3 = true ∧
      (∀ p ∈ T₂, inBox p) ∧ (∀ p ∈ T₃, inBox p) ∧
      (∀ x, x ∈ t2 ↔ ∃ p ∈ T₂, encCell p = x) ∧
      (∀ x, x ∈ t3 ↔ ∃ p ∈ T₃, encCell p = x) ∧
      t2.length ≤ 5 ∧ t3.length ≤ 5 ∧
      t2.Pairwise (· < ·) ∧ t3.Pairwise (· < ·) := by
  have hQ_len : Q.length = 5 := by
    have h5 : (pents.all fun P => P.length == 5) = true := by decide +kernel
    exact eq_of_beq (List.all_eq_true.mp h5 Q hQ)
  have hid_mem : (⟨false, false, false⟩, (0 : Cell)) ∈ autMoves Q := by
    refine autMoves_complete hQ _ _ ?_
    ext x
    simp [move, turn, sign]
  have hImg_props : ∀ (gm : Orientation × Cell) (P : Shape),
      gm ∈ autMoves Q → congruent Q.toFinset P → Disjoint Q.toFinset P →
      (∃ x ∈ Q.toFinset, ∃ y ∈ P, adjacent x y) →
      ∃ l : List Cell, l.toFinset = P.image (move gm.1 gm.2) ∧
        encSorted l ∈ c2List Q ∧ (∀ p ∈ P.image (move gm.1 gm.2), inBox p) ∧
        (encSorted l).length ≤ 5 := by
    intro gm P hgm hcong hdisj hadj
    have hfix := autMoves_fixes hQ hgm
    have hP'_cong : congruent Q.toFinset (P.image (move gm.1 gm.2)) :=
      motion_trans hcong ((congruent_iff P _).mpr ⟨gm.1, gm.2, rfl⟩)
    have hP'_disj : Disjoint Q.toFinset (P.image (move gm.1 gm.2)) := by
      rw [← hfix]
      exact (Finset.disjoint_image (move_injective gm.1 gm.2)).mpr hdisj
    have hP'_adj : ∃ x ∈ Q.toFinset, ∃ y ∈ P.image (move gm.1 gm.2), adjacent x y := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hadj
      exact ⟨move gm.1 gm.2 x, hfix ▸ Finset.mem_image_of_mem _ hx,
        move gm.1 gm.2 y, Finset.mem_image_of_mem _ hy, move_adjacent gm.1 gm.2 hxy⟩
    obtain ⟨⟨l, hl_set, hl_mem⟩, hl_box⟩ := mem_c2List_of_adj hQ hP'_cong hP'_disj hP'_adj
    have hl_inBox : ∀ p ∈ P.image (move gm.1 gm.2), inBox p := by
      intro p hp
      have := hl_box p hp
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hl_enc_len : (encSorted l).length ≤ 5 := by
      have hcard_l : l.toFinset.card = 5 := by
        rw [hl_set, ← motion_card hP'_cong]
        have hnd : Q.Nodup := by
          have : (pents.all fun P => P.Nodup) = true := by decide +kernel
          exact of_decide_eq_true (List.all_eq_true.mp this Q hQ)
        rw [List.toFinset_card_of_nodup hnd, hQ_len]
      have hlen : (encSorted l).length ≤ l.toFinset.card := by
        have hsub : (encSorted l).Nodup :=
          List.Pairwise.imp (fun {a b} h => Nat.ne_of_lt h) (encSorted_sorted l)
        have hmap_sub : (encSorted l).toFinset ⊆ l.toFinset.image encCell := by
          intro z hz
          obtain ⟨p, hp, rfl⟩ := mem_encSorted.mp (List.mem_toFinset.mp hz)
          exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hp)
        calc (encSorted l).length
            = (encSorted l).toFinset.card := (List.toFinset_card_of_nodup hsub).symm
          _ ≤ (l.toFinset.image encCell).card := Finset.card_le_card hmap_sub
          _ ≤ l.toFinset.card := Finset.card_image_le
      omega
    exact ⟨l, hl_set, hl_mem, hl_inBox, hl_enc_len⟩
  let candOf : Orientation × Cell → List (List ℕ) := fun gm =>
    if hgm : gm ∈ autMoves Q then
      let s2 := Classical.choose (hImg_props gm P₂ hgm h2_cong h2_disj h2_adj)
      let s3 := Classical.choose (hImg_props gm P₃ hgm h3_cong h3_disj h3_adj)
      [encSorted s2, encSorted s3]
    else []
  let allT : List (List ℕ) := (autMoves Q).flatMap candOf
  have hallT_ne : allT ≠ [] := by
    intro h
    have hmem : candOf (⟨false, false, false⟩, 0) = [] := by
      have : ∀ x ∈ candOf (⟨false, false, false⟩, 0), x ∈ allT := fun x hx =>
        List.mem_flatMap.mpr ⟨_, hid_mem, hx⟩
      rw [h] at this
      cases hc : candOf (⟨false, false, false⟩, 0) with
      | nil => rfl
      | cons a _ => exact absurd (this a (hc ▸ List.mem_cons_self)) (by simp)
    simp only [candOf, hid_mem, ↓reduceDIte] at hmem
    simp at hmem
  have hex_min : ∀ (xs : List (List ℕ)), xs ≠ [] →
      ∃ m ∈ xs, ∀ x ∈ xs, listNatLe m x = true := by
    intro xs hne
    cases xs with
    | nil => exact absurd rfl hne
    | cons a as =>
      let m := as.foldl (fun best x => if listNatLe x best then x else best) a
      have hm_fold : ∀ (l : List (List ℕ)) (init : List ℕ),
          let r := l.foldl (fun best x => if listNatLe x best then x else best) init
          (r = init ∨ r ∈ l) ∧ listNatLe r init = true ∧ ∀ x ∈ l, listNatLe r x = true := by
        intro l
        induction l with
        | nil => intro init; exact ⟨Or.inl rfl, (listNatLe_total init init).elim id id, by simp⟩
        | cons y ys ih =>
          intro init
          dsimp
          set nxt := if listNatLe y init then y else init
          obtain ⟨h1, h2, h3⟩ := ih nxt
          have hle_init : listNatLe nxt init = true := by
            dsimp [nxt]
            split_ifs with hy
            · exact hy
            · exact (listNatLe_total init init).elim id id
          have hle_y : listNatLe nxt y = true := by
            dsimp [nxt]
            split_ifs with hy
            · exact (listNatLe_total y y).elim id id
            · exact (listNatLe_total y init).resolve_left hy
          refine ⟨?_, listNatLe_trans h2 hle_init, ?_⟩
          · rcases h1 with heq | hy'
            · rw [heq]
              dsimp [nxt]
              split_ifs
              · exact Or.inr List.mem_cons_self
              · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem y hy')
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact listNatLe_trans h2 hle_y
            · exact h3 x hx'
      obtain ⟨h1, h2, h3⟩ := hm_fold as a
      refine ⟨m, ?_, ?_⟩
      · rcases h1 with heq | hmem
        · exact heq ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem a hmem
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h2
        · exact h3 x hx'
  obtain ⟨t_min, htmin_mem, htmin_le⟩ := hex_min allT hallT_ne
  obtain ⟨gm0, hgm0_aut, htmin_cand⟩ := List.mem_flatMap.mp htmin_mem
  have h2_0 := Classical.choose_spec (hImg_props gm0 P₂ hgm0_aut h2_cong h2_disj h2_adj)
  have h3_0 := Classical.choose_spec (hImg_props gm0 P₃ hgm0_aut h3_cong h3_disj h3_adj)
  let l2 := Classical.choose (hImg_props gm0 P₂ hgm0_aut h2_cong h2_disj h2_adj)
  let l3 := Classical.choose (hImg_props gm0 P₃ hgm0_aut h3_cong h3_disj h3_adj)
  change t_min ∈ (if h : gm0 ∈ autMoves Q then [encSorted l2, encSorted l3] else []) at htmin_cand
  rw [dif_pos hgm0_aut] at htmin_cand
  have hmap_aut : ∀ (gm' : Orientation × Cell), gm' ∈ autMoves Q →
      ∀ (P : Shape) (hP_or : P = P₂ ∨ P = P₃)
        (hP_cong : congruent Q.toFinset P) (hP_disj : Disjoint Q.toFinset P)
        (hP_adj : ∃ x ∈ Q.toFinset, ∃ y ∈ P, adjacent x y),
      let l0 := Classical.choose (hImg_props gm0 P hgm0_aut hP_cong hP_disj hP_adj)
      mapAut gm' (encSorted l0) ∈ allT := by
    intro gm' hgm' P hP_or hP_cong hP_disj hP_adj l0
    have hl0 := Classical.choose_spec (hImg_props gm0 P hgm0_aut hP_cong hP_disj hP_adj)
    let gm1 : Orientation × Cell := (compose gm0.1 gm'.1, gm'.2 + turn gm'.1 gm0.2)
    have hgm1_fix : Q.toFinset.image (move gm1.1 gm1.2) = Q.toFinset := by
      have himg : Q.toFinset.image (move gm1.1 gm1.2) =
          (Q.toFinset.image (move gm0.1 gm0.2)).image (move gm'.1 gm'.2) := by
        rw [Finset.image_image]
        refine Finset.image_congr fun u _ => ?_
        simp [gm1, move, turn_add, turn_comp, add_assoc]
      rw [himg, autMoves_fixes hQ hgm0_aut, autMoves_fixes hQ hgm']
    have hgm1_aut : gm1 ∈ autMoves Q := autMoves_complete hQ gm1.1 gm1.2 hgm1_fix
    have hl1 := Classical.choose_spec (hImg_props gm1 P hgm1_aut hP_cong hP_disj hP_adj)
    let l1 := Classical.choose (hImg_props gm1 P hgm1_aut hP_cong hP_disj hP_adj)
    have heq_set : (l0.map (move gm'.1 gm'.2)).toFinset = l1.toFinset := by
      rw [hl1.1]
      ext z
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hw' : w ∈ P.image (move gm0.1 gm0.2) := hl0.1 ▸ List.mem_toFinset.mpr hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw'
        refine ⟨u, hu, ?_⟩
        simp [gm1, move, turn_add, turn_comp, add_assoc]
      · rintro ⟨u, hu, rfl⟩
        refine ⟨move gm0.1 gm0.2 u, ?_, ?_⟩
        · rw [← List.mem_toFinset, hl0.1]
          exact Finset.mem_image_of_mem _ hu
        · simp [gm1, move, turn_add, turn_comp, add_assoc]
    have heq_enc : mapAut gm' (encSorted l0) = encSorted l1 := by
      refine sorted_eq_of_mem_iff (sortUniqueNat_sorted _) (encSorted_sorted l1) ?_
      intro z
      simp only [mapAut, sortUniqueNat_mem, List.mem_map, mem_encSorted]
      constructor
      · rintro ⟨e, ⟨w, hw, rfl⟩, rfl⟩
        have hw_box : inBox w := hl0.2.2.1 w (hl0.1 ▸ List.mem_toFinset.mpr hw)
        rw [decCell_encCell hw_box]
        have hm_mem : move gm'.1 gm'.2 w ∈ l1 := by
          rw [← List.mem_toFinset, ← heq_set, List.mem_toFinset]
          exact List.mem_map_of_mem hw
        exact ⟨_, hm_mem, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        have hq' : q ∈ l0.map (move gm'.1 gm'.2) := by
          rw [← List.mem_toFinset, heq_set, List.mem_toFinset]
          exact hq
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq'
        have hw_box : inBox w := hl0.2.2.1 w (hl0.1 ▸ List.mem_toFinset.mpr hw)
        refine ⟨encCell w, ⟨w, hw, rfl⟩, ?_⟩
        rw [decCell_encCell hw_box]
    rw [heq_enc]
    refine List.mem_flatMap.mpr ⟨gm1, hgm1_aut, ?_⟩
    simp only [candOf, hgm1_aut, ↓reduceDIte, List.mem_cons, List.mem_nil_iff, or_false]
    rcases hP_or with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have ht23_disj : ∀ (x : ℕ), ¬ (x ∈ encSorted l2 ∧ x ∈ encSorted l3) := by
    intro x ⟨hx2, hx3⟩
    rw [mem_encSorted] at hx2 hx3
    obtain ⟨p₂, hp₂, hp₂_enc⟩ := hx2
    obtain ⟨p₃, hp₃, hp₃_enc⟩ := hx3
    have hp₂_im : p₂ ∈ P₂.image (move gm0.1 gm0.2) := h2_0.1 ▸ List.mem_toFinset.mpr hp₂
    have hp₃_im : p₃ ∈ P₃.image (move gm0.1 gm0.2) := h3_0.1 ▸ List.mem_toFinset.mpr hp₃
    have hp_eq : p₂ = p₃ :=
      encCell_inj (h2_0.2.2.1 p₂ hp₂_im) (h3_0.2.2.1 p₃ hp₃_im) (hp₂_enc.trans hp₃_enc.symm)
    have hdisj_im : Disjoint (P₂.image (move gm0.1 gm0.2)) (P₃.image (move gm0.1 gm0.2)) :=
      (Finset.disjoint_image (move_injective gm0.1 gm0.2)).mpr h23_disj
    exact Finset.disjoint_left.mp hdisj_im hp₂_im (hp_eq ▸ hp₃_im)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at htmin_cand
  rcases htmin_cand with rfl | rfl
  · have htmin_reps : encSorted l2 ∈ c2Reps Q := by
      simp only [c2Reps, List.mem_filter, List.all_eq_true]
      exact ⟨h2_0.2.1, fun gm' hgm' => htmin_le _ (hmap_aut gm' hgm' P₂ (Or.inl rfl) h2_cong h2_disj h2_adj)⟩
    have hle23 : listNatLe (encSorted l2) (encSorted l3) = true :=
      htmin_le (encSorted l3) (List.mem_flatMap.mpr ⟨gm0, hgm0_aut, by
        simp only [candOf, hgm0_aut, ↓reduceDIte, List.mem_cons, List.mem_nil_iff, or_false]; exact Or.inr rfl⟩)
    have hdisj23 : disjointFuel 10 (encSorted l2) (encSorted l3) = true :=
      disjointFuel_spec 10 _ _ (encSorted_sorted _) (encSorted_sorted _)
        (by have h2l : (encSorted l2).length ≤ 5 := h2_0.2.2.2; have h3l : (encSorted l3).length ≤ 5 := h3_0.2.2.2; omega) ht23_disj
    refine ⟨gm0, P₂.image (move gm0.1 gm0.2), P₃.image (move gm0.1 gm0.2), encSorted l2, encSorted l3,
      hgm0_aut, Or.inl ⟨rfl, rfl⟩, htmin_reps, h3_0.2.1, hle23, hdisj23, h2_0.2.2.1, h3_0.2.2.1,
      (fun x => by rw [mem_encSorted]; constructor; { rintro ⟨p, hp, rfl⟩; exact ⟨p, h2_0.1 ▸ List.mem_toFinset.mpr hp, rfl⟩ }; { rintro ⟨p, hp, rfl⟩; exact ⟨p, List.mem_toFinset.mp (h2_0.1 ▸ hp), rfl⟩ }),
      (fun x => by rw [mem_encSorted]; constructor; { rintro ⟨p, hp, rfl⟩; exact ⟨p, h3_0.1 ▸ List.mem_toFinset.mpr hp, rfl⟩ }; { rintro ⟨p, hp, rfl⟩; exact ⟨p, List.mem_toFinset.mp (h3_0.1 ▸ hp), rfl⟩ }),
      h2_0.2.2.2, h3_0.2.2.2, encSorted_sorted _, encSorted_sorted _⟩
  · have htmin_reps : encSorted l3 ∈ c2Reps Q := by
      simp only [c2Reps, List.mem_filter, List.all_eq_true]
      exact ⟨h3_0.2.1, fun gm' hgm' => htmin_le _ (hmap_aut gm' hgm' P₃ (Or.inr rfl) h3_cong h3_disj h3_adj)⟩
    have hle32 : listNatLe (encSorted l3) (encSorted l2) = true :=
      htmin_le (encSorted l2) (List.mem_flatMap.mpr ⟨gm0, hgm0_aut, by
        simp only [candOf, hgm0_aut, ↓reduceDIte, List.mem_cons, List.mem_nil_iff, or_false]; exact Or.inl rfl⟩)
    have hdisj32 : disjointFuel 10 (encSorted l3) (encSorted l2) = true :=
      disjointFuel_spec 10 _ _ (encSorted_sorted _) (encSorted_sorted _)
        (by have h2l : (encSorted l2).length ≤ 5 := h2_0.2.2.2; have h3l : (encSorted l3).length ≤ 5 := h3_0.2.2.2; omega)
        (fun x ⟨h1, h2⟩ => ht23_disj x ⟨h2, h1⟩)
    refine ⟨gm0, P₃.image (move gm0.1 gm0.2), P₂.image (move gm0.1 gm0.2), encSorted l3, encSorted l2,
      hgm0_aut, Or.inr ⟨rfl, rfl⟩, htmin_reps, h2_0.2.1, hle32, hdisj32, h3_0.2.2.1, h2_0.2.2.1,
      (fun x => by rw [mem_encSorted]; constructor; { rintro ⟨p, hp, rfl⟩; exact ⟨p, h3_0.1 ▸ List.mem_toFinset.mpr hp, rfl⟩ }; { rintro ⟨p, hp, rfl⟩; exact ⟨p, List.mem_toFinset.mp (h3_0.1 ▸ hp), rfl⟩ }),
      (fun x => by rw [mem_encSorted]; constructor; { rintro ⟨p, hp, rfl⟩; exact ⟨p, h2_0.1 ▸ List.mem_toFinset.mpr hp, rfl⟩ }; { rintro ⟨p, hp, rfl⟩; exact ⟨p, List.mem_toFinset.mp (h2_0.1 ▸ hp), rfl⟩ }),
      h3_0.2.2.2, h2_0.2.2.2, encSorted_sorted _, encSorted_sorted _⟩

lemma pents_length_eq : pents.length = 12 := by decide +kernel
lemma tris_length_eq : tris.length = 2 := by decide +kernel

lemma nthShape_mem {α : Type*} [Inhabited α] (n : ℕ) (xs : List α) (hn : n < xs.length) :
    nthShape n xs ∈ xs := by
  induction xs generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => exact List.mem_cons_self
    | succ n =>
      exact List.mem_cons_of_mem x (ih n (Nat.lt_of_succ_lt_succ hn))

lemma mem_iff_nthShape {α : Type*} [Inhabited α] (xs : List α) (a : α) :
    a ∈ xs ↔ ∃ n : ℕ, n < xs.length ∧ nthShape n xs = a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    constructor
    · intro h
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨0, by simp, rfl⟩
      · obtain ⟨n, hn, rfl⟩ := ih.mp h'
        exact ⟨n + 1, Nat.succ_lt_succ hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact nthShape_mem n (x :: xs) hn

end OMA.Step_oeis_a380455_H2

open Finset OMA.S_oeis_a380455 OMA.Step_oeis_a380455_H2

theorem OMA.solution : OMA.R_oeis_a380455_R1.H2 := by
  classical
  intro j ⟨board, factors, hboard_poly, hboard_card, hfactors_card, hfact, hnoncong⟩
  by_contra hj
  have hj4 : 4 ≤ j := by omega
  have hcard_pos : 0 < factors.card := by omega
  have hfactor_dvd : ∀ t ∈ factors, t.card = 3 ∨ t.card = 5 ∨ t.card = 15 := by
    intro t ht
    have hprime := (hfact t ht).1
    have htile := (hfact t ht).2
    have hdvd : t.card ∣ 15 := hboard_card ▸ tile_area htile
    have hgt1 := hprime.2.1
    have hle : t.card ≤ 15 := Nat.le_of_dvd (by decide) hdvd
    interval_cases htc : t.card <;> simp_all
  by_cases h15 : ∃ t ∈ factors, t.card = 15
  · obtain ⟨t, ht, htc⟩ := h15
    have ht_cong : congruent t board := single_tile (hfact t ht).2 (htc.trans hboard_card.symm)
    have hsub : factors ⊆ {t} := by
      intro s hs
      have hsc : s.card = 15 := by
        rcases hfactor_dvd s hs with h3 | h5 | h15'
        · have hs_tile_t : tiles s t := tiles_of_congruent_right (motion_symm ht_cong) (hfact s hs).2
          have := (hfact t ht).1.2.2 s (hfact s hs).1.1 (by omega) hs_tile_t
          omega
        · have hs_tile_t : tiles s t := tiles_of_congruent_right (motion_symm ht_cong) (hfact s hs).2
          have := (hfact t ht).1.2.2 s (hfact s hs).1.1 (by omega) hs_tile_t
          omega
        · exact h15'
      have hs_cong : congruent s board := single_tile (hfact s hs).2 (hsc.trans hboard_card.symm)
      rw [Finset.mem_singleton]
      exact hnoncong s hs t ht (motion_trans hs_cong (motion_symm ht_cong))
    have hle1 : factors.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  · push Not at h15
    have h35 : ∀ t ∈ factors, t.card = 3 ∨ t.card = 5 := by
      intro t ht
      rcases hfactor_dvd t ht with h3 | h5 | h15'
      · exact Or.inl h3
      · exact Or.inr h5
      · exact absurd h15' (h15 t ht)
    let f3 := factors.filter (fun t => t.card = 3)
    let f5 := factors.filter (fun t => t.card = 5)
    have hpart_factors : factors.card = f3.card + f5.card := by
      rw [← Finset.card_filter_add_card_filter_not (s := factors) (p := fun t => t.card = 3)]
      congr 1
      apply congrArg Finset.card
      ext t
      simp only [f5, Finset.mem_filter]
      constructor
      · rintro ⟨ht, hne3⟩
        exact ⟨ht, (h35 t ht).resolve_left hne3⟩
      · rintro ⟨ht, h5⟩
        exact ⟨ht, by omega⟩
    have hf3_le : f3.card ≤ 2 := by
      have hmap : ∀ t ∈ f3, ∃ i : Fin 2, congruent (nthShape i.val tris).toFinset t := by
        intro t ht
        have ht_f := (Finset.mem_filter.mp ht).1
        have htc := (Finset.mem_filter.mp ht).2
        obtain ⟨C, hC, hcong⟩ := classify_triomino t (hfact t ht_f).1.1 htc
        obtain ⟨n, hn, rfl⟩ := (mem_iff_nthShape tris C).mp hC
        exact ⟨⟨n, tris_length_eq ▸ hn⟩, hcong⟩
      let g3 : Shape → Fin 2 := fun t =>
        if h : t ∈ f3 then Classical.choose (hmap t h) else 0
      have hinj : Set.InjOn g3 f3 := by
        intro t₁ ht₁ t₂ ht₂ heq
        have hc₁ := Classical.choose_spec (hmap t₁ ht₁)
        have hc₂ := Classical.choose_spec (hmap t₂ ht₂)
        have hg₁ : g3 t₁ = Classical.choose (hmap t₁ ht₁) := dif_pos ht₁
        have hg₂ : g3 t₂ = Classical.choose (hmap t₂ ht₂) := dif_pos ht₂
        rw [hg₁, hg₂] at heq
        rw [heq] at hc₁
        exact hnoncong t₁ (Finset.mem_filter.mp ht₁).1 t₂ (Finset.mem_filter.mp ht₂).1
          (motion_trans (motion_symm hc₁) hc₂)
      have := Finset.card_le_card_of_injOn g3 (fun t _ => Finset.mem_univ _) hinj
      simpa using this
    have hf5_nonempty : f5.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.card_empty, add_zero] at hpart_factors
      omega
    -- Map f5 into Fin 12
    have hmap5 : ∀ t ∈ f5, ∃ i : Fin 12, congruent (nthShape i.val pents).toFinset t := by
      intro t ht
      have ht_f := (Finset.mem_filter.mp ht).1
      have htc := (Finset.mem_filter.mp ht).2
      obtain ⟨C, hC, hcong⟩ := classify_pentomino t (hfact t ht_f).1.1 htc
      obtain ⟨n, hn, rfl⟩ := (mem_iff_nthShape pents C).mp hC
      exact ⟨⟨n, pents_length_eq ▸ hn⟩, hcong⟩
    let g5 : Shape → Fin 12 := fun t =>
      if h : t ∈ f5 then Classical.choose (hmap5 t h) else 0
    have hinj5 : Set.InjOn g5 f5 := by
      intro t₁ ht₁ t₂ ht₂ heq
      have hc₁ := Classical.choose_spec (hmap5 t₁ ht₁)
      have hc₂ := Classical.choose_spec (hmap5 t₂ ht₂)
      have hg₁ : g5 t₁ = Classical.choose (hmap5 t₁ ht₁) := dif_pos ht₁
      have hg₂ : g5 t₂ = Classical.choose (hmap5 t₂ ht₂) := dif_pos ht₂
      rw [hg₁, hg₂] at heq
      rw [heq] at hc₁
      exact hnoncong t₁ (Finset.mem_filter.mp ht₁).1 t₂ (Finset.mem_filter.mp ht₂).1
        (motion_trans (motion_symm hc₁) hc₂)
    let A : Finset (Fin 12) := f5.image g5
    have hA_card : A.card = f5.card := Finset.card_image_of_injOn hinj5
    have hA_ge2 : 2 ≤ A.card := by omega
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    let a : Fin 12 := A.min' hA_ne
    have ha_mem : a ∈ A := Finset.min'_mem A hA_ne
    obtain ⟨t_a, ht_a_f5, hga⟩ := Finset.mem_image.mp ha_mem
    have ha_lt11 : a.val < 11 := by
      have ha_le : ∀ b ∈ A, a ≤ b := fun b hb => Finset.min'_le A b hb
      obtain ⟨b, hb_mem, hba⟩ := Finset.exists_mem_ne hA_ge2 a
      have := ha_le b hb_mem
      have : a.val < b.val := lt_of_le_of_ne this (Fin.val_ne_of_ne hba.symm)
      omega
    let Q := nthShape a.val pents
    have hQ_mem : Q ∈ pents := nthShape_mem a.val pents (by rw [pents_length_eq]; exact a.isLt)
    have hta_cong : congruent Q.toFinset t_a := by
      have h := Classical.choose_spec (hmap5 t_a ht_a_f5)
      have hg : g5 t_a = Classical.choose (hmap5 t_a ht_a_f5) := dif_pos ht_a_f5
      rwa [← hg, hga] at h
    have hQ_tiles : tiles Q.toFinset board :=
      tiles_of_congruent_left hta_cong (hfact t_a (Finset.mem_filter.mp ht_a_f5).1).2
    obtain ⟨parts, hparts_ne, hparts_cov, hparts_cong, hparts_disj⟩ := hQ_tiles
    have hparts_card : parts.card = 3 := by
      have h1 : (∑ p ∈ parts, p.card) = parts.card * 5 := calc
        _ = ∑ _p ∈ parts, 5 := Finset.sum_congr rfl fun p hp => by
          rw [← motion_card (hparts_cong p hp), motion_card hta_cong, (Finset.mem_filter.mp ht_a_f5).2]
        _ = parts.card * 5 := by simp
      have hcb : (parts.biUnion id).card = ∑ p ∈ parts, p.card :=
        Finset.card_biUnion (fun i hi j hj ne => hparts_disj i hi j hj ne)
      rw [hparts_cov, hboard_card] at hcb
      omega
    have hparts_ne_each : ∀ P ∈ parts, P.Nonempty := by
      intro P hP
      have hcardP : P.card = 5 := by
        rw [← motion_card (hparts_cong P hP), motion_card hta_cong, (Finset.mem_filter.mp ht_a_f5).2]
      exact Finset.card_pos.mp (by omega)
    obtain ⟨C, hC_parts, hC_adj⟩ :=
      center_of_three_connected hboard_poly hparts_card hparts_cov hparts_ne_each hparts_disj
    have hC_cong : congruent C Q.toFinset := motion_symm (hparts_cong C hC_parts)
    obtain ⟨g0, o0, hC_eq⟩ := (congruent_iff C Q.toFinset).mp hC_cong
    let board₀ := board.image (move g0 o0)
    have hparts_erase_card : (parts.erase C).card = 2 := by
      rw [Finset.card_erase_of_mem hC_parts, hparts_card]
    obtain ⟨P₂_orig, hP₂_mem⟩ := Finset.card_pos.mp (by omega : 0 < (parts.erase C).card)
    have hP₂_parts := Finset.mem_of_mem_erase hP₂_mem
    have hP₂_ne : P₂_orig ≠ C := (Finset.mem_erase.mp hP₂_mem).1
    have hparts_erase2 : ((parts.erase C).erase P₂_orig).card = 1 := by
      rw [Finset.card_erase_of_mem hP₂_mem, hparts_erase_card]
    obtain ⟨P₃_orig, hP₃_mem⟩ := Finset.card_pos.mp (by omega : 0 < ((parts.erase C).erase P₂_orig).card)
    have hP₃_erase := Finset.mem_of_mem_erase hP₃_mem
    have hP₃_parts := Finset.mem_of_mem_erase hP₃_erase
    have hP₃_ne2 : P₃_orig ≠ P₂_orig := (Finset.mem_erase.mp hP₃_mem).1
    have hP₃_neC : P₃_orig ≠ C := (Finset.mem_erase.mp hP₃_erase).1
    have hparts_eq3 : parts = {C, P₂_orig, P₃_orig} := by
      refine Finset.eq_of_subset_of_card_le (fun P hP => ?_) ?_
      · by_contra hnot
        have hsub : {C, P₂_orig, P₃_orig, P} ⊆ parts := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hc4 : ({C, P₂_orig, P₃_orig, P} : Finset Shape).card = 4 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          rw [Finset.card_insert_of_notMem (by simp [hP₂_ne.symm, hP₃_neC.symm, Ne.symm hnot.1]),
              Finset.card_insert_of_notMem (by simp [hP₃_ne2.symm, Ne.symm hnot.2.1]),
              Finset.card_insert_of_notMem (by simp [Ne.symm hnot.2.2]),
              Finset.card_singleton]
        have := Finset.card_le_card hsub
        omega
      · have hc3 : ({C, P₂_orig, P₃_orig} : Finset Shape).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hP₂_ne.symm, hP₃_neC.symm]),
              Finset.card_insert_of_notMem (by simp [hP₃_ne2.symm]),
              Finset.card_singleton]
        omega
    let P₂ := P₂_orig.image (move g0 o0)
    let P₃ := P₃_orig.image (move g0 o0)
    have h2_cong : congruent Q.toFinset P₂ :=
      motion_trans (hparts_cong P₂_orig hP₂_parts) ((congruent_iff P₂_orig P₂).mpr ⟨g0, o0, rfl⟩)
    have h3_cong : congruent Q.toFinset P₃ :=
      motion_trans (hparts_cong P₃_orig hP₃_parts) ((congruent_iff P₃_orig P₃).mpr ⟨g0, o0, rfl⟩)
    have h2_disj : Disjoint Q.toFinset P₂ := by
      rw [hC_eq]
      exact (Finset.disjoint_image (move_injective g0 o0)).mpr (hparts_disj C hC_parts P₂_orig hP₂_parts hP₂_ne.symm)
    have h3_disj : Disjoint Q.toFinset P₃ := by
      rw [hC_eq]
      exact (Finset.disjoint_image (move_injective g0 o0)).mpr (hparts_disj C hC_parts P₃_orig hP₃_parts hP₃_neC.symm)
    have h23_disj : Disjoint P₂ P₃ :=
      (Finset.disjoint_image (move_injective g0 o0)).mpr (hparts_disj P₂_orig hP₂_parts P₃_orig hP₃_parts hP₃_ne2.symm)
    have h2_adj : ∃ x ∈ Q.toFinset, ∃ y ∈ P₂, adjacent x y := by
      obtain ⟨u, hu, v, hv, huv⟩ := hC_adj P₂_orig hP₂_parts hP₂_ne
      exact ⟨move g0 o0 u, hC_eq ▸ Finset.mem_image_of_mem _ hu,
        move g0 o0 v, Finset.mem_image_of_mem _ hv, move_adjacent g0 o0 huv⟩
    have h3_adj : ∃ x ∈ Q.toFinset, ∃ y ∈ P₃, adjacent x y := by
      obtain ⟨u, hu, v, hv, huv⟩ := hC_adj P₃_orig hP₃_parts hP₃_neC
      exact ⟨move g0 o0 u, hC_eq ▸ Finset.mem_image_of_mem _ hu,
        move g0 o0 v, Finset.mem_image_of_mem _ hv, move_adjacent g0 o0 huv⟩
    obtain ⟨gm, T₂, T₃, t2, t3, hgm_aut, hT_cases, ht2_reps, ht3_list, hle23, hdisj23,
      hT2_box, hT3_box, ht2_mem, ht3_mem, ht2_len, ht3_len, ht2_sorted, ht3_sorted⟩ :=
      exists_aut_min Q hQ_mem P₂ P₃ h2_cong h2_disj h2_adj h3_cong h3_disj h3_adj h23_disj
    let boardStar := board₀.image (move gm.1 gm.2)
    have hboard_cong : congruent board boardStar :=
      motion_trans ((congruent_iff board board₀).mpr ⟨g0, o0, rfl⟩)
        ((congruent_iff board₀ boardStar).mpr ⟨gm.1, gm.2, rfl⟩)
    have hboardStar_eq : boardStar = Q.toFinset ∪ T₂ ∪ T₃ := by
      have hb0 : board₀ = Q.toFinset ∪ P₂ ∪ P₃ := by
        dsimp [board₀]
        rw [← hparts_cov, hparts_eq3]
        ext z
        simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_union, id_eq, P₂, P₃]
        constructor
        · rintro ⟨w, ⟨R, rfl | rfl | rfl, hw⟩, rfl⟩
          · left; left; rw [hC_eq]; exact Finset.mem_image_of_mem _ hw
          · left; right; exact ⟨w, hw, rfl⟩
          · right; exact ⟨w, hw, rfl⟩
        · rintro ((hz | hz) | hz)
          · rw [hC_eq] at hz
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
            exact ⟨w, ⟨C, Or.inl rfl, hw⟩, rfl⟩
          · obtain ⟨w, hw, rfl⟩ := hz
            exact ⟨w, ⟨P₂_orig, Or.inr (Or.inl rfl), hw⟩, rfl⟩
          · obtain ⟨w, hw, rfl⟩ := hz
            exact ⟨w, ⟨P₃_orig, Or.inr (Or.inr rfl), hw⟩, rfl⟩
      have hfix := autMoves_fixes hQ_mem hgm_aut
      dsimp [boardStar]
      rw [hb0, Finset.image_union, Finset.image_union, hfix]
      rcases hT_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · ext z; simp only [Finset.mem_union]; tauto
    have hboardStar_box : ∀ p ∈ boardStar, inBox p := by
      intro p hp
      rw [hboardStar_eq] at hp
      rcases Finset.mem_union.mp hp with hp1 | hp3
      · rcases Finset.mem_union.mp hp1 with hpQ | hp2
        · exact pents_inBox hQ_mem p (List.mem_toFinset.mp hpQ)
        · exact hT2_box p hp2
      · exact hT3_box p hp3
    let qEnc := encSorted Q
    have hqEnc_len : qEnc.length ≤ 5 := by
      have h5 : (pents.all fun P => P.length == 5) = true := by decide +kernel
      exact le_trans encSorted_length_le (le_of_eq (eq_of_beq (List.all_eq_true.mp h5 Q hQ_mem)))
    let t23 := mergeFuel 10 t2 t3
    obtain ⟨ht23_sorted, ht23_len, ht23_mem⟩ :=
      mergeFuel_spec 10 t2 t3 ht2_sorted ht3_sorted (by omega)
    let boardList := mergeFuel 16 qEnc t23
    obtain ⟨hbList_sorted, _, hbList_mem⟩ :=
      mergeFuel_spec 16 qEnc t23 (encSorted_sorted Q) ht23_sorted (by have hlen1 : t23.length ≤ t2.length + t3.length := ht23_len; omega)
    have hboardList_iff : ∀ x, x ∈ boardList ↔ ∃ p ∈ boardStar, encCell p = x := by
      intro x
      rw [hbList_mem, mem_encSorted, ht23_mem, ht2_mem, ht3_mem, hboardStar_eq]
      simp only [Finset.mem_union, List.mem_toFinset]
      constructor
      · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
        · exact ⟨p, Or.inl (Or.inl hp), rfl⟩
        · exact ⟨p, Or.inl (Or.inr hp), rfl⟩
        · exact ⟨p, Or.inr hp, rfl⟩
      · rintro ⟨p, (hp | hp) | hp, rfl⟩
        · exact Or.inl ⟨p, hp, rfl⟩
        · exact Or.inr (Or.inl ⟨p, hp, rfl⟩)
        · exact Or.inr (Or.inr ⟨p, hp, rfl⟩)
    have hcheck_a := checkPent4_all ⟨a.val, ha_lt11⟩
    have hcp : countPents4 boardList (pentOris4.drop (a.val + 1)) 0 = true :=
      checkPairs4_spec qEnc (pentOris4.drop (a.val + 1)) (c2List Q) (c2Reps Q) hcheck_a
        t2 ht2_reps t3 ht3_list hle23 hdisj23
    have hcount := countPents4_spec boardList (pentOris4.drop (a.val + 1)) 0 hcp
    simp only [zero_add] at hcount
    have hcan_pent : ∀ b ∈ A.erase a,
        canTile4 3 ((relOrients (nthShape b.val pents)).map toOri4) boardList = true := by
      intro b hb
      obtain ⟨b_ne, hb_A⟩ := Finset.mem_erase.mp hb
      obtain ⟨t_b, ht_b_f5, hgb⟩ := Finset.mem_image.mp hb_A
      have hb_mem := nthShape_mem b.val pents (by rw [pents_length_eq]; exact b.isLt)
      have htb_cong : congruent (nthShape b.val pents).toFinset t_b := by
        have h := Classical.choose_spec (hmap5 t_b ht_b_f5)
        have hg : g5 t_b = Classical.choose (hmap5 t_b ht_b_f5) := dif_pos ht_b_f5
        rwa [← hg, hgb] at h
      have htb_tiles : tiles (nthShape b.val pents).toFinset boardStar :=
        tiles_of_congruent_right hboard_cong
          (tiles_of_congruent_left htb_cong (hfact t_b (Finset.mem_filter.mp ht_b_f5).1).2)
      obtain ⟨pb, hpb_ne, hpb_cov, hpb_cong, hpb_disj⟩ := htb_tiles
      have hpb_card : pb.card = 3 := by
        have h1 : (∑ p ∈ pb, p.card) = pb.card * 5 := calc
          _ = ∑ _p ∈ pb, 5 := Finset.sum_congr rfl fun p hp => by
            rw [← motion_card (hpb_cong p hp), motion_card htb_cong, (Finset.mem_filter.mp ht_b_f5).2]
          _ = pb.card * 5 := by simp
        have hcb : (pb.biUnion id).card = ∑ p ∈ pb, p.card :=
          Finset.card_biUnion (fun i hi j hj ne => hpb_disj i hi j hj ne)
        have hbc15 : boardStar.card = 15 := by rw [← motion_card hboard_cong, hboard_card]
        rw [hpb_cov, hbc15] at hcb
        omega
      have haux := canTileAux_of_tiles (pents_nonempty hb_mem) (pents_inBox hb_mem) 3 boardStar boardList
        hboardStar_box hbList_sorted hboardList_iff ⟨pb, hpb_card, hpb_cov, hpb_cong, hpb_disj⟩
      have horis_mem : relOrients (nthShape b.val pents) ∈ pentOrisList :=
        List.mem_map.mpr ⟨nthShape b.val pents, hb_mem, rfl⟩
      exact canTileAux_imp_canTile4 _ (pentOris_shape _ horis_mem) 3 boardList hbList_sorted haux
    let dropList := pentOris4.drop (a.val + 1)
    have hdrop_len : dropList.length = 12 - (a.val + 1) := by
      simp [dropList, pentOris4, pentOrisList, pents_length_eq]
    have h_ab_lt : ∀ b ∈ A.erase a, a.val + 1 ≤ b.val := by
      intro b hb
      have hle : a ≤ b := Finset.min'_le A b (Finset.mem_erase.mp hb).2
      have hne : b ≠ a := (Finset.mem_erase.mp hb).1
      exact Fin.lt_def.mp (lt_of_le_of_ne hle hne.symm)
    let idxFn : Fin 12 → Fin dropList.length := fun b =>
      ⟨b.val - (a.val + 1), by rw [hdrop_len]; have := b.isLt; omega⟩
    let S_idx : Finset (Fin dropList.length) := (A.erase a).image idxFn
    have hS_idx_inj : Set.InjOn idxFn (A.erase a) := by
      intro b₁ hb₁ b₂ hb₂ heq
      have h1 := h_ab_lt b₁ hb₁
      have h2 := h_ab_lt b₂ hb₂
      have hv := congrArg Fin.val heq
      dsimp [idxFn] at hv
      exact Fin.ext (by omega)
    have hS_idx_card : S_idx.card = (A.erase a).card :=
      Finset.card_image_of_injOn hS_idx_inj
    have hdrop_get : ∀ (k : ℕ) (hk : k < dropList.length),
        dropList[k]'hk = (relOrients (nthShape (a.val + 1 + k) pents)).map toOri4 := by
      intro k hk
      have hsum : a.val + 1 + k < pents.length := by rw [pents_length_eq]; omega
      have h1 : dropList[k]'hk = (pentOris4.drop (a.val + 1))[k]'hk := rfl
      rw [h1, List.getElem_drop]
      simp only [pentOris4, pentOrisList, List.getElem_map]
      congr 2
      have hnth : ∀ (m : ℕ) (xs : List (List Cell)) (hm : m < xs.length),
          xs[m]'hm = nthShape m xs := by
        intro m
        induction m with
        | zero => intro xs hm; cases xs with | nil => simp at hm | cons x xs => rfl
        | succ m ih => intro xs hm; cases xs with | nil => simp at hm | cons x xs => exact ih xs (Nat.lt_of_succ_lt_succ hm)
      exact hnth (a.val + 1 + k) pents hsum
    have hS_idx_all : ∀ i ∈ S_idx, canTile4 3 (dropList[i.val]'i.isLt) boardList = true := by
      intro i hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi
      have h1 := h_ab_lt b hb
      rw [hdrop_get]
      dsimp [idxFn]
      have hadd : a.val + 1 + (b.val - (a.val + 1)) = b.val := by omega
      rw [hadd]
      exact hcan_pent b hb
    have hpHits_ge : (A.erase a).card ≤ (dropList.filter (fun oris => canTile4 3 oris boardList)).length := by
      rw [← hS_idx_card]
      exact card_finset_le_length_filter dropList (fun oris => canTile4 3 oris boardList) S_idx hS_idx_all
    have hpHits_pos : (dropList.filter (fun oris => canTile4 3 oris boardList)).length ≠ 0 := by
      have : 1 ≤ (A.erase a).card := by rw [Finset.card_erase_of_mem ha_mem]; omega
      omega
    have htHits_bound : f3.card ≤
        (if canTile2 5 tri0Lit2 boardList then 1 else 0) +
        (if canTile2 5 tri1Lit2 boardList then 1 else 0) := by
      have hmap : ∀ t ∈ f3, ∃ i : Fin 2, congruent (nthShape i.val tris).toFinset t := by
        intro t ht
        have ht_f := (Finset.mem_filter.mp ht).1
        have htc := (Finset.mem_filter.mp ht).2
        obtain ⟨C, hC, hcong⟩ := classify_triomino t (hfact t ht_f).1.1 htc
        obtain ⟨n, hn, rfl⟩ := (mem_iff_nthShape tris C).mp hC
        exact ⟨⟨n, tris_length_eq ▸ hn⟩, hcong⟩
      let g3 : Shape → Fin 2 := fun t => if h : t ∈ f3 then Classical.choose (hmap t h) else 0
      have hinj : Set.InjOn g3 f3 := by
        intro t₁ ht₁ t₂ ht₂ heq
        have hc₁ := Classical.choose_spec (hmap t₁ ht₁)
        have hc₂ := Classical.choose_spec (hmap t₂ ht₂)
        have hg₁ : g3 t₁ = Classical.choose (hmap t₁ ht₁) := dif_pos ht₁
        have hg₂ : g3 t₂ = Classical.choose (hmap t₂ ht₂) := dif_pos ht₂
        rw [hg₁, hg₂] at heq
        rw [heq] at hc₁
        exact hnoncong t₁ (Finset.mem_filter.mp ht₁).1 t₂ (Finset.mem_filter.mp ht₂).1
          (motion_trans (motion_symm hc₁) hc₂)
      let B : Finset (Fin 2) := f3.image g3
      have hB_card : B.card = f3.card := Finset.card_image_of_injOn hinj
      have hcan_tri : ∀ i ∈ B, canTileAux 5 (relOrients (nthShape i.val tris)) boardList = true := by
        intro i hi
        obtain ⟨t_i, ht_i_f3, hgi⟩ := Finset.mem_image.mp hi
        have hi_mem := nthShape_mem i.val tris (by rw [tris_length_eq]; exact i.isLt)
        have hti_cong : congruent (nthShape i.val tris).toFinset t_i := by
          have h := Classical.choose_spec (hmap t_i ht_i_f3)
          have hg : g3 t_i = Classical.choose (hmap t_i ht_i_f3) := dif_pos ht_i_f3
          rwa [← hg, hgi] at h
        have hti_tiles : tiles (nthShape i.val tris).toFinset boardStar :=
          tiles_of_congruent_right hboard_cong
            (tiles_of_congruent_left hti_cong (hfact t_i (Finset.mem_filter.mp ht_i_f3).1).2)
        obtain ⟨pt, hpt_ne, hpt_cov, hpt_cong, hpt_disj⟩ := hti_tiles
        have hpt_card : pt.card = 5 := by
          have h1 : (∑ p ∈ pt, p.card) = pt.card * 3 := calc
            _ = ∑ _p ∈ pt, 3 := Finset.sum_congr rfl fun p hp => by
              rw [← motion_card (hpt_cong p hp), motion_card hti_cong, (Finset.mem_filter.mp ht_i_f3).2]
            _ = pt.card * 3 := by simp
          have hcb : (pt.biUnion id).card = ∑ p ∈ pt, p.card :=
            Finset.card_biUnion (fun i hi j hj ne => hpt_disj i hi j hj ne)
          have hbc15 : boardStar.card = 15 := by rw [← motion_card hboard_cong, hboard_card]
          rw [hpt_cov, hbc15] at hcb
          omega
        exact canTileAux_of_tiles (tris_nonempty hi_mem) (tris_inBox hi_mem) 5 boardStar boardList
          hboardStar_box hbList_sorted hboardList_iff ⟨pt, hpt_card, hpt_cov, hpt_cong, hpt_disj⟩
      have hB_le : B.card ≤ (if 0 ∈ B then 1 else 0) + (if 1 ∈ B then 1 else 0) := by
        have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i => by fin_cases i <;> simp
        have hsub : B ⊆ {0, 1} := fun i _ => by
          rcases hfin2 i with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        by_cases h0 : (0 : Fin 2) ∈ B <;> by_cases h1 : (1 : Fin 2) ∈ B
        · have hle := Finset.card_le_card hsub
          have hc2 : ({0, 1} : Finset (Fin 2)).card ≤ 2 := by
            exact le_trans (Finset.card_insert_le _ _) (by simp)
          rw [if_pos h0, if_pos h1]
          omega
        · have hsub0 : B ⊆ {0} := fun i hi => by
            rcases hfin2 i with rfl | rfl
            · exact Finset.mem_singleton_self 0
            · exact absurd hi h1
          have hle := Finset.card_le_card hsub0
          rw [Finset.card_singleton] at hle
          rw [if_pos h0, if_neg h1]
          omega
        · have hsub1 : B ⊆ {1} := fun i hi => by
            rcases hfin2 i with rfl | rfl
            · exact absurd hi h0
            · exact Finset.mem_singleton_self 1
          have hle := Finset.card_le_card hsub1
          rw [Finset.card_singleton] at hle
          rw [if_neg h0, if_pos h1]
          omega
        · have hsubE : B = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
            rcases hfin2 i with rfl | rfl
            · exact h0 hi
            · exact h1 hi
          rw [hsubE, Finset.card_empty]
          exact Nat.zero_le _
      have h0_imp : (0 : Fin 2) ∈ B → canTile2 5 tri0Lit2 boardList = true := by
        intro h0m
        rw [← tri0Lit2_eq]
        exact canTileAux_imp_canTile2 _ tri0_shape 5 boardList hbList_sorted (hcan_tri 0 h0m)
      have h1_imp : (1 : Fin 2) ∈ B → canTile2 5 tri1Lit2 boardList = true := by
        intro h1m
        rw [← tri1Lit2_eq]
        exact canTileAux_imp_canTile2 _ tri1_shape 5 boardList hbList_sorted (hcan_tri 1 h1m)
      rw [← hB_card]
      calc B.card
          ≤ (if (0 : Fin 2) ∈ B then 1 else 0) + (if (1 : Fin 2) ∈ B then 1 else 0) := hB_le
        _ ≤ (if canTile2 5 tri0Lit2 boardList then 1 else 0) +
            (if canTile2 5 tri1Lit2 boardList then 1 else 0) := by
          apply Nat.add_le_add
          · by_cases h0 : (0 : Fin 2) ∈ B
            · rw [if_pos h0, if_pos (h0_imp h0)]
            · rw [if_neg h0]; exact Nat.zero_le _
          · by_cases h1 : (1 : Fin 2) ∈ B
            · rw [if_pos h1, if_pos (h1_imp h1)]
            · rw [if_neg h1]; exact Nat.zero_le _
    rw [if_neg hpHits_pos] at hcount
    change (dropList.filter (fun oris => canTile4 3 oris boardList)).length +
        ((if canTile2 5 tri0Lit2 boardList then 1 else 0) +
         (if canTile2 5 tri1Lit2 boardList then 1 else 0)) ≤ 2 at hcount
    have hA_erase : (A.erase a).card + 1 = A.card := Finset.card_erase_add_one ha_mem
    have h_f5 : f5.card = A.card := hA_card.symm
    omega
