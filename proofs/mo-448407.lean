import OMAStatements.S_mo_448407

open OMA.S_mo_448407

namespace Crossings

theorem orient_swap (a b c : Pt) : orient b a c = -orient a b c := by unfold orient; ring
theorem orient_cyc (a b c : Pt) : orient b c a = orient a b c := by unfold orient; ring
theorem orient_mix (a b c d : Pt) (t : ℝ) :
    orient a b (mix c d t)=(1-t)*orient a b c+t*orient a b d := by unfold orient mix; ring
theorem inside_line {z a b : Pt} (h : inside z a b) : orient a b z=0 := by
  obtain ⟨t,_,_,rfl⟩ := h
  unfold orient mix
  ring

theorem straddle {u v t : ℝ} (ht : 0<t) (ht' : t<1) (hu : u≠0) (h : (1-t)*u+t*v=0) :
    u*v<0 := by
  rcases lt_or_gt_of_ne hu with hn | hp
  · have neg := mul_neg_of_pos_of_neg (sub_pos.mpr ht') hn
    have pos : 0<t*v := by linarith
    exact mul_neg_of_neg_of_pos hn ((mul_pos_iff_of_pos_left ht).mp pos)
  · have pos := mul_pos (sub_pos.mpr ht') hp
    have neg : t*v<0 := by linarith
    exact mul_neg_of_pos_of_neg hp (lt_of_not_ge (fun hv => (not_lt_of_ge (mul_nonneg ht.le hv)) neg))

theorem fraction {u v : ℝ} (h : u*v<0) : 0<u/(u-v) ∧ u/(u-v)<1 := by
  rcases mul_neg_iff.mp h with ⟨hp,hn⟩ | ⟨hn,hp⟩
  · have d : 0<u-v := by linarith
    exact ⟨div_pos hp d,(div_lt_one d).mpr (by linarith)⟩
  · have d : u-v<0 := by linarith
    exact ⟨div_pos_of_neg_of_neg hn d,(div_lt_one_of_neg d).mpr (by linarith)⟩

theorem pair_iff (a b c d : Pt) (hc : orient a b c≠0) (ha : orient c d a≠0) :
    (∃ z, inside z a b ∧ inside z c d) ↔
      orient a b c*orient a b d<0 ∧ orient c d a*orient c d b<0 := by
  constructor
  · rintro ⟨z,hab,hcd⟩
    have l := inside_line hab
    have l' := inside_line hcd
    obtain ⟨u,hu,hu',ez⟩ := hab
    obtain ⟨v,hv,hv',ez'⟩ := hcd
    rw [ez',orient_mix] at l
    rw [ez,orient_mix] at l'
    exact ⟨straddle hv hv' hc l,straddle hu hu' ha l'⟩
  · rintro ⟨s,t⟩
    let u := orient c d a/(orient c d a-orient c d b)
    let v := orient a b c/(orient a b c-orient a b d)
    have eu := fraction t
    have ev := fraction s
    refine ⟨mix a b u,⟨u,eu.1,eu.2,rfl⟩,v,ev.1,ev.2,?_⟩
    have nonzero {x y : ℝ} (h : x*y<0) : x-y≠0 := by
      intro he
      have eq : x=y := by linarith
      rw [eq] at h
      nlinarith [sq_nonneg y]
    ext <;> dsimp [mix,u,v] <;> field_simp [nonzero s,nonzero t] <;> unfold orient <;> ring

theorem inside_symm {z a b : Pt} (h : inside z a b) : inside z b a := by
  obtain ⟨t,ht,ht',rfl⟩ := h
  refine ⟨1-t,by linarith,by linarith,?_⟩
  ext <;> simp [mix] <;> ring

theorem distinct_edges {z a b c : Pt} (h : orient a b c≠0)
    (hab : inside z a b) (hac : inside z a c) : False := by
  obtain ⟨t,ht,_,rfl⟩ := hac
  have e := inside_line hab
  rw [orient_mix,show orient a b a=0 by simp [orient],mul_zero,zero_add] at e
  exact (mul_ne_zero ht.ne' h) e

theorem unique_cross {p q a b c d : Pt} (h : orient c d a≠0)
    (hp : inside p a b ∧ inside p c d) (hq : inside q a b ∧ inside q c d) : p=q := by
  obtain ⟨⟨u,hu,hu',ep⟩,pc⟩ := hp
  obtain ⟨⟨v,hv,hv',eq⟩,qc⟩ := hq
  have lp := inside_line pc
  have lq := inside_line qc
  rw [ep,orient_mix] at lp
  rw [eq,orient_mix] at lq
  have e : (u-v)*(orient c d a-orient c d b)=0 := by linarith only [lp,lq]
  rcases mul_eq_zero.mp e with z | z
  · rw [ep,eq,sub_eq_zero.mp z]
  · rw [← sub_eq_zero.mp z] at lp
    exact (h (by linarith only [lp])).elim

noncomputable def side (a b c : Pt) : Bool := decide (0 < orient a b c)

noncomputable def meet (a b c d : Pt) : Bool :=
  @decide (∃ z, inside z a b ∧ inside z c d) (Classical.propDecidable _)

theorem side_ne {u v : ℝ} (hu : u≠0) (hv : v≠0) :
    (decide (0<u) != decide (0<v)) = decide (u*v<0) := by
  rcases lt_or_gt_of_ne hu with h | h <;> rcases lt_or_gt_of_ne hv with g | g <;>
    simp [mul_neg_iff,h,g,h.not_gt,g.not_gt]

theorem meet_sign (a b c d : Pt) (hc : orient a b c≠0) (hd : orient a b d≠0)
    (ha : orient c d a≠0) (hb : orient c d b≠0) :
    meet a b c d = ((side a b c != side a b d) && (side c d a != side c d b)) := by
  unfold meet side
  rw [side_ne hc hd,side_ne ha hb]
  apply Bool.eq_iff_iff.mpr
  simpa using pair_iff a b c d hc ha

theorem side_cyc (a b c : Pt) : side b c a=side a b c := by simp [side,orient_cyc a b c]
theorem side_reversed (a b c : Pt) (h : orient a b c≠0) : side a c b= !side a b c := by
  have neg : orient a c b = -orient a b c := by unfold orient; ring
  unfold side
  rw [neg]
  rcases lt_or_gt_of_ne h with e | e <;> simp [e,e.not_gt]

def quadBit (a b c d : Bool) : Bool := !(a ^^ b ^^ c ^^ d)

theorem quad_formula (a b c d : Bool) :
    (((a != b) && (c != d)) ^^ ((a == c) && (b == d)) ^^ ((b != c) && (a != d))) =
    quadBit a b c d := by decide +revert

theorem quad_parity (a b c d : Pt) (h₁ : orient a b c≠0) (h₂ : orient a b d≠0)
    (h₃ : orient a c d≠0) (h₄ : orient b c d≠0) :
    (meet a b c d ^^ meet a c b d ^^ meet a d b c) =
      quadBit (side a b c) (side a b d) (side a c d) (side b c d) := by
  have cs : ∀ u v w : Pt, orient u v w≠0 → orient u w v≠0 := by
    intro u v w g
    have eq : orient u w v = -orient u v w := by unfold orient; ring
    rwa [eq,neg_ne_zero]
  have cy : ∀ u v w : Pt, orient u v w≠0 → orient v w u≠0 := by
    intro u v w g; rwa [orient_cyc]
  rw [meet_sign a b c d h₁ h₂ (cy _ _ _ h₃) (cy _ _ _ h₄),
    meet_sign a c b d (cs _ _ _ h₁) h₃ (cy _ _ _ h₂) (cs _ _ _ h₄),
    meet_sign a d b c (cs _ _ _ h₂) (cs _ _ _ h₃) (cy _ _ _ h₁) h₄]
  rw [side_cyc a c d, side_cyc b c d,side_cyc a b d,side_cyc a b c,
    side_reversed a b c h₁,side_reversed b c d h₄,side_reversed a b d h₂,side_reversed a c d h₃]
  generalize side a b c=x, side a b d=y, side a c d=z, side b c d=w
  cases x <;> cases y <;> cases z <;> cases w <;> rfl

theorem quad_not_two (a b c d : Pt) (h₁ : orient a b c≠0) (h₂ : orient a b d≠0)
    (h₃ : orient a c d≠0) (h₄ : orient b c d≠0) :
    (meet a b c d).toNat + (meet a c b d).toNat + (meet a d b c).toNat ≠ 2 := by
  have cs : ∀ u v w : Pt, orient u v w≠0 → orient u w v≠0 := by
    intro u v w g
    have eq : orient u w v = -orient u v w := by unfold orient; ring
    rwa [eq,neg_ne_zero]
  have cy : ∀ u v w : Pt, orient u v w≠0 → orient v w u≠0 := by
    intro u v w g; rwa [orient_cyc]
  rw [meet_sign a b c d h₁ h₂ (cy _ _ _ h₃) (cy _ _ _ h₄),
    meet_sign a c b d (cs _ _ _ h₁) h₃ (cy _ _ _ h₂) (cs _ _ _ h₄),
    meet_sign a d b c (cs _ _ _ h₂) (cs _ _ _ h₃) (cy _ _ _ h₁) h₄]
  rw [side_cyc a c d, side_cyc b c d,side_cyc a b d,side_cyc a b c,
    side_reversed a b c h₁,side_reversed b c d h₄,side_reversed a b d h₂,side_reversed a c d h₃]
  generalize side a b c=x, side a b d=y, side a c d=z, side b c d=w
  cases x <;> cases y <;> cases z <;> cases w <;> decide

abbrev Edge := ℕ × ℕ

def edges : List ℕ → List Edge
  | [] => []
  | i::is => is.map (fun j => (i,j)) ++ edges is

def disjointE (e f : Edge) : Bool :=
  e.1 != f.1 && e.1 != f.2 && e.2 != f.1 && e.2 != f.2

def matchings : List Edge → List (List Edge)
  | [] => [[]]
  | e::es =>
    let rest := matchings es
    rest ++ ((rest.filter (fun m => m.all (disjointE e))).map (e::·))

theorem matching_mem (es : List Edge) (take : Edge → Bool)
    (good : (es.filter take).Pairwise (fun a b => disjointE a b = true)) :
    es.filter take ∈ matchings es := by
  induction es with
  | nil => simp [matchings]
  | cons e es ih =>
    cases he : take e with
    | false =>
      apply List.mem_append_left
      simpa [he] using ih (by simpa [he] using good)
    | true =>
      simp only [List.filter_cons,he,if_true] at good ⊢
      obtain ⟨hg,tail⟩ := List.pairwise_cons.mp good
      exact List.mem_append_right _ (List.mem_map.mpr
        ⟨_,List.mem_filter.mpr ⟨ih tail,List.all_eq_true.mpr hg⟩,rfl⟩)

def quadAt (onEdge : ℕ → ℕ → Bool) (a b c d : ℕ) : Bool :=
  (onEdge a b && onEdge c d) ^^ (onEdge a c && onEdge b d) ^^ (onEdge a d && onEdge b c)

def fiveAt (four : ℕ → ℕ → ℕ → ℕ → Bool) (a b c d e : ℕ) : Bool :=
  four a b c d ^^ four a b c e ^^ four a b d e ^^ four a c d e ^^ four b c d e

def fiveList (r : ℕ → ℕ → Bool) : List ℕ → Bool
  | [a,b,c,d,e] => fiveAt (quadAt r) a b c d e
  | _ => false

def hits (n : ℕ) (m : List Edge) : ℕ :=
  ((List.range n).sublistsLen 5).countP (fiveList (fun i j => m.contains (i,j)))

def allowedHits (n : ℕ) (m : List Edge) : Bool :=
  match n with
  | 5 => decide (2 ≤ m.length → hits 5 m=1)
  | 6 => decide (2 ≤ m.length → hits 6 m=2 ∨ hits 6 m=6)
  | 7 => decide (hits 7 m ≤ 9)
  | 4 => decide (2 ≤ m.length → quadAt (fun i j => m.contains (i,j)) 0 1 2 3 = true)
  | _ => true

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem match_cert (n : ℕ) (hn : 4≤n ∧ n≤7) (m : List Edge)
    (hm : m ∈ matchings (edges (List.range n))) : allowedHits n m=true := by
  have h : (matchings (edges (List.range n))).all (allowedHits n) = true := by
    obtain ⟨lo,hi⟩ := hn
    interval_cases n <;> decide
  exact List.all_eq_true.mp h _ hm

abbrev Place := ℕ → Pt
def Good (p : Place) (n : ℕ) : Prop :=
  ∀ i j k, i<n → j<n → k<n → i≠j → i≠k → j≠k → orient (p i) (p j) (p k)≠0

noncomputable def atLoc (p : Place) (z : Pt) (e : Edge) : Bool :=
  @decide (inside z (p e.1) (p e.2)) (Classical.propDecidable _)

noncomputable def matching (p : Place) (n : ℕ) (z : Pt) : List Edge :=
  (edges (List.range n)).filter (atLoc p z)

theorem edges_spec {xs : List ℕ} (hs : xs.Pairwise (· < ·)) (i j : ℕ) :
    (i,j) ∈ edges xs ↔ i∈xs ∧ j∈xs ∧ i<j := by
  induction xs with
  | nil => simp [edges]
  | cons a xs ih =>
    obtain ⟨lt,tail⟩ := List.pairwise_cons.mp hs
    simp only [edges,List.mem_append,List.mem_map,Prod.mk.injEq,List.mem_cons,ih tail]
    constructor
    · rintro (⟨b,hb,rfl,rfl⟩ | ⟨hi,hj,hij⟩)
      · exact ⟨Or.inl rfl,Or.inr hb,lt _ hb⟩
      · exact ⟨Or.inr hi,Or.inr hj,hij⟩
    · rintro ⟨ha,hb,hij⟩
      rcases ha with rfl | hi <;> rcases hb with rfl | hj
      · omega
      · exact Or.inl ⟨_,hj,rfl,rfl⟩
      · have := lt _ hi; omega
      · exact Or.inr ⟨hi,hj,hij⟩

theorem edges_nodup {xs : List ℕ} (hs : xs.Pairwise (· < ·)) : (edges xs).Nodup := by
  induction xs with
  | nil => simp [edges]
  | cons a xs ih =>
    obtain ⟨lt,tail⟩ := List.pairwise_cons.mp hs
    rw [edges,List.nodup_append']
    refine ⟨?_,ih tail,?_⟩
    · exact List.Nodup.map (f := fun j => (a,j)) (fun _ _ h => (Prod.mk.inj h).2) (tail.imp (fun h => Nat.ne_of_lt h))
    · intro e he he'
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
      have ha := ((edges_spec tail a j).mp he').1
      exact (Nat.lt_irrefl a) (lt a ha)

theorem match_spec {p : Place} {n i j : ℕ} {z : Pt} :
    (i,j) ∈ matching p n z ↔ i<n ∧ j<n ∧ i<j ∧ inside z (p i) (p j) := by
  simp [matching,edges_spec List.pairwise_lt_range,atLoc,and_assoc]

theorem match_is_matching (p : Place) (n : ℕ) (z : Pt) (g : Good p n) :
    matching p n z ∈ matchings (edges (List.range n)) := by
  apply matching_mem
  have nd : (matching p n z).Nodup := (edges_nodup List.pairwise_lt_range).filter _
  apply nd.imp_of_mem
  intro e f he hf hne
  rcases e with ⟨a,b⟩
  rcases f with ⟨c,d⟩
  obtain ⟨ha,hb,hab,x⟩ := match_spec.mp he
  obtain ⟨hc,hd,hcd,y⟩ := match_spec.mp hf
  have no {i j k : ℕ} (hi : i<n) (hj : j<n) (hk : k<n) (hij : i≠j)
      (hik : i≠k) (hjk : j≠k) (u : inside z (p i) (p j)) (v : inside z (p i) (p k)) : False :=
    distinct_edges (g i j k hi hj hk hij hik hjk) u v
  have ac : a≠c := by
    rintro rfl
    exact no ha hb hd (by omega) (by omega) (fun e => hne (by simp [e])) x y
  have ad : a≠d := by
    rintro rfl
    exact no ha hb hc (by omega) (by omega) (by omega) x (inside_symm y)
  have bc : b≠c := by
    rintro rfl
    exact no hb ha hd (by omega) (by omega) (by omega) (inside_symm x) y
  have bd : b≠d := by
    rintro rfl
    exact no hb ha hc (by omega) (by omega) ac (inside_symm x) (inside_symm y)
  simpa [disjointE] using And.intro (And.intro (And.intro ac ad) bc) bd

noncomputable def geomQuad (p : Place) (a b c d : ℕ) :=
  meet (p a) (p b) (p c) (p d) ^^ meet (p a) (p c) (p b) (p d) ^^ meet (p a) (p d) (p b) (p c)

theorem five_bits (a b c d e f g h i j : Bool) :
    (quadBit a b d g ^^ quadBit a c e h ^^ quadBit b c f i ^^
    quadBit d e f j ^^ quadBit g h i j) = true := by decide +revert

theorem five_parity (p : Place) (n : ℕ) (g : Good p n) (a b c d e : ℕ)
    (hab : a<b) (hbc : b<c) (hcd : c<d) (hde : d<e) (hen : e<n) :
    fiveAt (geomQuad p) a b c d e = true := by
  have q (i j k l : ℕ) (h : i<j) (h' : j<k) (h'' : k<l) (hl : l<n) :
      geomQuad p i j k l = quadBit (side (p i) (p j) (p k)) (side (p i) (p j) (p l))
        (side (p i) (p k) (p l)) (side (p j) (p k) (p l)) := by
    apply quad_parity <;> apply g <;> omega
  unfold fiveAt
  rw [q a b c d hab hbc hcd (by omega),q a b c e hab hbc (by omega) hen,
    q a b d e hab (by omega) hde hen,q a c d e (by omega) hcd hde hen,q b c d e hbc hcd hde hen]
  apply five_bits

def hasEdge (m : List Edge) (i j : ℕ) : Bool := m.contains (i,j)

theorem has_match (p : Place) (n : ℕ) (z : Pt) (i j : ℕ) (h : i<j) (hj : j<n) :
    hasEdge (matching p n z) i j = true ↔ inside z (p i) (p j) := by
  simp [hasEdge,match_spec,h,hj,show i<n by omega]

structure Patch (p : Place) (n : ℕ) (u v : Pt) : Prop where
  good : Good p n
  diff : u≠v
  cover : ∀ a b c d, a<n → b<n → c<n → d<n → a<b → c<d →
    a≠c → a≠d → b≠c → b≠d → ∀ z, inside z (p a) (p b) → inside z (p c) (p d) → z=u ∨ z=v

def pairFlag (m : List Edge) (a b c d : ℕ) := hasEdge m a b && hasEdge m c d

theorem split_meet {p n u v} (h : Patch p n u v) (a b c d : ℕ)
    (hab : a<b) (hcd : c<d) (hb : b<n) (hd : d<n)
    (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) :
    let x := pairFlag (matching p n u) a b c d
    let y := pairFlag (matching p n v) a b c d
    meet (p a) (p b) (p c) (p d) = (x ^^ y) ∧ ¬(x=true ∧ y=true) := by
  dsimp only
  have flag (z : Pt) : pairFlag (matching p n z) a b c d = true ↔
      inside z (p a) (p b) ∧ inside z (p c) (p d) := by
    simp [pairFlag,has_match p n z a b hab hb,has_match p n z c d hcd hd]
  have iff' : meet (p a) (p b) (p c) (p d) = true ↔
      pairFlag (matching p n u) a b c d=true ∨ pairFlag (matching p n v) a b c d=true := by
    simp only [meet,decide_eq_true_eq,flag]
    constructor
    · rintro ⟨z,e,f⟩
      rcases h.cover a b c d (by omega) hb (by omega) hd hab hcd hac had hbc hbd z e f with rfl | rfl
      · exact Or.inl ⟨e,f⟩
      · exact Or.inr ⟨e,f⟩
    · rintro (e | e)
      · exact ⟨u,e⟩
      · exact ⟨v,e⟩
  have ex : ¬(pairFlag (matching p n u) a b c d=true ∧ pairFlag (matching p n v) a b c d=true) := by
    rintro ⟨x,y⟩
    exact h.diff (unique_cross (h.good c d a (by omega) hd (by omega) (by omega) hac.symm had.symm)
      ((flag u).mp x) ((flag v).mp y))
  refine ⟨?_,ex⟩
  apply Bool.eq_iff_iff.mpr
  rw [iff']
  cases hx : pairFlag (matching p n u) a b c d <;> cases hy : pairFlag (matching p n v) a b c d <;> simp [hx,hy] at ex ⊢

theorem split_quad {p n u v} (h : Patch p n u v) (a b c d : ℕ)
    (hab : a<b) (hbc : b<c) (hcd : c<d) (hd : d<n) :
    geomQuad p a b c d = (quadAt (hasEdge (matching p n u)) a b c d ^^
      quadAt (hasEdge (matching p n v)) a b c d) := by
  unfold geomQuad
  rw [(split_meet h a b c d hab hcd (by omega) hd (by omega) (by omega) (by omega) (by omega)).1,
    (split_meet h a c b d (by omega) (by omega) (by omega) hd (by omega) (by omega) (by omega) (by omega)).1,
    (split_meet h a d b c (by omega) hbc hd (by omega) (by omega) (by omega) (by omega) (by omega)).1]
  unfold quadAt pairFlag
  simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem split_five {p n u v} (h : Patch p n u v) (a b c d e : ℕ)
    (hab : a<b) (hbc : b<c) (hcd : c<d) (hde : d<e) (he : e<n) :
    (fiveAt (quadAt (hasEdge (matching p n u))) a b c d e ^^
      fiveAt (quadAt (hasEdge (matching p n v))) a b c d e) = true := by
  have geo := five_parity p n h.good a b c d e hab hbc hcd hde he
  unfold fiveAt at *
  rw [split_quad h a b c d hab hbc hcd (by omega),split_quad h a b c e hab hbc (by omega) he,
    split_quad h a b d e hab (by omega) hde he,split_quad h a c d e (by omega) hcd hde he,
    split_quad h b c d e hbc hcd hde he] at geo
  convert geo using 1
  simp only [Bool.xor_assoc,Bool.xor_left_comm]

theorem hit_sum {p n u v} (h : Patch p n u v) :
    hits n (matching p n u) + hits n (matching p n v) = ((List.range n).sublistsLen 5).length := by
  let r := fiveList (hasEdge (matching p n u))
  let s := fiveList (hasEdge (matching p n v))
  have comp (l : List ℕ) (hl : l ∈ (List.range n).sublistsLen 5) : (r l ^^ s l)=true := by
    obtain ⟨sub,len⟩ := List.mem_sublistsLen.mp hl
    obtain ⟨a,b,c,d,e,rfl⟩ : ∃ a b c d e, l=[a,b,c,d,e] := by
      rcases l with _ | ⟨a,l⟩ <;> try simp at len
      rcases l with _ | ⟨b,l⟩ <;> try simp at len
      rcases l with _ | ⟨c,l⟩ <;> try simp at len
      rcases l with _ | ⟨d,l⟩ <;> try simp at len
      rcases l with _ | ⟨e,l⟩ <;> try simp at len
      cases l with | nil => exact ⟨_,_,_,_,_,rfl⟩ | cons f l => simp at len
    have sorted := List.pairwise_lt_range.sublist sub
    simp at sorted
    have he : e<n := List.mem_range.mp (sub.subset (by simp))
    apply split_five h a b c d e <;> aesop
  change List.countP r _ + List.countP s _ = _
  generalize eq : (List.range n).sublistsLen 5 = xs at *
  clear eq
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have xcomp := comp x (by simp)
    have tail := ih (fun l hl => comp l (List.mem_cons_of_mem _ hl))
    cases hr : r x <;> cases hs : s x <;> simp_all <;> omega

theorem small_charge {p u v n} (h : Patch p n u v) (hn : n=5 ∨ n=6 ∨ n=7)
    (active : n<7 → 2≤(matching p n u).length ∧ 2≤(matching p n v).length) : False := by
  have lo : 4≤n ∧ n≤7 := by omega
  have cert (z : Pt) := match_cert n lo _ (match_is_matching p n z h.good)
  have sum := hit_sum h
  rcases hn with rfl | rfl | rfl
  · have counts (z : Pt) : 2≤(matching p 5 z).length → hits 5 (matching p 5 z)=1 :=
      of_decide_eq_true (cert z)
    have := counts _ (active (by decide)).1
    have := counts _ (active (by decide)).2
    have c : ((List.range 5).sublistsLen 5).length=1 := by decide
    omega
  · have counts (z : Pt) : 2≤(matching p 6 z).length →
        hits 6 (matching p 6 z)=2 ∨ hits 6 (matching p 6 z)=6 := of_decide_eq_true (cert z)
    have := counts _ (active (by decide)).1
    have := counts _ (active (by decide)).2
    have c : ((List.range 6).sublistsLen 5).length=6 := by decide
    omega
  · have counts (z : Pt) : hits 7 (matching p 7 z)≤9 := of_decide_eq_true (cert z)
    have := counts u
    have := counts v
    have c : ((List.range 7).sublistsLen 5).length=21 := by decide
    omega

theorem four_count {p u v} (h : Patch p 4 u v) (hu : 2≤(matching p 4 u).length)
    (hv : 2≤(matching p 4 v).length) : False := by
  let x := matching p 4 u
  let y := matching p 4 v
  let total := fun m => (pairFlag m 0 1 2 3).toNat + (pairFlag m 0 2 1 3).toNat +
    (pairFlag m 0 3 1 2).toNat
  have counts : (matchings (edges (List.range 4))).all (fun (m : List Edge) => decide (2 ≤ m.length → total m=1)) = true := by decide
  have one (z : Pt) : 2≤(matching p 4 z).length → total (matching p 4 z)=1 :=
    of_decide_eq_true (List.all_eq_true.mp counts _ (match_is_matching p 4 z h.good))
  have xu := one u hu
  have yv := one v hv
  have pair (a b c d : ℕ) (ab : a<b) (cd : c<d) (bn : b<4) (dn : d<4)
      (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) :
      (meet (p a) (p b) (p c) (p d)).toNat = (pairFlag x a b c d).toNat + (pairFlag y a b c d).toNat := by
    obtain ⟨eq,ex⟩ := split_meet h a b c d ab cd bn dn ac ad bc bd
    change ¬(pairFlag x a b c d=true ∧ pairFlag y a b c d=true) at ex
    change meet (p a) (p b) (p c) (p d) = (pairFlag x a b c d ^^ pairFlag y a b c d) at eq
    rw [eq]
    cases hx : pairFlag x a b c d <;> cases hy : pairFlag y a b c d <;> simp_all
  have ab := pair 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ac := pair 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ad := pair 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ng := quad_not_two (p 0) (p 1) (p 2) (p 3) (by apply h.good <;> decide)
    (by apply h.good <;> decide) (by apply h.good <;> decide) (by apply h.good <;> decide)
  change total x=1 at xu
  change total y=1 at yv
  dsimp only [total] at xu yv
  omega

theorem active_matching {p : Place} {n : ℕ} {S : Finset Pt} {z : Pt}
    (sur : ∀ t∈S, ∃ i<n, p i=t) (w : crossing S z) : 2≤(matching p n z).length := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,ac,ad,bc,bd,cd,x,y⟩ := w
  obtain ⟨i,hi,rfl⟩ := sur a ha
  obtain ⟨j,hj,rfl⟩ := sur b hb
  obtain ⟨k,hk,rfl⟩ := sur c hc
  obtain ⟨l,hl,rfl⟩ := sur d hd
  have edge (s t : ℕ) (hs : s<n) (ht : t<n) (ne : p s≠p t) (v : inside z (p s) (p t)) :
      (min s t,max s t) ∈ matching p n z := by
    have neq : s≠t := fun e => ne (congrArg p e)
    rcases lt_or_gt_of_ne neq with h|h
    · rw [min_eq_left h.le,max_eq_right h.le]
      exact match_spec.mpr ⟨hs,ht,h,v⟩
    · rw [min_eq_right h.le,max_eq_left h.le]
      exact match_spec.mpr ⟨ht,hs,h,inside_symm v⟩
  have e := edge i j hi hj ab x
  have f := edge k l hk hl cd y
  have diff : min i j ≠ min k l := by
    have ik : i≠k := fun w => ac (congrArg p w)
    have il : i≠l := fun w => ad (congrArg p w)
    have jk : j≠k := fun w => bc (congrArg p w)
    have jl : j≠l := fun w => bd (congrArg p w)
    omega
  generalize eq : matching p n z=m at e f ⊢
  rcases m with _|⟨t,m⟩
  · simp at e
  rcases m with _|⟨t',m⟩
  · simp at e f
    exact (diff (congrArg Prod.fst (e.trans f.symm))).elim
  · simp

theorem no_two (S : Finset Pt) (g : general S) (u v : Pt) (diff : u≠v)
    (wu : crossing S u) (wv : crossing S v) (cover : ∀ z, crossing S z → z=u ∨ z=v) : False := by
  classical
  let bij := S.equivFin.symm
  let p : Place := fun i => if hi : i<S.card then (bij ⟨i,hi⟩).val else (0,0)
  have mem (i : ℕ) (hi : i<S.card) : p i∈S := by simp [p,hi]
  have inj (i j : ℕ) (hi : i<S.card) (hj : j<S.card) (h : i≠j) : p i≠p j := by
    intro eq
    have hval : (bij ⟨i,hi⟩).val = (bij ⟨j,hj⟩).val := by simpa [p,hi,hj] using eq
    exact h (congrArg Fin.val (bij.injective (Subtype.ext hval)))
  have sur : ∀ t∈S, ∃ i<S.card, p i=t := by
    intro t ht
    obtain ⟨i,hi⟩ := bij.surjective ⟨t,ht⟩
    exact ⟨i.val,i.isLt,by simpa [p,i.isLt] using congrArg Subtype.val hi⟩
  have enough : 4≤S.card := by
    obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,ac,ad,bc,bd,cd,_,_⟩ := wu
    have sub : ({a,b,c,d} : Finset Pt) ⊆ S := by
      intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> assumption
    have h := Finset.card_le_card sub
    simpa [ab,ac,ad,bc,bd,cd] using h
  let n := min S.card 7
  have hn : n≤S.card := Nat.min_le_left _ _
  have patch : Patch p n u v := by
    refine ⟨?_,diff,?_⟩
    · intro i j k hi hj hk ij ik jk
      exact g _ (mem _ (hi.trans_le hn)) _ (mem _ (hj.trans_le hn)) _ (mem _ (hk.trans_le hn))
        (inj i j (by omega) (by omega) ij) (inj i k (by omega) (by omega) ik) (inj j k (by omega) (by omega) jk)
    · intro a b c d ha hb hc hd ab cd ac ad bc bd z x y
      apply cover
      exact ⟨_,mem a (by omega),_,mem b (by omega),_,mem c (by omega),_,mem d (by omega),
        inj a b (by omega) (by omega) ab.ne,inj a c (by omega) (by omega) ac,
        inj a d (by omega) (by omega) ad,inj b c (by omega) (by omega) bc,
        inj b d (by omega) (by omega) bd,inj c d (by omega) (by omega) cd.ne,x,y⟩
  have active (h : n<7) : 2≤(matching p n u).length ∧ 2≤(matching p n v).length := by
    have e : n=S.card := by dsimp [n] at *; omega
    rw [e]
    exact ⟨active_matching sur wu,active_matching sur wv⟩
  by_cases four : n=4
  · have act := active (by omega)
    rw [four] at patch act
    exact four_count patch act.1 act.2
  · apply small_charge patch _ active
    dsimp [n] at *
    omega

theorem crossing_mono {S T : Finset Pt} (h : S ⊆ T) {z : Pt} (w : crossing S z) : crossing T z := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rest⟩ := w
  exact ⟨a,h ha,b,h hb,c,h hc,d,h hd,rest⟩

theorem retain {S : Finset Pt} (Z : Finset Pt) (w : ∀ z ∈ Z, crossing S z) :
    ∃ T ⊆ S, T.card ≤ 4*Z.card ∧ ∀ z∈Z, crossing T z := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp,by simp⟩
  | @insert z Z fresh ih =>
    obtain ⟨a,ha,b,hb,c,hc,d,hd,rest⟩ := w z (by simp)
    obtain ⟨T,ts,tc,keep⟩ := ih (fun q hq => w q (Finset.mem_insert_of_mem hq))
    let U : Finset Pt := {a,b,c,d}
    have us : U ⊆ S := by
      intro t ht; simp [U] at ht; rcases ht with rfl | rfl | rfl | rfl <;> assumption
    have uz : crossing U z := ⟨a,by simp [U],b,by simp [U],c,by simp [U],d,by simp [U],rest⟩
    refine ⟨T∪U,Finset.union_subset ts us,?_,?_⟩
    · have lu := Finset.card_union_le T U
      have hu : U.card≤4 := Finset.card_le_four
      rw [Finset.card_insert_of_notMem fresh]
      omega
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | old
      · exact crossing_mono Finset.subset_union_right uz
      · exact crossing_mono Finset.subset_union_left (keep _ old)

theorem bounded_iff (k : ℕ) : spectrum k ↔
    ∃ S Z : Finset Pt, S.card ≤ 4*k ∧ Z.card=k ∧ realizes S Z := by
  constructor
  · rintro ⟨S,Z,hk,g,eq⟩
    obtain ⟨T,ts,tc,w⟩ := retain Z (fun z hz => (eq z).mp hz)
    exact ⟨T,Z,hk ▸ tc,hk,
      fun a ha b hb c hc => g a (ts ha) b (ts hb) c (ts hc),
      fun z => ⟨w z,fun hz => (eq z).mpr (crossing_mono ts hz)⟩⟩
  · rintro ⟨S,Z,_,hk,h⟩
    exact ⟨S,Z,hk,h⟩

theorem two_gap : ¬spectrum 2 := by
  classical
  rintro ⟨S,Z,hk,g,eq⟩
  obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp hk
  apply no_two S g u v huv ((eq u).mp (by simp)) ((eq v).mp (by simp))
  intro z hz
  simpa using (eq z).mpr hz

theorem coordinate_iff (k : ℕ) : spectrum k ↔ ∃ n ≤ 4*k, coordinateTest n k := by
  classical
  constructor
  · intro h
    obtain ⟨S,Z,hs,hk,g,eq⟩ := (bounded_iff k).mp h
    let ep := S.equivFin.symm
    let eqv := (Z.equivFinOfCardEq hk).symm
    let p : Fin S.card → Pt := fun i => (ep i).val
    let q : Fin k → Pt := fun i => (eqv i).val
    have ontoP (t : Pt) (ht : t∈S) : ∃ i, p i=t := by
      obtain ⟨i,e⟩ := ep.surjective ⟨t,ht⟩
      exact ⟨i,congrArg Subtype.val e⟩
    have ontoQ (t : Pt) (ht : t∈Z) : ∃ i, q i=t := by
      obtain ⟨i,e⟩ := eqv.surjective ⟨t,ht⟩
      exact ⟨i,congrArg Subtype.val e⟩
    refine ⟨S.card,hs,p,q,Subtype.val_injective.comp eqv.injective,?_,?_⟩
    · intro i j l
      exact g _ (ep i).property _ (ep j).property _ (ep l).property
    · intro z
      constructor
      · rintro ⟨i,rfl⟩
        obtain ⟨a,ha,b,hb,c,hc,d,hd,rest⟩ := (eq _).mp (eqv i).property
        obtain ⟨a,rfl⟩ := ontoP _ ha
        obtain ⟨b,rfl⟩ := ontoP _ hb
        obtain ⟨c,rfl⟩ := ontoP _ hc
        obtain ⟨d,rfl⟩ := ontoP _ hd
        exact ⟨a,b,c,d,rest⟩
      · rintro ⟨a,b,c,d,rest⟩
        exact ontoQ z ((eq z).mpr ⟨_,(ep a).property,_,(ep b).property,_,(ep c).property,_,(ep d).property,rest⟩)
  · rintro ⟨n,_,p,q,inj,g,eq⟩
    let S := Finset.univ.image p
    let Z := Finset.univ.image q
    have mp (i : Fin n) : p i∈S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have zp (z : Pt) : z∈Z ↔ ∃ i, q i=z := by simp [Z]
    have ontoP (t : Pt) (ht : t∈S) : ∃ i, p i=t := by simpa [S] using ht
    refine ⟨S,Z,by simp [Z,Finset.card_image_of_injective _ inj],?_,?_⟩
    · intro a ha b hb c hc
      obtain ⟨a,rfl⟩ := ontoP _ ha
      obtain ⟨b,rfl⟩ := ontoP _ hb
      obtain ⟨c,rfl⟩ := ontoP _ hc
      exact g a b c
    · intro z
      rw [zp,eq]
      constructor
      · rintro ⟨a,b,c,d,rest⟩
        exact ⟨_,mp a,_,mp b,_,mp c,_,mp d,rest⟩
      · rintro ⟨a,ha,b,hb,c,hc,d,hd,rest⟩
        obtain ⟨a,rfl⟩ := ontoP _ ha
        obtain ⟨b,rfl⟩ := ontoP _ hb
        obtain ⟨c,rfl⟩ := ontoP _ hc
        obtain ⟨d,rfl⟩ := ontoP _ hd
        exact ⟨a,b,c,d,rest⟩

end Crossings

theorem OMA.solution : type_of% @OMA.S_mo_448407.main :=
  ⟨Crossings.coordinate_iff, Crossings.two_gap⟩
