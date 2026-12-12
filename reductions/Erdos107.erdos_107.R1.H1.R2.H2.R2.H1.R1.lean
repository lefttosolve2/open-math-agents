import OMAReductions.R_Erdos107_erdos_107_R1_H1_R2_H2_R2

/-!
# Eliminate the two extreme points in the one-sided hexagon problem

Index by increasing abscissa and retain only the fourteen interior vertices.
A sign is true for a cup. Over a fixed interior table `s`, the signs `A i j`
with the left endpoint and `D i j` with the right endpoint satisfy two
independent lists of unit or binary clauses, called `side` below. The right
list uses reversed indices. In particular it only takes two new literals
to forbid a cup and a cap of total size eight on shared endpoints.

One of the following two **binary** couplings applies. If there is no cap
of size four between the extremes, each pair gives `A i j ∨ D i j` and a
four-cup between two positive outer turns would complete a six-cup. If there
is such a cap, a four-cup between the extremes would give a convex hexagon,
so every pair gives `¬ A i j ∨ ¬ D i j` and a negative inner turn between
two negative outer turns would complete a five-cap. No sign involving both
extremes is needed. Each step can therefore be approached by enumerating
interior order types and checking an implication graph on 182 variables.

The ordered-triple approach goes back to Szekeres and Peters (2006). The
shared-endpoint formulation also appears in Baek and Balko's SAT encoding
(https://github.com/jcpaik/erdos-szekeres-sat). The indexing and determinant
identities below adapt @damred's parent reduction, PR #250341, which credits
@YevhenDiachenko0's cups-and-caps argument, PR #204815.
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R2_H2_R2_H1_R1

open Finset
open scoped Classical

/-- Positive coupling. It suffices to force a six-cup spanning both extremes. -/
def H1 : Prop :=
  let T := Fin 14 → Fin 14 → Fin 14 → Bool
  let B := Fin 14 → Fin 14 → Bool
  let q (a b c d : Bool) := (a=d → b=a ∧ c=a) ∧ (a=c → b=a) ∧ (b=d → c=b)
  let ok (s : T) :=
    (∀ a b c d, a < b → b < c → c < d → q (s a b c) (s a b d) (s a c d) (s b c d)) ∧
    (∀ a b c d e, a < b → b < c → c < d → d < e → s a b c || s b c d || s c d e) ∧
    (∀ a b c d e f, a < b → b < c → c < d → d < e → e < f →
      ¬ (s a b c && s b c d && s c d e && s d e f)) ∧
    (∀ a b c d i j, a < b → b < c → c < d → a < i → i < j → j < d →
      (s a b c && s b c d) → (s a i j || s i j d)) ∧
    (∀ a b c d e i, a < b → b < c → c < d → d < e → a < i → i < e →
      (s a b c && s b c d && s c d e) → s a i e)
  let side (s : T) (A : B) :=
    (∀ i j k, i < j → j < k → q (A i j) (A i k) (A j k) (s i j k)) ∧
    (∀ i j k l, i < j → j < k → k < l → A i j || s i j k || s j k l) ∧
    (∀ i j k l m, i < j → j < k → k < l → l < m → ¬ (A i j && s i j k && s j k l && s k l m)) ∧
    (∀ i j k a b, i < j → j < k → a < b → b < k → (A i j && s i j k) → (A a b || s a b k)) ∧
    (∀ i j k l a, i < j → j < k → k < l → a < l → (A i j && s i j k && s j k l) → A a l)
  ∀ (s : T) (A D : B), ok s → side s A →
    side (fun i j k => s k.rev j.rev i.rev) (fun i j => D j.rev i.rev) →
    (∀ i j, i < j → A i j || D i j) →
    ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ (A i j && s i j k && s j k l && D k l)

/-- Negative coupling. It suffices to force a five-cap spanning both extremes. -/
def H2 : Prop :=
  let T := Fin 14 → Fin 14 → Fin 14 → Bool
  let B := Fin 14 → Fin 14 → Bool
  let q (a b c d : Bool) := (a=d → b=a ∧ c=a) ∧ (a=c → b=a) ∧ (b=d → c=b)
  let ok (s : T) :=
    (∀ a b c d, a < b → b < c → c < d → q (s a b c) (s a b d) (s a c d) (s b c d)) ∧
    (∀ a b c d e, a < b → b < c → c < d → d < e → s a b c || s b c d || s c d e) ∧
    (∀ a b c d e f, a < b → b < c → c < d → d < e → e < f →
      ¬ (s a b c && s b c d && s c d e && s d e f)) ∧
    (∀ a b c d i j, a < b → b < c → c < d → a < i → i < j → j < d →
      (s a b c && s b c d) → (s a i j || s i j d)) ∧
    (∀ a b c d e i, a < b → b < c → c < d → d < e → a < i → i < e →
      (s a b c && s b c d && s c d e) → s a i e)
  let side (s : T) (A : B) :=
    (∀ i j k, i < j → j < k → q (A i j) (A i k) (A j k) (s i j k)) ∧
    (∀ i j k l, i < j → j < k → k < l → A i j || s i j k || s j k l) ∧
    (∀ i j k l m, i < j → j < k → k < l → l < m → ¬ (A i j && s i j k && s j k l && s k l m)) ∧
    (∀ i j k a b, i < j → j < k → a < b → b < k → (A i j && s i j k) → (A a b || s a b k)) ∧
    (∀ i j k l a, i < j → j < k → k < l → a < l → (A i j && s i j k && s j k l) → A a l)
  ∀ (s : T) (A D : B), ok s → side s A →
    side (fun i j k => s k.rev j.rev i.rev) (fun i j => D j.rev i.rev) →
    (∀ i j, i < j → ¬ (A i j && D i j)) →
    ∃ i j k, i < j ∧ j < k ∧ ¬ (A i j || s i j k || D j k)

section Chains

variable {s : Fin 16 → Fin 16 → Fin 16 → Bool}

private theorem append_vertex
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (s a b c = s b c d → s a b d = s a b c ∧ s a c d = s a b c) ∧
      (s a b c = s a c d → s a b d = s a b c) ∧
      (s a b d = s b c d → s a c d = s a b d))
    {C : Finset (Fin 16)} {x y z : Fin 16} {v : Bool}
    (hC : ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k → s i j k = v)
    (hx : x ∈ C) (hy : y ∈ C) (above : ∀ i ∈ C, i ≤ x ∨ i = y)
    (xy : x < y) (yz : y < z) (turn : s x y z = v) :
    ∀ i ∈ insert z C, ∀ j ∈ insert z C, ∀ k ∈ insert z C, i < j → j < k → s i j k = v := by
  have last (i) (hi : i ∈ C) (iy : i < y) : s i y z = v := by
    rcases (above i hi) with h | rfl
    · rcases h.eq_or_lt with rfl | ix
      · exact turn
      have h0 := hC i hi x hx y hy ix xy
      exact ((packet i x y z ix xy yz).1 (h0.trans turn.symm)).2.trans h0
    · exact (lt_irrefl _ iy).elim
  intro i hi j hj k hk ij jk
  have kz : k ≤ z := by
    rcases mem_insert.mp hk with rfl | h
    · exact le_rfl
    have := above k h
    omega
  have hi' := (mem_insert.mp hi).resolve_left (by omega)
  have hj' := (mem_insert.mp hj).resolve_left (by omega)
  rcases mem_insert.mp hk with kz' | hk'
  · subst k
    rcases above j hj' with h | rfl
    · have jy := lt_of_le_of_lt h xy
      have h0 := hC i hi' j hj' y hy ij jy
      exact ((packet i j y z ij jy yz).1 (h0.trans (last j hj' jy).symm)).1.trans h0
    · exact last i hi' ij
  · exact hC i hi' j hj' k hk' ij jk

private theorem thin (i j : Fin 16) (v : Bool) :
    ∀ a ∈ ({j,i} : Finset (Fin 16)), ∀ b ∈ ({j,i} : Finset (Fin 16)),
      ∀ c ∈ ({j,i} : Finset (Fin 16)), a < b → b < c → s a b c = v := by
  simp only [mem_insert, mem_singleton]
  intros
  omega

private theorem chain3
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (s a b c = s b c d → s a b d = s a b c ∧ s a c d = s a b c) ∧
      (s a b c = s a c d → s a b d = s a b c) ∧
      (s a b d = s b c d → s a c d = s a b d))
    ( a b c : Fin 16) (t : Bool) (ab : a < b) (bc : b < c)
    (abc : s a b c = t) :
    ∀ u ∈ ({c,b,a} : Finset (Fin 16)), ∀ v ∈ ({c,b,a} : Finset (Fin 16)), ∀ w ∈ ({c,b,a} : Finset (Fin 16)), u < v → v < w → s u v w = t := by
  apply append_vertex packet (thin a b t) (x := a) (y := b)
    (by simp) (by simp) _ ab bc abc
  simp only [mem_insert, mem_singleton]
  intros
  omega

private theorem chain4
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (s a b c = s b c d → s a b d = s a b c ∧ s a c d = s a b c) ∧
      (s a b c = s a c d → s a b d = s a b c) ∧
      (s a b d = s b c d → s a c d = s a b d))
    ( a b c d : Fin 16) (t : Bool) (ab : a < b) (bc : b < c) (cd : c < d)
    (abc : s a b c = t) (bcd : s b c d = t) :
    ∀ u ∈ ({d,c,b,a} : Finset (Fin 16)), ∀ v ∈ ({d,c,b,a} : Finset (Fin 16)), ∀ w ∈ ({d,c,b,a} : Finset (Fin 16)), u < v → v < w → s u v w = t := by
  apply append_vertex packet (chain3 packet a b c t ab bc abc) (x := b) (y := c)
    (by simp) (by simp) _ bc cd bcd
  simp only [mem_insert, mem_singleton]
  intros
  omega

private theorem chain5
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (s a b c = s b c d → s a b d = s a b c ∧ s a c d = s a b c) ∧
      (s a b c = s a c d → s a b d = s a b c) ∧
      (s a b d = s b c d → s a c d = s a b d))
    ( a b c d e : Fin 16) (t : Bool) (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (abc : s a b c = t) (bcd : s b c d = t) (cde : s c d e = t) :
    ∀ u ∈ ({e,d,c,b,a} : Finset (Fin 16)), ∀ v ∈ ({e,d,c,b,a} : Finset (Fin 16)), ∀ w ∈ ({e,d,c,b,a} : Finset (Fin 16)), u < v → v < w → s u v w = t := by
  apply append_vertex packet (chain4 packet a b c d t ab bc cd abc bcd) (x := c) (y := d)
    (by simp) (by simp) _ cd de cde
  simp only [mem_insert, mem_singleton]
  intros
  omega

private theorem chain6
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (s a b c = s b c d → s a b d = s a b c ∧ s a c d = s a b c) ∧
      (s a b c = s a c d → s a b d = s a b c) ∧
      (s a b d = s b c d → s a c d = s a b d))
    ( a b c d e f : Fin 16) (t : Bool) (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (abc : s a b c = t) (bcd : s b c d = t) (cde : s c d e = t) (hdef : s d e f = t) :
    ∀ u ∈ ({f,e,d,c,b,a} : Finset (Fin 16)), ∀ v ∈ ({f,e,d,c,b,a} : Finset (Fin 16)), ∀ w ∈ ({f,e,d,c,b,a} : Finset (Fin 16)), u < v → v < w → s u v w = t := by
  apply append_vertex packet (chain5 packet a b c d e t ab bc cd de abc bcd cde) (x := d) (y := e)
    (by simp) (by simp) _ de ef hdef
  simp only [mem_insert, mem_singleton]
  intros
  omega

private theorem packet_step : ∀ t x y : Bool, (y=t → (!t)=t) → (y=x → t=y) → x=t := by
  decide

/-- A point of one chain has the same turn against *all* flanking pairs of the union. -/
private theorem stable_on_union
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (s a b c = s b c d → s a b d = s a b c ∧ s a c d = s a b c) ∧
      (s a b c = s a c d → s a b d = s a b c) ∧
      (s a b d = s b c d → s a c d = s a b d))
    {C D : Finset (Fin 16)} {a z : Fin 16} {t : Bool}
    (lo : ∀ i ∈ C ∪ D, a ≤ i) (hi : ∀ i ∈ C ∪ D, i ≤ z)
    (ac : a ∈ C) (zc : z ∈ C) (ad : a ∈ D) (zd : z ∈ D)
    (c : ∀ u ∈ C, ∀ v ∈ C, ∀ w ∈ C, u < v → v < w → s u v w = t)
    (d : ∀ u ∈ D, ∀ v ∈ D, ∀ w ∈ D, u < v → v < w → s u v w = !t) :
    ∀ v ∈ C, ∀ u ∈ C ∪ D, ∀ w ∈ C ∪ D, u < v → v < w → s u v w = t := by
  intro v hv u hu w hw uv vw
  have av := lt_of_le_of_lt (lo u hu) uv
  have vz := lt_of_lt_of_le vw (hi w hw)
  have core := c a ac v hv z zc av vz
  have left (i : Fin 16) (ic : i ∈ C) (iv : i < v) : s i v w = t := by
    rcases mem_union.mp hw with wc | wd
    · exact c _ ic _ hv _ wc iv vw
    rcases (hi w hw).eq_or_lt with rfl | wz
    · exact c _ ic _ hv _ zc iv vw
    have wing := d a ad w wd z zd (av.trans vw) wz
    have other := c _ ic _ hv _ zc iv vz
    apply packet_step t _ (s v w z)
    · intro h
      exact wing.symm.trans (((packet a v w z av vw wz).2.2 (core.trans h.symm)).trans core)
    · intro h
      exact (other.symm.trans ((packet i v w z iv vw wz).1 h.symm).1).trans h.symm
  rcases mem_union.mp hu with uc | ud
  · exact left u uc uv
  rcases (lo u hu).eq_or_lt with rfl | au
  · exact left _ ac uv
  have wing := d a ad u ud z zd au (uv.trans vz)
  have core' := left a ac av
  apply packet_step t _ (s a u v)
  · intro h
    exact wing.symm.trans (((packet a u v z au uv vz).2.1 (h.trans core.symm)).trans h)
  · intro h
    exact core'.symm.trans ((packet a u v w au uv vw).1 h).2

private theorem glue
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (s a b c = s b c d → s a b d = s a b c ∧ s a c d = s a b c) ∧
      (s a b c = s a c d → s a b d = s a b c) ∧
      (s a b d = s b c d → s a c d = s a b d))
    (no : ¬ ∃ Y : Finset (Fin 16), Y.card = 6 ∧
      ∀ v ∈ Y, ∀ i ∈ Y, ∀ j ∈ Y, ∀ k ∈ Y, ∀ l ∈ Y,
        i < v → v < j → k < v → v < l → s i v j = s k v l)
    {C D : Finset (Fin 16)} {a z : Fin 16} (az : a < z)
    (lo : ∀ i ∈ C ∪ D, a ≤ i) (hi : ∀ i ∈ C ∪ D, i ≤ z)
    (ac : a ∈ C) (zc : z ∈ C) (ad : a ∈ D) (zd : z ∈ D)
    (size : C.card + D.card = 8)
    (c : ∀ u ∈ C, ∀ v ∈ C, ∀ w ∈ C, u < v → v < w → s u v w = true)
    (d : ∀ u ∈ D, ∀ v ∈ D, ∀ w ∈ D, u < v → v < w → s u v w = false) : False := by
  have inter : C ∩ D = {a,z} := by
    ext i
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨ic, id⟩ := mem_inter.mp h
      have hU := mem_union_left D ic
      have h1 := lo i hU
      have h2 := hi i hU
      simp only [mem_insert, mem_singleton]
      by_contra! h'
      have h3 := c a ac i ic z zc (by omega) (by omega)
      exact Bool.noConfusion (h3.symm.trans (d a ad i id z zd (by omega) (by omega)))
    · simp only [mem_insert, mem_singleton, mem_inter]
      rintro (rfl|rfl)
      · exact ⟨ac,ad⟩
      · exact ⟨zc,zd⟩
  have hsize := card_union_add_card_inter C D
  rw [inter, show ({a,z} : Finset (Fin 16)).card = 2 by simp [az.ne]] at hsize
  apply no
  refine ⟨C ∪ D, by omega, ?_⟩
  intro v hv i hi' j hj k hk l hl iv vj kv vl
  rcases mem_union.mp hv with vc | vd
  · have H := stable_on_union packet lo hi ac zc ad zd c d v vc
    exact (H i hi' j hj iv vj).trans (H k hk l hl kv vl).symm
  · have H := stable_on_union packet (C := D) (D := C) (by rw [union_comm]; exact lo)
        (by rw [union_comm]; exact hi) ad zd ac zc d c v vd
    rw [union_comm D C] at H
    exact (H i hi' j hj iv vj).trans (H k hk l hl kv vl).symm

private theorem forbid5
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (s a b c = s b c d → s a b d = s a b c ∧ s a c d = s a b c) ∧
      (s a b c = s a c d → s a b d = s a b c) ∧
      (s a b d = s b c d → s a c d = s a b d))
    (cap : ¬ ∃ Y : Finset (Fin 16), Y.card = 5 ∧
      ∀ u ∈ Y, ∀ v ∈ Y, ∀ w ∈ Y, u < v → v < w → s u v w = false)
    (a b c d e : Fin 16) (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (abc : s a b c = false) (bcd : s b c d = false) (cde : s c d e = false) : False := by
  apply cap
  refine ⟨({e,d,c,b,a} : Finset (Fin 16)), ?_, chain5 packet a b c d e false ab bc cd de abc bcd cde⟩
  rw [card_insert_of_notMem (show e ∉ ({d,c,b,a} : Finset (Fin 16)) by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (show d ∉ ({c,b,a} : Finset (Fin 16)) by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (show c ∉ ({b,a} : Finset (Fin 16)) by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (show b ∉ ({a} : Finset (Fin 16)) by simp only [mem_singleton]; omega), card_singleton]

private theorem forbid6
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (s a b c = s b c d → s a b d = s a b c ∧ s a c d = s a b c) ∧
      (s a b c = s a c d → s a b d = s a b c) ∧
      (s a b d = s b c d → s a c d = s a b d))
    (no : ¬ ∃ Y : Finset (Fin 16), Y.card = 6 ∧
      ∀ v ∈ Y, ∀ i ∈ Y, ∀ j ∈ Y, ∀ k ∈ Y, ∀ l ∈ Y,
        i < v → v < j → k < v → v < l → s i v j = s k v l)
    (a b c d e f : Fin 16) (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (abc : s a b c = true) (bcd : s b c d = true) (cde : s c d e = true) (hdef : s d e f = true) : False := by
  apply no
  refine ⟨({f,e,d,c,b,a} : Finset (Fin 16)), ?_, ?_⟩
  · rw [card_insert_of_notMem (show f ∉ ({e,d,c,b,a} : Finset (Fin 16)) by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (show e ∉ ({d,c,b,a} : Finset (Fin 16)) by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (show d ∉ ({c,b,a} : Finset (Fin 16)) by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (show c ∉ ({b,a} : Finset (Fin 16)) by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (show b ∉ ({a} : Finset (Fin 16)) by simp only [mem_singleton]; omega), card_singleton]
  · intro v hv i hi j hj k hk l hl iv vj kv vl
    have h := chain6 packet a b c d e f true ab bc cd de ef abc bcd cde hdef
    exact (h i hi v hv j hj iv vj).trans (h k hk v hv l hl kv vl).symm

private theorem forbid44
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (s a b c = s b c d → s a b d = s a b c ∧ s a c d = s a b c) ∧
      (s a b c = s a c d → s a b d = s a b c) ∧
      (s a b d = s b c d → s a c d = s a b d))
    (no : ¬ ∃ Y : Finset (Fin 16), Y.card = 6 ∧
      ∀ v ∈ Y, ∀ i ∈ Y, ∀ j ∈ Y, ∀ k ∈ Y, ∀ l ∈ Y,
        i < v → v < j → k < v → v < l → s i v j = s k v l)
    (a b c d i j : Fin 16) (ab : a < b) (bc : b < c) (cd : c < d)
    (abc : s a b c = true) (bcd : s b c d = true)
    (ai : a < i) (ij : i < j) (jd : j < d)
    (aij : s a i j = false) (ijd : s i j d = false) : False := by
  apply glue packet no (C := ({d,c,b,a} : Finset (Fin 16))) (D := ({d,j,i,a} : Finset (Fin 16)))
    (a := a) (z := d) (by omega) _ _ (by simp) (by simp) (by simp) (by simp) _
    (chain4 packet a b c d true ab bc cd abc bcd)
    (chain4 packet a i j d false ai ij jd aij ijd)
  · simp only [mem_union, mem_insert, mem_singleton]; intros; omega
  · simp only [mem_union, mem_insert, mem_singleton]; intros; omega
  · rw [card_insert_of_notMem (show d ∉ ({c,b,a} : Finset (Fin 16)) by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (show c ∉ ({b,a} : Finset (Fin 16)) by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (show b ∉ ({a} : Finset (Fin 16)) by simp only [mem_singleton]; omega),
    card_insert_of_notMem (show d ∉ ({j,i,a} : Finset (Fin 16)) by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (show j ∉ ({i,a} : Finset (Fin 16)) by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (show i ∉ ({a} : Finset (Fin 16)) by simp only [mem_singleton]; omega), card_singleton]

private theorem forbid53
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (s a b c = s b c d → s a b d = s a b c ∧ s a c d = s a b c) ∧
      (s a b c = s a c d → s a b d = s a b c) ∧
      (s a b d = s b c d → s a c d = s a b d))
    (no : ¬ ∃ Y : Finset (Fin 16), Y.card = 6 ∧
      ∀ v ∈ Y, ∀ i ∈ Y, ∀ j ∈ Y, ∀ k ∈ Y, ∀ l ∈ Y,
        i < v → v < j → k < v → v < l → s i v j = s k v l)
    (a b c d e i : Fin 16) (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (abc : s a b c = true) (bcd : s b c d = true) (cde : s c d e = true)
    (ai : a < i) (ie : i < e)
    (aie : s a i e = false) : False := by
  apply glue packet no (C := ({e,d,c,b,a} : Finset (Fin 16))) (D := ({e,i,a} : Finset (Fin 16)))
    (a := a) (z := e) (by omega) _ _ (by simp) (by simp) (by simp) (by simp) _
    (chain5 packet a b c d e true ab bc cd de abc bcd cde)
    (chain3 packet a i e false ai ie aie)
  · simp only [mem_union, mem_insert, mem_singleton]; intros; omega
  · simp only [mem_union, mem_insert, mem_singleton]; intros; omega
  · rw [card_insert_of_notMem (show e ∉ ({d,c,b,a} : Finset (Fin 16)) by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (show d ∉ ({c,b,a} : Finset (Fin 16)) by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (show c ∉ ({b,a} : Finset (Fin 16)) by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (show b ∉ ({a} : Finset (Fin 16)) by simp only [mem_singleton]; omega),
    card_insert_of_notMem (show e ∉ ({i,a} : Finset (Fin 16)) by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (show i ∉ ({a} : Finset (Fin 16)) by simp only [mem_singleton]; omega), card_singleton]

end Chains

private theorem reverse_packet : ∀ x y z t : Bool,
    ((x = t → y = x ∧ z = x) ∧ (x = z → y = x) ∧ (y = t → z = y)) →
    ((t = x → z = t ∧ y = t) ∧ (t = y → z = t) ∧ (z = x → y = z)) := by
  decide

private theorem no_or3 : ∀ x y z : Bool, ¬ (x || y || z) →
    x = false ∧ y = false ∧ z = false := by decide

private theorem no_or2 : ∀ x y : Bool, ¬ (x || y) → x = false ∧ y = false := by decide

private theorem all4 : ∀ x y z t : Bool, (x && y && z && t) →
    x = true ∧ y = true ∧ z = true ∧ t = true := by decide

private theorem all3 : ∀ x y z : Bool, (x && y && z) →
    x = true ∧ y = true ∧ z = true := by decide

private theorem both : ∀ x y : Bool, (x && y) → x = true ∧ y = true := by decide

set_option maxHeartbeats 1400000 in
private theorem two_ends (h₁ : H1) (h₂ : H2)
    (s : Fin 16 → Fin 16 → Fin 16 → Bool)
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (s a b c = s b c d → s a b d = s a b c ∧ s a c d = s a b c) ∧
      (s a b c = s a c d → s a b d = s a b c) ∧
      (s a b d = s b c d → s a c d = s a b d))
    (cap : ¬ ∃ Y : Finset (Fin 16), Y.card = 5 ∧
      ∀ u ∈ Y, ∀ v ∈ Y, ∀ w ∈ Y, u < v → v < w → s u v w = false)
    (no : ¬ ∃ Y : Finset (Fin 16), Y.card = 6 ∧
      ∀ v ∈ Y, ∀ i ∈ Y, ∀ j ∈ Y, ∀ k ∈ Y, ∀ l ∈ Y,
        i < v → v < j → k < v → v < l → s i v j = s k v l) : False := by
  let mid (i : Fin 14) : Fin 16 := ⟨i.val+1, by omega⟩
  let rev (i : Fin 14) := mid i.rev
  have lt : StrictMono mid := by intro i j ij; simp [mid]; exact ij
  have rt : StrictAnti rev := by intro i j ij; apply lt; simpa using ij
  have lo (i : Fin 14) : 0 < mid i := by change 0 < i.val + 1; omega
  have hi (i : Fin 14) : mid i < 15 := by change i.val + 1 < 15; omega
  have fin (i : Fin 14) : rev i < 15 := hi _
  let S (i j k : Fin 14) := s (mid i) (mid j) (mid k)
  let L (i j : Fin 14) := s 0 (mid i) (mid j)
  let R (i j : Fin 14) := s (mid i) (mid j) 15
  let T := Fin 14 → Fin 14 → Fin 14 → Bool
  let B := Fin 14 → Fin 14 → Bool
  let q (a b c d : Bool) := (a=d → b=a ∧ c=a) ∧ (a=c → b=a) ∧ (b=d → c=b)
  let ok (s : T) :=
    (∀ a b c d, a < b → b < c → c < d → q (s a b c) (s a b d) (s a c d) (s b c d)) ∧
    (∀ a b c d e, a < b → b < c → c < d → d < e → s a b c || s b c d || s c d e) ∧
    (∀ a b c d e f, a < b → b < c → c < d → d < e → e < f →
      ¬ (s a b c && s b c d && s c d e && s d e f)) ∧
    (∀ a b c d i j, a < b → b < c → c < d → a < i → i < j → j < d →
      (s a b c && s b c d) → (s a i j || s i j d)) ∧
    (∀ a b c d e i, a < b → b < c → c < d → d < e → a < i → i < e →
      (s a b c && s b c d && s c d e) → s a i e)
  let side (s : T) (A : B) :=
    (∀ i j k, i < j → j < k → q (A i j) (A i k) (A j k) (s i j k)) ∧
    (∀ i j k l, i < j → j < k → k < l → A i j || s i j k || s j k l) ∧
    (∀ i j k l m, i < j → j < k → k < l → l < m → ¬ (A i j && s i j k && s j k l && s k l m)) ∧
    (∀ i j k a b, i < j → j < k → a < b → b < k → (A i j && s i j k) → (A a b || s a b k)) ∧
    (∀ i j k l a, i < j → j < k → k < l → a < l → (A i j && s i j k && s j k l) → A a l)
  have interior : ok S := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b c d ab bc cd
      exact packet _ _ _ _ (lt ab) (lt bc) (lt cd)
    · intro a b c d e ab bc cd de
      by_contra h
      obtain ⟨x,y,z⟩ := no_or3 _ _ _ h
      exact forbid5 packet cap _ _ _ _ _ (lt ab) (lt bc) (lt cd) (lt de) x y z
    · intro a b c d e f ab bc cd de ef h
      obtain ⟨x,y,z,w⟩ := all4 _ _ _ _ h
      exact forbid6 packet no _ _ _ _ _ _ (lt ab) (lt bc) (lt cd) (lt de) (lt ef) x y z w
    · intro a b c d i j ab bc cd ai ij jd h
      by_contra g
      obtain ⟨x,y⟩ := both _ _ h
      obtain ⟨z,w⟩ := no_or2 _ _ g
      exact forbid44 packet no _ _ _ _ _ _ (lt ab) (lt bc) (lt cd) x y (lt ai) (lt ij) (lt jd) z w
    · intro a b c d e i ab bc cd de ai ie h
      by_contra g
      obtain ⟨x,y,z⟩ := all3 _ _ _ h
      exact forbid53 packet no _ _ _ _ _ _ (lt ab) (lt bc) (lt cd) (lt de) x y z
        (lt ai) (lt ie) (Bool.eq_false_iff.mpr g)
  have left : side S L := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j k ij jk
      exact packet _ _ _ _ (lo i) (lt ij) (lt jk)
    · intro i j k l ij jk kl
      by_contra h
      obtain ⟨x,y,z⟩ := no_or3 _ _ _ h
      exact forbid5 packet cap _ _ _ _ _ (lo i) (lt ij) (lt jk) (lt kl) x y z
    · intro i j k l m ij jk kl lm h
      obtain ⟨x,y,z,w⟩ := all4 _ _ _ _ h
      exact forbid6 packet no _ _ _ _ _ _ (lo i) (lt ij) (lt jk) (lt kl) (lt lm) x y z w
    · intro i j k a b ij jk ab bk h
      by_contra g
      obtain ⟨x,y⟩ := both _ _ h
      obtain ⟨z,w⟩ := no_or2 _ _ g
      exact forbid44 packet no _ _ _ _ _ _ (lo i) (lt ij) (lt jk) x y (lo a) (lt ab) (lt bk) z w
    · intro i j k l a ij jk kl al h
      by_contra g
      obtain ⟨x,y,z⟩ := all3 _ _ _ h
      exact forbid53 packet no _ _ _ _ _ _ (lo i) (lt ij) (lt jk) (lt kl) x y z
        (lo a) (lt al) (Bool.eq_false_iff.mpr g)
  have right : side (fun i j k => S k.rev j.rev i.rev) (fun i j => R j.rev i.rev) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j k ij jk
      exact reverse_packet _ _ _ _ (packet _ _ _ _ (rt jk) (rt ij) (fin i))
    · intro i j k l ij jk kl
      by_contra h
      obtain ⟨x,y,z⟩ := no_or3 _ _ _ h
      exact forbid5 packet cap _ _ _ _ _ (rt kl) (rt jk) (rt ij) (fin i) z y x
    · intro i j k l m ij jk kl lm h
      obtain ⟨x,y,z,w⟩ := all4 _ _ _ _ h
      exact forbid6 packet no _ _ _ _ _ _ (rt lm) (rt kl) (rt jk) (rt ij) (fin i) w z y x
    · intro i j k a b ij jk ab bk h
      by_contra g
      obtain ⟨x,y⟩ := both _ _ h
      obtain ⟨z,w⟩ := no_or2 _ _ g
      exact forbid44 packet no _ _ _ _ _ _ (rt jk) (rt ij) (fin i) y x (rt bk) (rt ab) (fin a) w z
    · intro i j k l a ij jk kl al h
      by_contra g
      obtain ⟨x,y,z⟩ := all3 _ _ _ h
      exact forbid53 packet no _ _ _ _ _ _ (rt kl) (rt jk) (rt ij) (fin i) z y x
        (rt al) (fin a) (Bool.eq_false_iff.mpr g)
  by_cases h : ∀ i j, i < j → (L i j || R i j) = true
  · obtain ⟨i,j,k,l,ij,jk,kl,hit⟩ := h₁ S L R interior left right h
    obtain ⟨x,y,z,w⟩ := all4 _ _ _ _ hit
    exact forbid6 packet no _ _ _ _ _ _ (lo i) (lt ij) (lt jk) (lt kl) (hi l) x y z w
  · push Not at h
    obtain ⟨a,b,ab,bad⟩ := h
    have bothneg : L a b = false ∧ R a b = false := by simpa using bad
    have h' : ∀ i j, i < j → ¬ (L i j && R i j) := by
      intro i j ij hit
      obtain ⟨x,y⟩ := both _ _ hit
      exact forbid44 packet no _ _ _ _ _ _ (lo i) (lt ij) (hi j) x y
        (lo a) (lt ab) (hi b) bothneg.1 bothneg.2
    obtain ⟨i,j,k,ij,jk,hit⟩ := h₂ S L R interior left right h'
    obtain ⟨x,y,z⟩ := no_or3 _ _ _ hit
    exact forbid5 packet cap _ _ _ _ _ (lo i) (lt ij) (lt jk) (hi k) x y z

private theorem sign_of_positive_linear_combination {x y z u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (h : u*z = v*x + w*y)
    (hs : decide (0 < x) = decide (0 < y)) :
    decide (0 < z) = decide (0 < x) := by
  by_cases hx : 0 < x
  · have hy : 0 < y := of_decide_eq_true (by simpa [hx] using hs.symm)
    have hz : 0 < z := pos_of_mul_pos_right
      (h.symm ▸ add_pos (mul_pos hv hx) (mul_pos hw hy)) hu.le
    simp [hx, hz]
  · have hy : ¬ 0 < y := of_decide_eq_false (by simpa [hx] using hs.symm)
    have hprod : u*z ≤ 0 := by
      rw [h]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hv.le (le_of_not_gt hx))
        (mul_nonpos_of_nonneg_of_nonpos hw.le (le_of_not_gt hy))
    have hz : ¬ 0 < z := fun hz => (not_lt_of_ge hprod) (mul_pos hu hz)
    simp [hx, hz]

private theorem indexed_position {n : ℕ} {Q : Finset (ℝ × ℝ)} (hcard : Q.card = n)
    (hinj : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) :
    ∃ p : Fin n → ℝ × ℝ, (∀ i, p i ∈ Q) ∧ StrictMono (fun i => (p i).1) := by
  let X := Q.image Prod.fst
  have hc : X.card = n := (Finset.card_image_of_injOn hinj).trans hcard
  let x := X.orderEmbOfFin hc
  have hx (i : Fin n) : ∃ a ∈ Q, a.1 = x i :=
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem X hc i)
  choose p hp hpx using hx
  exact ⟨p,hp,fun i j hij => by change (p i).1 < (p j).1; rw [hpx,hpx]; exact x.strictMono hij⟩

set_option maxHeartbeats 650000 in
theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R2_H2_R2.H1 := by
  intro h₁ h₂ Q card inj gp noCap _
  obtain ⟨p,hp,hx⟩ := indexed_position card inj
  have hp' : Function.Injective p := fun _ _ h => hx.injective (congrArg Prod.fst h)
  let det (a b c : Fin 16) : ℝ :=
    ((p b).1 - (p a).1) * ((p c).2 - (p b).2) - ((p b).2 - (p a).2) * ((p c).1 - (p b).1)
  let s (a b c : Fin 16) := decide (0 < det a b c)
  have image (Y : Finset (Fin 16)) : Y.image p ⊆ Q := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hp i
  by_contra noSix
  apply two_ends h₁ h₂ s
  · intro a b c d ab bc cd
    have hab : (p a).1 < (p b).1 := hx ab
    have hbc : (p b).1 < (p c).1 := hx bc
    have hcd : (p c).1 < (p d).1 := hx cd
    dsimp only [s]
    refine ⟨fun h => ⟨?_, ?_⟩, ?_, ?_⟩
    · apply sign_of_positive_linear_combination (u := (p c).1 - (p b).1)
        (v := (p d).1 - (p b).1) (w := (p b).1 - (p a).1)
        (by linarith) (by linarith) (by linarith) _ h
      dsimp only [det]; ring
    · apply sign_of_positive_linear_combination (u := (p c).1 - (p b).1)
        (v := (p d).1 - (p c).1) (w := (p c).1 - (p a).1)
        (by linarith) (by linarith) (by linarith) _ h
      dsimp only [det]; ring
    · intro h
      apply sign_of_positive_linear_combination (u := (p c).1 - (p a).1)
        (v := (p d).1 - (p a).1) (w := (p b).1 - (p a).1)
        (by linarith) (by linarith) (by linarith) _ h
      dsimp only [det]; ring
    · intro h
      apply sign_of_positive_linear_combination (u := (p d).1 - (p b).1)
        (v := (p d).1 - (p c).1) (w := (p d).1 - (p a).1)
        (by linarith) (by linarith) (by linarith) _ h
      dsimp only [det]; ring
  · rintro ⟨Y,size,neg⟩
    refine noCap ⟨Y.image p, image Y, (card_image_of_injective _ hp').trans size, ?_⟩
    intro x hx' y hy z hz xy yz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    have hn := neg a ha b hb c hc (hx.lt_iff_lt.mp xy) (hx.lt_iff_lt.mp yz)
    have hn' : ¬ 0 < det a b c := of_decide_eq_false hn
    exact lt_of_le_of_ne (le_of_not_gt hn') (gp _ (hp a) _ (hp b) _ (hp c) xy yz)
  · rintro ⟨Y,size,stable⟩
    refine noSix ⟨Y.image p, image Y, (card_image_of_injective _ hp').trans size, ?_⟩
    intro y hy conflict
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨x,hx',z,hz,xv,vz,neg⟩ := conflict.1
    obtain ⟨a,ha,c,hc,av,vc,pos⟩ := conflict.2
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hc
    have he := stable v hv i hi j hj k hk l hl (hx.lt_iff_lt.mp xv)
      (hx.lt_iff_lt.mp vz) (hx.lt_iff_lt.mp av) (hx.lt_iff_lt.mp vc)
    have hpv : 0 < det k v l := pos
    have his : 0 < det i v j := of_decide_eq_true (he.trans (decide_eq_true hpv))
    exact (not_lt_of_ge his.le) neg

end OMA.R_Erdos107_erdos_107_R1_H1_R2_H2_R2_H1_R1
