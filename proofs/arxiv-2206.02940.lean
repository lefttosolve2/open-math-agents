import OMAStatements.S_arxiv_2206_02940
import Mathlib

/-!
# A cubic infection sequence for the tetrahedron process

Refutes Noel and Ranganathan's Conjecture 25. The construction follows the
layered argument of Espuny Díaz, Janzer, Kronenberg and Lada
(https://arxiv.org/abs/2209.02015), with separate paths of private vertices
connecting the bottom lanes and the top phases.

Within a phase, a top vertex is joined to successive pairs on the lower
levels. The two consecutive pairs and their fixed third pair form a lower
triangle. Successive phases are connected by a path of overlapping
tetrahedra. The contact lemma identifies every tetrahedron that can add
an edge, so the infection advances exactly one position per round.
-/

namespace Bootstrap

open OMA.S_arxiv_2206_02940 (step)

private def tri {V : Type*} [DecidableEq V] (a b c : V) : Finset V := {a,b,c}

private theorem four_faces {V : Type*} [DecidableEq V] {a b c d : V}
    (ht : ({a,b,c,d} : Finset V).card = 4)
    {F : Finset V} (hF : F ⊆ ({a,b,c,d} : Finset V)) (hc : F.card = 3) :
    F = tri a b c ∨ F = tri a b d ∨ F = tri a c d ∨ F = tri b c d := by
  have hex (x y z : V) (h : F ⊆ ({x,y,z} : Finset V)) : F = tri x y z := by
    apply Finset.eq_of_subset_of_card_le h
    apply le_trans (Finset.card_insert_le _ _)
    calc
      _ ≤ (Finset.card ({z} : Finset V) + 1) + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ = _ := by simp [hc]
  by_cases ha : a ∈ F
  · by_cases hb : b ∈ F
    · by_cases hc' : c ∈ F
      · by_cases hd : d ∈ F
        · have heq : F = ({a,b,c,d} : Finset V) := by
            apply Finset.Subset.antisymm hF
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          rw [heq, ht] at hc
          omega
        · left
          apply hex
          intro x hx
          have h := hF hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          aesop
      · right; left
        apply hex
        intro x hx
        have h := hF hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        aesop
    · right; right; left
      apply hex
      intro x hx
      have h := hF hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      aesop
  · right; right; right
    apply hex
    intro x hx
    have h := hF hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
    aesop

private def Face {V : Type*} (e T : Finset V) : Prop := e.card = 3 ∧ e ⊆ T

private def Ready {V : Type*} (G : Set (Finset V)) (e T : Finset V) : Prop :=
  T.card = 4 ∧ Face e T ∧ ∀ f, Face f T → f ≠ e → f ∈ G

private theorem step_of_ready {V : Type*} {G : Set (Finset V)} {e T : Finset V}
    (h : Ready G e T) : e ∈ step G :=
  Or.inr ⟨h.2.1.1, T, h.1, h.2.1.2, fun f hf hfs hfe => h.2.2 f ⟨hf,hfs⟩ hfe⟩

private theorem support_pair {V : Type*} [DecidableEq V] {G : Set (Finset V)}
    {e T : Finset V} (h : Ready G e T)
    {a b : V} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    ∃ f ∈ G, a ∈ f ∧ b ∈ f := by
  let X := (T.erase a).erase b
  have hb' : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hab.symm,hb⟩
  have hX : X.card = 2 := by
    simp [X, Finset.card_erase_of_mem, ha, hb', h.1]
  obtain ⟨c,d,hcd,hXeq⟩ := Finset.card_eq_two.mp hX
  have get (x : V) (hx : x ∈ X) : x ≠ b ∧ x ≠ a ∧ x ∈ T := by
    simpa [X, Finset.mem_erase] using hx
  have hc := get c (by simp [hXeq])
  have hd := get d (by simp [hXeq])
  have hface (x : V) (hx : x ≠ b ∧ x ≠ a ∧ x ∈ T) : Face (tri a b x) T :=
    ⟨Finset.card_eq_three.mpr ⟨a,b,x,hab,hx.2.1.symm,hx.1.symm,rfl⟩,
      by simp [tri, Finset.insert_subset_iff, ha, hb, hx.2.2]⟩
  have hne : tri a b c ≠ tri a b d := by
    intro he
    have hm : c ∈ tri a b d := he ▸ (by simp [tri] : c ∈ tri a b c)
    simp [tri, hc.1, hc.2.1, hcd] at hm
  by_cases hec : tri a b c = e
  · exact ⟨tri a b d, h.2.2 _ (hface d hd) (fun hd => hne (hec.trans hd.symm)),
      by simp [tri], by simp [tri]⟩
  · exact ⟨tri a b c, h.2.2 _ (hface c hc) hec, by simp [tri], by simp [tri]⟩


/-- Fixed triples and an ordered list of triples that become infected. -/
private structure Course (V : Type*) where
  fixed : Set (Finset V)
  edge : ℕ → Finset V
  last : ℕ
  fixed_card : ∀ e ∈ fixed, e.card = 3
  edge_card : ∀ i ≤ last, (edge i).card = 3
  edge_not_fixed : ∀ i ≤ last, edge i ∉ fixed
  edge_inj : ∀ i ≤ last, ∀ j ≤ last, edge i = edge j → i = j
  advances : ∀ i < last, ∃ T, Ready (fixed ∪ {edge i}) (edge (i + 1)) T
  no_shortcut : ∀ e T, Ready (fixed ∪ {f | ∃ i ≤ last, edge i = f}) e T →
    e ∈ fixed ∨ ∃ i ≤ last, edge i = e ∧
      (i = 0 ∨ (∃ f, Face f T ∧ f ≠ e ∧ f = edge (i - 1)) ∨
        (∃ f, Face f T ∧ f ≠ e ∧ f = edge (i + 1) ∧ i < last))

private def Course.stage {V : Type*} (P : Course V) (t : ℕ) : Set (Finset V) :=
  P.fixed ∪ {e | ∃ i ≤ P.last, i ≤ t ∧ P.edge i = e}

private theorem Course.stage_step {V : Type*} (P : Course V) (t : ℕ) :
    step (P.stage t) = P.stage (t + 1) := by
  apply Set.Subset.antisymm
  · intro e h
    rcases h with h | ⟨hc,T,hT,he,h⟩
    · rcases h with hf | ⟨i,hi,hit,rfl⟩
      · exact Or.inl hf
      · exact Or.inr ⟨i,hi,by omega,rfl⟩
    · have hr : Ready (P.fixed ∪ {f | ∃ i ≤ P.last, P.edge i = f}) e T :=
        ⟨hT,⟨hc,he⟩,fun f hf hfe => by
          rcases h f hf.1 hf.2 hfe with h | ⟨i,hi,_,rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨i,hi,rfl⟩⟩
      rcases P.no_shortcut e T hr with h | ⟨i,hi,rfl,hpred⟩
      · exact Or.inl h
      · refine Or.inr ⟨i,hi,?_,rfl⟩
        rcases hpred with rfl | ⟨f,hf,hne,rfl⟩ | ⟨f,hf,hne,rfl,his⟩
        · omega
        · rcases h _ hf.1 hf.2 hne with hfix | ⟨j,hj,hjt,heq⟩
          · exact (P.edge_not_fixed _ (by omega) hfix).elim
          · have := P.edge_inj _ hj _ (by omega) heq
            omega
        · rcases h _ hf.1 hf.2 hne with hfix | ⟨j,hj,hjt,heq⟩
          · exact (P.edge_not_fixed _ (by omega) hfix).elim
          · have := P.edge_inj _ hj _ (by omega) heq
            omega
  · intro e h
    rcases h with hfix | ⟨i,hi,hit,rfl⟩
    · exact Or.inl (Or.inl hfix)
    · by_cases hle : i ≤ t
      · exact Or.inl (Or.inr ⟨i,hi,hle,rfl⟩)
      · have heq : i = t + 1 := by omega
        subst i
        obtain ⟨T,hT⟩ := P.advances t (by omega)
        apply step_of_ready (T := T)
        refine ⟨hT.1,hT.2.1,fun f hf hne => ?_⟩
        rcases hT.2.2 _ hf hne with hh | hh
        · exact Or.inl hh
        · have hEq : f = P.edge t := hh
          exact Or.inr ⟨t,by omega,le_rfl,hEq.symm⟩

private theorem Course.run {V : Type*} (P : Course V) (t : ℕ) :
    (step^[t]) (P.stage 0) = P.stage t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, P.stage_step]

private theorem Course.not_stable {V : Type*} (P : Course V) {t : ℕ} (ht : t < P.last) :
    step ((step^[t]) (P.stage 0)) ≠ (step^[t]) (P.stage 0) := by
  rw [P.run, P.stage_step]
  intro heq
  have hm : P.edge (t + 1) ∈ P.stage (t + 1) := Or.inr ⟨t + 1,by omega,le_rfl,rfl⟩
  rw [heq] at hm
  rcases hm with hfix | ⟨i,hi,hit,heq⟩
  · exact P.edge_not_fixed _ (by omega) hfix
  · have := P.edge_inj _ hi _ (by omega) heq
    omega


/-! ## The layered construction -/
private inductive Node where
  | top (i : ℕ)
  | bottom (j : ℕ)
  | middle (l : ℕ)
  | turn (j : ℕ) (a : Fin 4)
  | transfer (i : ℕ) (a : Fin 9)
  deriving DecidableEq

private def pair {V : Type*} [DecidableEq V] (a b : V) : Finset V := {a,b}
private def quad {V : Type*} [DecidableEq V] (a b c d : V) : Finset V := {a,b,c,d}

private def turnNode (n j p : ℕ) : Node :=
  match p with
  | 0 => .bottom j
  | 1 => .middle (2*n)
  | 2 => .turn j 0
  | 3 => .turn j 1
  | 4 => .turn j 2
  | 5 => .turn j 3
  | 6 => .bottom (j+1)
  | _ => .middle 0

private def transferNode (n i p : ℕ) : Node :=
  match p with
  | 0 => .top i
  | 1 => .bottom (n-1)
  | 2 => .middle (2*n)
  | 12 => .top (i+1)
  | 13 => .bottom 0
  | 14 => .middle 0
  | p => .transfer i ⟨(p-3)%9, Nat.mod_lt _ (by decide)⟩

private def color : Node → Fin 4
  | .top _ => 3
  | .bottom _ => 0
  | .middle l => ⟨1 + l % 2, by omega⟩
  | .turn _ a => ⟨(a.val+2)%3, by omega⟩
  | .transfer _ a => ⟨(a.val+6)%4, by omega⟩

private def laneWidth (n : ℕ) := 2*n+6
private def laneLast (n : ℕ) := (n-1) * laneWidth n + 2*n
private def phaseWidth (n : ℕ) := laneLast n + 12
private def courseLast (n : ℕ) := (n-1) * phaseWidth n + laneLast n

private def routePair (n l : ℕ) : Finset Node :=
  let j := l / laneWidth n
  let a := l % laneWidth n
  if a ≤ 2*n then pair (.bottom j) (.middle a)
  else pair (turnNode n j (a-2*n)) (turnNode n j (a-2*n+1))

private def transferFace (n i p : ℕ) : Finset Node :=
  tri (transferNode n i p) (transferNode n i (p+1)) (transferNode n i (p+2))

private def routeFace (n s : ℕ) : Finset Node :=
  let i := s / phaseWidth n
  let l := s % phaseWidth n
  if l ≤ laneLast n then insert (.top i) (routePair n l)
  else transferFace n i (l-laneLast n)

private inductive LowerFace (n : ℕ) : Finset Node → Prop
  | lane (j l : ℕ) (hj : j < n) (hl : l < 2*n) :
      LowerFace n (tri (.bottom j) (.middle l) (.middle (l+1)))
  | turn (j p : ℕ) (hj : j+1 < n) (hp : p < 6) :
      LowerFace n (tri (turnNode n j p) (turnNode n j (p+1)) (turnNode n j (p+2)))

private inductive FixedPair (n : ℕ) : Finset Node → Prop
  | lane (l : ℕ) (hl : l < 2*n) : FixedPair n (pair (.middle l) (.middle (l+1)))
  | turn (j p : ℕ) (hj : j+1 < n) (hp : p < 6) :
      FixedPair n (pair (turnNode n j p) (turnNode n j (p+2)))

private inductive FixedFace (n : ℕ) : Finset Node → Prop
  | lower {e : Finset Node} : LowerFace n e → FixedFace n e
  | top {e : Finset Node} (i : ℕ) (hi : i < n) : FixedPair n e →
      FixedFace n (insert (.top i) e)
  | transferL (i p : ℕ) (hi : i+1 < n) (hp : p < 12) :
      FixedFace n (tri (transferNode n i p) (transferNode n i (p+1)) (transferNode n i (p+3)))
  | transferR (i p : ℕ) (hi : i+1 < n) (hp : p < 12) :
      FixedFace n (tri (transferNode n i p) (transferNode n i (p+2)) (transferNode n i (p+3)))

private theorem turn_cases {p : ℕ} (hp : p < 8) :
    p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega

private theorem color_turn (n j p : ℕ) (hp : p < 8) :
    (color (turnNode n j p)).val = p % 3 := by
  rcases turn_cases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [turnNode,color]

private theorem color_transfer (n i p : ℕ) (hp : p < 15) :
    (color (transferNode n i p)).val = (p+3) % 4 := by
  interval_cases p <;> simp [transferNode,color]

private theorem turn_inj (n j : ℕ) (hn : 0 < n) :
    Set.InjOn (turnNode n j) (Set.Iio 8) := by
  intro p hp q hq heq
  change p < 8 at hp
  change q < 8 at hq
  rcases turn_cases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases turn_cases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [turnNode]


private theorem div_mod_at {w j a : ℕ} (ha : a < w) :
    (j*w+a) / w = j ∧ (j*w+a) % w = a := by
  have hw : 0 < w := by omega
  constructor
  · rw [Nat.mul_comm j w, Nat.add_comm, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt ha]
    simp
  · rw [Nat.mul_comm j w, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private theorem routePair_lane (n j a : ℕ) (ha : a ≤ 2*n) :
    routePair n (j*laneWidth n+a) = pair (.bottom j) (.middle a) := by
  have hw : a < laneWidth n := by unfold laneWidth; omega
  simp [routePair, (div_mod_at hw).1, (div_mod_at hw).2, ha]

private theorem pair_comm {V : Type*} [DecidableEq V] (a b : V) : pair a b = pair b a := by
  ext x
  simp [pair,or_comm]

private theorem routePair_turn (n j p : ℕ) (hp : p ≤ 6) :
    routePair n (j*laneWidth n + (2*n+p)) =
        pair (turnNode n j p) (turnNode n j (p+1)) := by
  rcases eq_or_lt_of_le hp with rfl | hp
  · have hEq : j*laneWidth n + (2*n+6) = (j+1)*laneWidth n + 0 := by
      rw [Nat.add_mul, one_mul, Nat.add_zero]
      rfl
    rw [hEq,routePair_lane n (j+1) 0 (by omega)]
    rfl
  · by_cases hzero : p = 0
    · subst p
      rw [Nat.add_zero, routePair_lane n j (2*n) (by omega)]
      rfl
    have hw : 2*n+p < laneWidth n := by unfold laneWidth; omega
    simp only [routePair,(div_mod_at hw).1,(div_mod_at hw).2]
    rw [if_neg (by omega : ¬ 2*n+p ≤ 2*n)]
    congr 2 <;> omega

private theorem lane_index {n j a : ℕ} (hn : 0 < n) (hj : j < n) (ha : a ≤ 2*n) :
    j*laneWidth n+a ≤ laneLast n := by
  apply Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) ha

private theorem turn_index {n j p : ℕ} (hj : j+1 < n) (hp : p ≤ 6) :
    j*laneWidth n+(2*n+p) ≤ laneLast n := by
  have he : j*laneWidth n+(2*n+6) = (j+1)*laneWidth n := by
    rw [Nat.add_mul, one_mul]
    rfl
  have hm := Nat.mul_le_mul_right (laneWidth n) (show j+1 ≤ n-1 by omega)
  unfold laneLast
  omega

private theorem index_cases {n l : ℕ} (hn : 0 < n) (hl : l ≤ laneLast n) :
    (∃ j a, j < n ∧ a ≤ 2*n ∧ l = j*laneWidth n+a) ∨
      ∃ j p, j+1 < n ∧ 1 ≤ p ∧ p ≤ 5 ∧ l = j*laneWidth n+(2*n+p) := by
  let j := l / laneWidth n
  let a := l % laneWidth n
  have hw : 0 < laneWidth n := by unfold laneWidth; omega
  have hdiv : j*laneWidth n + a = l := by
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.mod_add_div _ _
  have ha := Nat.mod_lt l hw
  change a < laneWidth n at ha
  have hj : j ≤ n-1 := by
    by_contra hj
    have hm := Nat.mul_le_mul_right (laneWidth n) (show n-1+1 ≤ j by omega)
    rw [Nat.add_mul, one_mul] at hm
    unfold laneLast at hl
    unfold laneWidth at *
    omega
  by_cases h : a ≤ 2*n
  · exact Or.inl ⟨j,a,by omega,h,hdiv.symm⟩
  · have hj' : j+1<n := by
      by_contra hj'
      have hEq : j = n-1 := by omega
      rw [hEq] at hdiv
      unfold laneLast at hl
      omega
    have hEq : a = 2*n+(a-2*n) := by omega
    have hp : 1 ≤ a-2*n ∧ a-2*n ≤ 5 := by unfold laneWidth at ha; omega
    exact Or.inr ⟨j,a-2*n,hj',hp.1,hp.2,by rw [←hEq,hdiv]⟩

private theorem pair_eq_pair {V : Type*} [DecidableEq V] {a b c d : V} :
    pair a b = pair c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ pair c d := h ▸ (by simp [pair] : a ∈ pair a b)
    have hb : b ∈ pair c d := h ▸ (by simp [pair] : b ∈ pair a b)
    have hc : c ∈ pair a b := h.symm ▸ (by simp [pair] : c ∈ pair c d)
    have hd : d ∈ pair a b := h.symm ▸ (by simp [pair] : d ∈ pair c d)
    simp only [pair,Finset.mem_insert,Finset.mem_singleton] at *
    aesop
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact pair_comm _ _

private theorem routePair_not_fixed {n l : ℕ} (hn : 0 < n) (hl : l ≤ laneLast n) :
    ¬ FixedPair n (routePair n l) := by
  intro h
  rcases index_cases hn hl with ⟨j,a,_,ha,rfl⟩ | ⟨j,p,_,hp,hp',rfl⟩
  · rw [routePair_lane _ _ _ ha] at h
    generalize he : pair (Node.bottom j) (Node.middle a) = e at h
    cases h with
    | lane b hb => simp [pair_eq_pair] at he
    | turn j' p' hj hp'' =>
        interval_cases p' <;> simp [turnNode,pair_eq_pair] at he
  · rw [routePair_turn _ _ _ (by omega)] at h
    generalize he : pair (turnNode n j p) (turnNode n j (p+1)) = e at h
    cases h with
    | lane b hb => interval_cases p <;> simp [turnNode,pair_eq_pair] at he
    | turn j' p' hj hp'' =>
        interval_cases p <;> interval_cases p' <;> simp [turnNode,pair_eq_pair] at he

private theorem routePair_inj {n a b : ℕ} (hn : 0 < n)
    (ha : a ≤ laneLast n) (hb : b ≤ laneLast n) (he : routePair n a = routePair n b) :
    a = b := by
  rcases index_cases hn ha with ⟨j,a,_,ha',rfl⟩ | ⟨j,p,_,hp,hp',rfl⟩ <;>
    rcases index_cases hn hb with ⟨l,b,_,hb',rfl⟩ | ⟨l,q,_,hq,hq',rfl⟩
  · rw [routePair_lane _ _ _ ha',routePair_lane _ _ _ hb'] at he
    simp [pair_eq_pair] at he
    rcases he with ⟨rfl,rfl⟩
    rfl
  · rw [routePair_lane _ _ _ ha',routePair_turn _ _ _ (by omega)] at he
    interval_cases q <;> simp [pair_eq_pair,turnNode] at he
  · rw [routePair_turn _ _ _ (by omega),routePair_lane _ _ _ hb'] at he
    interval_cases p <;> simp [pair_eq_pair,turnNode] at he
  · rw [routePair_turn _ _ _ (by omega),routePair_turn _ _ _ (by omega)] at he
    interval_cases p <;> interval_cases q <;> simp [pair_eq_pair,turnNode] at he ⊢ <;> omega

private def PairFrame (n l : ℕ) (a b c : Node) : Prop :=
  l < laneLast n ∧ routePair n l = pair a b ∧ routePair n (l+1) = pair b c ∧
    FixedPair n (pair a c) ∧ LowerFace n (tri a b c)

private theorem lane_before_last {n j a : ℕ} (hj : j < n) (ha : a < 2*n) :
    j*laneWidth n+a < laneLast n := by
  have hm := Nat.mul_le_mul_right (laneWidth n) (show j ≤ n-1 by omega)
  unfold laneLast
  omega

private theorem turn_before_last {n j p : ℕ} (hj : j+1 < n) (hp : p < 6) :
    j*laneWidth n+(2*n+p) < laneLast n := by
  have h := turn_index hj (show p+1 ≤ 6 by omega)
  omega

private theorem tri_swap {V : Type*} [DecidableEq V] (a b c : V) :
    tri a b c = tri b a c := by
  ext x
  simp [tri,or_left_comm]

private theorem lane_frame {n j a : ℕ} (hj : j < n) (ha : a < 2*n) :
    PairFrame n (j*laneWidth n+a) (.middle a) (.bottom j) (.middle (a+1)) := by
  refine ⟨lane_before_last hj ha,?_,?_,FixedPair.lane a ha,?_⟩
  · rw [routePair_lane _ _ _ (by omega),pair_comm]
  · rw [Nat.add_assoc,routePair_lane _ _ _ (by omega)]
  · rw [tri_swap]
    exact LowerFace.lane j a hj ha

private theorem turn_frame {n j p : ℕ} (hj : j+1 < n) (hp : p < 6) :
    PairFrame n (j*laneWidth n+(2*n+p))
      (turnNode n j p) (turnNode n j (p+1)) (turnNode n j (p+2)) := by
  refine ⟨turn_before_last hj hp,routePair_turn _ _ _ (by omega),?_,
    FixedPair.turn j p hj hp,LowerFace.turn j p hj hp⟩
  rw [Nat.add_assoc, Nat.add_assoc,routePair_turn _ _ _ (by omega)]

private theorem lowerFace_frame {n : ℕ} {e : Finset Node} (h : LowerFace n e) :
    ∃ l a b c, PairFrame n l a b c ∧ e = tri a b c := by
  cases h with
  | lane j a hj ha =>
    exact ⟨_,_,_,_,lane_frame hj ha,tri_swap _ _ _⟩
  | turn j p hj hp =>
    exact ⟨_,_,_,_,turn_frame hj hp,rfl⟩

private theorem routePair_frame {n l : ℕ} (hn : 0 < n) (hl : l < laneLast n) :
    ∃ a b c, PairFrame n l a b c := by
  rcases index_cases hn hl.le with ⟨j,a,hj,ha,rfl⟩ | ⟨j,p,hj,hp,hp',rfl⟩
  · rcases eq_or_lt_of_le ha with rfl | ha
    · have hj' : j+1 < n := by
        by_contra h
        have he : j = n-1 := by omega
        subst j
        exact (lt_irrefl _) hl
      exact ⟨_,_,_,by simpa only [Nat.add_zero] using turn_frame hj' (p:=0) (by decide)⟩
    · exact ⟨_,_,_,lane_frame hj ha⟩
  · exact ⟨_,_,_,turn_frame hj (by omega)⟩

private theorem routeFace_lane {n i l : ℕ} (hl : l ≤ laneLast n) :
    routeFace n (i*phaseWidth n+l) = insert (.top i) (routePair n l) := by
  have hw : l < phaseWidth n := by unfold phaseWidth; omega
  simp [routeFace, (div_mod_at hw).1, (div_mod_at hw).2, hl]

private theorem routeFace_transfer {n i p : ℕ} (hn : 0 < n) (hp : p ≤ 12) :
    routeFace n (i*phaseWidth n+(laneLast n+p)) = transferFace n i p := by
  rcases eq_or_lt_of_le hp with rfl | hp
  · have he : i*phaseWidth n+(laneLast n+12) = (i+1)*phaseWidth n+0 := by
      rw [Nat.add_mul,one_mul,Nat.add_zero]
      rfl
    rw [he, routeFace_lane (by omega),show 0 = 0*laneWidth n+0 by simp,
      routePair_lane _ _ _ (by omega)]
    rfl
  · by_cases hzero : p = 0
    · subst p
      rw [Nat.add_zero, routeFace_lane le_rfl]
      unfold laneLast
      rw [routePair_lane _ _ _ (by omega)]
      rfl
    have hw : laneLast n+p < phaseWidth n := by unfold phaseWidth; omega
    simp only [routeFace,(div_mod_at hw).1,(div_mod_at hw).2]
    rw [if_neg (by omega : ¬ laneLast n+p ≤ laneLast n)]
    congr 1
    omega

private theorem phase_index {n i l : ℕ} (hi : i < n) (hl : l ≤ laneLast n) :
    i*phaseWidth n+l ≤ courseLast n :=
  Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) hl

private theorem transfer_index {n i p : ℕ} (hi : i+1 < n) (hp : p ≤ 12) :
    i*phaseWidth n+(laneLast n+p) ≤ courseLast n := by
  have he : i*phaseWidth n+(laneLast n+12) = (i+1)*phaseWidth n := by
    rw [Nat.add_mul,one_mul]
    rfl
  have hm := Nat.mul_le_mul_right (phaseWidth n) (show i+1 ≤ n-1 by omega)
  unfold courseLast
  omega

private theorem course_cases {n s : ℕ} (hn : 0 < n) (hs : s ≤ courseLast n) :
    (∃ i l, i < n ∧ l ≤ laneLast n ∧ s = i*phaseWidth n+l) ∨
      ∃ i p, i+1 < n ∧ 1 ≤ p ∧ p ≤ 11 ∧ s = i*phaseWidth n+(laneLast n+p) := by
  let i := s / phaseWidth n
  let l := s % phaseWidth n
  have hw : 0 < phaseWidth n := by unfold phaseWidth; omega
  have hdiv : i*phaseWidth n+l = s := by
    rw [Nat.mul_comm,Nat.add_comm]
    exact Nat.mod_add_div _ _
  have hl := Nat.mod_lt s hw
  change l < phaseWidth n at hl
  have hi : i ≤ n-1 := by
    by_contra hi
    have hm := Nat.mul_le_mul_right (phaseWidth n) (show n-1+1 ≤ i by omega)
    rw [Nat.add_mul,one_mul] at hm
    unfold courseLast at hs
    unfold phaseWidth at *
    omega
  by_cases h : l ≤ laneLast n
  · exact Or.inl ⟨i,l,by omega,h,hdiv.symm⟩
  · have hi' : i+1 < n := by
      by_contra hi'
      have hEq : i = n-1 := by omega
      rw [hEq] at hdiv
      unfold courseLast at hs
      omega
    have hEq : l = laneLast n+(l-laneLast n) := by omega
    have hp : 1 ≤ l-laneLast n ∧ l-laneLast n ≤ 11 := by unfold phaseWidth at hl; omega
    exact Or.inr ⟨i,l-laneLast n,hi',hp.1,hp.2,by rw [←hEq,hdiv]⟩


/-! ## Locating tetrahedra from their pairwise contacts -/
private theorem window_of_diameter {V : Type*} [DecidableEq V] (idx : ℕ → V)
    (len r : ℕ) (S : Finset V) (hc : S.card = r+1) (hinj : Set.InjOn idx (Set.Iio len))
    (hcover : ∀ x ∈ S, ∃ p < len, idx p = x)
    (hdiam : ∀ p q, p < len → q < len → idx p ∈ S → idx q ∈ S → q ≤ p+r) :
    ∃ p, p+r < len ∧ S = (Finset.Icc p (p+r)).image idx := by
  classical
  let I := (Finset.range len).filter (fun p => idx p ∈ S)
  have him : I.image idx = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hp).2
    · intro hx
      obtain ⟨p,hp,rfl⟩ := hcover x hx
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp,hx⟩,rfl⟩
  have hcard : I.card = r+1 := by
    rw [←hc,←him,Finset.card_image_of_injOn]
    intro p hp q hq h
    exact hinj (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hq).1) h
  have hI : I.Nonempty := Finset.card_pos.mp (by omega)
  let p := I.min' hI
  have hp : p ∈ I := Finset.min'_mem _ _
  have hsub : I ⊆ Finset.Icc p (p+r) := by
    intro q hq
    exact Finset.mem_Icc.mpr ⟨I.min'_le q hq,
      hdiam p q (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
        (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2⟩
  have hIcc : I = Finset.Icc p (p+r) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcard,Nat.card_Icc]
    omega
  have ht : p+r ∈ I := hIcc ▸ Finset.mem_Icc.mpr (by omega)
  exact ⟨p,Finset.mem_range.mp (Finset.mem_filter.mp ht).1,by rw [←hIcc,him]⟩

private def TightPair {V : Type*} (idx : ℕ → V) (len width : ℕ) (a b : V) : Prop :=
  ∃ p < len, ∃ q < len, idx p = a ∧ idx q = b ∧ p ≤ q+width ∧ q ≤ p+width

private theorem anchored_window {V : Type*} [DecidableEq V] (idx : ℕ → V)
    {len r left right : ℕ} {S : Finset V} {a : ℕ}
    (hc : S.card = r+1) (hinj : Set.InjOn idx (Set.Iio len))
    (ha : idx a ∈ S) (hal : a < len) (hav : left ≤ a ∧ a < right)
    (hlen : len ≤ right+r) (hleft : left ≤ r) (hsep : left+2*r ≤ right)
    (hpair : ∀ p, left ≤ p → p < right → p < len → idx p ∈ S →
      ∀ y ∈ S, y ≠ idx p → TightPair idx len r (idx p) y) :
    ∃ p, p+r < len ∧ S = (Finset.Icc p (p+r)).image idx := by
  have hloc (y : V) (hy : y ∈ S) :
      ∃ p < len, idx p = y ∧ p ≤ a+r ∧ a ≤ p+r := by
    by_cases he : y = idx a
    · exact ⟨a,hal,he.symm,by omega,by omega⟩
    obtain ⟨p,hp,q,hq,hp',hq',h₁,h₂⟩ := hpair a hav.1 hav.2 hal ha y hy he
    have he' := hinj hp hal hp'
    subst p
    exact ⟨q,hq,hq',h₂,h₁⟩
  apply window_of_diameter idx len r S hc hinj
  · intro y hy
    obtain ⟨p,hp,he,_,_⟩ := hloc y hy
    exact ⟨p,hp,he⟩
  · intro p q hp hq hpS hqS
    by_cases he : p=q
    · omega
    have hneq : idx p ≠ idx q := fun h => he (hinj hp hq h)
    by_cases hp' : left ≤ p ∧ p < right
    · obtain ⟨i,hi,j,hj,hip,hjq,_,hji⟩ := hpair p hp'.1 hp'.2 hp hpS _ hqS hneq.symm
      have hpi := hinj hi hp hip
      have hqj := hinj hj hq hjq
      omega
    by_cases hq' : left ≤ q ∧ q < right
    · obtain ⟨i,hi,j,hj,hiq,hjp,hij,_⟩ := hpair q hq'.1 hq'.2 hq hqS _ hpS hneq
      have hqi := hinj hi hq hiq
      have hpj := hinj hj hp hjp
      omega
    obtain ⟨i,hi,hip,hi₁,hi₂⟩ := hloc (idx p) hpS
    obtain ⟨j,hj,hjq,hj₁,hj₂⟩ := hloc (idx q) hqS
    have hpi := hinj hi hp hip
    have hqj := hinj hj hq hjq
    omega


private def transferPos (n i : ℕ) : Node → ℕ
  | .top j => if j = i then 0 else 12
  | .bottom j => if j = n-1 then 1 else 13
  | .middle j => if j = 2*n then 2 else 14
  | .transfer _ a => a.val+3
  | .turn _ _ => 15

private theorem transfer_pos (n i p : ℕ) (hn : 2 ≤ n) (hp : p < 15) :
    transferPos n i (transferNode n i p) = p := by
  have hz' : 0 ≠ n-1 := by omega
  interval_cases p <;> simp [transferNode,transferPos,hz']
  all_goals omega

private theorem transfer_inj (n i : ℕ) (hn : 2 ≤ n) :
    Set.InjOn (transferNode n i) (Set.Iio 15) := by
  intro p hp q hq h
  have he := congrArg (transferPos n i) h
  rw [transfer_pos _ _ _ hn hp, transfer_pos _ _ _ hn hq] at he
  exact he

private theorem transfer_private {n i p j : ℕ} {a : Fin 9} (hp : p < 15)
    (h : transferNode n i p = .transfer j a) : i = j ∧ p = a.val+3 := by
  interval_cases p <;> simp_all [transferNode, Fin.ext_iff]
  all_goals omega

private theorem transfer_private_of_index {n i p : ℕ} (hp : 3 ≤ p ∧ p < 12) :
    ∃ a : Fin 9, transferNode n i p = .transfer i a := by
  obtain ⟨h₁,h₂⟩ := hp
  interval_cases p <;> exact ⟨_,rfl⟩

private theorem turn_private {n j p k : ℕ} {a : Fin 4} (hp : p < 8)
    (h : turnNode n j p = .turn k a) : j = k ∧ p = a.val+2 := by
  interval_cases p <;> simp_all [turnNode,Fin.ext_iff]
  all_goals omega

private theorem turn_private_of_index {n j p : ℕ} (hp : 2 ≤ p ∧ p < 6) :
    ∃ a : Fin 4, turnNode n j p = .turn j a := by
  obtain ⟨h₁,h₂⟩ := hp
  interval_cases p <;> exact ⟨_,rfl⟩

private theorem color_sep_of_fin {a b : Node} (h : (color a).val ≠ (color b).val) :
    a ≠ b := fun he => h (congrArg (fun x => (color x).val) he)

private theorem image_injOn {V : Type*} [DecidableEq V] {f : ℕ → V} {n : ℕ}
    (hf : Set.InjOn f (Set.Iio n)) {A B : Finset ℕ}
    (hA : ∀ i ∈ A, i < n) (hB : ∀ i ∈ B, i < n)
    (he : A.image f = B.image f) : A = B := by
  have fwd (A B : Finset ℕ) (hA : ∀ i ∈ A, i < n) (hB : ∀ i ∈ B, i < n)
      (he : A.image f = B.image f) : A ⊆ B := by
    intro i hi
    have h : f i ∈ B.image f := he ▸ Finset.mem_image.mpr ⟨i,hi,rfl⟩
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    have e := hf (hB j hj) (hA i hi) he
    exact e ▸ hj
  exact Finset.Subset.antisymm (fwd A B hA hB he) (fwd B A hB hA he.symm)

private theorem transfer_some_private {n i p : ℕ} (hp : 1 ≤ p ∧ p ≤ 11) :
    ∃ a : Fin 9, Node.transfer i a ∈ transferFace n i p := by
  let q := max p 3
  have hq : 3 ≤ q ∧ q < 12 := by unfold q; omega
  obtain ⟨a,ha⟩ := transfer_private_of_index (n:=n) (i:=i) hq
  refine ⟨a,?_⟩
  rw [←ha]
  simp only [transferFace,tri,Finset.mem_insert,Finset.mem_singleton]
  have he : q=p ∨ q=p+1 ∨ q=p+2 := by unfold q; omega
  rcases he with he|he|he <;> simp [he]


/-- Possible contacts between two vertices on the lower levels. -/
private inductive LowerLink (n : ℕ) : Finset Node → Prop
  | lane (j l : ℕ) (hj : j < n) (hl : l ≤ 2*n) :
      LowerLink n (pair (.bottom j) (.middle l))
  | middle (l : ℕ) (hl : l < 2*n) :
      LowerLink n (pair (.middle l) (.middle (l+1)))
  | turn (j p q : ℕ) (hj : j+1 < n) (hp : p < q) (hq : q < 8) (hw : q ≤ p+2) :
      LowerLink n (pair (turnNode n j p) (turnNode n j q))

private theorem routePair_link {n l : ℕ} (hn : 0 < n) (hl : l ≤ laneLast n) :
    LowerLink n (routePair n l) := by
  rcases index_cases hn hl with ⟨j,a,hj,ha,rfl⟩ | ⟨j,p,hj,hp,hp',rfl⟩
  · rw [routePair_lane _ _ _ ha]
    exact LowerLink.lane j a hj ha
  · rw [routePair_turn _ _ _ (by omega)]
    exact LowerLink.turn j p (p+1) hj (by omega) (by omega) (by omega)

private theorem fixedPair_link {n : ℕ} {e : Finset Node} (he : FixedPair n e) :
    LowerLink n e := by
  cases he with
  | lane l hl => exact LowerLink.middle l hl
  | turn j p hj hp => exact LowerLink.turn j p (p+2) hj (by omega) (by omega) (by omega)

private def Lower (v : Node) : Prop :=
  match v with
  | .top _ | .transfer _ _ => False
  | _ => True

private theorem turn_is_lower {n j p : ℕ} (hp : p < 8) : Lower (turnNode n j p) := by
  interval_cases p <;> trivial

private theorem lower_color {v : Node} (hv : Lower v) : color v ≠ 3 := by
  cases v with
  | top => contradiction
  | transfer => contradiction
  | bottom => simp [color]
  | middle l =>
      intro he
      have h := congrArg Fin.val he
      simp [color] at h
      omega
  | turn j a =>
      intro he
      have h := congrArg Fin.val he
      simp [color] at h
      omega

private theorem link_shape {n : ℕ} {e : Finset Node} (he : LowerLink n e) :
    ∃ a b, e = pair a b ∧ Lower a ∧ Lower b ∧ color a ≠ color b := by
  cases he with
  | lane j l hj hl =>
      refine ⟨_,_,rfl,trivial,trivial,?_⟩
      intro h
      have he := congrArg Fin.val h
      simp [color] at he
      omega
  | middle l hl =>
      refine ⟨_,_,rfl,trivial,trivial,?_⟩
      intro h
      have he := congrArg Fin.val h
      simp [color] at he
      omega
  | turn j p q hj hp hq hw =>
      refine ⟨_,_,rfl,turn_is_lower (by omega),turn_is_lower hq,?_⟩
      intro h
      have he := congrArg Fin.val h
      rw [color_turn _ _ _ (by omega),color_turn _ _ _ hq] at he
      omega

private inductive Supporting (n : ℕ) : Finset Node → Prop
  | lower {e : Finset Node} : LowerFace n e → Supporting n e
  | upper {e : Finset Node} (i : ℕ) (hi : i < n) : LowerLink n e →
      Supporting n (insert (.top i) e)
  | transfer (i p q r : ℕ) (hi : i+1 < n) (hpq : p < q) (hqr : q < r)
      (hr : r < 15) (hw : r ≤ p+3) :
      Supporting n (tri (transferNode n i p) (transferNode n i q) (transferNode n i r))

private theorem fixed_support {n : ℕ} {e : Finset Node} (he : FixedFace n e) :
    Supporting n e := by
  cases he with
  | lower h => exact Supporting.lower h
  | top i hi he => exact Supporting.upper i hi (fixedPair_link he)
  | transferL i p hi hp =>
      exact Supporting.transfer i p (p+1) (p+3) hi (by omega) (by omega) (by omega) (by omega)
  | transferR i p hi hp =>
      exact Supporting.transfer i p (p+2) (p+3) hi (by omega) (by omega) (by omega) (by omega)

private theorem moving_support {n s : ℕ} (hn : 0 < n) (hs : s ≤ courseLast n) :
    Supporting n (routeFace n s) := by
  rcases course_cases hn hs with ⟨i,l,hi,hl,rfl⟩|⟨i,p,hi,hp,hp',rfl⟩
  · rw [routeFace_lane hl]
    exact Supporting.upper i hi (routePair_link hn hl)
  · rw [routeFace_transfer hn (by omega)]
    exact Supporting.transfer i p (p+1) (p+2) hi (by omega) (by omega) (by omega) (by omega)

private theorem two_of_three {V : Type*} [DecidableEq V]
    {a b c x y : V} (hx : x ∈ tri a b c) (hy : y ∈ tri a b c) (hxy : x ≠ y) :
    pair x y = pair a b ∨ pair x y = pair a c ∨ pair x y = pair b c := by
  simp only [tri,Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    simp_all only [ne_eq,not_true_eq_false,pair_eq_pair,true_or,or_true,and_self]

private inductive Contact (n : ℕ) : Finset Node → Prop
  | low {e : Finset Node} : LowerLink n e → Contact n e
  | top (i : ℕ) (a : Node) (hi : i < n) (ha : Lower a) : Contact n (pair (.top i) a)
  | transfer (i p q : ℕ) (hi : i+1 < n) (hpq : p < q) (hq : q < 15) (hw : q ≤ p+3) :
      Contact n (pair (transferNode n i p) (transferNode n i q))

private theorem contact_of_support {n : ℕ} {e : Finset Node} (he : Supporting n e)
    {a b : Node} (ha : a ∈ e) (hb : b ∈ e) (hab : a ≠ b) : Contact n (pair a b) := by
  cases he with
  | lower he =>
      cases he with
      | lane j l hj hl =>
          rcases two_of_three ha hb hab with h|h|h <;> rw [h]
          · exact Contact.low (LowerLink.lane j l hj (by omega))
          · exact Contact.low (LowerLink.lane j (l+1) hj (by omega))
          · exact Contact.low (LowerLink.middle l hl)
      | turn j p hj hp =>
          rcases two_of_three ha hb hab with h|h|h <;> rw [h] <;>
            exact Contact.low (LowerLink.turn j _ _ hj (by omega) (by omega) (by omega))
  | upper i hi he =>
      obtain ⟨x,y,rfl,hx,hy,_⟩ := link_shape he
      rcases two_of_three (a:=.top i) (b:=x) (c:=y) ha hb hab with h|h|h <;> rw [h]
      · exact Contact.top i x hi hx
      · exact Contact.top i y hi hy
      · exact Contact.low he
  | transfer i p q r hi hpq hqr hr hw =>
      rcases two_of_three ha hb hab with h|h|h <;> rw [h] <;>
        exact Contact.transfer i _ _ hi (by omega) (by omega) (by omega)

private theorem contact_color {n : ℕ} {a b : Node} (h : Contact n (pair a b)) :
    color a ≠ color b := by
  generalize he : pair a b = e at h
  have from_pair (c d : Node) (he : pair a b = pair c d) (hcd : color c ≠ color d) :
      color a ≠ color b := by
    rcases pair_eq_pair.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hcd
    · exact hcd.symm
  cases h with
  | low h =>
      obtain ⟨c,d,rfl,_,_,hcd⟩ := link_shape h
      exact from_pair c d he hcd
  | top i c hi hc => exact from_pair _ _ he (lower_color hc).symm
  | transfer i p q hi hpq hq hw =>
      apply from_pair _ _ he
      intro h
      have he' := congrArg Fin.val h
      rw [color_transfer _ _ _ (by omega),color_transfer _ _ _ (by omega)] at he'
      omega


private theorem link_turn {n j : ℕ} {c : Fin 4} {a : Node}
    (h : LowerLink n (pair (.turn j c) a)) :
    j+1 < n ∧ TightPair (turnNode n j) 8 2 (.turn j c) a := by
  generalize he : pair (.turn j c) a = e at h
  cases h with
  | lane k l hk hl => simp [pair_eq_pair] at he
  | middle l hl => simp [pair_eq_pair] at he
  | turn k p q hk hp hq hw =>
      rcases pair_eq_pair.mp he with ⟨hp',hq'⟩|⟨hq',hp'⟩
      · have he := (turn_private (by omega) hp'.symm).1
        subst k
        exact ⟨hk,p,by omega,q,hq,hp'.symm,hq'.symm,by omega,hw⟩
      · have he := (turn_private hq hq'.symm).1
        subst k
        exact ⟨hk,q,hq,p,by omega,hq'.symm,hp'.symm,hw,by omega⟩

private theorem contact_transfer {n i : ℕ} {c : Fin 9} {a : Node}
    (h : Contact n (pair (.transfer i c) a)) :
    i+1 < n ∧ TightPair (transferNode n i) 15 3 (.transfer i c) a := by
  generalize he : pair (.transfer i c) a = e at h
  cases h with
  | low h =>
      obtain ⟨x,y,rfl,hx,hy,_⟩ := link_shape h
      rcases pair_eq_pair.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        contradiction
  | top j b hj hb =>
      simp [pair_eq_pair] at he
      rcases he with ⟨rfl,rfl⟩
      exact False.elim hb
  | transfer k p q hk hp hq hw =>
      rcases pair_eq_pair.mp he with ⟨hp',hq'⟩|⟨hq',hp'⟩
      · have he := (transfer_private (by omega) hp'.symm).1
        subst k
        exact ⟨hk,p,by omega,q,hq,hp'.symm,hq'.symm,by omega,hw⟩
      · have he := (transfer_private hq hq'.symm).1
        subst k
        exact ⟨hk,q,hq,p,by omega,hq'.symm,hp'.symm,hw,by omega⟩

private theorem transfer_lower_positions {n i p : ℕ}
    (hp : p < 15) (h : Lower (transferNode n i p)) : p = 1 ∨ p = 2 ∨ p = 13 ∨ p = 14 := by
  interval_cases p <;> simp_all [transferNode,Lower]

private theorem contact_lower {n : ℕ} {a b : Node} (ha : Lower a) (hb : Lower b)
    (h : Contact n (pair a b)) : LowerLink n (pair a b) := by
  generalize he : pair a b = e at h
  cases h with
  | low h => exact he.symm ▸ h
  | top i x hi hx =>
      rcases pair_eq_pair.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> contradiction
  | transfer i p q hi hp hq hw =>
      have hLower : Lower (transferNode n i p) ∧ Lower (transferNode n i q) := by
        rcases pair_eq_pair.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨ha,hb⟩
        · exact ⟨hb,ha⟩
      rcases transfer_lower_positions (by omega) hLower.1 with rfl|rfl|rfl|rfl <;>
        rcases transfer_lower_positions hq hLower.2 with rfl|rfl|rfl|rfl <;>
        try omega
      · exact LowerLink.lane _ _ (by omega) le_rfl
      · exact LowerLink.lane _ _ (by omega) (by omega)

private theorem transfer_top_index {n i p k : ℕ} (hi : i+1<n) (hp : p < 15)
    (h : transferNode n i p = .top k) : k < n := by
  interval_cases p <;> simp_all [transferNode]
  all_goals omega

private theorem contact_top_index {n i : ℕ} {a : Node}
    (h : Contact n (pair (.top i) a)) : i < n := by
  generalize he : pair (.top i) a = e at h
  cases h with
  | low h =>
      obtain ⟨x,y,rfl,hx,hy,_⟩ := link_shape h
      rcases pair_eq_pair.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> contradiction
  | top j v hj hv =>
      rcases pair_eq_pair.mp he with ⟨h,rfl⟩|⟨h,rfl⟩
      · simpa using Node.top.inj h ▸ hj
      · subst v
        contradiction
  | transfer j p q hj hp hq hw =>
      rcases pair_eq_pair.mp he with ⟨h,_⟩|⟨h,_⟩
      · exact transfer_top_index hj (by omega) h.symm
      · exact transfer_top_index hj hq h.symm

private theorem interval_two {p : ℕ} : Finset.Icc p (p+2) = tri p (p+1) (p+2) := by
  ext x
  simp only [Finset.mem_Icc,tri,Finset.mem_insert,Finset.mem_singleton]
  omega

private theorem interval_three {p : ℕ} : Finset.Icc p (p+3) = quad p (p+1) (p+2) (p+3) := by
  ext x
  simp only [Finset.mem_Icc,quad,Finset.mem_insert,Finset.mem_singleton]
  omega

private def Clique {V : Type*} [DecidableEq V] (R : Finset V → Prop) (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → R (pair a b)

private theorem turn_triangle {n j : ℕ} {c : Fin 4} {S : Finset Node} (hn : 0 < n)
    (hc : S.card = 3) (hcl : Clique (LowerLink n) S) (ha : Node.turn j c ∈ S) :
    LowerFace n S := by
  have isJ : j+1<n := by
    obtain ⟨x,hx,hne⟩ := Finset.exists_mem_ne (show 1 < S.card by omega) (Node.turn j c)
    exact (link_turn (hcl _ ha _ hx hne.symm)).1
  have hpos : 2 ≤ c.val+2 ∧ c.val+2 < 6 := by omega
  have he : turnNode n j (c.val+2) = .turn j c := by
    have hh := c.isLt
    have hpos' : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 ∨ c.val = 3 := by omega
    rcases hpos' with h|h|h|h <;> simp [h,turnNode,Fin.ext_iff]
  obtain ⟨p,hp,hS⟩ := anchored_window (turnNode n j)
    (len:=8) (r:=2) (left:=2) (right:=6) hc (turn_inj n j hn) (he.symm ▸ ha)
    (by omega) hpos (by decide) (by decide) (by decide) (by
      intro p h₁ h₂ h₃ hm y hy hne
      obtain ⟨d,hd⟩ := turn_private_of_index (n:=n) (j:=j) ⟨h₁,h₂⟩
      have hh := hcl _ hm _ hy hne.symm
      rw [hd] at hh ⊢
      exact (link_turn hh).2)
  rw [hS,interval_two]
  simpa [tri] using LowerFace.turn j p isJ (by omega)

private theorem transfer_tetrahedron {n i : ℕ} {c : Fin 9} {T : Finset Node}
    (hn : 2 ≤ n) (hc : T.card = 4) (hcl : Clique (Contact n) T)
    (ha : Node.transfer i c ∈ T) :
    ∃ p < 12, i+1<n ∧
      T = quad (transferNode n i p) (transferNode n i (p+1))
        (transferNode n i (p+2)) (transferNode n i (p+3)) := by
  have isI : i+1<n := by
    obtain ⟨x,hx,hne⟩ := Finset.exists_mem_ne (show 1 < T.card by omega) (Node.transfer i c)
    exact (contact_transfer (hcl _ ha _ hx hne.symm)).1
  have hpos : 3 ≤ c.val+3 ∧ c.val+3 < 12 := by omega
  have he : transferNode n i (c.val+3) = .transfer i c := by
    have hp : c.val+3 < 12 := hpos.2
    obtain ⟨d,hd⟩ := transfer_private_of_index (n:=n) (i:=i) hpos
    have hval := (transfer_private (by omega) hd).2
    have he : d = c := Fin.ext (by omega)
    exact he ▸ hd
  obtain ⟨p,hp,hT⟩ := anchored_window (transferNode n i)
    (len:=15) (r:=3) (left:=3) (right:=12) hc (transfer_inj n i hn) (he.symm ▸ ha)
    (by omega) hpos (by decide) (by decide) (by decide) (by
      intro p h₁ h₂ h₃ hm y hy hne
      obtain ⟨d,hd⟩ := transfer_private_of_index (n:=n) (i:=i) ⟨h₁,h₂⟩
      have hh := hcl _ hm _ hy hne.symm
      rw [hd] at hh ⊢
      exact (contact_transfer hh).2)
  exact ⟨p,by omega,isI,by simpa [interval_three,quad] using hT⟩


private theorem middle_link {n a b : ℕ}
    (h : LowerLink n (pair (.middle a) (.middle b))) :
    (a < 2*n ∧ b = a+1) ∨ (b < 2*n ∧ a = b+1) := by
  generalize he : pair (Node.middle a) (Node.middle b) = e at h
  cases h with
  | lane j l hj hl => simp [pair_eq_pair] at he
  | middle l hl =>
      simp [pair_eq_pair] at he
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [hl]
  | turn j p q hj hp hq hw =>
      have hp' : p < 8 := by omega
      interval_cases p <;> interval_cases q <;> simp [pair_eq_pair,turnNode] at he

private theorem bottom_link {n j a : ℕ}
    (h : LowerLink n (pair (.bottom j) (.middle a))) : j < n := by
  generalize he : pair (Node.bottom j) (Node.middle a) = e at h
  cases h with
  | lane k l hk hl => simp [pair_eq_pair] at he; omega
  | middle l hl => simp [pair_eq_pair] at he
  | turn k p q hk hp hq hw =>
      have hp' : p < 8 := by omega
      interval_cases p <;> interval_cases q <;> simp [pair_eq_pair,turnNode] at he <;> omega

private theorem clique_colors {n : ℕ} {S : Finset Node} (hcl : Clique (Contact n) S) :
    (S.image color).card = S.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  by_contra hne
  exact contact_color (hcl a ha b hb hne) he

private theorem lower_triangle {n : ℕ} {S : Finset Node} (hn : 0 < n)
    (hc : S.card = 3) (hL : ∀ a ∈ S, Lower a) (hcl : Clique (LowerLink n) S) :
    LowerFace n S := by
  by_cases hturn : ∃ j c, Node.turn j c ∈ S
  · obtain ⟨j,c,h⟩ := hturn
    exact turn_triangle hn hc hcl h
  have hcc := clique_colors (n:=n) (S:=S) (fun a ha b hb h => Contact.low (hcl a ha b hb h))
  have hzero : (0 : Fin 4) ∈ S.image color := by
    by_contra h
    have hs : S.image color ⊆ ({1,2} : Finset (Fin 4)) := by
      intro c hc'
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc'
      have h3 := lower_color (hL a ha)
      have h0 : color a ≠ 0 := by intro he; exact h (he ▸ hc')
      generalize color a = c at *
      fin_cases c <;> simp_all
    have hh := Finset.card_le_card hs
    simp at hh
    omega
  obtain ⟨a,ha,h0⟩ := Finset.mem_image.mp hzero
  have hb' : ∃ j, a = .bottom j := by
    cases a with
    | top i => exact False.elim (hL _ ha)
    | transfer i p => exact False.elim (hL _ ha)
    | turn j p => exact False.elim (hturn ⟨j,p,ha⟩)
    | bottom j => exact ⟨j,rfl⟩
    | middle l =>
        have hv := congrArg Fin.val h0
        simp [color] at hv
  obtain ⟨j,rfl⟩ := hb'
  have hs : (S.erase (.bottom j)).card = 2 := by simp [Finset.card_erase_of_mem ha,hc]
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hs
  have ha' : a ∈ S.erase (.bottom j) := by simp [he]
  have hb' : b ∈ S.erase (.bottom j) := by simp [he]
  have toMid (x : Node) (hx : x ∈ S.erase (.bottom j)) : ∃ l, x = .middle l := by
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hx
    cases x with
    | top i => exact False.elim (hL _ hm)
    | transfer i p => exact False.elim (hL _ hm)
    | turn j p => exact False.elim (hturn ⟨j,p,hm⟩)
    | middle l => exact ⟨l,rfl⟩
    | bottom k =>
      have h := contact_color (Contact.low (hcl _ hm _ ha hne))
      exact False.elim (h rfl)
  obtain ⟨l,rfl⟩ := toMid a ha'
  obtain ⟨k,rfl⟩ := toMid b hb'
  have hs' : S = tri (.bottom j) (.middle l) (.middle k) := by
    rw [←Finset.insert_erase ha,he]
    rfl
  have hh := middle_link (hcl _ (Finset.mem_of_mem_erase ha') _ (Finset.mem_of_mem_erase hb') hab)
  have hj := bottom_link (hcl _ ha _ (Finset.mem_of_mem_erase ha') (by simp))
  rcases hh with ⟨hl,rfl⟩|⟨hk,rfl⟩
  · exact hs' ▸ LowerFace.lane j l hj hl
  · rw [hs']
    have e : tri (Node.bottom j) (Node.middle (k+1)) (Node.middle k) =
        tri (Node.bottom j) (Node.middle k) (Node.middle (k+1)) := by
      ext x; simp [tri,or_comm]
    rw [e]
    exact LowerFace.lane j k hj hk

private theorem ordinary_tetrahedron {n : ℕ} {T : Finset Node} (hn : 0 < n)
    (hc : T.card = 4) (hcl : Clique (Contact n) T)
    (hp : ∀ i a, Node.transfer i a ∉ T) :
    ∃ i < n, ∃ e, LowerFace n e ∧ T = insert (.top i) e := by
  have he : T.image color = Finset.univ := Finset.eq_univ_of_card (T.image color)
    (by rw [clique_colors hcl,hc]; decide)
  have hh : (3 : Fin 4) ∈ T.image color := by simp [he]
  obtain ⟨a,ha,h3⟩ := Finset.mem_image.mp hh
  have htop : ∃ i, a = .top i := by
    cases a with
    | top i => exact ⟨i,rfl⟩
    | transfer i p => exact False.elim (hp i p ha)
    | bottom j => exact False.elim (lower_color (v:=.bottom j) trivial h3)
    | middle l => exact False.elim (lower_color (v:=.middle l) trivial h3)
    | turn j p => exact False.elim (lower_color (v:=.turn j p) trivial h3)
  obtain ⟨i,rfl⟩ := htop
  let S := T.erase (.top i)
  have hS : S.card = 3 := by simp [S,Finset.card_erase_of_mem ha,hc]
  have hL (a : Node) (ha' : a ∈ S) : Lower a := by
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp ha'
    cases a with
    | transfer j p => exact hp j p hm
    | top j => exact contact_color (hcl _ hm _ ha hne) rfl
    | bottom | middle | turn => trivial
  have hh : Clique (LowerLink n) S := by
    intro a ha b hb hab
    exact contact_lower (hL a ha) (hL b hb)
      (hcl _ (Finset.mem_of_mem_erase ha) _ (Finset.mem_of_mem_erase hb) hab)
  obtain ⟨a,ha',hne⟩ := Finset.exists_mem_ne (show 1 < T.card by omega) (Node.top i)
  exact ⟨i,contact_top_index (hcl _ ha _ ha' hne.symm),S,lower_triangle hn hS hL hh,
    (Finset.insert_erase ha).symm⟩


private theorem link_lower {n : ℕ} {a b : Node} (h : LowerLink n (pair a b)) :
    Lower a ∧ Lower b := by
  obtain ⟨x,y,he,hx,hy,_⟩ := link_shape h
  rcases pair_eq_pair.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨hx,hy⟩
  · exact ⟨hy,hx⟩

private theorem tri_card {V : Type*} [DecidableEq V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (tri a b c).card = 3 :=
  Finset.card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩

private theorem quad_card {V : Type*} [DecidableEq V] {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : (quad a b c d).card = 4 :=
  Finset.card_eq_four.mpr ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩

/-- The four faces of a tetrahedron that carries one step of the infection. -/
private structure Frame (n s : ℕ) (T : Finset Node) : Prop where
  step_index : s < courseLast n
  cardinal : T.card = 4
  before : Face (routeFace n s) T
  after : Face (routeFace n (s+1)) T
  changed : routeFace n s ≠ routeFace n (s+1)
  complete : ∀ e, Face e T → FixedFace n e ∨ e = routeFace n s ∨ e = routeFace n (s+1)

private theorem backbone_frame {n i l : ℕ} {a b c : Node} (hn : 0 < n) (hi : i<n)
    (h : PairFrame n l a b c) :
    Frame n (i*phaseWidth n+l) (quad (.top i) a b c) := by
  obtain ⟨hl,hab,hbc,hac,hlo⟩ := h
  have hl₁ : l+1 ≤ laneLast n := by omega
  have habL := hab ▸ routePair_link hn hl.le
  have hbcL := hbc ▸ routePair_link hn hl₁
  have hacL := fixedPair_link hac
  have hLab := link_lower habL
  have hLbc := link_lower hbcL
  have hAB : a ≠ b := fun h => contact_color (Contact.low habL) (congrArg color h)
  have hAC : a ≠ c := fun h => contact_color (Contact.low hacL) (congrArg color h)
  have hBC : b ≠ c := fun h => contact_color (Contact.low hbcL) (congrArg color h)
  have ht (x : Node) (h : Lower x) : Node.top i ≠ x :=
    fun he => (lower_color h) (congrArg color he.symm)
  have hTa := ht a hLab.1
  have hTb := ht b hLab.2
  have hTc := ht c hLbc.2
  have hcd := quad_card hTa hTb hTc hAB hAC hBC
  have hr₀ : routeFace n (i*phaseWidth n+l) = tri (.top i) a b := by
    rw [routeFace_lane hl.le, hab]; rfl
  have hr₁ : routeFace n (i*phaseWidth n+l+1) = tri (.top i) b c := by
    rw [Nat.add_assoc,routeFace_lane hl₁,hbc]; rfl
  refine ⟨?_,hcd,?_,?_,?_,?_⟩
  · have h := phase_index hi hl₁
    omega
  · rw [hr₀]
    exact ⟨tri_card hTa hTb hAB,by simp [tri,quad,Finset.insert_subset_iff]⟩
  · rw [hr₁]
    exact ⟨tri_card hTb hTc hBC,by simp [tri,quad,Finset.insert_subset_iff]⟩
  · rw [hr₀,hr₁]
    intro h
    have hm : a ∈ tri (.top i) b c := h ▸ (by simp [tri] : a ∈ tri (.top i) a b)
    simp [tri,hTa.symm,hAB,hAC] at hm
  · intro E hE
    rw [hr₀,hr₁]
    rcases four_faces hcd hE.2 hE.1 with rfl|rfl|rfl|rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (FixedFace.top i hi hac)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (FixedFace.lower hlo)

private theorem transfer_frame {n i p : ℕ} (hn : 0 < n) (hi : i+1<n) (hp : p<12) :
    Frame n (i*phaseWidth n+(laneLast n+p))
      (quad (transferNode n i p) (transferNode n i (p+1))
        (transferNode n i (p+2)) (transferNode n i (p+3))) := by
  let g := transferNode n i
  have sep (a b : ℕ) (ha : p ≤ a) (hb : b ≤ p+3) (hab : a<b) : g a ≠ g b := by
    apply color_sep_of_fin
    dsimp [g]
    rw [color_transfer _ _ _ (by omega),color_transfer _ _ _ (by omega)]
    omega
  have h01 := sep p (p+1) (by omega) (by omega) (by omega)
  have h02 := sep p (p+2) (by omega) (by omega) (by omega)
  have h03 := sep p (p+3) (by omega) (by omega) (by omega)
  have h12 := sep (p+1) (p+2) (by omega) (by omega) (by omega)
  have h13 := sep (p+1) (p+3) (by omega) (by omega) (by omega)
  have h23 := sep (p+2) (p+3) (by omega) (by omega) (by omega)
  have hcd := quad_card h01 h02 h03 h12 h13 h23
  have hr₀ : routeFace n (i*phaseWidth n+(laneLast n+p)) =
      tri (g p) (g (p+1)) (g (p+2)) := routeFace_transfer hn (by omega)
  have hr₁ : routeFace n (i*phaseWidth n+(laneLast n+p)+1) =
      tri (g (p+1)) (g (p+2)) (g (p+3)) := by
    rw [Nat.add_assoc,Nat.add_assoc,routeFace_transfer hn (by omega)]
    rfl
  refine ⟨?_,hcd,?_,?_,?_,?_⟩
  · have h := transfer_index hi (show p+1 ≤ 12 by omega)
    omega
  · rw [hr₀]
    exact ⟨tri_card h01 h02 h12,by simp [tri,quad,Finset.insert_subset_iff,g]⟩
  · rw [hr₁]
    exact ⟨tri_card h12 h13 h23,by simp [tri,quad,g]⟩
  · rw [hr₀,hr₁]
    intro h
    have hm : g p ∈ tri (g (p+1)) (g (p+2)) (g (p+3)) :=
      h ▸ (by simp [tri] : g p ∈ tri (g p) (g (p+1)) (g (p+2)))
    simp [tri,h01,h02,h03] at hm
  · intro E hE
    rw [hr₀,hr₁]
    rcases four_faces hcd hE.2 hE.1 with rfl|rfl|rfl|rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (FixedFace.transferL i p hi hp)
    · exact Or.inl (FixedFace.transferR i p hi hp)
    · exact Or.inr (Or.inr rfl)

private theorem all_frames {n : ℕ} (hn : 2 ≤ n) {T : Finset Node} (hc : T.card = 4)
    (hcl : Clique (Contact n) T) : ∃ s, Frame n s T := by
  by_cases h : ∃ i a, Node.transfer i a ∈ T
  · obtain ⟨i,a,ha⟩ := h
    obtain ⟨p,hp,hi,rfl⟩ := transfer_tetrahedron hn hc hcl ha
    exact ⟨_,transfer_frame (by omega) hi hp⟩
  · obtain ⟨i,hi,E,hE,rfl⟩ := ordinary_tetrahedron (by omega) hc hcl (by push Not at h; exact h)
    obtain ⟨l,a,b,c,hF,rfl⟩ := lowerFace_frame hE
    exact ⟨_,backbone_frame (by omega) hi hF⟩

private theorem every_frame {n s : ℕ} (hn : 2 ≤ n) (hs : s < courseLast n) :
    ∃ T, Frame n s T := by
  rcases course_cases (by omega) hs.le with ⟨i,l,hi,hl,rfl⟩|⟨i,p,hi,hp,hp',rfl⟩
  · rcases eq_or_lt_of_le hl with rfl|hl
    · have hi' : i+1<n := by
        by_contra h
        have he : i=n-1 := by omega
        subst i
        exact (lt_irrefl _) hs
      exact ⟨_,by simpa only [Nat.add_zero] using
        transfer_frame (n:=n) (p:=0) (by omega) hi' (by decide)⟩
    · obtain ⟨a,b,c,h⟩ := routePair_frame (by omega) hl
      exact ⟨_,backbone_frame (by omega) hi h⟩
  · exact ⟨_,transfer_frame (by omega) hi (by omega)⟩


private theorem all_lower {n : ℕ} {e : Finset Node} (h : LowerFace n e) :
    ∀ v ∈ e, Lower v := by
  cases h with
  | lane j l hj hl =>
    intro v hv
    simp only [tri,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> trivial
  | turn j p hj hp =>
    intro v hv
    simp only [tri,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> exact turn_is_lower (by omega)

private theorem all_pair_lower {n : ℕ} {e : Finset Node} (h : LowerLink n e) :
    ∀ v ∈ e, Lower v := by
  obtain ⟨a,b,rfl,ha,hb,_⟩ := link_shape h
  intro v hv
  simp only [pair,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl <;> assumption

private theorem upper_no_transfer {n i : ℕ} {e : Finset Node} (h : LowerLink n e)
    (j : ℕ) (c : Fin 9) : Node.transfer j c ∉ insert (.top i) e := by
  intro hm
  rcases Finset.mem_insert.mp hm with he|he
  · cases he
  · exact all_pair_lower h _ he

private theorem upper_eq {n i j : ℕ} {e f : Finset Node} (he : LowerLink n e)
    (hf : LowerLink n f) (h : insert (.top i) e = insert (.top j) f) : i=j ∧ e=f := by
  have hm : Node.top i ∈ insert (.top j) f := h ▸ (Finset.mem_insert_self _ _)
  rcases Finset.mem_insert.mp hm with he'|he'
  · have hEq := Node.top.inj he'
    subst j
    have ht₁ : Node.top i ∉ e := fun h => all_pair_lower he _ h
    have ht₂ : Node.top i ∉ f := fun h => all_pair_lower hf _ h
    have hh := congrArg (fun T : Finset Node => T.erase (.top i)) h
    exact ⟨rfl,by simpa [ht₁,ht₂] using hh⟩
  · exact False.elim (all_pair_lower hf _ he')

private theorem transfer_family {n i j p q r : ℕ} {a : Fin 9}
    (hp : p<15) (hq : q<15) (hr : r<15)
    (h : Node.transfer i a ∈ tri (transferNode n j p) (transferNode n j q)
      (transferNode n j r)) : j=i := by
  simp only [tri,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h|h|h
  · exact (transfer_private hp h.symm).1
  · exact (transfer_private hq h.symm).1
  · exact (transfer_private hr h.symm).1

private theorem transfer_fixed_private {n i p x : ℕ} (hp : p < 12) :
    ∃ a : Fin 9, Node.transfer i a ∈ tri (transferNode n i p) (transferNode n i x)
      (transferNode n i (p+3)) := by
  by_cases hl : 3 ≤ p
  · obtain ⟨a,ha⟩ := transfer_private_of_index (n:=n) (i:=i) ⟨hl,hp⟩
    exact ⟨a, by rw [←ha]; simp [tri]⟩
  · obtain ⟨a,ha⟩ := transfer_private_of_index (n:=n) (i:=i) (p:=p+3) (by omega)
    exact ⟨a, by rw [←ha]; simp [tri]⟩

private theorem transfer_window_eq {n i p q u v : ℕ} (hn : 2 ≤ n)
    (hp : p ≤ 12) (hu : 0<u) (huv : u<v) (hq : q+v<15)
    (h : transferFace n i p = tri (transferNode n i q) (transferNode n i (q+u))
      (transferNode n i (q+v))) : p=q ∧ v=2 := by
  have e : tri p (p+1) (p+2) = tri q (q+u) (q+v) := by
    apply image_injOn (transfer_inj n i hn)
    · intro x hx
      simp only [tri,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> omega
    · intro x hx
      simp only [tri,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> omega
    · simpa [tri,transferFace] using h
  have h1 : p ∈ tri q (q+u) (q+v) := e ▸ (by simp [tri] : p∈tri p (p+1) (p+2))
  have h2 : q ∈ tri p (p+1) (p+2) := e.symm ▸ (by simp [tri] : q∈tri q (q+u) (q+v))
  have h3 : p+2 ∈ tri q (q+u) (q+v) := e ▸ (by simp [tri] : p+2∈tri p (p+1) (p+2))
  have h4 : q+v ∈ tri p (p+1) (p+2) := e.symm ▸ (by simp [tri] : q+v∈tri q (q+u) (q+v))
  simp only [tri,Finset.mem_insert,Finset.mem_singleton] at h1 h2 h3 h4
  omega

private theorem moving_inj {n s t : ℕ} (hn : 2 ≤ n) (hs : s ≤ courseLast n)
    (ht : t ≤ courseLast n) (h : routeFace n s = routeFace n t) : s=t := by
  have hn₁ : 0 < n := by omega
  rcases course_cases hn₁ hs with ⟨i,l,hi,hl,rfl⟩|⟨i,p,hi,hp,hp',rfl⟩ <;>
    rcases course_cases hn₁ ht with ⟨j,k,hj,hk,rfl⟩|⟨j,q,hj,hq,hq',rfl⟩
  · rw [routeFace_lane hl,routeFace_lane hk] at h
    obtain ⟨rfl,he⟩ := upper_eq (routePair_link hn₁ hl) (routePair_link hn₁ hk) h
    have := routePair_inj hn₁ hl hk he
    omega
  · rw [routeFace_lane hl,routeFace_transfer hn₁ (by omega)] at h
    obtain ⟨a,ha⟩ := transfer_some_private (n:=n) (i:=j) ⟨hq,hq'⟩
    exact (upper_no_transfer (routePair_link hn₁ hl) j a (h.symm ▸ ha)).elim
  · rw [routeFace_transfer hn₁ (by omega),routeFace_lane hk] at h
    obtain ⟨a,ha⟩ := transfer_some_private (n:=n) (i:=i) ⟨hp,hp'⟩
    exact (upper_no_transfer (routePair_link hn₁ hk) i a (h ▸ ha)).elim
  · rw [routeFace_transfer hn₁ (by omega),routeFace_transfer hn₁ (by omega)] at h
    obtain ⟨a,ha⟩ := transfer_some_private (n:=n) (i:=i) ⟨hp,hp'⟩
    have hm : Node.transfer i a ∈ transferFace n j q := h ▸ ha
    have hEq := transfer_family (by omega) (by omega) (by omega) hm
    subst j
    have he := (transfer_window_eq (q:=q) (u:=1) (v:=2) hn
      (by omega) (by decide) (by decide) (by omega) h).1
    omega

private theorem moving_not_fixed {n s : ℕ} (hn : 2 ≤ n) (hs : s ≤ courseLast n) :
    ¬ FixedFace n (routeFace n s) := by
  intro h
  have hn₁ : 0 < n := by omega
  rcases course_cases hn₁ hs with ⟨i,l,hi,hl,rfl⟩|⟨i,p,hi,hp,hp',rfl⟩
  · rw [routeFace_lane hl] at h
    generalize he : insert (.top i) (routePair n l) = e at h
    cases h with
    | lower h =>
      exact all_lower h (.top i) (he ▸ Finset.mem_insert_self _ _)
    | top j hj h =>
      obtain ⟨_,he⟩ := upper_eq (routePair_link hn₁ hl) (fixedPair_link h) he
      exact routePair_not_fixed hn₁ hl (he.symm ▸ h)
    | transferL j q hj hq =>
      obtain ⟨a,ha⟩ := transfer_fixed_private (n:=n) (i:=j) (x:=q+1) hq
      exact upper_no_transfer (routePair_link hn₁ hl) j a (he.symm ▸ ha)
    | transferR j q hj hq =>
      obtain ⟨a,ha⟩ := transfer_fixed_private (n:=n) (i:=j) (x:=q+2) hq
      exact upper_no_transfer (routePair_link hn₁ hl) j a (he.symm ▸ ha)
  · rw [routeFace_transfer hn₁ (by omega)] at h
    obtain ⟨a,ha⟩ := transfer_some_private (n:=n) (i:=i) ⟨hp,hp'⟩
    generalize he : transferFace n i p = e at h
    cases h with
    | lower h => exact all_lower h (.transfer i a) (he ▸ ha)
    | top j hj h => exact upper_no_transfer (fixedPair_link h) i a (he ▸ ha)
    | transferL j q hj hq =>
      have hEq := transfer_family (by omega) (by omega) (by omega) (he ▸ ha)
      subst j
      have hbad := (transfer_window_eq (u:=1) (v:=3) hn (by omega)
        (by decide) (by decide) (by omega) he).2
      omega
    | transferR j q hj hq =>
      have hEq := transfer_family (by omega) (by omega) (by omega) (he ▸ ha)
      subst j
      have hbad := (transfer_window_eq (u:=2) (v:=3) hn (by omega)
        (by decide) (by decide) (by omega) he).2
      omega


private theorem support_card {n : ℕ} (hn : 0<n) {e : Finset Node} (h : Supporting n e) :
    e.card = 3 := by
  cases h with
  | lower h =>
      obtain ⟨l,a,b,c,he,rfl⟩ := lowerFace_frame h
      obtain ⟨hl,ha,hb,hc,_⟩ := he
      have hab := ha ▸ routePair_link hn hl.le
      have hbc := hb ▸ routePair_link hn (by omega)
      have hac := fixedPair_link hc
      exact tri_card
        (fun h => contact_color (Contact.low hab) (congrArg color h))
        (fun h => contact_color (Contact.low hac) (congrArg color h))
        (fun h => contact_color (Contact.low hbc) (congrArg color h))
  | upper i hi h =>
      obtain ⟨a,b,rfl,ha,hb,hab⟩ := link_shape h
      exact tri_card (fun h => lower_color ha (congrArg color h.symm))
        (fun h => lower_color hb (congrArg color h.symm))
        (fun h => hab (congrArg color h))
  | transfer i p q r hi hp hq hr hw =>
      apply tri_card <;> apply color_sep_of_fin <;>
      rw [color_transfer _ _ _ (by omega),color_transfer _ _ _ (by omega)] <;> omega

private def course (n : ℕ) (hn : 2≤n) : Course Node where
  fixed := {e | FixedFace n e}
  edge := routeFace n
  last := courseLast n
  fixed_card _ he := support_card (by omega) (fixed_support he)
  edge_card _ h := support_card (by omega) (moving_support (by omega) h)
  edge_not_fixed _ h := moving_not_fixed hn h
  edge_inj _ hi _ hj h := moving_inj hn hi hj h
  advances s hs := by
    obtain ⟨T,hT⟩ := every_frame hn hs
    refine ⟨T,hT.cardinal,hT.after,?_⟩
    intro f hf hne
    rcases hT.complete f hf with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hne h).elim
  no_shortcut e T h := by
    have hcl : Clique (Contact n) T := by
      intro a ha b hb hab
      obtain ⟨f,hf,ha',hb'⟩ := support_pair h ha hb hab
      apply contact_of_support _ ha' hb' hab
      rcases hf with hf|⟨s,hs,rfl⟩
      · exact fixed_support hf
      · exact moving_support (by omega) hs
    obtain ⟨s,hT⟩ := all_frames hn h.1 hcl
    have hs := hT.step_index
    rcases hT.complete e h.2.1 with he | he | he
    · exact Or.inl he
    · exact Or.inr ⟨s,hs.le,he.symm,Or.inr (Or.inr
        ⟨_,hT.after,fun h => hT.changed (he.symm.trans h.symm),rfl,hs⟩)⟩
    · exact Or.inr ⟨s+1,by omega,he.symm,Or.inr (Or.inl
        ⟨_,hT.before,fun h => hT.changed (h.trans he),by rw [Nat.add_sub_cancel]⟩)⟩

/-! ## Finite vertex labels and the cubic lower bound -/
private def Bounded (n : ℕ) : Node → Prop
  | .top i => i < n
  | .bottom j => j < n
  | .middle l => l ≤ 2*n
  | .turn j _ => j < n
  | .transfer i _ => i < n

private instance (n : ℕ) : DecidablePred (Bounded n) := by
  intro x
  cases x <;> unfold Bounded <;> infer_instance

private theorem turn_bounded {n j p : ℕ} (hj : j+1<n) (hp : p<8) :
    Bounded n (turnNode n j p) := by
  interval_cases p <;> simp [turnNode,Bounded] <;> omega

private theorem transfer_bounded {n i p : ℕ} (hi : i+1<n) (hp : p<15) :
    Bounded n (transferNode n i p) := by
  interval_cases p <;> simp [transferNode,Bounded] <;> omega

private theorem lowLink_bounded {n : ℕ} {e : Finset Node} (h : LowerLink n e) :
    ∀ a ∈ e, Bounded n a := by
  cases h with
  | lane j l hj hl =>
      intro a ha
      simp only [pair,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact hj
      · exact hl
  | middle l hl =>
      intro a ha
      simp only [pair,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl <;> simp [Bounded] <;> omega
  | turn j p q hj hp hq hw =>
      intro a ha
      simp only [pair,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl <;> exact turn_bounded hj (by omega)

private theorem support_bounded {n : ℕ} {e : Finset Node} (h : Supporting n e) :
    ∀ a ∈ e, Bounded n a := by
  cases h with
  | lower h =>
      cases h with
      | lane j l hj hl =>
          intro a ha
          simp only [tri,Finset.mem_insert,Finset.mem_singleton] at ha
          rcases ha with rfl|rfl|rfl <;> simp [Bounded] <;> omega
      | turn j p hj hp =>
          intro a ha
          simp only [tri,Finset.mem_insert,Finset.mem_singleton] at ha
          rcases ha with rfl|rfl|rfl <;> exact turn_bounded hj (by omega)
  | upper i hi h =>
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact hi
      · exact lowLink_bounded h a ha
  | transfer i p q r hi hp hq hr hw =>
      intro a ha
      simp only [tri,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl|rfl <;> exact transfer_bounded hi (by omega)

private def slot (n : ℕ) : Node → ℕ
  | .top i => i
  | .bottom j => n+j
  | .middle l => 2*n+l
  | .turn j a => 4*n+1+4*j+a.val
  | .transfer i a => 8*n+1+9*i+a.val

private theorem slot_bound {n : ℕ} {x : Node} (hx : Bounded n x) : slot n x < 17*n+1 := by
  cases x <;> simp only [Bounded,slot] at * <;> omega

private def finiteEmbedding (n : ℕ) : {v // Bounded n v} ↪ Fin (17*n+1) where
  toFun a := ⟨slot n a.val,slot_bound a.property⟩
  inj' := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    apply Subtype.ext
    have he : slot n x = slot n y := congrArg Fin.val h
    cases x <;> cases y <;> simp only [Bounded,slot] at hx hy he <;>
      simp only [Node.top.injEq,Node.bottom.injEq,Node.middle.injEq,Node.turn.injEq,
        Node.transfer.injEq,Fin.ext_iff] <;> omega


private def pushGraph {A B : Type*} (f : A ↪ B) (G : Set (Finset A)) : Set (Finset B) :=
  Finset.map f '' G

private theorem push_mem {A B : Type*} (f : A ↪ B) {G : Set (Finset A)} {E : Finset A} :
    E.map f ∈ pushGraph f G ↔ E ∈ G := by
  constructor
  · rintro ⟨F,hF,hEq⟩
    exact Finset.map_injective f hEq ▸ hF
  · intro h
    exact ⟨E,h,rfl⟩

private theorem push_inj {A B : Type*} (f : A ↪ B) :
    Function.Injective (pushGraph f) := by
  intro G H h
  ext e
  rw [←push_mem f, h, push_mem f]

private theorem preimage_face {A B : Type*} (f : A ↪ B) {T : Finset B}
    (h : ∀ x ∈ T, x ∈ Set.range f) : ∃ U : Finset A, U.map f = T := by
  classical
  use T.preimage f f.injective.injOn
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_preimage.mp hy
  · intro hx
    obtain ⟨y,rfl⟩ := h x hx
    exact Finset.mem_map.mpr ⟨y,Finset.mem_preimage.mpr hx,rfl⟩

private theorem step_push {A B : Type*} (f : A ↪ B) (G : Set (Finset A)) :
    step (pushGraph f G) = pushGraph f (step G) := by
  classical
  apply Set.Subset.antisymm
  · intro E h
    rcases h with h | ⟨he,T,hT,hsub,hready⟩
    · obtain ⟨F,hF,rfl⟩ := h
      exact ⟨F,Or.inl hF,rfl⟩
    · have hr : Ready (pushGraph f G) E T :=
        ⟨hT,⟨he,hsub⟩,fun e he hne => hready e he.1 he.2 hne⟩
      have hR (x : B) (hx : x ∈ T) : x ∈ Set.range f := by
        obtain ⟨y,hy,hyne⟩ := Finset.exists_mem_ne (show 1<T.card by omega) x
        obtain ⟨D,hD,hx',_⟩ := support_pair hr hx hy hyne.symm
        obtain ⟨d,_,rfl⟩ := hD
        exact Finset.coe_map_subset_range f d hx'
      obtain ⟨U,rfl⟩ := preimage_face f hR
      obtain ⟨F,hFU,rfl⟩ := Finset.subset_map_iff.mp hsub
      refine ⟨F, Or.inr ⟨by simpa using he,U,by simpa using hT,hFU,?_⟩,rfl⟩
      intro D hD hDU hne
      apply (push_mem f).mp
      exact hready (D.map f) (by simpa using hD) (Finset.map_subset_map.mpr hDU)
        (fun hh => hne (Finset.map_injective f hh))
  · rintro E ⟨F,hF,rfl⟩
    rcases hF with h | ⟨hf,T,hT,hFT,hready⟩
    · exact Or.inl ⟨F,h,rfl⟩
    · refine Or.inr ⟨by simpa using hf,T.map f,by simpa using hT,
          Finset.map_subset_map.mpr hFT,?_⟩
      intro D hD hDT hne
      obtain ⟨d,hdT,rfl⟩ := Finset.subset_map_iff.mp hDT
      refine ⟨d,hready d (by simpa using hD) hdT ?_,rfl⟩
      intro h
      exact hne (congrArg (Finset.map f) h)

private theorem iterate_push {A B : Type*} (f : A ↪ B) (G : Set (Finset A)) (t : ℕ) :
    (step^[t]) (pushGraph f G) = pushGraph f ((step^[t]) G) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,step_push]

private theorem nonstable_push {A B : Type*} (f : A ↪ B) {G : Set (Finset A)} {t : ℕ}
    (h : step ((step^[t]) G) ≠ (step^[t]) G) :
    step ((step^[t]) (pushGraph f G)) ≠ (step^[t]) (pushGraph f G) := by
  rw [iterate_push,step_push]
  exact fun hh => h (push_inj f hh)

private theorem finite_example (n t : ℕ) (hn : 2≤n) (ht : t < courseLast n) :
    ∃ G : Set (Finset (Fin (17*n+1))), (∀ e ∈ G, e.card=3) ∧
      step ((step^[t]) G) ≠ (step^[t]) G := by
  let P := course n hn
  let G₀ : Set (Finset {v // Bounded n v}) :=
    {e | e.map (Function.Embedding.subtype _) ∈ P.stage 0}
  have hm : pushGraph (Function.Embedding.subtype (Bounded n)) G₀ = P.stage 0 := by
    ext e
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro he
      have hb : ∀ x ∈ e, Bounded n x := by
        rcases he with he|⟨i,hi,_,rfl⟩
        · exact support_bounded (fixed_support he)
        · exact support_bounded (moving_support (by omega) hi)
      have heq := Finset.subtype_map_of_mem hb
      refine ⟨e.subtype (Bounded n),?_,heq⟩
      change ((e.subtype (Bounded n)).map (Function.Embedding.subtype _)) ∈ P.stage 0
      rw [heq]
      exact he
  have hG : step ((step^[t]) G₀) ≠ (step^[t]) G₀ := by
    intro hh
    have h := P.not_stable (t:=t) ht
    rw [←hm,iterate_push,step_push,hh] at h
    exact h rfl
  refine ⟨pushGraph (finiteEmbedding n) G₀,?_,nonstable_push (finiteEmbedding n) hG⟩
  rintro _ ⟨e,he,rfl⟩
  rw [Finset.card_map]
  have hx : e.map (Function.Embedding.subtype (Bounded n)) ∈ P.stage 0 := he
  have hc : (e.map (Function.Embedding.subtype (Bounded n))).card = 3 := by
    rcases hx with hf|⟨i,hi,_,heq⟩
    · exact P.fixed_card _ hf
    · rw [←heq]
      exact P.edge_card _ hi
  simpa using hc

private theorem cubic (n : ℕ) (hn : 0<n) : 2*n^3 ≤ courseLast n := by
  have hn' : n-1+1=n := by omega
  have hl : 2*n^2 ≤ laneLast n := by
    have h := Nat.mul_le_mul_left (n-1) (show 2*n ≤ laneWidth n by unfold laneWidth; omega)
    have hEq : (n-1)*(2*n)+2*n = n*(2*n) := by
      calc
        _ = (n-1+1)*(2*n) := by ring
        _ = _ := by rw [hn']
    unfold laneLast
    calc
      2*n^2 = n*(2*n) := by ring
      _ = (n-1)*(2*n)+2*n := hEq.symm
      _ ≤ _ := Nat.add_le_add_right h _
  have hphase : 2*n^2 ≤ phaseWidth n := by unfold phaseWidth; omega
  unfold courseLast
  calc
    2*n^3 = n*(2*n^2) := by ring
    _ = (n-1)*(2*n^2)+(2*n^2) := by
      calc
        _ = (n-1+1)*(2*n^2) := by rw [hn']
        _ = _ := by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ hphase) hl

theorem disproof : ¬ (∃ C N : ℕ, ∀ n ≥ N, ∀ G : Set (Finset (Fin n)),
    (∀ e ∈ G, e.card=3) →
    step ((step^[C*n^2]) G) = (step^[C*n^2]) G) := by
  rintro ⟨C,N,h⟩
  let n : ℕ := 324*C+N+2
  have hn : 2≤n := by unfold n; omega
  have hN : N≤17*n+1 := by unfold n; omega
  have ht : C*(17*n+1)^2 < courseLast n := by
    have hbase : 17*n+1 ≤ 18*n := by omega
    have hpow := Nat.pow_le_pow_left hbase 2
    have hcoef : 324*C < 2*n := by unfold n; omega
    have hpos : 0<n^2 := pow_pos (by omega) 2
    calc
      C*(17*n+1)^2 ≤ C*(18*n)^2 := Nat.mul_le_mul_left _ hpow
      _ = (324*C)*n^2 := by ring
      _ < (2*n)*n^2 := Nat.mul_lt_mul_of_pos_right hcoef hpos
      _ = 2*n^3 := by ring
      _ ≤ courseLast n := cubic n (by omega)
  obtain ⟨G,hG,hnG⟩ := finite_example n _ hn ht
  exact hnG (h _ hN G hG)

end Bootstrap

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2206_02940.main) :=
  Bootstrap.disproof
