import OMAReductions.R_oeis_a194435_R1_H2_R1
import Mathlib
-- Credit: @DoyeonKim3604
/-
Adjacent clocks for the X-seeded toothpick process (OEIS A194435).
The result transports the pre-dyadic shell for the axial seed to the eight
precise dyadic tips for the diagonal seed. Its only mathematical premise is
the axial shell, quantified over the initial condition and the step rule.
The proof reuses two libraries of established local facts below. The new
comparison, starting in namespace TwoClocks, needs simultaneous control
of old edges, degree-one emitters, diagonal obstacles and both clock offsets.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a194435.R1.H1.lean#L6-L420
-- The Pascal calculation for the rightmost column of the diagonal seed.

namespace ToothpickPascal
open scoped symmDiff

def advance (r : ℤ) (A : Finset ℤ) : Finset ℤ :=
  A.image (· + r) ∆ A.image (· - r)

def S (s : ℕ) : Finset ℤ := (advance 1)^[s] {0}

theorem S_zero : S 0 = {0} := rfl

theorem S_succ (s : ℕ) : S (s+1) = advance 1 (S s) :=
  Function.iterate_succ_apply' ..

theorem mem_advance (x r : ℤ) (A : Finset ℤ) :
    x ∈ advance r A ↔ (x-r ∈ A ∧ x+r ∉ A) ∨ (x+r ∈ A ∧ x-r ∉ A) := by
  have plus : x ∈ A.image (· + r) ↔ x-r ∈ A := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨a,ha,e⟩ => by rwa [← e, add_sub_cancel_right],
      fun h => ⟨_,h,sub_add_cancel ..⟩⟩
  have minus : x ∈ A.image (· - r) ↔ x+r ∈ A := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨a,ha,e⟩ => by rwa [← e, sub_add_cancel],
      fun h => ⟨_,h,add_sub_cancel_right ..⟩⟩
  simp only [advance,Finset.mem_symmDiff,plus,minus]

theorem advance_twice (r : ℤ) (A : Finset ℤ) :
    advance r (advance r A) = advance (2*r) A := by
  ext x
  simp only [mem_advance,sub_add_cancel,add_sub_cancel_right,
    show x-r-r=x-2*r by ring, show x+r+r=x+2*r by ring]
  tauto

theorem iterate_pow_two (k : ℕ) (A : Finset ℤ) :
    (advance 1)^[2^k] A = advance (2^k) A := by
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, Function.iterate_add_apply, ih, ih, advance_twice, pow_succ, mul_comm]

theorem S_pow_two (k : ℕ) : S (2^k) = {-(2^k),2^k} := by
  rw [S,iterate_pow_two]
  ext x
  have hr : (0:ℤ) < 2^k := by positivity
  simp only [mem_advance,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem parity {n : ℕ} {x : ℤ} (hx : x ∈ S n) : x % 2 = (n:ℤ) % 2 := by
  induction n generalizing x with
  | zero =>
    simp [S] at hx
    simp [hx]
  | succ n ih =>
    rw [S_succ, mem_advance] at hx
    rcases hx with h|h
    · have := ih h.1; omega
    · have := ih h.1; omega

end ToothpickPascal

namespace ToothpickFrontier
open OMA.S_oeis_a194435

def Inside (t : ℤ) (v : Point) : Prop :=
  -t ≤ v.1 ∧ v.1 ≤ t ∧ -t ≤ v.2 ∧ v.2 ≤ t

def UnitDelta (v : Point) : Prop := Inside 1 v

def UnitEdge (e : Edge) : Prop :=
  UnitDelta (e.2.1-e.1.1,e.2.2-e.1.2)
/-- Extract the source, predecessor, and forward turn of any accepted proposal. -/

theorem raw_witness {S : Finset Edge} {e : Edge} (hr : e ∈ rawCandidates S) :
    ∃ v ∈ vertices S, (neighbors S v).card = 1 ∧
    ∃ u ∈ neighbors S v, ∃ d ∈ branchDirs (v.1-u.1,v.2-u.2),
      e = mkEdge v (v.1+d.1,v.2+d.2) := by
  obtain ⟨v,hv,hp⟩ := Finset.mem_biUnion.mp hr
  by_cases hn : (neighbors S v).card = 1
  · simp only [hn,if_true,Finset.mem_biUnion,Finset.mem_image,List.mem_toFinset] at hp
    obtain ⟨u,hu,d,hd,hde⟩ := hp
    exact ⟨v,hv,hn,u,hu,d,hd,hde.symm⟩
  · simp [hn] at hp

theorem added_raw {S : Finset Edge} {e : Edge} (he : e ∈ addedEdges S) :
    e ∈ rawCandidates S := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1

theorem delta_reverse {u v : Point} (h : UnitDelta (u.1-v.1,u.2-v.2)) :
    UnitDelta (v.1-u.1,v.2-u.2) := by
  simp only [UnitDelta,Inside] at *
  omega

theorem neighbor_unit {S : Finset Edge} (hS : ∀ e ∈ S, UnitEdge e)
    {v u : Point} (hu : u ∈ neighbors S v) : UnitDelta (v.1-u.1,v.2-u.2) := by
  obtain ⟨e,he,heu⟩ := Finset.mem_image.mp hu
  obtain ⟨he,hv⟩ := Finset.mem_filter.mp he
  have h := hS e he
  split at heu
  · rename_i hv'
    rw [← heu, ← hv']
    exact delta_reverse h
  · rename_i hv'
    rw [← heu, ← hv.resolve_left hv']
    exact h

theorem branch_unit {w d : Point} (hw : UnitDelta w) (hd : d ∈ branchDirs w) :
    UnitDelta d := by
  unfold branchDirs at hd
  split at hd
  · simp at hd
    rcases hd with rfl | rfl <;> simp_all [UnitDelta, Inside]
  · split at hd <;> simp at hd <;>
      rcases hd with rfl | rfl <;> simp_all [UnitDelta,Inside]

theorem unit_mk (v d : Point) (h : UnitDelta d) :
    UnitEdge (mkEdge v (v.1+d.1,v.2+d.2)) := by
  unfold mkEdge
  split <;> simp [UnitEdge,UnitDelta,Inside] at * <;> omega

def Good (t : ℤ) (S : Finset Edge) : Prop :=
  ∀ e ∈ S, Inside t e.1 ∧ Inside t e.2 ∧ UnitEdge e

theorem vertex_inside {t : ℤ} {S : Finset Edge} (hs : Good t S)
    {v : Point} (hv : v ∈ vertices S) : Inside t v := by
  obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact (hs e he).1
  · exact (hs e he).2.1

theorem step_good {t : ℤ} {S : Finset Edge} (hs : Good t S) : Good (t+1) (step S) := by
  intro e he
  have widen {v : Point} (h : Inside t v) : Inside (t+1) v := by
    unfold Inside at *; omega
  rcases Finset.mem_union.mp he with old | new
  · exact ⟨widen (hs e old).1, widen (hs e old).2.1, (hs e old).2.2⟩
  · obtain ⟨v,hv,_,u,hu,d,hd,rfl⟩ := raw_witness (added_raw new)
    have hi := vertex_inside hs hv
    have h := branch_unit (neighbor_unit (fun f hf => (hs f hf).2.2) hu) hd
    have hj : Inside (t+1) (v.1+d.1,v.2+d.2) := by
      simp only [Inside, UnitDelta] at *; omega
    refine ⟨?_, ?_, unit_mk _ _ h⟩ <;> unfold mkEdge <;> split <;> first | exact hj | exact widen hi

theorem structure_good (t : ℕ) : Good (t:ℤ) (structureAt t) := by
  cases t with
  | zero => simp [Good,structureAt]
  | succ n =>
    induction n with
    | zero => unfold Good UnitEdge UnitDelta Inside; decide
    | succ n ih => exact_mod_cast step_good ih

theorem speed (t : ℕ) {v : Point} (hv : v ∈ vertices (structureAt t)) :
    Inside (t:ℤ) v := vertex_inside (structure_good t) hv

theorem rightmost_source {t : ℕ} {e : Edge} (he : e ∈ rawCandidates (structureAt t))
    (hx : e.1.1 = (t:ℤ)+1 ∨ e.2.1 = (t:ℤ)+1) :
    ∃ v ∈ vertices (structureAt t), v.1 = (t:ℤ) ∧ (neighbors (structureAt t) v).card = 1 ∧
      ∃ u ∈ neighbors (structureAt t) v, ∃ d ∈ branchDirs (v.1-u.1,v.2-u.2),
        d.1 = 1 ∧ e = mkEdge v (v.1+d.1,v.2+d.2) := by
  obtain ⟨v,hv,hn,u,hu,d,hd,heq⟩ := raw_witness he
  have hi := speed t hv
  have h := branch_unit (neighbor_unit (fun f hf => (structure_good t f hf).2.2) hu) hd
  have hh : v.1+d.1 = (t:ℤ)+1 := by
    rw [heq] at hx
    unfold mkEdge at hx
    split at hx <;> simp only at hx <;> unfold Inside at hi <;> omega
  refine ⟨v,hv,?_,hn,u,hu,d,hd,?_,heq⟩ <;> simp only [Inside, UnitDelta] at * <;> omega

theorem raw_rightmost_source {t : ℕ} {e : Edge} (he : e ∈ rawCandidates (structureAt t))
    (hx : e.1.1 = (t:ℤ)+1 ∨ e.2.1 = (t:ℤ)+1) :
    ∃ z y : ℤ, e = (((t:ℤ),z),((t:ℤ)+1,y)) ∧ ((t:ℤ),z) ∈ vertices (structureAt t) ∧
      (neighbors (structureAt t) ((t:ℤ),z)).card = 1 ∧
      ∃ u ∈ neighbors (structureAt t) ((t:ℤ),z), (1,y-z) ∈ branchDirs ((t:ℤ)-u.1,z-u.2) := by
  obtain ⟨⟨vx,z⟩,hv,rfl,hn,u,hu,⟨dx,dy⟩,hd,hdx,heq⟩ := rightmost_source he hx
  change dx = 1 at hdx
  subst dx
  exact ⟨z,z+dy, by simpa [mkEdge,ptLe] using heq, hv, hn, u, hu, by simpa using hd⟩

theorem neighbor_mem_iff {S : Finset Edge} {u v : Point} :
    u ∈ neighbors S v ↔ (v,u) ∈ S ∨ (u,v) ∈ S := by
  constructor
  · intro hu
    obtain ⟨⟨a,b⟩,he,hh⟩ := Finset.mem_image.mp hu
    obtain ⟨he,hab⟩ := Finset.mem_filter.mp he
    change a = v ∨ b = v at hab
    change (if a = v then b else a) = u at hh
    by_cases ha : a = v
    · simp only [ha, if_true] at hh
      simpa [ha,hh] using Or.inl (b := (u,v) ∈ S) he
    · simp only [ha, if_false] at hh
      exact Or.inr (by simpa [hh, hab.resolve_left ha] using he)
  · rintro (h|h)
    · apply Finset.mem_image.mpr
      exact ⟨(v,u), Finset.mem_filter.mpr ⟨h, Or.inl rfl⟩, by simp⟩
    · apply Finset.mem_image.mpr
      exact ⟨(u,v), Finset.mem_filter.mpr ⟨h, Or.inr rfl⟩, by dsimp; split <;> simp_all⟩
/-- There are no pre-existing incident edges at the new right boundary. Every neighbor
is one column to its left and corresponds to one accepted oriented proposal. -/

theorem right_neighbor_step {t : ℕ} {u : Point} {y : ℤ} :
    u ∈ neighbors (step (structureAt t)) ((t:ℤ)+1,y) ↔
      u.1 = (t:ℤ) ∧ (u,((t:ℤ)+1,y)) ∈ addedEdges (structureAt t) := by
  rw [neighbor_mem_iff]
  constructor
  · rintro (h|h)
    · obtain ho|hn := Finset.mem_union.mp h
      · have hi := (structure_good t _ ho).1.2.1
        simp at hi
      · obtain ⟨z,w,he,_⟩ := raw_rightmost_source (added_raw hn) (Or.inl rfl)
        have hbad := congrArg (fun e : Edge => e.1.1) he
        simp at hbad
    · obtain ho|hn := Finset.mem_union.mp h
      · have hi := (structure_good t _ ho).2.1.2.1
        simp at hi
      · obtain ⟨z,w,he,_⟩ := raw_rightmost_source (added_raw hn) (Or.inr rfl)
        exact ⟨congrArg (fun e : Edge => e.1.1) he,hn⟩
  · exact fun h => Or.inr (Finset.mem_union_right _ h.2)

theorem right_neighbor_next {t : ℕ} (ht : 1 ≤ t) {u : Point} {y : ℤ} :
    u ∈ neighbors (structureAt (t+1)) ((t:ℤ)+1,y) ↔
      u.1 = (t:ℤ) ∧ (u,((t:ℤ)+1,y)) ∈ addedEdges (structureAt t) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  exact right_neighbor_step

end ToothpickFrontier

namespace ToothpickBoundary
open OMA.S_oeis_a194435

def edgeR (t z y : ℤ) : Edge := ((t,z),(t+1,y))

theorem vertex_of_neighbor {S : Finset Edge} {v u : Point}
    (hu : u ∈ neighbors S v) : v ∈ vertices S := by
  obtain ⟨e,he,_⟩ := Finset.mem_image.mp hu
  obtain ⟨he,hv⟩ := Finset.mem_filter.mp he
  apply Finset.mem_biUnion.mpr
  exact ⟨e,he,by rcases hv with h|h <;> simp [← h]⟩

theorem no_edge {S : Finset Edge} {t : ℤ} (bound : ∀ v ∈ vertices S, v.1 ≤ t)
    (z y : ℤ) : edgeR t z y ∉ S := by
  intro h
  have h' : (t+1,y) ∈ vertices S := Finset.mem_biUnion.mpr ⟨_,h,by simp [edgeR]⟩
  have := bound _ h'
  dsimp at this
  omega

theorem raw_at {S : Finset Edge} {t : ℤ} (bound : ∀ v ∈ vertices S, v.1 ≤ t)
    (z y : ℤ) :
    edgeR t z y ∈ rawCandidates S ↔
      (neighbors S (t,z)).card = 1 ∧ ∃ u ∈ neighbors S (t,z),
        ((1:ℤ),y-z) ∈ branchDirs (t-u.1,z-u.2) := by
  constructor
  · intro h
    obtain ⟨v,hv,he⟩ := Finset.mem_biUnion.mp h
    change edgeR t z y ∈ (if (neighbors S v).card = 1 then _ else ∅) at he
    split at he
    next hh =>
      obtain ⟨u,hu,he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp he
      have bx := bound v hv
      unfold mkEdge at eq
      split at eq
      next _ =>
        have e1 := congrArg Prod.fst eq
        have e2 := congrArg Prod.snd eq
        change v = (t,z) at e1
        subst v
        change (t+d.1,z+d.2) = (t+1,y) at e2
        have h1 := congrArg Prod.fst e2
        have h2 := congrArg Prod.snd e2
        dsimp at h1 h2
        have de : d = ((1:ℤ),y-z) := Prod.ext (by omega) (by omega)
        exact ⟨hh,u,hu,by simpa [de] using hd⟩
      next _ =>
        have e2 := congrArg Prod.snd eq
        change v = (t+1,y) at e2
        rw [e2] at bx
        dsimp at bx
        omega
    next => simp at he
  · rintro ⟨hh,u,hu,hd⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨(t,z),vertex_of_neighbor hu,?_⟩
    simp only [hh,if_true]
    apply Finset.mem_biUnion.mpr
    refine ⟨u,hu,Finset.mem_image.mpr ⟨(1,y-z),by simpa using hd,?_⟩⟩
    simp [mkEdge,ptLe,edgeR]

theorem added_at {S : Finset Edge} {t : ℤ} (bound : ∀ v ∈ vertices S, v.1 ≤ t)
    (z y : ℤ) :
    edgeR t z y ∈ addedEdges S ↔ edgeR t z y ∈ rawCandidates S ∧
      (z = y ∨ edgeR t y z ∉ rawCandidates S) := by
  have op (a b : ℤ) : oppDiag (edgeR t a b) = edgeR t b a := by simp [oppDiag,edgeR,mkEdge,ptLe]
  have dg (a b : ℤ) : isDiag (edgeR t a b) = true ↔ a ≠ b := by simp [edgeR,isDiag]
  have free (a b : ℤ) : edgeR t a b ∈ freeCandidates S ↔ edgeR t a b ∈ rawCandidates S := by
    simp [freeCandidates,op,no_edge bound]
  simp only [addedEdges,Finset.mem_filter,free,op,dg]
  tauto

def evenRow (S : Finset Edge) (t : ℤ) (A : Finset ℤ) : Prop :=
  ∀ z, neighbors S (t,z) = if z ∈ A then {(t-1,z)} else ∅

theorem diag_from_even {S : Finset Edge} {t : ℤ} {A : Finset ℤ}
    (bound : ∀ v ∈ vertices S, v.1 ≤ t) (row : evenRow S t A)
    (sep : ∀ z ∈ A, z+1 ∉ A) (z y : ℤ) :
    edgeR t z y ∈ addedEdges S ↔ z ∈ A ∧ (y=z+1 ∨ y=z-1) := by
  have raw (a b : ℤ) : edgeR t a b ∈ rawCandidates S ↔ a ∈ A ∧ (b=a+1 ∨ b=a-1) := by
    rw [raw_at bound,row]
    by_cases h : a ∈ A
    · simp [h,branchDirs]
      omega
    · simp [h]
  rw [added_at bound,raw,raw]
  constructor
  · exact And.left
  · rintro ⟨hz, hy⟩
    refine ⟨⟨hz,hy⟩, Or.inr (fun hh => ?_)⟩
    rcases hy with h1|h2
    · exact sep z hz (by simpa [h1] using hh.1)
    · exact sep y hh.1 (by rwa [show y+1=z by omega])

def parents (t y : ℤ) (A : Finset ℤ) : Finset Point :=
  (if y-1 ∈ A then {(t,y-1)} else ∅) ∪ (if y+1 ∈ A then {(t,y+1)} else ∅)

theorem axis_from_odd {S : Finset Edge} {t : ℤ} {A : Finset ℤ}
    (bound : ∀ v ∈ vertices S, v.1 ≤ t)
    (row : ∀ z, neighbors S (t,z) = parents (t-1) z A) (z y : ℤ) :
    edgeR t z y ∈ addedEdges S ↔
      y=z ∧ ((z-1 ∈ A ∧ z+1 ∉ A) ∨ (z-1 ∉ A ∧ z+1 ∈ A)) := by
  have raw (a b : ℤ) : edgeR t a b ∈ rawCandidates S ↔
      b=a ∧ ((a-1 ∈ A ∧ a+1 ∉ A) ∨ (a-1 ∉ A ∧ a+1 ∈ A)) := by
    rw [raw_at bound,row]
    have hn : a-1 ≠ a+1 := by omega
    by_cases h : a-1 ∈ A <;> by_cases j : a+1 ∈ A <;>
      simp [parents,h,j,hn,branchDirs] <;> omega
  rw [added_at bound,raw,raw]
  tauto

end ToothpickBoundary

namespace ToothpickBoundary
open OMA.S_oeis_a194435 ToothpickFrontier ToothpickPascal

theorem boundAt (t : ℕ) : ∀ v ∈ vertices (structureAt t), v.1 ≤ (t:ℤ) :=
  fun _ hv => (vertex_inside (structure_good t) hv).2.1

theorem row_two : evenRow (structureAt 2) 2 (S 1) := by
  intro z
  have hS : S 1 = {(-1:ℤ),1} := by simpa using S_pow_two 0
  rw [hS]
  by_cases h : -2 ≤ z ∧ z ≤ 2
  · obtain ⟨hl,hh⟩ := h
    interval_cases z <;> decide
  · have eq : neighbors (structureAt 2) (2,z) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hv := vertex_inside (structure_good 2) (vertex_of_neighbor hu)
      simp [Inside] at hv
      omega
    rw [eq]
    simp
    omega

theorem separated (s : ℕ) : ∀ z ∈ S s, z+1 ∉ S s := by
  intro z hz h
  have h0 := parity hz
  have h1 := parity h
  omega

theorem odd_row {t : ℕ} (ht : 1 ≤ t) {A : Finset ℤ}
    (hr : evenRow (structureAt t) (t:ℤ) A) (hsep : ∀ z ∈ A, z+1 ∉ A) (y : ℤ) :
    neighbors (structureAt (t+1)) ((t:ℤ)+1,y) = parents t y A := by
  ext u
  obtain ⟨x,z⟩ := u
  rw [right_neighbor_next ht]
  by_cases hx : x = (t:ℤ)
  · subst x
    change (_ = _ ∧ edgeR t z y ∈ _) ↔ _
    rw [diag_from_even (boundAt _) hr hsep]
    by_cases hl : y-1 ∈ A <;> by_cases hh : y+1 ∈ A <;>
      simp [parents,hl,hh] <;> grind
  · by_cases hl : y-1 ∈ A <;> by_cases hh : y+1 ∈ A <;> simp [parents,hx,hl,hh]

theorem next_even {t : ℕ} (ht : 1 ≤ t) {A : Finset ℤ}
    (hr : ∀ z, neighbors (structureAt t) ((t:ℤ),z) = parents ((t:ℤ)-1) z A) :
    evenRow (structureAt (t+1)) ((t:ℤ)+1) (advance 1 A) := by
  intro y
  ext u
  obtain ⟨x,z⟩ := u
  rw [right_neighbor_next ht]
  by_cases hx : x = (t:ℤ)
  · subst x
    change (_ = _ ∧ edgeR t z y ∈ _) ↔ _
    rw [axis_from_odd (boundAt _) hr]
    have hmem := mem_advance y 1 A
    split <;> simp_all only [true_and,Finset.mem_singleton,Finset.notMem_empty,
      add_sub_cancel_right,Prod.mk.injEq] <;> grind
  · split <;> simp [hx]

theorem right_even (s : ℕ) (hs : 1 ≤ s) :
    evenRow (structureAt (2*s)) (2*(s:ℤ)) (S s) := by
  induction s, hs using Nat.le_induction with
  | base => simpa using row_two
  | succ s hs ih =>
    have hr : evenRow (structureAt (2*s)) ((2*s:ℕ):ℤ) (S s) := by simpa using ih
    have hodd := odd_row (by omega : 1 ≤ 2*s) hr (separated s)
    have hh : ∀ z, neighbors (structureAt (2*s+1)) (((2*s+1:ℕ):ℤ),z) =
        parents (((2*s+1:ℕ):ℤ)-1) z (S s) := by
      intro z
      simpa using hodd z
    have result := next_even (by omega : 1 ≤ 2*s+1) hh
    rw [S_succ]
    convert result using 1 <;> push_cast <;> ring_nf

end ToothpickBoundary
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a194433.lean
-- Use the common edge types and step rule, changing only the seed.

namespace AnalogPlus
open OMA.S_oeis_a194435 hiding structureAt initialCross

def initialCross : Finset Edge :=
  { mkEdge (0, 0) (1, 0),
    mkEdge (0, 0) (-1, 0),
    mkEdge (0, 0) (0, 1),
    mkEdge (0, 0) (0, -1) }

def structureAt : ℕ → Finset Edge
  | 0 => ∅
  | 1 => initialCross
  | n + 2 => step (structureAt (n + 1))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194433.R1.lean
-- Local laws, beam arrival, and the dyadic axial column. Only dependencies
-- of the transport proof are included. The namespace is local to this file.

theorem mk_cases :
    ∀ (p q : Point), mkEdge p q = (p,q) ∨ mkEdge p q = (q,p) := by
  exact fun (p q : Point) => by
    unfold mkEdge
    split <;> simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mk_swap :
    ∀ (p q : Point), mkEdge q p = mkEdge p q := by
  exact fun (p q : Point) => by
    rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    simp only [mkEdge, ptLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    split <;> split <;> simp_all [Prod.ext_iff] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem canon_mk :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ (p q : Point), Canonical (mkEdge p q) := by
  intro Canonical
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [Canonical,h]
    · unfold Canonical
      rw [h]
      exact (mk_swap p q).trans h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem turn_mk :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := by
  intro rot turn
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [turn,h]
    · simp [turn,h,mk_swap]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem turn_four :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ (e : Edge) (_he : Canonical e), turn (turn (turn (turn e))) = e := by
  intro rot turn Canonical
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @AnalogPlus.turn_mk
  exact fun (e : Edge) (he : Canonical e) => by
    let x := e.1
    let y := e.2
    have first : turn e = mkEdge (rot x) (rot y) := rfl
    have second := congrArg (fun z => turn (turn z)) (turn_mk (rot x) (rot y))
    have third := congrArg turn (turn_mk (rot (rot x)) (rot (rot y)))
    have fourth := turn_mk (rot (rot (rot x))) (rot (rot (rot y)))
    exact (congrArg (fun z => turn (turn (turn z))) first).trans
      (second.trans (third.trans (fourth.trans (by simpa only [x,y,rot,neg_neg] using he))))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mem_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := by
  intro rot turn Closed Canonical
  have turn_four : ∀ (e : Edge) (_he : Canonical e), turn (turn (turn (turn e))) = e := @AnalogPlus.turn_four
  exact fun {S : Finset Edge} (h : Closed S) (e : Edge) (he : Canonical e) => by
    refine ⟨fun ht => ?_, h e⟩
    simpa only [turn_four e he] using h _ (h _ (h _ ht))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diag_mk :
    ∀ (p q : Point), isDiag (mkEdge p q) = (p.1 != q.1 && p.2 != q.2) := by
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h <;> rw [h] <;> simp only [isDiag]
    congr 1 <;> exact bne_comm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diag_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    ∀ (e : Edge), isDiag (turn e) = isDiag e := by
  intro rot turn
  exact fun (e : Edge) => by
    unfold turn
    rw [diag_mk]
    apply Bool.eq_iff_iff.mpr
    simp [rot,isDiag,and_comm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem opp_mk :
    ∀ (p q : Point), oppDiag (mkEdge p q) = mkEdge (p.1,q.2) (q.1,p.2) := by
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [oppDiag,h]
    · simpa [oppDiag,h] using mk_swap (p.1,q.2) (q.1,p.2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem opp_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := by
  intro rot turn
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @AnalogPlus.turn_mk
  exact fun (e : Edge) => by
    change turn (mkEdge _ _) = oppDiag (mkEdge (rot e.1) (rot e.2))
    rw [turn_mk,opp_mk]
    exact mk_swap _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem neighbor_iff :
    ∀ (S : Finset Edge) (v u : Point), u ∈ neighbors S v ↔ ∃ e ∈ S,
          (e.1 = v ∧ e.2 = u) ∨ (e.1 = u ∧ e.2 = v) := by
  exact fun (S : Finset Edge) (v u : Point) => by
    simp only [neighbors,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨e,⟨he,hv⟩,hu⟩
      refine ⟨e,he,?_⟩
      split at hu <;> grind
    · rintro ⟨e,he,h|h⟩
      · exact ⟨e,⟨he,Or.inl h.1⟩,by simp [h.1,h.2]⟩
      · exact ⟨e,⟨he,Or.inr h.2⟩,by grind⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem neighbor_mk :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := by
  intro Canonical
  exact fun {S : Finset Edge} (canon : ∀ e ∈ S, Canonical e) (v u : Point) => by
    rw [neighbor_iff]
    constructor
    · rintro ⟨e,he,h|h⟩
      · rw [←h.1,←h.2,canon e he]
        exact he
      · rw [mk_swap,←h.1,←h.2,canon e he]
        exact he
    · intro h
      refine ⟨_,h,?_⟩
      rcases mk_cases v u with hh|hh <;> simp [hh]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem rot_inj :
    let rot (p : Point) : Point := (-p.2, p.1)
    Function.Injective rot := by
  intro rot
  exact by
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    simpa [rot, Prod.ext_iff, and_comm] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem neighbors_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
        (v : Point), neighbors S (rot v) = (neighbors S v).image rot := by
  intro rot turn Closed Canonical
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @AnalogPlus.canon_mk
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @AnalogPlus.turn_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @AnalogPlus.mem_turn
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @AnalogPlus.neighbor_mk
  have rot_inj : Function.Injective rot := @AnalogPlus.rot_inj
  exact fun {S : Finset Edge} (hc : Closed S) (canon : ∀ e ∈ S, Canonical e)
      (v : Point) => by
    ext u
    let w : Point := (u.2,-u.1)
    have rw' : rot w = u := by simp [w,rot]
    rw [←rw',neighbor_mk canon,←turn_mk,mem_turn hc (mkEdge v w) (canon_mk _ _),←neighbor_mk canon]
    constructor
    · exact Finset.mem_image_of_mem _
    · rintro hm
      obtain ⟨z,hz,h⟩ := Finset.mem_image.mp hm
      rwa [←rot_inj h]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem vertex_iff :
    ∀ (S : Finset Edge) (v : Point), v ∈ vertices S ↔ ∃ u, u ∈ neighbors S v := by
  exact fun (S : Finset Edge) (v : Point) => by
    simp only [vertices, Finset.mem_biUnion, Finset.mem_insert,Finset.mem_singleton,neighbor_iff]
    grind

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dirs_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    ∀ (d b : Point) (_hd : d ≠ (0,0)) (_hb : b ∈ branchDirs d), rot b ∈ branchDirs (rot d) := by
  intro rot
  exact fun (d b : Point) (hd : d ≠ (0,0)) (hb : b ∈ branchDirs d) => by
    obtain ⟨x,y⟩ := d
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simp_all [rot,branchDirs,Prod.ext_iff] <;> grind

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_witness :
    ∀ (S : Finset Edge) (e : Edge), e ∈ rawCandidates S ↔
        ∃ v ∈ vertices S, (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e := by
  exact fun (S : Finset Edge) (e : Edge) => by
    simp only [rawCandidates, Finset.mem_biUnion]
    constructor
    · rintro ⟨v,hv,hh⟩
      split at hh
      · exact ⟨v,hv,by assumption,by simpa only [Finset.mem_biUnion,Finset.mem_image,List.mem_toFinset] using hh⟩
      · simp at hh
    · rintro ⟨v,hv,hd,hh⟩
      exact ⟨v,hv,by simpa only [hd,if_true,Finset.mem_biUnion,Finset.mem_image,List.mem_toFinset] using hh⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_closed :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
        (_loops : ∀ e ∈ S, e.1 ≠ e.2), Closed (rawCandidates S) := by
  intro rot turn Closed Canonical
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @AnalogPlus.turn_mk
  have rot_inj : Function.Injective rot := @AnalogPlus.rot_inj
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @AnalogPlus.neighbors_turn
  have dirs_turn : ∀ (d b : Point) (_hd : d ≠ (0,0)) (_hb : b ∈ branchDirs d), rot b ∈ branchDirs (rot d) := @AnalogPlus.dirs_turn
  exact fun {S : Finset Edge} (hc : Closed S) (canon : ∀ e ∈ S, Canonical e)
      (loops : ∀ e ∈ S, e.1 ≠ e.2) => by
    intro e he
    obtain ⟨v,hv,hd,u,hu,b,hb,rfl⟩ := (raw_witness _ _).1 he
    have hu' : rot u ∈ neighbors S (rot v) := by
      rw [neighbors_turn hc canon]
      exact Finset.mem_image_of_mem _ hu
    have hd' : (neighbors S (rot v)).card = 1 := by
      rw [neighbors_turn hc canon,Finset.card_image_of_injective _ rot_inj,hd]
    have hv' : rot v ∈ vertices S := (vertex_iff _ _).2 ⟨_,hu'⟩
    have huv : v ≠ u := by
      rintro rfl
      obtain ⟨f,hf,h|h⟩ := (neighbor_iff _ _ _).1 hu <;> exact loops f hf (h.1.trans h.2.symm)
    have hdiff : (v.1-u.1,v.2-u.2) ≠ (0,0) := by
      simp only [ne_eq,Prod.ext_iff] at huv ⊢
      grind
    have hh := dirs_turn _ _ hdiff hb
    apply (raw_witness _ _).2
    refine ⟨_,hv',hd',_,hu',rot b,?_,?_⟩
    · convert hh using 2; simp [rot]; omega
    · rw [turn_mk]
      simp [rot,add_comm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_canon :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := by
  intro Canonical
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @AnalogPlus.canon_mk
  exact fun {S : Finset Edge} {e : Edge} (h : e ∈ rawCandidates S) => by
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := (raw_witness _ _).1 h
    exact canon_mk _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem free_closed :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    ∀ {S : Finset Edge} (_hc : Closed S) (_hr : Closed (rawCandidates S)), Closed (freeCandidates S) := by
  intro rot turn Closed
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @AnalogPlus.canon_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @AnalogPlus.mem_turn
  have diag_turn : ∀ (e : Edge), isDiag (turn e) = isDiag e := @AnalogPlus.diag_turn
  have opp_turn : ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := @AnalogPlus.opp_turn
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @AnalogPlus.raw_canon
  exact fun {S : Finset Edge} (hc : Closed S) (hr : Closed (rawCandidates S)) => by
    intro e he
    obtain ⟨he,hn,hx⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨hr _ he,?_,?_⟩
    · exact fun h => hn ((mem_turn hc _ (raw_canon he)).1 h)
    · rw [diag_turn,←opp_turn,mem_turn hc (oppDiag e) (canon_mk _ _)]
      exact hx

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_closed :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    ∀ {S : Finset Edge} (_hf : Closed (freeCandidates S)), Closed (addedEdges S) := by
  intro rot turn Closed
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @AnalogPlus.canon_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @AnalogPlus.mem_turn
  have diag_turn : ∀ (e : Edge), isDiag (turn e) = isDiag e := @AnalogPlus.diag_turn
  have opp_turn : ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := @AnalogPlus.opp_turn
  exact fun {S : Finset Edge} (hf : Closed (freeCandidates S)) => by
    intro e he
    obtain ⟨he,hx⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨hf _ he,?_⟩
    rw [diag_turn,←opp_turn,mem_turn hf (oppDiag e) (canon_mk _ _)]
    exact hx

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_unit :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    ∀ {S : Finset Edge} (_hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
        (_h : e ∈ rawCandidates S), UnitEdge e := by
  intro UnitEdge
  exact fun {S : Finset Edge} (hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
      (h : e ∈ rawCandidates S) => by
    obtain ⟨v,_,_,u,hu,b,hb,rfl⟩ := (raw_witness _ _).1 h
    obtain ⟨f,hf,h⟩ := (neighbor_iff _ _ _).1 hu
    have hf' := hs _ hf
    have hbds : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := by
      unfold UnitEdge at hf'
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    have valid : -1 ≤ b.1 ∧ b.1 ≤ 1 ∧ -1 ≤ b.2 ∧ b.2 ≤ 1 ∧ (b.1 ≠ 0 ∨ b.2 ≠ 0) := by
      by_cases hx : v.1-u.1=0 <;> by_cases hy : v.2-u.2=0 <;>
        simp [branchDirs,hx,hy] at hb <;> rcases hb with rfl|rfl <;> dsimp <;> omega
    rcases mk_cases v (v.1+b.1,v.2+b.2) with hh|hh <;>
      rw [hh] <;> simp only [UnitEdge,ne_eq,Prod.ext_iff] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_raw :
    ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ addedEdges S), e ∈ rawCandidates S := by
  exact fun {S : Finset Edge} {e : Edge} (h : e ∈ addedEdges S) => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_invariants :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := by
  intro rot turn Closed Canonical UnitEdge Invariants
  have raw_closed : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (_loops : ∀ e ∈ S, e.1 ≠ e.2), Closed (rawCandidates S) := @AnalogPlus.raw_closed
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @AnalogPlus.raw_canon
  have free_closed : ∀ {S : Finset Edge} (_hc : Closed S) (_hr : Closed (rawCandidates S)), Closed (freeCandidates S) := @AnalogPlus.free_closed
  have added_closed : ∀ {S : Finset Edge} (_hf : Closed (freeCandidates S)), Closed (addedEdges S) := @AnalogPlus.added_closed
  have raw_unit : ∀ {S : Finset Edge} (_hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
      (_h : e ∈ rawCandidates S), UnitEdge e := @AnalogPlus.raw_unit
  exact fun {S : Finset Edge} (hs : Invariants S) => by
    obtain ⟨hc,hcan,hu⟩ := hs
    exact ⟨added_closed (free_closed hc (raw_closed hc hcan (fun e he => (hu e he).2.2.2.2))),
      fun _ he => raw_canon (added_raw he),fun _ he => raw_unit hu (added_raw he)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem structure_invariants :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    ∀ (n : ℕ), Invariants (structureAt n) := by
  intro rot turn Closed Canonical UnitEdge Invariants
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @AnalogPlus.canon_mk
  have added_invariants : ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := @AnalogPlus.added_invariants
  exact fun (n : ℕ) => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|n
      · simp [structureAt,Invariants,Closed]
      rcases n with _|n
      · change Closed initialCross ∧ (∀ e ∈ initialCross, Canonical e) ∧ ∀ e ∈ initialCross, UnitEdge e
        constructor
        · intro e he
          simp only [initialCross,Finset.mem_insert,Finset.mem_singleton] at he
          rcases he with rfl|rfl|rfl|rfl <;> decide
        constructor <;> intro e he <;>
          simp only [initialCross,Finset.mem_insert,Finset.mem_singleton] at he <;>
          rcases he with rfl|rfl|rfl|rfl <;> first | exact canon_mk _ _ | (unfold UnitEdge; decide)
      · obtain ⟨hc,hcan,hu⟩ := ih (n+1) (by omega)
        obtain ⟨hac,hacan,hau⟩ := added_invariants ⟨hc,hcan,hu⟩
        change Invariants (structureAt (n+1) ∪ addedEdges (structureAt (n+1)))
        refine ⟨?_,?_,?_⟩
        · intro e he
          rcases Finset.mem_union.mp he with he|he
          · exact Finset.mem_union_left _ (hc _ he)
          · exact Finset.mem_union_right _ (hac _ he)
        · intro e he
          exact (Finset.mem_union.mp he).elim (hcan e) (hacan e)
        · intro e he
          exact (Finset.mem_union.mp he).elim (hu e) (hau e)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mirror_twice :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := by
  intro mirror
  exact fun (b : Bool) (p : Point) => by
    cases b <;> simp [mirror]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mirrored_mk :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := by
  intro mirror mirrored
  exact fun (b : Bool) (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [mirrored,h]
    · simp [mirrored,h,mk_swap]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mem_mirrored :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
        (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := by
  intro Canonical EdgeMapClosed mirror mirrored
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @AnalogPlus.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @AnalogPlus.mirrored_mk
  exact fun {b : Bool} {S : Finset Edge} (hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (he : Canonical e) => by
    refine ⟨fun h => ?_,hc _⟩
    have hh := hc _ h
    change mirrored b (mkEdge (mirror b e.1) (mirror b e.2)) ∈ S at hh
    rwa [mirrored_mk,mirror_twice,mirror_twice,he] at hh

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem neighbors_mirror :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
        (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := by
  intro Canonical EdgeMapClosed mirror
  let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @AnalogPlus.canon_mk
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @AnalogPlus.neighbor_mk
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @AnalogPlus.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @AnalogPlus.mirrored_mk
  have mem_mirrored : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := @AnalogPlus.mem_mirrored
  exact fun {b : Bool} {S : Finset Edge} (hc : EdgeMapClosed (mirror b) S)
      (canon : ∀ e ∈ S, Canonical e) (v : Point) => by
    ext u
    let w := mirror b u
    have hw : mirror b w = u := mirror_twice b u
    rw [←hw,neighbor_mk canon,←mirrored_mk,mem_mirrored hc _ (canon_mk _ _),←neighbor_mk canon]
    constructor
    · exact Finset.mem_image_of_mem _
    · intro h
      obtain ⟨z,hz,hh⟩ := Finset.mem_image.mp h
      have h' := congrArg (mirror b) hh
      rw [mirror_twice,mirror_twice] at h'
      rwa [←h']

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dirs_mirror :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (t : Bool) (d b : Point) (_hb : b ∈ branchDirs d), mirror t b ∈ branchDirs (mirror t d) := by
  intro mirror
  exact fun (t : Bool) (d b : Point) (hb : b ∈ branchDirs d) => by
    obtain ⟨x,y⟩ := d
    cases t <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simp_all [mirror,branchDirs] <;> grind

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_mirror :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ {t : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror t) S)
        (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror t) (rawCandidates S) := by
  intro Canonical EdgeMapClosed mirror
  let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @AnalogPlus.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @AnalogPlus.mirrored_mk
  have neighbors_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := @AnalogPlus.neighbors_mirror
  have dirs_mirror : ∀ (t : Bool) (d b : Point) (_hb : b ∈ branchDirs d), mirror t b ∈ branchDirs (mirror t d) := @AnalogPlus.dirs_mirror
  exact fun {t : Bool} {S : Finset Edge} (hc : EdgeMapClosed (mirror t) S)
      (canon : ∀ e ∈ S, Canonical e) => by
    intro e he
    obtain ⟨v,_,hd,u,hu,b,hb,rfl⟩ := (raw_witness _ _).1 he
    have hu' : mirror t u ∈ neighbors S (mirror t v) := by
      rw [neighbors_mirror hc canon]
      exact Finset.mem_image_of_mem _ hu
    have hd' : (neighbors S (mirror t v)).card = 1 := by
      rw [neighbors_mirror hc canon,Finset.card_image_of_injective _ (Function.LeftInverse.injective (mirror_twice t)),hd]
    have hh := dirs_mirror t _ _ hb
    apply (raw_witness _ _).2
    refine ⟨_,(vertex_iff _ _).2 ⟨_,hu'⟩,hd',_,hu',mirror t b,?_,?_⟩
    · cases t <;> convert hh using 2 <;> simp [mirror] <;> omega
    · change _ = mirrored t _
      rw [mirrored_mk]
      cases t <;> simp [mirror,add_comm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diag_mirrored :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ (b : Bool) (e : Edge), isDiag (mirrored b e) = isDiag e := by
  intro mirror mirrored
  exact fun (b : Bool) (e : Edge) => by
    unfold mirrored
    rw [diag_mk]
    apply Bool.eq_iff_iff.mpr
    cases b <;> simp [mirror,isDiag]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem opp_mirrored :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ (b : Bool) (e : Edge), mirrored b (oppDiag e) = oppDiag (mirrored b e) := by
  intro mirror mirrored
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @AnalogPlus.mirrored_mk
  exact fun (b : Bool) (e : Edge) => by
    change mirrored b (mkEdge _ _) = oppDiag (mkEdge (mirror b e.1) (mirror b e.2))
    rw [mirrored_mk,opp_mk]
    cases b <;> rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_mirror :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
        (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror b) (addedEdges S) := by
  intro Canonical EdgeMapClosed mirror
  let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @AnalogPlus.canon_mk
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @AnalogPlus.raw_canon
  have mem_mirrored : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := @AnalogPlus.mem_mirrored
  have raw_mirror : ∀ {t : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror t) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror t) (rawCandidates S) := @AnalogPlus.raw_mirror
  have diag_mirrored : ∀ (b : Bool) (e : Edge), isDiag (mirrored b e) = isDiag e := @AnalogPlus.diag_mirrored
  have opp_mirrored : ∀ (b : Bool) (e : Edge), mirrored b (oppDiag e) = oppDiag (mirrored b e) := @AnalogPlus.opp_mirrored
  exact fun {b : Bool} {S : Finset Edge} (hc : EdgeMapClosed (mirror b) S)
      (canon : ∀ e ∈ S, Canonical e) => by
    have hr := raw_mirror hc canon
    have hf : EdgeMapClosed (mirror b) (freeCandidates S) := by
      intro e he
      obtain ⟨he,hn,hx⟩ := Finset.mem_filter.mp he
      change mirrored b e ∈ freeCandidates S
      refine Finset.mem_filter.mpr ⟨hr _ he,?_,?_⟩
      · exact fun h => hn ((mem_mirrored hc _ (raw_canon he)).1 h)
      · rwa [diag_mirrored,←opp_mirrored,mem_mirrored hc (oppDiag e) (canon_mk _ _)]
    intro e he
    obtain ⟨he,hx⟩ := Finset.mem_filter.mp he
    change mirrored b e ∈ addedEdges S
    refine Finset.mem_filter.mpr ⟨hf _ he,?_⟩
    rwa [diag_mirrored,←opp_mirrored,mem_mirrored hf (oppDiag e) (canon_mk _ _)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem stage_reflection :
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := by
  intro EdgeMapClosed mirror
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @AnalogPlus.structure_invariants
  have added_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror b) (addedEdges S) := @AnalogPlus.added_mirror
  exact fun (b : Bool) (n : ℕ) => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|n
      · simp [structureAt,EdgeMapClosed]
      rcases n with _|n
      · change EdgeMapClosed (mirror b) initialCross
        intro e he
        simp only [initialCross,Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with rfl|rfl|rfl|rfl <;> cases b <;> decide
      · have hc := ih (n+1) (by omega)
        have can := (structure_invariants (n+1)).2.1
        intro e he
        rcases Finset.mem_union.mp he with he|he
        · exact Finset.mem_union_left _ (hc _ he)
        · exact Finset.mem_union_right _ (added_mirror hc can _ he)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem in_mk_edge :
    ∀ {p q t u : Point} (_h : mkEdge p q = mkEdge t u), (p = t ∧ q = u) ∨ (p = u ∧ q = t) := by
  exact fun {p q t u : Point} (h : mkEdge p q = mkEdge t u) => by
    rcases mk_cases p q with hh|hh <;> rcases mk_cases t u with h'|h' <;>
      rw [hh,h'] at h <;> simp only [Prod.mk.injEq] at h <;> tauto

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem unit_neighbor :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
        {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := by
  intro UnitEdge
  exact fun {S : Finset Edge} (h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (hv : u ∈ neighbors S v) => by
    obtain ⟨e,he,hp⟩ := (neighbor_iff _ _ _).1 hv
    have hh := h _ he
    unfold UnitEdge at hh
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem direction_bounds :
    ∀ {v u b : Point}
        (_lim : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1)
        (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), -1 ≤ b.1 ∧ b.1 ≤ 1 ∧ -1 ≤ b.2 ∧ b.2 ≤ 1 := by
  exact fun {v u b : Point}
      (lim : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1)
      (hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) => by
    by_cases hx : v.1-u.1=0 <;> by_cases hy : v.2-u.2=0 <;>
      simp [branchDirs,hx,hy] at hb <;> rcases hb with rfl|rfl <;> dsimp <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bound_next :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let FrontBound (n : ℕ) (p q : Point) : Prop :=
      p.1 ≤ n ∧ (p.1 = n →
        p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
        (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
        (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
    ∀ {n : ℕ} {v u b : Point} (_hv : FrontBound n v u)
        (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) (_width : b.1 ≤ 1), FrontBound (n+1) (v.1+b.1,v.2+b.2) v := by
  intro peak FrontBound
  exact fun {n : ℕ} {v u b : Point} (hv : FrontBound n v u)
      (hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) (width : b.1 ≤ 1) => by
    obtain ⟨lim,front⟩ := hv
    unfold FrontBound
    simp only [Nat.cast_add,Nat.cast_one]
    refine ⟨by omega,fun eq => ?_⟩
    have f : v.1 = n := by omega
    have bx : b.1 = 1 := by omega
    obtain ⟨hy,par,ux,shape,tip⟩ := front f
    have dx : v.1-u.1=1 := by omega
    split at shape
    next ev =>
      simp [branchDirs,dx,shape] at hb
      rcases hb with rfl|rfl <;> simp only at * <;>
        unfold peak at * <;> push_cast <;> split <;> omega
    next ev =>
      have ny : v.2-u.2 ≠ 0 := by omega
      simp [branchDirs,dx,ny] at hb
      rcases hb with rfl|rfl <;> simp only at * <;>
        unfold peak at * <;> push_cast <;> split <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bounds_at :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let FrontBound (n : ℕ) (p q : Point) : Prop :=
      p.1 ≤ n ∧ (p.1 = n →
        p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
        (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
        (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
    ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := by
  intro peak FrontBound
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @AnalogPlus.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @AnalogPlus.unit_neighbor
  have bound_next : ∀ {n : ℕ} {v u b : Point} (_hv : FrontBound n v u)
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) (_width : b.1 ≤ 1), FrontBound (n+1) (v.1+b.1,v.2+b.2) v := @AnalogPlus.bound_next
  exact fun (n : ℕ) => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|n
      · simp [structureAt,neighbors]
      rcases n with _|n
      · intro p q h
        obtain ⟨e,he,h⟩ := (neighbor_iff _ _ _).1 h
        simp only [structureAt,initialCross,Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with rfl|rfl|rfl|rfl <;> rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
          unfold FrontBound peak <;> decide
      · let t := n+1
        have hold := ih t (by dsimp [t]; omega)
        intro p q h
        obtain ⟨e,he,hpair⟩ := (neighbor_iff _ _ _).1 h
        change e ∈ structureAt t ∪ addedEdges (structureAt t) at he
        rcases Finset.mem_union.mp he with he|he
        · have hbefore := hold p q ((neighbor_iff _ _ _).2 ⟨_,he,hpair⟩)
          refine ⟨by have := hbefore.1; dsimp [t] at *; omega,?_⟩
          intro eq
          have := hbefore.1
          dsimp [t] at *
          omega
        · obtain ⟨v,_,_,u,hu,b,hb,rfl⟩ := (raw_witness _ _).1 (added_raw he)
          have hv := hold v u hu
          have wh := (direction_bounds (unit_neighbor (structure_invariants t).2.2 hu) hb).2.1
          let z : Point := (v.1+b.1,v.2+b.2)
          have hz : FrontBound (t+1) z v := bound_next hv hb wh
          have hvz : FrontBound (t+1) v z := by
            have hl := hv.1
            constructor <;> dsimp [t] at * <;> omega
          rcases mk_cases v z with hh|hh <;>
            change (mkEdge v z).1 = p ∧ (mkEdge v z).2 = q ∨ (mkEdge v z).1 = q ∧ (mkEdge v z).2 = p at hpair <;>
            rw [hh] at hpair <;> rcases hpair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact hz | exact hvz

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem vertex_bound :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := by
  intro peak
  let FrontBound (n : ℕ) (p q : Point) : Prop :=
    p.1 ≤ n ∧ (p.1 = n →
      p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
      (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
      (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @AnalogPlus.bounds_at
  exact fun {p : Point} {n : ℕ} (hp : p ∈ vertices (structureAt n)) => by
    obtain ⟨u,hu⟩ := (vertex_iff _ _).1 hp
    obtain ⟨hx,hf⟩ := bounds_at n p u hu
    exact ⟨hx,fun h => ⟨(hf h).1,(hf h).2.1⟩⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem tip_neighbors :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n), neighbors (structureAt n) (frontPoint n) = {frontPrev n} := by
  intro peak frontPoint frontPrev
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let FrontBound (n : ℕ) (p q : Point) : Prop :=
    p.1 ≤ n ∧ (p.1 = n →
      p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
      (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
      (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @AnalogPlus.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @AnalogPlus.structure_invariants
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @AnalogPlus.bounds_at
  exact fun {n : ℕ} (hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n) => by
    ext q
    rw [Finset.mem_singleton]
    constructor
    · intro h
      have hh := ((bounds_at n _ _ h).2 rfl)
      exact Prod.ext hh.2.2.1 (hh.2.2.2.2 rfl)
    · rintro rfl
      exact (neighbor_mk (structure_invariants n).2.1 _ _).2 hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_from_tip :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
        (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := by
  intro peak frontPoint frontPrev
  have tip_neighbors : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n), neighbors (structureAt n) (frontPoint n) = {frontPrev n} := @AnalogPlus.tip_neighbors
  exact fun {n : ℕ} (hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)) => by
    have hq := tip_neighbors hp
    have hn : frontPrev n ∈ neighbors (structureAt n) (frontPoint n) := by simp [hq]
    apply (raw_witness _ _).2
    refine ⟨_,(vertex_iff _ _).2 ⟨_,hn⟩,by simp [hq],_,hn,_,?_,rfl⟩
    simpa [frontPoint,frontPrev] using hb

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem edge_absent :
    ∀ {n : ℕ} {p q : Point} (_h : q ∉ vertices (structureAt n)), mkEdge p q ∉ structureAt n := by
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @AnalogPlus.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @AnalogPlus.structure_invariants
  exact fun {n : ℕ} {p q : Point} (h : q ∉ vertices (structureAt n)) => by
    intro he
    apply h
    apply (vertex_iff _ _).2
    refine ⟨p,(neighbor_mk (structure_invariants n).2.1 _ _).2 ?_⟩
    rwa [mk_swap]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_absent :
    ∀ {S : Finset Edge} {p q : Point} (_hp : p ∉ vertices S) (_hq : q ∉ vertices S), mkEdge p q ∉ rawCandidates S := by
  exact fun {S : Finset Edge} {p q : Point} (hp : p ∉ vertices S) (hq : q ∉ vertices S) => by
    intro he
    obtain ⟨v,hv,_,_,_,b,_,eq⟩ := (raw_witness _ _).1 he
    rcases in_mk_edge eq with hh|hh
    · exact hp (hh.1 ▸ hv)
    · exact hq (hh.1 ▸ hv)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diagonal_tip :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
        (_odd : n%2 ≠ 0) (s : ℤ) (_hs : s=1 ∨ s= -1), mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s) ∈ addedEdges (structureAt n) := by
  intro peak frontPoint frontPrev
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @AnalogPlus.vertex_bound
  have raw_from_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := @AnalogPlus.raw_from_tip
  exact fun {n : ℕ} (hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (odd : n%2 ≠ 0) (s : ℤ) (hs : s=1 ∨ s= -1) => by
    let e := mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s)
    have hb : (1,s) ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2) := by
      have he : peak n - ((n:ℤ)-1)/2 = 0 := by unfold peak; omega
      simpa [branchDirs,he] using hs
    have hr : e ∈ rawCandidates (structureAt n) := raw_from_tip hp _ hb
    have right (y : ℤ) : ((n:ℤ)+1,y) ∉ vertices (structureAt n) := by
      intro h
      have hx := (vertex_bound h).1
      dsimp at hx
      omega
    have across : ((n:ℤ),peak n+s) ∉ vertices (structureAt n) := by
      intro h
      have hx := ((vertex_bound h).2 rfl).2
      dsimp only at hx
      omega
    have id : oppDiag e = mkEdge ((n:ℤ),peak n+s) ((n:ℤ)+1,peak n) := opp_mk _ _
    have hfree : e ∈ freeCandidates (structureAt n) := by
      refine Finset.mem_filter.mpr ⟨hr,edge_absent (right _),?_⟩
      rintro ⟨_,ho⟩
      rw [id] at ho
      exact edge_absent (right _) ho
    refine Finset.mem_filter.mpr ⟨hfree,?_⟩
    rintro ⟨_,ho⟩
    change oppDiag e ∈ freeCandidates (structureAt n) at ho
    rw [id] at ho
    exact raw_absent across (right _) (Finset.mem_filter.mp ho).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem axial_tip :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
        (_even : n%2 = 0) (b : Point) (_hb : b=(1,0) ∨ b=(0,1)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ addedEdges (structureAt n) := by
  intro peak frontPoint frontPrev
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @AnalogPlus.vertex_bound
  have raw_from_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := @AnalogPlus.raw_from_tip
  exact fun {n : ℕ} (hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (even : n%2 = 0) (b : Point) (hb : b=(1,0) ∨ b=(0,1)) => by
    let e := mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2)
    have hd : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2) := by
      have ho : peak n - ((n:ℤ)-1)/2 = 1 := by unfold peak; omega
      simpa [branchDirs,ho] using hb
    have hr : e ∈ rawCandidates (structureAt n) := raw_from_tip hp _ hd
    have dn : isDiag e = false := by
      dsimp only [e]
      rw [diag_mk]
      rcases hb with rfl|rfl <;> simp [frontPoint]
    have noVertex : ((n:ℤ)+b.1,peak n+b.2) ∉ vertices (structureAt n) := by
      intro h
      have lim := vertex_bound h
      rcases hb with rfl|rfl <;> simp at lim
    have hf : e ∈ freeCandidates (structureAt n) := Finset.mem_filter.mpr ⟨hr,edge_absent noVertex,by simp [dn]⟩
    change e ∈ addedEdges (structureAt n)
    exact Finset.mem_filter.mpr ⟨hf,by simp [dn]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem peak_link :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ (n : ℕ) (_hn : 1 ≤ n), mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n := by
  intro peak frontPoint frontPrev
  have diagonal_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (_odd : n%2 ≠ 0) (s : ℤ) (_hs : s=1 ∨ s= -1), mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s) ∈ addedEdges (structureAt n) := @AnalogPlus.diagonal_tip
  have axial_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (_even : n%2 = 0) (b : Point) (_hb : b=(1,0) ∨ b=(0,1)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ addedEdges (structureAt n) := @AnalogPlus.axial_tip
  exact fun (n : ℕ) (hn : 1 ≤ n) => by
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => decide
      | succ t =>
        have h0 := ih (by omega)
        let m := t+1
        change mkEdge (frontPoint (m+1)) (frontPrev (m+1)) ∈ structureAt m ∪ addedEdges (structureAt m)
        apply Finset.mem_union_right
        rw [mk_swap]
        have hprev : frontPrev (m+1) = frontPoint m := by
          apply Prod.ext <;> simp [frontPrev, frontPoint, peak]
        rw [hprev]
        by_cases he : m%2 ≠ 0
        · convert diagonal_tip h0 he 1 (Or.inl rfl) using 2
          apply Prod.ext <;> simp [frontPoint,peak] <;> omega
        · have hh := axial_tip h0 (by omega) (1,0) (Or.inl rfl)
          convert hh using 2
          apply Prod.ext <;> simp [frontPoint,peak] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem column_dirs :
    ∀ {n : ℕ} {z d : ℤ} {u : Point}
        (_hu : u ∈ neighbors (structureAt n) ((n:ℤ),z)), (1,d) ∈ branchDirs ((n:ℤ)-u.1,z-u.2) ↔
          (if n%2=0 then d=0 else d= -1 ∨ d=1) := by
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  let FrontBound (n : ℕ) (p q : Point) : Prop :=
    p.1 ≤ n ∧ (p.1 = n →
      p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
      (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
      (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @AnalogPlus.bounds_at
  exact fun {n : ℕ} {z d : ℤ} {u : Point}
      (hu : u ∈ neighbors (structureAt n) ((n:ℤ),z)) => by
    have h := ((bounds_at n _ _ hu).2 rfl)
    obtain ⟨_,_,ux,shape,_⟩ := h
    dsimp only at ux shape
    have dx : (n:ℤ)-u.1=1 := by omega
    rw [dx]
    split at shape
    next odd =>
      have dy : z-u.2 = 0 := by omega
      simp [branchDirs,dy,odd,or_comm]
    next even =>
      have dy : z-u.2 ≠ 0 := by omega
      have ev : n%2=0 := by omega
      simp [branchDirs,dy,ev]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem right_absent :
    ∀ (n : ℕ) (y : ℤ), ((n:ℤ)+1,y) ∉ vertices (structureAt n) := by
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @AnalogPlus.vertex_bound
  exact fun (n : ℕ) (y : ℤ) => by
    intro h
    have ht := (vertex_bound h).1
    dsimp only at ht
    omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem structure_next :
    ∀ {n : ℕ} (_hn : 1 ≤ n), structureAt (n+1) = structureAt n ∪ addedEdges (structureAt n) := by
  exact fun {n : ℕ} (hn : 1 ≤ n) => by
    cases n <;> first | omega | rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem outgoing_column_added :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    ∀ {n : ℕ} {z y : ℤ} (_leaf : ColumnLeaf n z)
        (_step : if n%2=0 then y=z else y=z-1 ∨ y=z+1), mkEdge ((n:ℤ),z) ((n:ℤ)+1,y) ∈ addedEdges (structureAt n) := by
  intro ColumnLeaf
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @AnalogPlus.vertex_bound
  exact fun {n : ℕ} {z y : ℤ} (leaf : ColumnLeaf n z)
      (step : if n%2=0 then y=z else y=z-1 ∨ y=z+1) => by
    let e := mkEdge ((n:ℤ),z) ((n:ℤ)+1,y)
    obtain ⟨u, only⟩ := Finset.card_eq_one.mp leaf
    have hu : u ∈ neighbors (structureAt n) ((n:ℤ),z) := by simp [only]
    have hv : ((n:ℤ),z) ∈ vertices (structureAt n) := (vertex_iff _ _).2 ⟨u,hu⟩
    have hd := (column_dirs (d := y-z) hu).2 (by by_cases ev : n%2=0 <;> simp only [ev,if_true,if_false] at step ⊢ <;> omega)
    have raw : e ∈ rawCandidates (structureAt n) := by
      apply (raw_witness _ _).2
      exact ⟨_,hv,leaf,u,hu,(1,y-z),hd,by simp [e]⟩
    have other : oppDiag e = mkEdge ((n:ℤ),y) ((n:ℤ)+1,z) := opp_mk _ _
    have free : e ∈ freeCandidates (structureAt n) := by
      apply Finset.mem_filter.mpr
      refine ⟨raw,edge_absent (right_absent n y),?_⟩
      rintro ⟨_, h⟩
      exact edge_absent (right_absent n z) (other ▸ h)
    change e ∈ addedEdges (structureAt n)
    apply Finset.mem_filter.mpr
    refine ⟨free,?_⟩
    rintro ⟨diag, h⟩
    rw [other] at h
    have different : z ≠ y := by simpa [e,diag_mk] using diag
    have across : ((n:ℤ),y) ∉ vertices (structureAt n) := by
      intro hy
      have hz' := ((vertex_bound hv).2 rfl).2
      have hy' := ((vertex_bound hy).2 rfl).2
      dsimp only at hz' hy'
      split at step <;> omega
    exact raw_absent across (right_absent n z) (Finset.mem_filter.mp h).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem column_neighbors :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    ∀ {n : ℕ} (_hn : 1 ≤ n) (y : ℤ) (v : Point), v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v=((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n%2=0 then y=z else y=z-1 ∨ y=z+1) := by
  intro ColumnLeaf
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @AnalogPlus.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @AnalogPlus.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @AnalogPlus.unit_neighbor
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @AnalogPlus.vertex_bound
  have outgoing_column_added : ∀ {n : ℕ} {z y : ℤ} (_leaf : ColumnLeaf n z)
      (_step : if n%2=0 then y=z else y=z-1 ∨ y=z+1), mkEdge ((n:ℤ),z) ((n:ℤ)+1,y) ∈ addedEdges (structureAt n) := @AnalogPlus.outgoing_column_added
  exact fun {n : ℕ} (hn : 1 ≤ n) (y : ℤ) (v : Point) => by
    rw [neighbor_mk (structure_invariants _).2.1, mk_swap, structure_next hn, Finset.mem_union]
    constructor
    · rintro (old | new)
      · exact False.elim (edge_absent (right_absent n y) old)
      obtain ⟨s, hs, leaf, u, hu, b, dir, eq⟩ := (raw_witness _ _).1 (added_raw new)
      have bound := (vertex_bound hs).1
      have width := (direction_bounds (unit_neighbor (structure_invariants n).2.2 hu) dir).2.1
      rcases in_mk_edge eq with ⟨rfl, target⟩ | ⟨bad, _⟩
      · have tx := congrArg Prod.fst target
        have ty := congrArg Prod.snd target
        dsimp only at tx ty
        have sx : s.1=(n:ℤ) := by omega
        have bx : b.1=1 := by omega
        refine ⟨s.2, Prod.ext sx rfl, ?_, ?_⟩
        · change (neighbors (structureAt n) ((n:ℤ),s.2)).card = 1
          rwa [← sx]
        · have dir' : (1,b.2) ∈ branchDirs ((n:ℤ)-u.1,s.2-u.2) := by rwa [← sx, ← bx]
          have hu' : u ∈ neighbors (structureAt n) ((n:ℤ),s.2) := by rwa [← sx]
          have d := (column_dirs hu').1 dir'
          by_cases ev : n%2=0 <;> simp only [ev,if_true,if_false] at d ⊢ <;> omega
      · rw [bad] at hs
        exact False.elim (right_absent n y hs)
    · rintro ⟨z,rfl,leaf,step⟩
      exact Or.inr (outgoing_column_added leaf step)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bit_zero :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    ∀ (y : ℤ), bit 0 y = if y=0 then 1 else 0 := by
  intro bit
  exact fun (y : ℤ) => rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bit_succ :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    ∀ (t : ℕ) (y : ℤ), bit (t+1) y = bit t (y-1)+bit t (y+1) := by
  intro bit
  exact fun (t : ℕ) (y : ℤ) => rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem power_step :
    ∀ (f : ℕ → ℤ → ZMod 2)
        (_step : ∀ t y, f (t+1) y = f t (y-1)+f t (y+1))
        (j t : ℕ) (y : ℤ), f (t+2^j) y = f t (y-(2:ℤ)^j)+f t (y+(2:ℤ)^j) := by
  exact fun (f : ℕ → ℤ → ZMod 2)
      (step : ∀ t y, f (t+1) y = f t (y-1)+f t (y+1))
      (j t : ℕ) (y : ℤ) => by
    induction j generalizing t y with
    | zero => simpa using step t y
    | succ j ih =>
      have time : t+2^(j+1) = (t+2^j)+2^j := by rw [pow_succ]; omega
      rw [time, ih, ih, ih]
      have left : y-(2:ℤ)^j-2^j = y-2^(j+1) := by ring
      have right : y+(2:ℤ)^j+2^j = y+2^(j+1) := by ring
      rw [left, right, sub_add_cancel, add_sub_cancel_right]
      have two : (2 : ZMod 2) = 0 := by decide
      linear_combination f t y * two

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bit_at_power :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    ∀ (j : ℕ) (y : ℤ), bit (2^j) y = if y= -(2:ℤ)^j ∨ y=(2:ℤ)^j then 1 else 0 := by
  intro bit
  have bit_zero : ∀ (y : ℤ), bit 0 y = if y=0 then 1 else 0 := @AnalogPlus.bit_zero
  have bit_succ : ∀ (t : ℕ) (y : ℤ), bit (t+1) y = bit t (y-1)+bit t (y+1) := @AnalogPlus.bit_succ
  exact fun (j : ℕ) (y : ℤ) => by
    have h := power_step bit bit_succ j 0 y
    simp only [zero_add, bit_zero] at h
    have positive : (0 : ℤ) < 2^j := pow_pos (by decide) _
    rw [h]
    split_ifs <;> first | decide | omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bit_succ_ne_zero :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    ∀ (t : ℕ) (y : ℤ), bit (t+1) y ≠ 0 ↔
          (bit t (y-1) ≠ 0 ∧ bit t (y+1) = 0) ∨ (bit t (y-1) = 0 ∧ bit t (y+1) ≠ 0) := by
  intro bit
  exact fun (t : ℕ) (y : ℤ) => by
    have law : ∀ a b : ZMod 2, a+b ≠ 0 ↔ (a ≠ 0 ∧ b = 0) ∨ (a = 0 ∧ b ≠ 0) := by decide
    exact law _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem columnLeaf_next :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    let ColumnNeighborLaw (n : ℕ) : Prop :=
      ∀ (y : ℤ) (v : Point),
        v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v = ((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n % 2 = 0 then y=z else y=z-1 ∨ y=z+1)
    ∀ {n : ℕ} (_law : ColumnNeighborLaw n) (y : ℤ), ColumnLeaf (n+1) y ↔
          (if n%2=0 then ColumnLeaf n y else Xor (ColumnLeaf n (y-1)) (ColumnLeaf n (y+1))) := by
  intro ColumnLeaf ColumnNeighborLaw
  exact fun {n : ℕ} (law : ColumnNeighborLaw n) (y : ℤ) => by
    classical
    let N := neighbors (structureAt (n+1)) ((n:ℤ)+1,y)
    change N.card = 1 ↔ _
    by_cases even : n%2 = 0
    · rw [if_pos even]
      have mem (v : Point) : v ∈ N ↔ v = ((n:ℤ),y) ∧ ColumnLeaf n y := by
        rw [show (v ∈ N) ↔ _ from law y v]
        simp [even]
      by_cases l : ColumnLeaf n y
      · have e : N = {((n:ℤ),y)} := by ext v; simp [mem,l]
        simp [e,l]
      · have e : N = ∅ := by ext v; simp [mem,l]
        simp [e,l]
    · rw [if_neg even]
      let a : Point := (n,y-1)
      let b : Point := (n,y+1)
      have distinct : a ≠ b := by
        intro h
        have hh := congrArg Prod.snd h
        dsimp [a,b] at hh
        omega
      have mem (v : Point) : v ∈ N ↔
          (v=a ∧ ColumnLeaf n (y-1)) ∨ (v=b ∧ ColumnLeaf n (y+1)) := by
        rw [show (v ∈ N) ↔ _ from law y v]
        simp only [even, if_false]
        constructor
        · rintro ⟨z,rfl,l,h|h⟩
          · have zz : z = y+1 := by omega
            exact Or.inr ⟨by rw [zz],zz ▸ l⟩
          · have zz : z = y-1 := by omega
            exact Or.inl ⟨by rw [zz],zz ▸ l⟩
        · rintro (⟨rfl,l⟩|⟨rfl,l⟩)
          · exact ⟨y-1,rfl,l,Or.inr (by omega)⟩
          · exact ⟨y+1,rfl,l,Or.inl (by omega)⟩
      have e : N = (if ColumnLeaf n (y-1) then {a} else ∅) ∪
          (if ColumnLeaf n (y+1) then {b} else ∅) := by
        ext v
        by_cases l : ColumnLeaf n (y-1) <;> by_cases r : ColumnLeaf n (y+1) <;> simp [mem,l,r]
      rw [e]
      by_cases l : ColumnLeaf n (y-1) <;> by_cases r : ColumnLeaf n (y+1) <;>
        simp [l,r,Xor,distinct]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem columnLeaf_one :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    ∀ (y : ℤ), ColumnLeaf 1 y ↔ y=0 := by
  intro ColumnLeaf
  exact fun (y : ℤ) => by
    have vertices_one : vertices (structureAt 1) =
        {((0,0) : Point), (1,0), (-1,0), (0,1), (0,-1)} := by decide +kernel
    constructor
    · intro leaf
      change (neighbors (structureAt 1) (1,y)).card=1 at leaf
      have ne : (neighbors (structureAt 1) (1,y)).Nonempty := Finset.card_pos.mp (by omega)
      have v := (vertex_iff (structureAt 1) (1,y)).2 ne
      rw [vertices_one] at v
      simpa using v
    · rintro rfl
      unfold ColumnLeaf
      decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem columnLeaf_iff_bit :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    let ColumnNeighborLaw (n : ℕ) : Prop :=
      ∀ (y : ℤ) (v : Point),
        v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v = ((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n % 2 = 0 then y=z else y=z-1 ∨ y=z+1)
    ∀ (_laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n) {n : ℕ} (_hn : 1 ≤ n), ∀ y : ℤ, ColumnLeaf n y ↔ bit (n/2) y ≠ 0 := by
  intro ColumnLeaf bit ColumnNeighborLaw
  have bit_succ_ne_zero : ∀ (t : ℕ) (y : ℤ), bit (t+1) y ≠ 0 ↔
        (bit t (y-1) ≠ 0 ∧ bit t (y+1) = 0) ∨ (bit t (y-1) = 0 ∧ bit t (y+1) ≠ 0) := @AnalogPlus.bit_succ_ne_zero
  have columnLeaf_next : ∀ {n : ℕ} (_law : ColumnNeighborLaw n) (y : ℤ), ColumnLeaf (n+1) y ↔
        (if n%2=0 then ColumnLeaf n y else Xor (ColumnLeaf n (y-1)) (ColumnLeaf n (y+1))) := @AnalogPlus.columnLeaf_next
  have columnLeaf_one : ∀ (y : ℤ), ColumnLeaf 1 y ↔ y=0 := @AnalogPlus.columnLeaf_one
  exact fun (laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n) {n : ℕ} (hn : 1 ≤ n) => by
    induction n,hn using Nat.le_induction with
    | base => intro y; simp [columnLeaf_one,bit]
    | succ n hn ih =>
      intro y
      rw [columnLeaf_next (laws n hn)]
      by_cases h : n % 2 = 0
      · rw [if_pos h,show (n+1)/2=n/2 by omega,ih]
      · rw [if_neg h,show (n+1)/2=n/2+1 by omega,bit_succ_ne_zero]
        simp only [Xor,ih,not_not]
        tauto

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem columnLeaf_dyadic :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    let ColumnNeighborLaw (n : ℕ) : Prop :=
      ∀ (y : ℤ) (v : Point),
        v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v = ((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n % 2 = 0 then y=z else y=z-1 ∨ y=z+1)
    ∀ (_laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n)
        {k : ℕ} (_hk : 1 ≤ k) (y : ℤ), ColumnLeaf (2^k) y ↔ y = -(2:ℤ)^(k-1) ∨ y=(2:ℤ)^(k-1) := by
  intro ColumnLeaf ColumnNeighborLaw
  let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
  have bit_at_power : ∀ (j : ℕ) (y : ℤ), bit (2^j) y = if y= -(2:ℤ)^j ∨ y=(2:ℤ)^j then 1 else 0 := @AnalogPlus.bit_at_power
  have columnLeaf_iff_bit : ∀ (_laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n) {n : ℕ} (_hn : 1 ≤ n), ∀ y : ℤ, ColumnLeaf n y ↔ bit (n/2) y ≠ 0 := @AnalogPlus.columnLeaf_iff_bit
  exact fun (laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n)
      {k : ℕ} (hk : 1 ≤ k) (y : ℤ) => by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    have positive : 1 ≤ (2:ℕ)^(j+1) := Nat.one_le_pow _ _ (by decide)
    rw [columnLeaf_iff_bit laws positive, pow_succ, Nat.mul_div_cancel _ (by decide : 0<2),
      bit_at_power]
    change (if y = -(2:ℤ)^j ∨ y = (2:ℤ)^j then (1:ZMod 2) else 0) ≠ 0 ↔ _
    split_ifs <;> simp_all

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem outer_dyadic :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    ∀ {k : ℕ} (_hk : 1 ≤ k) (y : ℤ), ColumnLeaf (2^k) y ↔ y = -(2:ℤ)^(k-1) ∨ y=(2:ℤ)^(k-1) := by
  intro ColumnLeaf
  let ColumnNeighborLaw (n : ℕ) : Prop :=
    ∀ (y : ℤ) (v : Point),
      v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
        ∃ z : ℤ, v = ((n:ℤ),z) ∧ ColumnLeaf n z ∧
          (if n % 2 = 0 then y=z else y=z-1 ∨ y=z+1)
  have column_neighbors : ∀ {n : ℕ} (_hn : 1 ≤ n) (y : ℤ) (v : Point), v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
        ∃ z : ℤ, v=((n:ℤ),z) ∧ ColumnLeaf n z ∧
          (if n%2=0 then y=z else y=z-1 ∨ y=z+1) := @AnalogPlus.column_neighbors
  have columnLeaf_dyadic : ∀ (_laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n)
      {k : ℕ} (_hk : 1 ≤ k) (y : ℤ), ColumnLeaf (2^k) y ↔ y = -(2:ℤ)^(k-1) ∨ y=(2:ℤ)^(k-1) := @AnalogPlus.columnLeaf_dyadic
  exact fun {k : ℕ} (hk : 1 ≤ k) (y : ℤ) => columnLeaf_dyadic (fun _ hn => column_neighbors hn) hk y

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_of_proposes :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    ∀ {S v e} (_h : Proposes S v e), e ∈ rawCandidates S := by
  intro Proposes
  exact fun {S v e} (h : Proposes S v e) => by
    obtain ⟨hh,u,hu,b,hb,h⟩ := h
    exact (raw_witness _ _).2 ⟨v,(vertex_iff _ _).2 ⟨u,hu⟩,hh,u,hu,b,hb,h⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem exists_proposes :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := by
  intro Proposes
  exact fun {S e} (h : e ∈ rawCandidates S) => by
    obtain ⟨v,_,hf⟩ := (raw_witness _ _).1 h
    exact ⟨v,hf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem local_turn :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
    ∀ {v u b : Point} (_hv : UnitEdge (mkEdge v u))
        (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), isDiag (mkEdge v (v.1+b.1,v.2+b.2)) = !(isDiag (mkEdge v u)) ∧
        color (v.1+b.1,v.2+b.2) = nextColor (isDiag (mkEdge v u)) (color v) := by
  intro UnitEdge color nextColor
  exact fun {v u b : Point} (hv : UnitEdge (mkEdge v u))
      (hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) => by
    have lim : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 ∧ v ≠ u := by
      rcases mk_cases v u with he|he <;> rw [he] at hv <;>
        simp only [UnitEdge,ne_eq,Prod.ext_iff] at hv ⊢ <;> omega
    rw [diag_mk,diag_mk]
    by_cases hx : v.1 = u.1 <;> by_cases hy : v.2 = u.2 <;>
      simp_all [branchDirs,sub_eq_zero] <;> rcases hb with rfl|rfl <;>
      simp_all [color,nextColor,Prod.ext_iff] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem free_origin :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
    ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
        (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
        (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
          color v = c ∧ color z = nextColor t c := by
  intro rot turn Closed Canonical UnitEdge Invariants color Proposes AllFreeFresh Profile nextColor
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @AnalogPlus.neighbor_mk
  have local_turn : ∀ {v u b : Point} (_hv : UnitEdge (mkEdge v u))
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), isDiag (mkEdge v (v.1+b.1,v.2+b.2)) = !(isDiag (mkEdge v u)) ∧
      color (v.1+b.1,v.2+b.2) = nextColor (isDiag (mkEdge v u)) (color v) := @AnalogPlus.local_turn
  exact fun {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c)
      (prop : Proposes S v e) (he : e ∈ freeCandidates S) => by
    have fresh := age v e prop he
    obtain ⟨_,u,hu,b,hb,rfl⟩ := prop
    obtain ⟨ht,hc⟩ := prof v fresh u hu
    have hu' := (neighbor_mk inv.2.1 v u).1 hu
    have turn := local_turn (inv.2.2 _ hu') hb
    rw [ht,hc] at turn
    exact ⟨_,rfl,(vertex_iff _ _).2 ⟨u,hu⟩,turn.1,hc,turn.2⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diag_source_color :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    ∀ {S old : Finset Edge} {e : Edge} {t : Bool} {c : ℤ}
        (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
        (_he : e ∈ freeCandidates S) (_hd : isDiag e = true), color e.1 = c := by
  intro rot turn Closed Canonical UnitEdge Invariants color Proposes AllFreeFresh Profile
  let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @AnalogPlus.exists_proposes
  have free_origin : ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
        color v = c ∧ color z = nextColor t c := @AnalogPlus.free_origin
  exact fun {S old : Finset Edge} {e : Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c)
      (he : e ∈ freeCandidates S) (hd : isDiag e = true) => by
    obtain ⟨v,hv⟩ := exists_proposes (Finset.mem_filter.mp he).1
    obtain ⟨z,rfl,_,ht,hv,hz⟩ := free_origin inv age prof hv he
    cases t <;> simp_all [nextColor]
    rcases mk_cases v z with h|h <;> simp_all

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem opposite_changes_color :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    ∀ {e : Edge} (_unit : UnitEdge e) (_diag : isDiag e = true), color (oppDiag e).1 ≠ color e.1 := by
  intro UnitEdge color
  exact fun {e : Edge} (unit : UnitEdge e) (diag : isDiag e = true) => by
    simp only [isDiag,Bool.and_eq_true,bne_iff_ne] at diag
    unfold UnitEdge at unit
    unfold oppDiag
    rcases mk_cases (e.1.1,e.2.2) (e.2.1,e.1.2) with h|h <;>
      rw [h] <;> dsimp [color] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem opposite_is_diagonal :
    ∀ {e : Edge} (_diag : isDiag e = true), isDiag (oppDiag e) = true := by
  exact fun {e : Edge} (diag : isDiag e = true) => by
    rw [oppDiag,diag_mk]
    simp only [isDiag,Bool.and_eq_true,bne_iff_ne] at diag ⊢
    exact ⟨diag.1,diag.2.symm⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem free_eq_added :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
        (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := by
  intro rot turn Closed Canonical UnitEdge Invariants color Proposes AllFreeFresh Profile
  have raw_unit : ∀ {S : Finset Edge} (_hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
      (_h : e ∈ rawCandidates S), UnitEdge e := @AnalogPlus.raw_unit
  have diag_source_color : ∀ {S old : Finset Edge} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_he : e ∈ freeCandidates S) (_hd : isDiag e = true), color e.1 = c := @AnalogPlus.diag_source_color
  have opposite_changes_color : ∀ {e : Edge} (_unit : UnitEdge e) (_diag : isDiag e = true), color (oppDiag e).1 ≠ color e.1 := @AnalogPlus.opposite_changes_color
  exact fun {S old : Finset Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c) => by
    ext e
    constructor
    · exact fun h => (Finset.mem_filter.mp h).1
    intro he
    refine Finset.mem_filter.mpr ⟨he,?_⟩
    rintro ⟨hd,hcross⟩
    have hu := raw_unit inv.2.2 (Finset.mem_filter.mp he).1
    have hc := diag_source_color inv age prof he hd
    have hc' := diag_source_color inv age prof hcross (opposite_is_diagonal hd)
    exact opposite_changes_color hu hd (hc'.trans hc.symm)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem next_profile :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
    ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
        (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), Profile (step S) S (!t) (nextColor t c) := by
  intro rot turn Closed Canonical UnitEdge Invariants color Proposes AllFreeFresh Profile nextColor
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @AnalogPlus.exists_proposes
  have free_origin : ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
        color v = c ∧ color z = nextColor t c := @AnalogPlus.free_origin
  exact fun {S old : Finset Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c) => by
    intro p hp q hq
    obtain ⟨e,he,hpq⟩ := (neighbor_iff _ _ _).1 hq
    rcases Finset.mem_union.mp he with he|he
    · exact False.elim (hp ((vertex_iff _ _).2 ⟨q,(neighbor_iff _ _ _).2 ⟨e,he,hpq⟩⟩))
    have hfree := (Finset.mem_filter.mp he).1
    obtain ⟨v,hv⟩ := exists_proposes (added_raw he)
    obtain ⟨z,rfl,hv,ht,_,hz⟩ := free_origin inv age prof hv hfree
    rcases mk_cases v z with hh|hh <;> rw [hh] at hpq <;>
      rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first
      | exact False.elim (hp hv)
      | exact ⟨(congrArg isDiag (mk_swap _ _)).trans ht,hz⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem fresh_step :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    ∀ {S : Finset Edge} (_accepted : addedEdges S = freeCandidates S), AllFreeFresh (step S) S := by
  intro Proposes AllFreeFresh
  have raw_of_proposes : ∀ {S v e} (_h : Proposes S v e), e ∈ rawCandidates S := @AnalogPlus.raw_of_proposes
  exact fun {S : Finset Edge} (accepted : addedEdges S = freeCandidates S) => by
    intro v e proposal free old
    have inStep : S ⊆ step S := Finset.subset_union_left
    have inclusion : neighbors S v ⊆ neighbors (step S) v := by
      intro u hu
      obtain ⟨f, hf, ends⟩ := (neighbor_iff S v u).1 hu
      exact (neighbor_iff (step S) v u).2 ⟨f, inStep hf, ends⟩
    have positive := Finset.card_pos.mpr ((vertex_iff S v).1 old)
    have eqNeighbors : neighbors S v = neighbors (step S) v :=
      Finset.eq_of_subset_of_card_le inclusion (proposal.1 ▸ positive)
    have earlier : Proposes S v e := by
      unfold Proposes at proposal ⊢
      rwa [eqNeighbors]
    obtain ⟨_, absent, clear⟩ := Finset.mem_filter.mp free
    have wasFree : e ∈ freeCandidates S := by
      exact Finset.mem_filter.mpr ⟨raw_of_proposes earlier, fun h => absent (inStep h),
        fun h => clear ⟨h.1, inStep h.2⟩⟩
    exact absent (Finset.mem_union_right S (accepted.symm ▸ wasFree))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem seed_profile :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    Profile (structureAt 2) (structureAt 1) true 1 := by
  intro color Profile
  exact by
    have check : ∀ v ∈ vertices (structureAt 2) \ vertices (structureAt 1),
        ∀ u ∈ neighbors (structureAt 2) v,
          isDiag (mkEdge v u) = true ∧ color v = 1 := by decide +kernel
    intro v fresh u hu
    have seen := (vertex_iff (structureAt 2) v).2 ⟨u, hu⟩
    exact check v (Finset.mem_sdiff.mpr ⟨seen, fresh⟩) u hu

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem next_orientation :
    ∀ (n : ℕ), Bool.not (decide (n % 2 = 0)) = decide ((n + 1) % 2 = 0) := by
  exact fun (n : ℕ) => by
    by_cases he : n % 2 = 0
    · have ho : (n + 1) % 2 ≠ 0 := by omega
      simp [he, ho]
    · have ho : (n + 1) % 2 = 0 := by omega
      simp [he, ho]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem next_color_formula :
    let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
    ∀ (n : ℕ), nextColor (decide (n % 2 = 0)) ((((n + 1) / 2 : ℕ) : ℤ) % 2) =
          ((((n + 2) / 2 : ℕ) : ℤ) % 2) := by
  intro nextColor
  exact fun (n : ℕ) => by
    by_cases he : n % 2 = 0
    · simp only [nextColor, he, decide_true, if_true]
      omega
    · simp only [nextColor, he, decide_false, Bool.false_eq_true, if_false]
      omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem stages_from_two :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    ∀ (k : ℕ), AllFreeFresh (structureAt (k + 2)) (structureAt (k + 1)) ∧
        Profile (structureAt (k + 2)) (structureAt (k + 1))
          (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := by
  intro color Proposes AllFreeFresh Profile
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @AnalogPlus.structure_invariants
  have free_eq_added : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := @AnalogPlus.free_eq_added
  have next_profile : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), Profile (step S) S (!t) (nextColor t c) := @AnalogPlus.next_profile
  have fresh_step : ∀ {S : Finset Edge} (_accepted : addedEdges S = freeCandidates S), AllFreeFresh (step S) S := @AnalogPlus.fresh_step
  have seed_profile : Profile (structureAt 2) (structureAt 1) true 1 := @AnalogPlus.seed_profile
  have next_color_formula : ∀ (n : ℕ), nextColor (decide (n % 2 = 0)) ((((n + 1) / 2 : ℕ) : ℤ) % 2) =
        ((((n + 2) / 2 : ℕ) : ℤ) % 2) := @AnalogPlus.next_color_formula
  exact fun (k : ℕ) => by
    induction k with
    | zero =>
      exact ⟨fresh_step (S := structureAt 1) (by decide +kernel), seed_profile⟩
    | succ k ih =>
      have inv := structure_invariants (k + 2)
      have profile := next_profile inv ih.1 ih.2
      rw [next_orientation, next_color_formula] at profile
      exact ⟨fresh_step (free_eq_added inv ih.1 ih.2), profile⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem stage_age :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := by
  intro Proposes AllFreeFresh
  let color (v : Point) : ℤ := (v.1 + v.2) % 2
  let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
    ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
      isDiag (mkEdge v u) = diag ∧ color v = c
  have stages_from_two : ∀ (k : ℕ), AllFreeFresh (structureAt (k + 2)) (structureAt (k + 1)) ∧
      Profile (structureAt (k + 2)) (structureAt (k + 1))
        (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := @AnalogPlus.stages_from_two
  exact fun (n : ℕ) (hn : 2 ≤ n) => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (stages_from_two k).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem stage_profile :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
          ((((n + 1) / 2 : ℕ) : ℤ) % 2) := by
  intro color Profile
  let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
    (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
      ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
  let AllFreeFresh (S old : Finset Edge) : Prop :=
    ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
  have stages_from_two : ∀ (k : ℕ), AllFreeFresh (structureAt (k + 2)) (structureAt (k + 1)) ∧
      Profile (structureAt (k + 2)) (structureAt (k + 1))
        (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := @AnalogPlus.stages_from_two
  exact fun (n : ℕ) (hn : 2 ≤ n) => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (stages_from_two k).2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem no_same_stage_cross :
    ∀ (n : ℕ), addedEdges (structureAt n) = freeCandidates (structureAt n) := by
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let color (v : Point) : ℤ := (v.1 + v.2) % 2
  let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
    (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
      ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
  let AllFreeFresh (S old : Finset Edge) : Prop :=
    ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
  let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
    ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
      isDiag (mkEdge v u) = diag ∧ color v = c
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @AnalogPlus.structure_invariants
  have free_eq_added : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := @AnalogPlus.free_eq_added
  have stage_age : ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := @AnalogPlus.stage_age
  have stage_profile : ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
        ((((n + 1) / 2 : ℕ) : ℤ) % 2) := @AnalogPlus.stage_profile
  exact fun (n : ℕ) => by
    rcases n with _ | _ | n
    · decide +kernel
    · decide +kernel
    · exact free_eq_added (structure_invariants _) (stage_age _ (by omega)) (stage_profile _ (by omega))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem frontierTips_coordinates :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    ∀ (n : ℕ) (x y : ℤ), (x,y) ∈ frontierTips n ↔
          ((x=n ∨ x= -(n:ℤ)) ∧ (y=peak n ∨ y= -peak n)) ∨
          ((y=n ∨ y= -(n:ℤ)) ∧ (x=peak n ∨ x= -peak n)) := by
  intro rot mirror peak frontPoint frontierTips
  exact fun (n : ℕ) (x y : ℤ) => by
    simp only [frontierTips,frontPoint,mirror,rot,neg_neg,Finset.mem_insert,
      Finset.mem_singleton,Prod.mk.injEq]
    tauto

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dyadic_peak :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    ∀ {k : ℕ} (_hk : 1 ≤ k), peak (2^k) = (2:ℤ)^(k-1) := by
  intro peak
  exact fun {k : ℕ} (hk : 1 ≤ k) => by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    simp [peak,pow_succ]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dyadic_boundary_tip :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    ∀ {k : ℕ} (_hk : 1≤k) (x y : ℤ)
        (_degree : (neighbors (structureAt (2^k)) (x,y)).card=1)
        (_face : x=((2^k:ℕ):ℤ) ∨ x= -((2^k:ℕ):ℤ) ∨ y=((2^k:ℕ):ℤ) ∨ y= -((2^k:ℕ):ℤ)), (x,y) ∈ frontierTips (2^k) := by
  intro rot mirror peak frontPoint frontierTips
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
    (neighbors (structureAt n) ((n:ℤ),y)).card = 1
  have rot_inj : Function.Injective rot := @AnalogPlus.rot_inj
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @AnalogPlus.neighbors_turn
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @AnalogPlus.structure_invariants
  have outer_dyadic : ∀ {k : ℕ} (_hk : 1 ≤ k) (y : ℤ), ColumnLeaf (2^k) y ↔ y = -(2:ℤ)^(k-1) ∨ y=(2:ℤ)^(k-1) := @AnalogPlus.outer_dyadic
  have frontierTips_coordinates : ∀ (n : ℕ) (x y : ℤ), (x,y) ∈ frontierTips n ↔
        ((x=n ∨ x= -(n:ℤ)) ∧ (y=peak n ∨ y= -peak n)) ∨
        ((y=n ∨ y= -(n:ℤ)) ∧ (x=peak n ∨ x= -peak n)) := @AnalogPlus.frontierTips_coordinates
  have dyadic_peak : ∀ {k : ℕ} (_hk : 1 ≤ k), peak (2^k) = (2:ℤ)^(k-1) := @AnalogPlus.dyadic_peak
  exact fun {k : ℕ} (hk : 1≤k) (x y : ℤ)
      (degree : (neighbors (structureAt (2^k)) (x,y)).card=1)
      (face : x=((2^k:ℕ):ℤ) ∨ x= -((2^k:ℕ):ℤ) ∨ y=((2^k:ℕ):ℤ) ∨ y= -((2^k:ℕ):ℤ)) => by
    let n : ℕ := 2^k
    let degreeOne (a b : ℤ) := (neighbors (structureAt n) (a,b)).card=1
    have turnOne {a b : ℤ} (h : degreeOne a b) : degreeOne (-b) a := by
      change (neighbors (structureAt n) (rot (a,b))).card=1
      rw [neighbors_turn (structure_invariants n).1 (structure_invariants n).2.1,
        Finset.card_image_of_injective _ rot_inj]
      exact h
    have right {a b : ℤ} (ha : a=(n:ℤ)) (deg : degreeOne a b) :
        b=peak n ∨ b= -peak n := by
      subst a
      have h := (outer_dyadic hk b).mp deg
      rw [← dyadic_peak hk] at h
      exact h.symm
    apply (frontierTips_coordinates n x y).mpr
    have h : degreeOne x y := degree
    rcases face with hx|hx|hy|hy
    · exact Or.inl ⟨Or.inl hx, right hx h⟩
    · have q := right (by omega : -x=(n:ℤ)) (turnOne (turnOne h))
      exact Or.inl ⟨Or.inr hx, by rcases q with q|q <;> omega⟩
    · have h3 := turnOne (turnOne (turnOne h))
      have q := right (by rw [neg_neg]; exact hy : - -y=(n:ℤ)) h3
      exact Or.inr ⟨Or.inl hy, by rcases q with q|q <;> omega⟩
    · exact Or.inr ⟨Or.inr hy, right (by omega : -y=(n:ℤ)) (turnOne h)⟩

end AnalogPlus
/-
The two clocks for the diagonal seed, common growth laws.
Source: OEIS A194435, OMA reductions A194433.R1 and A194435.R1.H1.
An offset d=0 denotes P, d=1 denotes X.
-/

namespace TwoClocks
open OMA.S_oeis_a194435 hiding structureAt initialCross
open AnalogPlus

abbrev X := OMA.S_oeis_a194435.structureAt
abbrev G (d : ℤ) := if d = 0 then structureAt else X

def R (p : Point) : Point := (-p.2,p.1)

def F (p : Point) : Point := (p.1,-p.2)

def J (p : Point) : Point := (p.2,p.1)

def Maps (S : Finset Edge) (f : Point → Point) := ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S

def Canon (e : Edge) := mkEdge e.1 e.2 = e

def UnitE (e : Edge) :=
  -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
  -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2

def Inv (S : Finset Edge) := Maps S R ∧ (∀ e ∈ S, Canon e) ∧ (∀ e ∈ S, UnitE e)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem nextG {t : ℕ} (ht : 1 ≤ t) (d : ℤ) : G d (t+1) = step (G d t) := by
  cases t with
  | zero => omega
  | succ n => unfold G; split <;> rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem grow {t s : ℕ} (h : t ≤ s) (d : ℤ) : G d t ⊆ G d s := by
  induction s, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ s _ ih =>
    apply ih.trans
    by_cases hs : 1 ≤ s
    · rw [nextG hs]; exact Finset.subset_union_left
    · have h0 : s = 0 := by omega
      subst s
      have : G d 0 = ∅ := by unfold G; split <;> rfl
      rw [this]; exact Finset.empty_subset _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem inv (d : ℤ) (t : ℕ) : Inv (G d t) := by
  unfold G
  split
  · exact structure_invariants _
  induction t using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|n
    · change Inv ∅; simp [Inv,Maps]
    rcases n with _|n
    · change Inv OMA.S_oeis_a194435.initialCross
      unfold Inv Maps Canon UnitE R; decide +kernel
    · have old := ih (n+1) (by omega)
      have new : Inv (addedEdges (X (n+1))) := added_invariants old
      change Inv (X (n+1) ∪ addedEdges (X (n+1)))
      refine ⟨?_,?_,?_⟩
      · intro e he
        rcases Finset.mem_union.mp he with he|he
        · exact Finset.mem_union_left _ (old.1 e he)
        · exact Finset.mem_union_right _ (new.1 e he)
      · intro e he; exact (Finset.mem_union.mp he).elim (old.2.1 e) (new.2.1 e)
      · intro e he; exact (Finset.mem_union.mp he).elim (old.2.2 e) (new.2.2 e)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem symF (d : ℤ) (t : ℕ) : Maps (G d t) F := by
  induction t using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|n
    · unfold G; split <;> change Maps ∅ F <;> simp [Maps]
    rcases n with _|n
    · unfold G; split
      · exact stage_reflection true 1
      · change Maps OMA.S_oeis_a194435.initialCross F
        unfold Maps F; decide +kernel
    · have old := ih (n+1) (by omega)
      have new : Maps (addedEdges (G d (n+1))) F := added_mirror (b:=true) old (inv d (n+1)).2.1
      rw [nextG (by omega)]
      intro e he
      rcases Finset.mem_union.mp he with he|he
      · exact Finset.mem_union_left _ (old e he)
      · exact Finset.mem_union_right _ (new e he)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem move {S : Finset Edge} {f : Point → Point} (h : Maps S f) {p q : Point}
    (he : mkEdge p q ∈ S) : mkEdge (f p) (f q) ∈ S := by
  have hh := h _ he
  rcases mk_cases p q with hm|hm <;> rw [hm] at hh
  · exact hh
  · rw [mk_swap]; exact hh

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem symJ (d : ℤ) (t : ℕ) : Maps (G d t) J := by
  intro e he
  simpa [F,R,J] using move (inv d t).1 (symF d t _ he)

def PropAt (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
  (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
    ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e

def Age (S old : Finset Edge) : Prop :=
  ∀ v e, PropAt S v e → e ∈ freeCandidates S → v ∉ vertices old

def Prof (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
  ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
    isDiag (mkEdge v u) = diag ∧ (v.1 + v.2)%2 = c

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem XP (n : ℕ) : Age (X (n+2)) (X (n+1)) ∧ ∃ b c, Prof (X (n+2)) (X (n+1)) b c := by
  induction n with
  | zero =>
    refine ⟨fresh_step (S := X 1) (by decide +kernel),false,1,?_⟩
    have check : ∀ v ∈ vertices (X 2) \ vertices (X 1),
        ∀ u ∈ neighbors (X 2) v, isDiag (mkEdge v u) = false ∧ (v.1+v.2)%2 = 1 := by decide +kernel
    intro v fresh u hu
    exact check v (Finset.mem_sdiff.mpr ⟨(vertex_iff _ v).2 ⟨u,hu⟩,fresh⟩) u hu
  | succ n ih =>
    obtain ⟨age,b,c,prof⟩ := ih
    have iv : Inv (X (n+2)) := by simpa [G] using inv 1 (n+2)
    exact ⟨fresh_step (free_eq_added iv age prof),_,_,next_profile iv age prof⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem freeG (d : ℤ) (n : ℕ) : addedEdges (G d n) = freeCandidates (G d n) := by
  unfold G; split
  · exact no_same_stage_cross n
  match n with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | n+2 =>
    obtain ⟨age,b,c,prof⟩ := XP n
    have iv : Inv (X (n+2)) := by simpa [G] using inv 1 (n+2)
    exact free_eq_added iv age prof

end TwoClocks

namespace TwoClocks
open OMA.S_oeis_a194435 hiding structureAt initialCross
open AnalogPlus

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
@[simp] theorem G0 : G 0 = structureAt := by simp [G]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
@[simp] theorem G1 : G 1 = X := by simp [G]

def Clear (S : Finset Edge) (p q : Point) :=
  ¬(isDiag (mkEdge p q) = true ∧ oppDiag (mkEdge p q) ∈ S)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem planar (d : ℤ) (t : ℕ) {p q : Point} (h : mkEdge p q ∈ G d t) : Clear (G d t) p q := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases t with _|t
    · unfold G at h; split at h <;> exact absurd h (Finset.notMem_empty _)
    rcases t with _|t
    · have check : ∀ e ∈ G d 1, ¬(isDiag e = true ∧ oppDiag e ∈ G d 1) := by
        unfold G; split <;> decide +kernel
      exact check _ h
    rw [nextG (by omega)] at h ⊢
    intro hc
    obtain ⟨diag,opp⟩ := hc
    rcases Finset.mem_union.mp h with a|a
    · rcases Finset.mem_union.mp opp with b|b
      · exact ih _ (by omega) a ⟨diag,b⟩
      · apply (Finset.mem_filter.mp (Finset.mem_filter.mp b).1).2.2
        rw [opp_mk,opp_mk]
        refine ⟨?_,a⟩
        simp only [diag_mk,Bool.and_eq_true,bne_iff_ne] at diag ⊢
        exact ⟨diag.1,Ne.symm diag.2⟩
    · rcases Finset.mem_union.mp opp with b|b
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp a).1).2.2 ⟨diag,b⟩
      · exact (Finset.mem_filter.mp a).2 ⟨diag,(Finset.mem_filter.mp b).1⟩

def beam (d x : ℤ) : Point := (x,(x+d)/2)
open ToothpickPascal ToothpickBoundary in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem pascalPeak (s : ℕ) : (s:ℤ) ∈ S s ∧ ∀ x ∈ S s, x ≤ (s:ℤ) := by
  induction s with
  | zero => simp [S_zero]
  | succ s ih =>
    rw [S_succ]
    constructor
    · apply (mem_advance _ _ _).mpr; left
      refine ⟨by simpa using ih.1,?_⟩
      intro h; have := ih.2 _ h; omega
    · intro x hx
      rcases (mem_advance _ _ _).mp hx with h|h <;> have := ih.2 _ h.1 <;> omega
open ToothpickPascal ToothpickBoundary in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem Xray (n : ℕ) (hn : 1 ≤ n) :
    neighbors (X n) (beam 1 n) = {beam 1 ((n:ℤ)-1)} := by

  by_cases h : n = 1
  · subst n; decide +kernel
  let s := n/2
  have hs : 1 ≤ s := by unfold s; omega
  have row : evenRow (X (2*s)) ((2*s:ℕ):ℤ) (S s) := by simpa using right_even s hs
  by_cases he : n%2 = 0
  · have eq : n = 2*s := by unfold s; omega
    rw [eq]
    have e : beam 1 (↑(2*s:ℕ)) = (((2*s:ℕ):ℤ),(s:ℤ)) := by
      apply Prod.ext <;> dsimp [beam]; omega
    rw [e,row,if_pos (pascalPeak s).1]
    congr 1
    apply Prod.ext <;> dsimp [beam]; omega
  · have eq : n = 2*s+1 := by unfold s; omega
    rw [eq]
    have e : beam 1 (↑(2*s+1:ℕ)) = (((2*s:ℕ):ℤ)+1,(s:ℤ)+1) := by
      apply Prod.ext <;> dsimp [beam]; omega
    have lo : (s:ℤ)+1-1 ∈ S s := by simpa using (pascalPeak s).1
    have hi : (s:ℤ)+1+1 ∉ S s := by intro bad; have := (pascalPeak s).2 _ bad; omega
    rw [e,odd_row (by omega) row (separated s),parents,if_pos lo,if_neg hi,Finset.union_empty]
    congr 1
    apply Prod.ext <;> dsimp [beam] <;> omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem ray {d : ℤ} (hd : 0 ≤ d ∧ d ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    neighbors (G d n) (beam d n) = {beam d ((n:ℤ)-1)} := by
  obtain ⟨a0,a1⟩ := hd; interval_cases d
  · simpa [beam] using tip_neighbors (peak_link n hn)
  · rw [G1]; exact Xray n hn

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem link {d i : ℤ} {n : ℕ} (hd : 0 ≤ d ∧ d ≤ 1) (hi : 1 ≤ i) (hi' : i ≤ n) :
    mkEdge (beam d i) (beam d (i-1)) ∈ G d n := by
  apply grow (t:=i.toNat) (s:=n) (by omega) d
  apply (neighbor_mk (inv _ _).2.1 _ _).mp
  have h := ray hd i.toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega)] at h
  simp [h]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem adj {p q : Point} {d : ℤ} {t : ℕ} (h : mkEdge p q ∈ G d t) :
    -1 ≤ p.1-q.1 ∧ p.1-q.1 ≤ 1 ∧ -1 ≤ p.2-q.2 ∧ p.2-q.2 ≤ 1 :=
  unit_neighbor (inv d t).2.2 ((neighbor_mk (inv d t).2.1 p q).mpr h)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem sep {p q : Point} {d : ℤ} {t : ℕ} (hd : 0 ≤ d ∧ d ≤ 1)
    (h : mkEdge p q ∈ G d t) (hx : 0 ≤ q.1)
    (lo : p.2 < (p.1+d)/2) (hi : (q.1+d)/2 < q.2) : False := by
  have a := adj h
  have b : oppDiag (mkEdge p q) = mkEdge (beam d (q.1+1)) (beam d (q.1+1-1)) := by
    rw [opp_mk]
    congr 1 <;> apply Prod.ext <;> dsimp [beam] <;> omega
  let N := max t (q.1+1).toNat
  apply planar d N (grow (le_max_left ..) d h)
  rw [b]
  exact ⟨by simp only [diag_mk,Bool.and_eq_true,bne_iff_ne]; omega,
    link hd (by omega) (by unfold N;omega)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem speed {p q : Point} {d : ℤ} {t : ℕ} (h : mkEdge p q ∈ G d t) : p.1 ≤ t := by
  have hv := (vertex_iff (G d t) p).mpr ⟨q,(neighbor_mk (inv d t).2.1 p q).mpr h⟩
  unfold G at hv; split at hv
  · exact (vertex_bound hv).1
  · exact (ToothpickFrontier.speed t hv).2.1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem beamTime {d x : ℤ} {t : ℕ} (hd : 0 ≤ d ∧ d ≤ 1) (ht : 1 ≤ t)
    (hx : 0 ≤ x) (card : (neighbors (G d t) (beam d x)).card = 1) : x = (t:ℤ) := by
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp card
  have uniq : ∀ q, mkEdge (beam d x) q ∈ G d t ↔ q = u := by
    intro q; rw [← neighbor_mk (inv d t).2.1,hu,Finset.mem_singleton]
  have hi := speed ((uniq u).mpr rfl)
  dsimp [beam] at hi
  by_contra bad
  have k := link hd (show 1 ≤ x+1 by omega) (show x+1 ≤ (t:ℤ) by omega)
  rw [add_sub_cancel_right,mk_swap] at k
  have a := (uniq _).mp k
  by_cases pos : 1 ≤ x
  · have b := (uniq _).mp (link hd pos (by omega))
    have := congrArg Prod.fst (a.trans b.symm)
    dsimp [beam] at this; omega
  · have zero : x = 0 := by omega
    have prev : mkEdge (beam d x) (-1,-d) ∈ G d 1 := by
      subst x; obtain ⟨a0,a1⟩ := hd; interval_cases d <;> decide +kernel
    have b := (uniq _).mp (grow ht d prev)
    have := congrArg Prod.fst (a.trans b.symm)
    dsimp [beam] at this; omega

end TwoClocks

namespace TwoClocks
open OMA.S_oeis_a194435 hiding structureAt initialCross
open AnalogPlus

def Aim (p u q : Point) : Prop :=
  (q.1-p.1,q.2-p.2) ∈ branchDirs (p.1-u.1,p.2-u.2)

def Arm (S : Finset Edge) (p q : Point) : Prop :=
  ∃ u, neighbors S p = {u} ∧ Aim p u q

def Shoot (S : Finset Edge) (p q : Point) : Prop :=
  Arm S p q ∧ Clear S p q

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem Arm.prop {S : Finset Edge} {p q : Point} (h : Arm S p q) :
    PropAt S p (mkEdge p q) := by
  obtain ⟨u,h,dir⟩ := h
  exact ⟨by simp [h],u,by simp [h],_,dir,by simp⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem Shoot.free {d : ℤ} {t : ℕ} {p q : Point} (h : Shoot (G d t) p q) :
    mkEdge p q ∈ freeCandidates (G d t) := by
  refine Finset.mem_filter.mpr ⟨raw_of_proposes h.1.prop,?_,h.2⟩
  intro old
  have hu := (neighbor_mk (inv d t).2.1 _ _).mpr old
  obtain ⟨u,hn,dir⟩ := h.1
  rw [hn,Finset.mem_singleton] at hu
  subst q
  unfold Aim branchDirs at dir
  split_ifs at dir <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at dir <;> omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem Shoot.added {d : ℤ} {t : ℕ} {p q : Point} (h : Shoot (G d t) p q) :
    mkEdge p q ∈ addedEdges (G d t) := by rw [freeG]; exact h.free

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem shoots {S : Finset Edge} {e : Edge} (he : e ∈ addedEdges S) :
    ∃ p q, e = mkEdge p q ∧ Shoot S p q := by
  have hf := (Finset.mem_filter.mp he).1
  obtain ⟨p,card,u,hu,b,dir,eq⟩ := exists_proposes (Finset.mem_filter.mp hf).1
  obtain ⟨z,single⟩ := Finset.card_eq_one.mp card
  rw [single,Finset.mem_singleton] at hu
  subst z
  subst e
  refine ⟨_,_,rfl,⟨u,single,?_⟩,(Finset.mem_filter.mp hf).2.2⟩
  simpa [Aim] using dir

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem shots {d : ℤ} {t : ℕ} {p q : Point} :
    mkEdge p q ∈ addedEdges (G d t) ↔ Shoot (G d t) p q ∨ Shoot (G d t) q p := by
  constructor
  · intro h
    obtain ⟨u,v,eq,k⟩ := shoots h
    rcases in_mk_edge eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl k
    · exact .inr k
  · rintro (h|h)
    · exact h.added
    · rw [mk_swap]; exact h.added

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem nearShot {d : ℤ} {t : ℕ} {p q : Point} (ht : 1 ≤ t) (h : Shoot (G d t) p q) :
    -1 ≤ p.1-q.1 ∧ p.1-q.1 ≤ 1 ∧ -1 ≤ p.2-q.2 ∧ p.2-q.2 ≤ 1 := by
  apply adj (d:=d) (t:=t+1)
  rw [nextG ht]; exact Finset.mem_union_right _ h.added

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem singleMove {d : ℤ} {t : ℕ} {p u : Point} {f : Point → Point}
    (hf : Maps (G d t) f) (hff : Function.Involutive f)
    (h : neighbors (G d t) p = {u}) :
    neighbors (G d t) (f p) = {f u} := by
  ext q
  rw [Finset.mem_singleton,← hff q,neighbor_mk (inv d t).2.1]
  have H := (neighbor_mk (inv d t).2.1 p (f q))
  rw [h,Finset.mem_singleton] at H
  constructor
  · intro e
    have m := move hf e
    rw [hff,hff] at m
    rw [H.mpr m]
  · intro eq
    exact move hf (H.mp (hff.injective eq))
/-- Transformations of the northeast beam used by the two charts. -/

def Wall (f : Point → Point) : Prop := f = id ∨ f = F ∨ f = J

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem Wall.map {f : Point → Point} (h : Wall f) (d : ℤ) (t : ℕ) : Maps (G d t) f := by
  rcases h with rfl|rfl|rfl
  · intro e he; change mkEdge e.1 e.2 ∈ _; rw [show mkEdge e.1 e.2 = e from (inv d t).2.1 _ he]; exact he
  · exact symF d t
  · exact symJ d t

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem Wall.inv {f : Point → Point} (h : Wall f) : Function.Involutive f := by
  rcases h with rfl|rfl|rfl <;> intro p <;> simp [F,J]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem wallSingle {d x : ℤ} {t : ℕ} (hd : 0 ≤ d ∧ d ≤ 1) (ht : 1 ≤ t)
    (hx : 0 ≤ x) {f : Point → Point} (hf : Wall f) (u : Point) :
    neighbors (G d t) (f (beam d x)) = {u} ↔ x = (t:ℤ) ∧ u = f (beam d (x-1)) := by
  constructor
  · intro h
    have m := singleMove (hf.map d t) hf.inv h
    rw [hf.inv] at m
    have hx' := beamTime hd ht hx (by simp [m])
    rw [hx'] at h ⊢
    have h' := singleMove (hf.map d t) hf.inv (ray hd t ht)
    exact ⟨rfl,Finset.singleton_inj.mp (h.symm.trans h')⟩
  · rintro ⟨rfl,rfl⟩
    exact singleMove (hf.map d t) hf.inv (ray hd t ht)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem wallClear {d x : ℤ} {t : ℕ} (hd : 0 ≤ d ∧ d ≤ 1) (ht : 1 ≤ t)
    (hx : 0 ≤ x) {f : Point → Point} (hf : Wall f) {q : Point}
    (h : Arm (G d t) (f (beam d x)) q) : Clear (G d t) (f (beam d x)) q := by
  obtain ⟨u,hu,dir⟩ := h
  obtain ⟨rfl,rfl⟩ := (wallSingle hd ht hx hf _).mp hu
  rintro ⟨diag,opp⟩
  rw [opp_mk,mk_swap] at opp
  have bx := speed opp
  rw [mk_swap] at opp
  have byy := speed (move (symJ _ _) opp)
  simp only [diag_mk,Bool.and_eq_true,bne_iff_ne] at diag
  rcases hf with rfl|rfl|rfl <;>
    dsimp [Aim,F,J,beam,branchDirs] at bx byy diag dir <;> split_ifs at dir <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at dir <;> omega

end TwoClocks

namespace TwoClocks
open OMA.S_oeis_a194435 hiding structureAt initialCross
open AnalogPlus

/-- true: northeast, false: east. -/

def Zone (m : Bool) (d : ℤ) (p : Point) : Prop :=
  if m then d ≤ p.1 ∧ d ≤ p.2 ∧ (p.1+d)/2 ≤ p.2 ∧ (p.2+d)/2 ≤ p.1
  else 1-d ≤ p.1 ∧ -((p.1+d)/2) ≤ p.2 ∧ p.2 ≤ (p.1+d)/2

def Core (m : Bool) (d : ℤ) (p : Point) : Prop :=
  if m then d ≤ p.1 ∧ d ≤ p.2 ∧ (p.1+d)/2 < p.2 ∧ (p.2+d)/2 < p.1
  else 1-d ≤ p.1 ∧ -((p.1+d)/2) < p.2 ∧ p.2 < (p.1+d)/2

def dx (m : Bool) : ℤ := if m then -1 else 1

def dy (m : Bool) : ℤ := if m then -1 else 0

def tr (m : Bool) (p : Point) : Point := (p.1+dx m,p.2+dy m)

def back (m : Bool) (p : Point) : Point := (p.1-dx m,p.2-dy m)

def tick (m : Bool) (t : ℕ) := if m then t-1 else t+1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
@[simp] theorem back_tr (m : Bool) (p : Point) : back m (tr m p) = p := by simp [tr,back]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
@[simp] theorem tr_back (m : Bool) (p : Point) : tr m (back m p) = p := by simp [tr,back]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem tr_inj (m : Bool) : Function.Injective (tr m) :=
  Function.LeftInverse.injective (back_tr m)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem tick_cast (m : Bool) {t : ℕ} (ht : 1 ≤ t) : (tick m t:ℤ) = (t:ℤ)+dx m := by
  cases m <;> simp [tick,dx]; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem tick_pos (m : Bool) {t : ℕ} (ht : 2 ≤ t) : 1 ≤ tick m t := by
  cases m <;> simp [tick]; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem tick_succ (m : Bool) {t : ℕ} (ht : 1 ≤ t) : tick m (t+1) = tick m t + 1 := by
  cases m <;> simp [tick]; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem tr_zone (m : Bool) (p : Point) : Zone m 0 (tr m p) ↔ Zone m 1 p := by
  cases m <;> simp [Zone,tr,dx,dy]; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem tr_core (m : Bool) (p : Point) : Core m 0 (tr m p) ↔ Core m 1 p := by
  cases m <;> simp [Core,tr,dx,dy]; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem Core.zone {m : Bool} {d : ℤ} {p : Point} (hp : Core m d p) : Zone m d p := by
  cases m <;> simp [Core,Zone] at * <;> omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem confined {m : Bool} {d : ℤ} {t : ℕ} {p q : Point} (hd : 0 ≤ d ∧ d ≤ 1)
    (hp : Core m d p) (h : mkEdge p q ∈ G d t) : Zone m d q := by
  have a := adj h
  cases m with
  | true =>
    simp only [Core,Zone,if_true] at hp ⊢
    refine ⟨by omega,by omega,?_,?_⟩
    · by_contra! lo
      rw [mk_swap] at h
      exact sep hd h (by omega) lo hp.2.2.1
    · by_contra! lo
      rw [mk_swap] at h
      exact sep hd (move (symJ _ _) h) (by dsimp [J];omega) lo hp.2.2.2
  | false =>
    simp [Core,Zone] at hp ⊢
    refine ⟨by omega,?_,?_⟩
    · by_contra! lo
      apply sep hd (move (symF _ _) h) <;> dsimp [F] <;> omega
    · by_contra! hi
      exact sep hd h (by omega) hp.2.2 hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem corners {m : Bool} {p q : Point} (hp : Core m 1 p)
    (near : -1 ≤ p.1-q.1 ∧ p.1-q.1 ≤ 1 ∧ -1 ≤ p.2-q.2 ∧ p.2-q.2 ≤ 1) :
    Zone m 1 (p.1,q.2) ∧ Zone m 1 (q.1,p.2) := by
  cases m <;> simp [Zone,Core] at * <;> omega

def Corr (m : Bool) (t : ℕ) :=
  ∀ p q, Zone m 1 p → Zone m 1 q →
  (mkEdge p q ∈ G 1 t ↔ mkEdge (tr m p) (tr m q) ∈ G 0 (tick m t))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem innerNbr {m : Bool} {t : ℕ} {p : Point} (corr : Corr m t) (hp : Core m 1 p)
    (q : Point) :
    q ∈ neighbors (G 1 t) p ↔ tr m q ∈ neighbors (G 0 (tick m t)) (tr m p) := by
  rw [neighbor_mk (inv _ _).2.1,neighbor_mk (inv _ _).2.1]
  constructor
  · intro h; exact (corr _ _ hp.zone (confined (by omega) hp h)).mp h
  · intro h
    have hq := confined (by omega) ((tr_core _ _).mpr hp) h
    exact (corr _ _ hp.zone ((tr_zone _ _).mp hq)).mpr h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem innerSingle {m : Bool} {t : ℕ} {p : Point} (corr : Corr m t) (hp : Core m 1 p)
    (u : Point) :
    neighbors (G 1 t) p = {u} ↔ neighbors (G 0 (tick m t)) (tr m p) = {tr m u} := by
  constructor
  · intro h
    ext q
    obtain ⟨v,rfl⟩ := Function.RightInverse.surjective (tr_back m) q
    rw [← innerNbr corr hp,h,Finset.mem_singleton,Finset.mem_singleton,(tr_inj m).eq_iff]
  · intro h
    ext q
    rw [innerNbr corr hp,h,Finset.mem_singleton,Finset.mem_singleton,(tr_inj m).eq_iff]

def Face (m : Bool) (p : Point) : Prop :=
  ∃ (f : Point → Point) (x : ℤ), Wall f ∧ 0 ≤ x ∧ 0 ≤ x + dx m ∧ p = f (beam 1 x) ∧
  (∀ y, tr m (f (beam 1 y)) = f (beam 0 (y + dx m)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem zoneCase {m : Bool} {p : Point} (hp : Zone m 1 p) : Core m 1 p ∨ Face m p := by
  by_cases h : Core m 1 p
  · exact .inl h
  right
  cases m with
  | true =>
    simp [Core,Zone] at h hp
    by_cases e : p.2 = (p.1+1)/2
    · refine ⟨id,p.1,Or.inl rfl,by omega,by simp [dx];omega,?_,?_⟩
      · apply Prod.ext <;> dsimp [beam] <;> omega
      · intro y; apply Prod.ext <;> simp [beam,tr,dx,dy] <;> omega
    · refine ⟨J,p.2,Or.inr (.inr rfl),by omega,by simp [dx];omega,?_,?_⟩
      · apply Prod.ext <;> dsimp [beam,J] <;> omega
      · intro y; apply Prod.ext <;> simp [beam,J,tr,dx,dy] <;> omega
  | false =>
    simp [Core,Zone] at h hp
    by_cases e : p.2 = (p.1+1)/2
    · refine ⟨id,p.1,Or.inl rfl,by omega,by dsimp [dx]; omega,?_,?_⟩
      · apply Prod.ext <;> dsimp [beam] <;> omega
      · intro y; apply Prod.ext <;> simp [beam,tr,dx,dy] <;> omega
    · refine ⟨F,p.1,Or.inr (.inl rfl),by omega,by dsimp [dx]; omega,?_,?_⟩
      · apply Prod.ext <;> dsimp [beam,F] <;> omega
      · intro y; apply Prod.ext <;> simp [beam,F,tr,dx,dy] <;> omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem single {m : Bool} {t : ℕ} {p : Point} (ht : 2 ≤ t) (corr : Corr m t)
    (hp : Zone m 1 p) (u : Point) :
    neighbors (G 1 t) p = {u} ↔ neighbors (G 0 (tick m t)) (tr m p) = {tr m u} := by
  rcases zoneCase hp with h|⟨f,x,hf,hx,hx',rfl,sh⟩
  · exact innerSingle corr h _
  rw [sh,wallSingle (by omega) (by omega) hx hf,wallSingle (by omega) (tick_pos _ ht) hx' hf]
  rw [tick_cast _ (by omega),show x+dx m - 1 = x-1+dx m by omega,← sh,(tr_inj m).eq_iff]
  simp

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem armEq {m : Bool} {t : ℕ} {p : Point} (ht : 2 ≤ t) (corr : Corr m t)
    (hp : Zone m 1 p) (q : Point) :
    Arm (G 1 t) p q ↔ Arm (G 0 (tick m t)) (tr m p) (tr m q) := by
  constructor
  · rintro ⟨u,h,a⟩
    exact ⟨_,(single ht corr hp u).mp h,by simpa [Aim,tr] using a⟩
  · rintro ⟨u,h,a⟩
    obtain ⟨v,rfl⟩ := Function.RightInverse.surjective (tr_back m) u
    exact ⟨_,(single ht corr hp v).mpr h,by simpa [Aim,tr] using a⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem shotEq {m : Bool} {t : ℕ} {p : Point} (ht : 2 ≤ t) (corr : Corr m t)
    (hp : Zone m 1 p) (q : Point) :
    Shoot (G 1 t) p q ↔ Shoot (G 0 (tick m t)) (tr m p) (tr m q) := by
  have ah := armEq ht corr hp q
  rcases zoneCase hp with h|⟨f,x,hf,hx,hx',rfl,sh⟩
  · have cc : -1 ≤ p.1-q.1 ∧ p.1-q.1 ≤ 1 ∧ -1 ≤ p.2-q.2 ∧ p.2-q.2 ≤ 1 →
        (Clear (G 1 t) p q ↔ Clear (G 0 (tick m t)) (tr m p) (tr m q)) := by
      intro near
      obtain ⟨j,k⟩ := corners h near
      simp only [Clear,diag_mk,opp_mk,corr _ _ j k,Bool.and_eq_true,bne_iff_ne]
      simp [tr]
    exact ⟨fun H => ⟨ah.mp H.1,(cc (nearShot (by omega) H)).mp H.2⟩,
      fun H => ⟨ah.mpr H.1,(cc (by simpa [tr] using nearShot (tick_pos _ ht) H)).mpr H.2⟩⟩
  · rw [sh] at ah ⊢
    exact ⟨fun H => ⟨ah.mp H.1,wallClear (by omega) (tick_pos _ ht) hx' hf (ah.mp H.1)⟩,
      fun H => ⟨ah.mpr H.1,wallClear (by omega) (by omega) hx hf (ah.mpr H.1)⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem stepCorr {m : Bool} {t : ℕ} (ht : 2 ≤ t) (corr : Corr m t) : Corr m (t+1) := by
  intro p q hp hq
  rw [tick_succ m (by omega),nextG (by omega),nextG (tick_pos m ht)]
  simp only [step,Finset.mem_union,corr _ _ hp hq,shots,shotEq ht corr hp,shotEq ht corr hq]

end TwoClocks

namespace TwoClocks
open OMA.S_oeis_a194435 hiding structureAt initialCross
open AnalogPlus

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem startCorr (m : Bool) : Corr m 2 := by
  have toP : ∀ e ∈ G 1 2, Zone m 1 e.1 → Zone m 1 e.2 →
      mkEdge (tr m e.1) (tr m e.2) ∈ G 0 (tick m 2) := by
    cases m <;> unfold Zone <;> decide +kernel
  have toX : ∀ e ∈ G 0 (tick m 2), Zone m 0 e.1 → Zone m 0 e.2 →
      mkEdge (back m e.1) (back m e.2) ∈ G 1 2 := by
    cases m <;> unfold Zone <;> decide +kernel
  intro p q hp hq
  constructor
  · intro h
    have a := toP _ h
    rcases mk_cases p q with e|e <;> rw [e] at a
    · exact a hp hq
    · rw [mk_swap];exact a hq hp
  · intro h
    have a := toX _ h
    have hp' := (tr_zone m _).mpr hp
    have hq' := (tr_zone m _).mpr hq
    rcases mk_cases (tr m p) (tr m q) with e|e <;> rw [e] at a
    · simpa using a hp' hq'
    · rw [mk_swap];simpa using a hq' hp'

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem clocks (m : Bool) (t : ℕ) (ht : 2 ≤ t) : Corr m t := by
  induction t,ht using Nat.le_induction with
  | base => exact startCorr m
  | succ t ht ih => exact stepCorr ht ih

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem oldEq {m : Bool} {p : Point} {t : ℕ} (hp : Core m 1 p) (ht : 2 ≤ t) :
    p ∈ vertices (G 1 t) ↔ tr m p ∈ vertices (G 0 (tick m t)) := by
  rw [vertex_iff,vertex_iff]
  constructor
  · rintro ⟨u,hu⟩; exact ⟨_,(innerNbr (clocks m t ht) hp u).mp hu⟩
  · rintro ⟨u,hu⟩
    obtain ⟨v,rfl⟩ := Function.RightInverse.surjective (tr_back m) u
    exact ⟨v,(innerNbr (clocks m t ht) hp v).mpr hu⟩

end TwoClocks

namespace TwoClocks
open OMA.S_oeis_a194435 hiding structureAt initialCross
open AnalogPlus

def PlusShell : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ p : Point, p ∉ vertices (G 0 (2^k-1-1)) →
    (neighbors (G 0 (2^k-1)) p).card = 1 →
    (|p.1| = ((2^k-1:ℕ):ℤ) ∨ |p.2| = ((2^k-1:ℕ):ℤ))

def Fresh (d : ℤ) (t : ℕ) (p u : Point) : Prop :=
  p ∉ vertices (G d (t-1)) ∧ neighbors (G d t) p = {u}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem Fresh.edge {d : ℤ} {t : ℕ} {p u : Point} (h : Fresh d t p u) : mkEdge p u ∈ G d t := by
  rw [← neighbor_mk (inv d t).2.1,h.2]; simp

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem Fresh.moveTo {d : ℤ} {t : ℕ} {p u : Point} (h : Fresh d t p u)
    {f : Point → Point} (hf : ∀ n, Maps (G d n) f) (hff : Function.Involutive f) :
    Fresh d t (f p) (f u) := by
  refine ⟨?_,singleMove (hf t) hff h.2⟩
  intro bad
  obtain ⟨q,hq⟩ := (vertex_iff _ _).mp bad
  have m := move (hf _) ((neighbor_mk (inv _ _).2.1 _ _).mp hq)
  rw [hff] at m
  exact h.1 ((vertex_iff _ _).mpr ⟨_,(neighbor_mk (inv _ _).2.1 _ _).mpr m⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem Fresh.shooting {d : ℤ} {t : ℕ} {p u : Point} (ht : 1 ≤ t) (h : Fresh d (t+1) p u) :
    Shoot (G d t) u p := by
  have edge := h.edge
  have old := h.1
  rw [Nat.add_sub_cancel] at old
  rw [nextG ht,step,Finset.mem_union,shots] at edge
  rcases edge with e|e|e
  · exact (old ((vertex_iff _ _).mpr ⟨u,(neighbor_mk (inv _ _).2.1 _ _).mpr e⟩)).elim
  · obtain ⟨v,ev,_⟩ := e.1
    exact (old ((vertex_iff _ _).mpr ⟨v,by simp [ev]⟩)).elim
  · exact e

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem shooterNew {t : ℕ} {p q : Point} (ht : 2 ≤ t) (h : Shoot (G 0 t) p q) :
    ∃ u, Fresh 0 t p u ∧ Aim p u q := by
  obtain ⟨u,hu,dir⟩ := h.1
  have age : Age (G 0 t) (G 0 (t-1)) := by rw [G0]; exact stage_age _ ht
  exact ⟨u,⟨age _ _ h.1.prop h.free,hu⟩,dir⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem plusFront {t : ℕ} {p u : Point} (h : mkEdge p u ∈ G 0 t) (hp : p.1 = t) :
    p.2 ≤ (t:ℤ)/2 ∧ u.1 = (t:ℤ)-1 ∧ (t%2 ≠ 0 → u.2=p.2) := by
  have b := (neighbor_mk (inv 0 t).2.1 _ _).mpr h
  rw [G0] at b
  have a := (bounds_at t p u b).2 hp
  exact ⟨a.1,a.2.2.1,fun g => by simpa only [if_pos g] using a.2.2.2.1⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem noMiddle {t : ℕ} {p u : Point} (h : Fresh 0 t p u)
    (hp : Core true 0 p) (rim : |p.1| = (t:ℤ) ∨ |p.2| = (t:ℤ)) : False := by
  simp [Core] at hp
  simp only [abs_eq_max_neg] at rim
  rcases rim with a|a
  · have := (plusFront h.edge (by omega)).1; omega
  · have := (plusFront (move (symJ _ _) h.edge) (by dsimp [J];omega)).1
    dsimp [J] at this; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem carry {t : ℕ} {p u q : Point} (ho : t%2 ≠ 0) (h : mkEdge p u ∈ G 0 t)
    (a : Aim p u q) (rim : |p.1| = (t:ℤ) ∨ |p.2| = (t:ℤ)) :
    |q.1| = (t:ℤ)+1 ∨ |q.2| = (t:ℤ)+1 := by
  simp only [abs_eq_max_neg] at rim ⊢
  have east : ∀ v w : Point, mkEdge v w ∈ G 0 t → v.1 = t → w.1 = (t:ℤ)-1 ∧ w.2=v.2 := by
    intro v w e hv
    have b := plusFront e hv
    exact ⟨b.2.1,b.2.2 ho⟩
  have m : Maps (G 0 t) (fun p => (-p.1,p.2)) := by rw [G0];exact stage_reflection false _
  have bb : (p.1 = t ∧ u.1 = (t:ℤ)-1 ∧ u.2=p.2) ∨
      (p.1 = -(t:ℤ) ∧ u.1 = -(t:ℤ)+1 ∧ u.2=p.2) ∨
      (p.2 = t ∧ u.2 = (t:ℤ)-1 ∧ u.1=p.1) ∨
      (p.2 = -(t:ℤ) ∧ u.2 = -(t:ℤ)+1 ∧ u.1=p.1) := by
    have i := east _ _ h
    have j := east _ _ (move m h)
    have k := east _ _ (move (symJ _ _) h)
    have l := east _ _ (move m (move (symJ _ _) h))
    dsimp [J] at j k l; omega
  unfold Aim branchDirs at a
  split_ifs at a <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at a <;> omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem powerEven {k : ℕ} (hk : 1 ≤ k) : (2^k:ℕ)%2 = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [pow_succ]; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem plusTips (shell : PlusShell) {k t : ℕ} (eq : t = 2^k) (hk : 1 ≤ k) (ht : 4 ≤ t)
    {p u : Point} (h : Fresh 0 t p u) :
    ((p.1=t ∨ p.1= -(t:ℤ)) ∧ (p.2=(t:ℤ)/2 ∨ p.2= -((t:ℤ)/2))) ∨
    ((p.2=t ∨ p.2= -(t:ℤ)) ∧ (p.1=(t:ℤ)/2 ∨ p.1= -((t:ℤ)/2))) := by
  have shot : Shoot (G 0 (t-1)) u p := Fresh.shooting (by omega) (by rwa [Nat.sub_add_cancel (by omega)])
  obtain ⟨v,fv,dir⟩ := shooterNew (by omega) shot
  have c : (neighbors (G 0 (t-1)) u).card = 1 := by rw [fv.2,Finset.card_singleton]
  have rim := shell k hk u
  rw [← eq] at rim
  have he : t%2 = 0 := eq ▸ powerEven hk
  have bound := carry (by omega) fv.edge dir (rim fv.1 c)
  have card : (neighbors (G 0 t) p).card = 1 := by rw [h.2,Finset.card_singleton]
  rw [G0,eq] at card
  rw [eq] at bound ⊢
  simp only [abs_eq_max_neg] at bound
  exact (frontierTips_coordinates _ _ _).mp (dyadic_boundary_tip hk p.1 p.2 card (by omega))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem noEast (shell : PlusShell) {k t : ℕ} (eq : t = 2^k) (hk : 1 ≤ k) (ht : 4 ≤ t)
    {p u : Point} (h : Fresh 0 (t+1) p u) (hp : Core false 0 p) : False := by
  have shot := Fresh.shooting (by omega) h
  obtain ⟨v,fv,dir⟩ := shooterNew (by omega) shot
  have b := plusTips shell eq hk ht fv
  have z := confined (by omega) hp h.edge
  simp [Core] at hp
  simp [Zone] at z
  have he : t%2 = 0 := eq ▸ powerEven hk
  have cfg : (u.1=t ∧ u.2=(t:ℤ)/2 ∧ v.1=(t:ℤ)-1 ∧ v.2=(t:ℤ)/2-1) ∨
             (u.1=t ∧ u.2= -((t:ℤ)/2) ∧ v.1=(t:ℤ)-1 ∧ v.2= -((t:ℤ)/2)+1) := by
    rcases (show u = beam 0 t ∨ u = F (beam 0 t) by
      simp [Prod.ext_iff,beam,F]; omega) with e|e
    · have a := fv.2
      rw [e,ray (by omega) t (by omega),Finset.singleton_inj] at a
      rw [e,← a]
      simp [beam]; omega
    · have a := fv.2
      rw [e,singleMove (symF 0 t) (show Function.Involutive F by intro p;simp [F])
        (ray (by omega) t (by omega)),Finset.singleton_inj] at a
      rw [e,← a]
      simp [beam,F]; omega
  unfold Aim branchDirs at dir
  split_ifs at dir <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at dir <;> omega

end TwoClocks

namespace TwoClocks
open OMA.S_oeis_a194435 hiding structureAt initialCross
open AnalogPlus

def Eight (t : ℕ) (p u : Point) : Prop :=
  (|p.1| = (t:ℤ) ∧ |p.2| = (t:ℤ)/2 ∧ |u.1| = (t:ℤ)-1 ∧ u.2=p.2) ∨
  (|p.2| = (t:ℤ) ∧ |p.1| = (t:ℤ)/2 ∧ |u.2| = (t:ℤ)-1 ∧ u.1=p.1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem onWall {m : Bool} {p u : Point} {t : ℕ} (hp : Face m p) (ht : 2 ≤ t)
    (even : t%2=0) (h : Fresh 1 t p u) : Eight t p u := by
  obtain ⟨f,x,hf,hx,_,rfl,_⟩ := hp
  obtain ⟨rfl,rfl⟩ := (wallSingle (by omega) (by omega) hx hf u).mp h.2
  rcases hf with rfl|rfl|rfl <;> simp [Eight,beam,F,J,abs_eq_max_neg] <;> omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem noCore (shell : PlusShell) {k t : ℕ} (eq : t = 2^k) (hk : 1 ≤ k) (ht : 4 ≤ t)
    {m : Bool} {p u : Point} (hp : Core m 1 p) (h : Fresh 1 t p u) : False := by
  have n := (innerSingle (clocks m t (by omega)) hp u).mp h.2
  have hs : Fresh 0 (tick m t) (tr m p) (tr m u) := by
    refine ⟨?_,n⟩
    have te : tick m t - 1 = tick m (t-1) := by cases m <;> simp [tick]; omega
    rw [te]; exact mt (oldEq hp (by omega)).mpr h.1
  have h' := (tr_core m p).mpr hp
  cases m with
  | true =>
    change Fresh 0 (t-1) _ _ at hs
    have rim := shell k hk
    rw [← eq] at rim
    exact noMiddle hs h' (rim _ hs.1 (by rw [hs.2,Finset.card_singleton]))
  | false => exact noEast shell eq hk ht hs h'

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem small {p u : Point} (h : Fresh 1 2 p u) : Eight 2 p u := by
  have check : ∀ p ∈ vertices (G 1 2) \ vertices (G 1 1), ∀ u ∈ neighbors (G 1 2) p,
      neighbors (G 1 2) p = {u} → Eight 2 p u := by
    unfold Eight; decide +kernel
  have hu : u ∈ neighbors (G 1 2) p := by rw [h.2];simp
  exact check p (Finset.mem_sdiff.mpr ⟨(vertex_iff _ _).mpr ⟨u,hu⟩,h.1⟩) u hu h.2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem quadrant (shell : PlusShell) {k t : ℕ} (eq : t = 2^k) (hk : 1 ≤ k) (ht : 4 ≤ t)
    {p u : Point} (h : Fresh 1 t p u) (xp : 0 ≤ p.1) (yp : 0 ≤ p.2) : Eight t p u := by
  have z : Zone true 1 p ∨ Zone false 1 p ∨ Zone false 1 (J p) := by
    simp [Zone,J];omega
  have ev : t%2=0 := eq ▸ powerEven hk
  rcases z with a|a|a
  · rcases zoneCase a with c|w
    · exact (noCore shell eq hk ht c h).elim
    · exact onWall w (by omega) ev h
  · rcases zoneCase a with c|w
    · exact (noCore shell eq hk ht c h).elim
    · exact onWall w (by omega) ev h
  · have m := h.moveTo (symJ 1) (by intro p; simp [J])
    rcases zoneCase a with c|w
    · exact (noCore shell eq hk ht c m).elim
    · simpa only [Eight,J,or_comm] using onWall w (by omega) ev m

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem halfPlane (shell : PlusShell) {k t : ℕ} (eq : t = 2^k) (hk : 1 ≤ k) (ht : 4 ≤ t)
    {p u : Point} (h : Fresh 1 t p u) (xp : 0 ≤ p.1) : Eight t p u := by
  by_cases yp : 0 ≤ p.2
  · exact quadrant shell eq hk ht h xp yp
  · have m := h.moveTo (symF 1) (by intro p; simp [F])
    simpa [Eight,F] using quadrant shell eq hk ht m xp (by dsimp [F];omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem allEight (shell : PlusShell) (k : ℕ) (hk : 1 ≤ k) {p u : Point}
    (h : Fresh 1 (2^k) p u) : Eight (2^k) p u := by
  by_cases e : k = 1
  · subst k; exact small h
  have ht : 4 ≤ (2^k:ℕ) := Nat.pow_le_pow_right (by omega : 0 < 2) (show 2 ≤ k by omega)
  by_cases xp : 0 ≤ p.1
  · exact halfPlane shell rfl hk ht h xp
  · let f : Point → Point := fun p => (-p.1,p.2)
    have maps (n : ℕ) : Maps (G 1 n) f := by
      intro e he
      simpa [J,F,f] using move (symJ _ _) (move (symF _ _) (symJ 1 n _ he))
    have m := h.moveTo maps (by intro p;simp [f])
    simpa [Eight,f] using halfPlane shell rfl hk ht m (by dsimp [f];omega)

end TwoClocks

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem OMA.solution : OMA.R_oeis_a194435_R1_H2_R1.H2 := by
  intro shell
  have hs : TwoClocks.PlusShell := by
    unfold TwoClocks.PlusShell
    rw [TwoClocks.G0]
    exact shell AnalogPlus.structureAt rfl rfl (fun _ => rfl)
  refine ⟨?_,fun n => (TwoClocks.XP n).1⟩
  intro k hk t S old p u hp hu
  exact TwoClocks.allEight hs k hk (p:=p) (u:=u) (by
    unfold TwoClocks.Fresh
    rw [TwoClocks.G1]
    exact ⟨hp,hu⟩)
