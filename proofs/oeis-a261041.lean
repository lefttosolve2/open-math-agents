import OMAStatements.S_oeis_a261041
import Mathlib

open OMA.S_oeis_a261041

namespace OMA.A261041Proof

def q0 {α β : Type*} (m : ℕ) (f : ℕ → α) (g : ℕ → β) : Prop :=
  ∀ i < m, ∀ j < m, (f i = f j ↔ g i = g j)

def step {α : Type*} [DecidableEq α] (f : ℕ → α) (k i : ℕ) : α :=
  if k < i then Equiv.swap (f 0) (f k) (f i) else f i

lemma q1 {α : Type*} [DecidableEq α] (f : ℕ → α) {k i : ℕ} (h : i ≤ k) :
    step f k i = f i := by simp [step, Nat.not_lt.mpr h]

lemma q2 {α : Type*} [DecidableEq α] (f : ℕ → α) (k : ℕ) :
    step (step f k) k = f := by
  funext i
  unfold step
  by_cases h : k < i <;> simp [h]

lemma q3 {α β : Type*} [DecidableEq α] [DecidableEq β]
    {m k : ℕ} {f : ℕ → α} {g : ℕ → β} (hk : k < m) (h : q0 m f g) :
    q0 m (step f k) (step g k) := by
  intro i hi j hj
  have h0 : 0 < m := by omega
  have hi0 := h i hi 0 h0
  have hik := h i hi k hk
  have hj0 := h j hj 0 h0
  have hjk := h j hj k hk
  have h00 := h 0 h0 0 h0
  have h0k := h 0 h0 k hk
  have h0j := h 0 h0 j hj
  have hki := h k hk i hi
  have hkj := h k hk j hj
  have hij := h i hi j hj
  by_cases hki' : k < i <;> by_cases hkj' : k < j <;>
    simp only [step, hki', hkj', if_true, if_false, Equiv.swap_apply_def]
  all_goals
    by_cases hi0' : f i = f 0 <;> by_cases hik' : f i = f k <;>
      by_cases hj0' : f j = f 0 <;> by_cases hjk' : f j = f k <;>
      simp_all

lemma q4 {α β : Type*} [DecidableEq α] [DecidableEq β]
    {m k : ℕ} {f : ℕ → α} {g : ℕ → β} (hk : k < m) :
    q0 m (step f k) (step g k) ↔ q0 m f g := by
  constructor
  · intro h
    simpa only [q2] using q3 hk h
  · exact q3 hk

def q5 {α : Type*} [DecidableEq α] (f : ℕ → α) : ℕ → ℕ → α
  | 0 => f
  | k + 1 => q5 (step f k) k

lemma q6 {α β : Type*} [DecidableEq α] [DecidableEq β]
    {m : ℕ} (k : ℕ) (hk : k ≤ m) (f : ℕ → α) (g : ℕ → β) :
    q0 m (q5 f k) (q5 g k) ↔ q0 m f g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [q5, q5, ih (by omega), q4 (by omega)]

def q7 {α : Type*} [DecidableEq α] (f : ℕ → α) : ℕ → Equiv.Perm α
  | 0 => Equiv.refl α
  | k + 1 => (Equiv.swap (f 0) (f k)).trans (q7 f k)

lemma q8 {α : Type*} [DecidableEq α] {f g : ℕ → α} (k : ℕ)
    (h0 : f 0 = g 0) (h : ∀ i < k, f i = g i) : q7 f k = q7 g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [q7, h0, h k (by omega), ih (fun i hi => h i (by omega))]

lemma q9 {α : Type*} [DecidableEq α] (f : ℕ → α) (k i : ℕ) :
    q5 f k i = q7 f (min k i) (f i) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [q5, ih]
    have hp : q7 (step f k) (min k i) = q7 f (min k i) :=
      q8 _ (q1 f (Nat.zero_le k))
        (fun j hj => q1 f (by omega))
    rw [hp]
    by_cases hki : k < i
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      simp [step, hki, q7]
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), q1 f (by omega)]

lemma qa {α : Type*} [DecidableEq α] (f : ℕ → α) (k : ℕ) :
    q7 f (k + 1) (f 0) = q7 f k (f k) := by
  simp [q7]

lemma qb {α : Type*} [DecidableEq α] (f : ℕ → α) {m i : ℕ}
    (hi : i + 2 < m) :
    (q5 f m i = q5 f m (i + 2) →
      q5 f m i = q5 f m (i + 1)) ↔
    (f (i + 1) = f (i + 2) → f (i + 1) = f 0) := by
  simp only [q9, Nat.min_eq_right (by omega : i ≤ m),
    Nat.min_eq_right (by omega : i + 1 ≤ m),
    Nat.min_eq_right (by omega : i + 2 ≤ m)]
  rw [← qa f i]
  change (q7 f (i + 1) (f 0) =
    q7 f (i + 1) (Equiv.swap (f 0) (f (i + 1)) (f (i + 2))) →
    q7 f (i + 1) (f 0) = q7 f (i + 1) (f (i + 1))) ↔ _
  simp only [Equiv.apply_eq_iff_eq]
  have hs : (f 0 = Equiv.swap (f 0) (f (i + 1)) (f (i + 2))) ↔
      f (i + 1) = f (i + 2) := by
    rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, eq_comm]
  rw [hs, eq_comm (a := f 0)]

def WordA {α : Type*} (m : ℕ) (f : ℕ → α) : Prop :=
  ∀ i, i + 2 < m → f (i + 1) = f (i + 2) → f (i + 1) = f 0

def WordB {α : Type*} (m : ℕ) (f : ℕ → α) : Prop :=
  ∀ i, i + 2 < m → f i = f (i + 2) → f i = f (i + 1)

lemma qc {α β : Type*} {m : ℕ} {f : ℕ → α} {g : ℕ → β}
    (h : q0 m f g) : WordB m f ↔ WordB m g := by
  unfold WordB
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [h i (by omega) (i + 2) hi, h i (by omega) (i + 1) (by omega)]

lemma qd {α : Type*} [DecidableEq α] (f : ℕ → α) (m : ℕ) :
    WordB m (q5 f m) ↔ WordA m f := by
  unfold WordA WordB
  exact forall_congr' fun i => forall_congr' fun hi => qb f hi

def qe {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (f : ι → α) : Finpartition (Finset.univ : Finset ι) :=
  Finpartition.ofSetoid (Setoid.ker f)

lemma qf {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (f : ι → α) (i j : ι) :
    (qe f).part i = (qe f).part j ↔ f i = f j := by
  rw [← Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ _) (Finset.mem_univ _)]
  simp only [qe, Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def]
  exact eq_comm

lemma qg {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (P Q : Finpartition s) (h : ∀ i, P.part i = Q.part i) : P = Q := by
  apply Finpartition.ext
  ext c
  constructor
  · intro hc
    obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hc
    have he := P.part_eq_of_mem hc hi
    rw [← he, h]
    exact Q.part_mem.mpr (P.subset hc hi)
  · intro hc
    obtain ⟨i, hi⟩ := Q.nonempty_of_mem_parts hc
    have he := Q.part_eq_of_mem hc hi
    rw [← he, ← h]
    exact P.part_mem.mpr (Q.subset hc hi)

lemma qh {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Finpartition (Finset.univ : Finset ι))
    (h : ∀ i j, P.part i = P.part j ↔ Q.part i = Q.part j) : P = Q := by
  apply qg P Q
  intro i
  ext j
  rw [P.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _),
    Q.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _), h]

def qi {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) (i : ℕ) : α :=
  if h : i < n + 1 then f ⟨i, h⟩ else f 0

lemma qj {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) (i : Fin (n + 1)) :
    qi f i.val = f i := by simp [qi, i.isLt]

lemma qk {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) {i : ℕ} (hi : i < n + 1) :
    qi f i = f ⟨i, hi⟩ := by simp [qi, hi]

def ql {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) :=
  qe (fun i => q5 (qi P.part) (n + 1) i.val)

lemma qm {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    q0 (n + 1) (qi (ql P).part) (q5 (qi P.part) (n + 1)) := by
  intro i hi j hj
  rw [qk _ hi, qk _ hj]
  exact qf _ _ _

lemma qn (n : ℕ) : Function.Injective (@ql n) := by
  intro P Q h
  apply qh P Q
  have ht : q0 (n + 1) (q5 (qi P.part) (n + 1))
      (q5 (qi Q.part) (n + 1)) := by
    intro i hi j hj
    rw [← qm P i hi j hj, ← qm Q i hi j hj, h]
  have hp := (q6 (n + 1) le_rfl _ _).mp ht
  intro i j
  simpa only [qj] using hp i.val i.isLt j.val j.isLt

lemma qo {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    WordB (n + 1) (qi (ql P).part) ↔ WordA (n + 1) (qi P.part) := by
  rw [qc (qm P), qd]

lemma qp {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (P Q : Finpartition s)
    (h : ∀ i j, P.part i = P.part j ↔ Q.part i = Q.part j) : P = Q := by
  apply qg P Q
  intro j
  ext i
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · rw [P.mem_part_iff_part_eq_part hi hj, Q.mem_part_iff_part_eq_part hi hj, h]
    · simp [P.part_eq_empty.mpr hj, Q.part_eq_empty.mpr hj]
  · exact iff_of_false (fun hm => hi (P.part_subset j hm)) (fun hm => hi (Q.part_subset j hm))

abbrev qq (n : ℕ) := Σ s : Finset (Fin n), Finpartition s

def qr {n : ℕ} (P : qq n) : Fin (n + 1) → Finset (Fin n) :=
  Fin.cons ∅ P.2.part

def qs {n : ℕ} (P : qq n) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) := qe (qr P)

lemma qt (n : ℕ) : Function.Injective (@qs n) := by
  rintro ⟨s, P⟩ ⟨t, Q⟩ he
  have hk : ∀ i j, qr ⟨s, P⟩ i = qr ⟨s, P⟩ j ↔
      qr ⟨t, Q⟩ i = qr ⟨t, Q⟩ j := by
    intro i j
    rw [← qf (qr ⟨s, P⟩) i j,
      ← qf (qr ⟨t, Q⟩) i j]
    change (qs ⟨s, P⟩).part i = (qs ⟨s, P⟩).part j ↔
      (qs ⟨t, Q⟩).part i = (qs ⟨t, Q⟩).part j
    rw [he]
  have hst : s = t := by
    ext i
    have h := hk i.succ 0
    simpa only [qr, Fin.cons_succ, Fin.cons_zero,
      Finpartition.part_eq_empty, not_iff_not] using h
  subst t
  have hpq : P = Q := by
    apply qp
    intro i j
    simpa only [qr, Fin.cons_succ] using hk i.succ j.succ
  subst Q
  rfl

lemma qu {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (f : ι → α) (c : α) (i j : ι) :
    let s := Finset.univ.filter (fun i => f i ≠ c)
    let P := Finpartition.ofSetSetoid (Setoid.ker f) s
    P.part i = P.part j ↔ f i = f j := by
  dsimp only
  let s := Finset.univ.filter (fun i => f i ≠ c)
  let P := Finpartition.ofSetSetoid (Setoid.ker f) s
  change P.part i = P.part j ↔ f i = f j
  have hs (x : ι) : x ∈ s ↔ f x ≠ c := by simp [s]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · rw [← P.mem_part_iff_part_eq_part hi hj]
      simp only [P, Finpartition.mem_part_ofSetSetoid_iff_rel, hi, hj, true_and,
        Setoid.ker_def, eq_comm]
    · have hj' : f j = c := by simpa only [hs, not_not] using hj
      rw [P.part_eq_empty.mpr hj, P.part_eq_empty, hj']
      exact iff_of_false (not_not.mpr hi) ((hs i).mp hi)
  · by_cases hj : j ∈ s
    · have hi' : f i = c := by simpa only [hs, not_not] using hi
      rw [P.part_eq_empty.mpr hi, eq_comm, P.part_eq_empty, hi']
      exact iff_of_false (not_not.mpr hj) (Ne.symm ((hs j).mp hj))
    · have hi' : f i = c := by simpa only [hs, not_not] using hi
      have hj' : f j = c := by simpa only [hs, not_not] using hj
      simp [P.part_eq_empty.mpr hi, P.part_eq_empty.mpr hj, hi', hj']

lemma qv (n : ℕ) : Function.Surjective (@qs n) := by
  intro Q
  let f : Fin n → Finset (Fin (n + 1)) := fun i => Q.part i.succ
  let : DecidableRel (Setoid.ker f).r := fun i j => inferInstanceAs (Decidable (f i = f j))
  let s := Finset.univ.filter (fun i => f i ≠ Q.part 0)
  let P := Finpartition.ofSetSetoid (Setoid.ker f) s
  refine ⟨⟨s, P⟩, ?_⟩
  apply qh
  intro i j
  rw [show qs ⟨s, P⟩ = qe (qr ⟨s, P⟩) from rfl, qf]
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp only [qr, Fin.cons_zero, Fin.cons_succ]
      rw [eq_comm, P.part_eq_empty]
      simp [s, f, eq_comm]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [qr, Fin.cons_zero, Fin.cons_succ]
      rw [P.part_eq_empty]
      simp [s, f]
    · simpa only [qr, Fin.cons_succ, P, s, f] using
        qu f (Q.part 0) i j

lemma qw {α β : Type*} {m : ℕ} {f : ℕ → α} {g : ℕ → β}
    (h : q0 m f g) : WordA m f ↔ WordA m g := by
  unfold WordA
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [h (i + 1) (by omega) (i + 2) hi, h (i + 1) (by omega) 0 (by omega)]

lemma qx {α : Type*} [DecidableEq α] {n : ℕ} (f : Fin (n + 1) → α) :
    q0 (n + 1) (qi (qe f).part) (qi f) := by
  intro i hi j hj
  rw [qk _ hi, qk _ hj, qk _ hi, qk _ hj, qf]

lemma qy {α : Type*} {n : ℕ} (c : α) (f : Fin n → α) (i : Fin n) :
    qi (Fin.cons c f) (i.val + 1) = f i := by
  simpa only [Fin.val_succ, Fin.cons_succ] using qj (Fin.cons c f) i.succ

lemma qz {α : Type*} {n : ℕ} (c : α) (f : Fin n → α) :
    qi (Fin.cons c f) 0 = c := by
  simpa only [Fin.val_zero, Fin.cons_zero] using qj (Fin.cons c f) 0

lemma qA {α : Type*} {n : ℕ} (c : α) (f : Fin n → α) :
    WordA (n + 1) (qi (Fin.cons c f)) ↔
    ∀ i j : Fin n, i.val + 1 = j.val → f i = f j → f i = c := by
  constructor
  · intro h i j hij
    have hij' : i.val + 2 = j.val + 1 := by omega
    have hh := h i.val (by omega)
    simpa only [hij', qy, qz] using hh
  · intro h i hi
    let x : Fin n := ⟨i, by omega⟩
    let y : Fin n := ⟨i + 1, by omega⟩
    have hh := h x y rfl
    simpa only [← qy c f x, ← qy c f y,
      qz, x, y, Nat.add_assoc] using hh

def qB {n : ℕ} (P : qq n) : Prop :=
  ∀ c ∈ P.2.parts, ∀ i j : Fin n, i ∈ c → j ∈ c → i.val + 1 ≠ j.val

lemma qC {n : ℕ} (s : Finset (Fin n)) (P : Finpartition s) :
    qB ⟨s, P⟩ ↔
    ∀ i j : Fin n, i.val + 1 = j.val → P.part i = P.part j → P.part i = ∅ := by
  constructor
  · intro h i j hij he
    by_contra hn
    have hi : i ∈ s := by simpa only [Finpartition.part_eq_empty, not_not] using hn
    have hj : j ∈ s := by
      have : P.part j ≠ ∅ := by rwa [← he]
      exact P.part_nonempty.mp (Finset.nonempty_iff_ne_empty.mpr this)
    exact h (P.part i) (P.part_mem.mpr hi) i j (P.mem_part hi)
      (by rw [he]; exact P.mem_part hj) hij
  · intro h c hc i j hi hj hij
    have hei := P.part_eq_of_mem hc hi
    have hej := P.part_eq_of_mem hc hj
    have hz := h i j hij (hei.trans hej.symm)
    exact P.ne_empty hc (hei.symm.trans hz)

lemma qD {n : ℕ} (P : qq n) :
    WordA (n + 1) (qi (qs P).part) ↔ qB P := by
  rcases P with ⟨s, P⟩
  rw [qs, qw (qx _)]
  exact (qA ∅ P.part).trans (qC s P).symm

lemma qE {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) :
    WordB (n + 1) (qi f) ↔
    ∀ x y z : Fin (n + 1), x.val + 1 = y.val → y.val + 1 = z.val →
      f x = f z → f x = f y := by
  constructor
  · intro h x y z hxy hyz
    have hxz : x.val + 2 = z.val := by omega
    have hh := h x.val (by omega)
    simpa only [hxz, hxy, qj] using hh
  · intro h i hi
    let x : Fin (n + 1) := ⟨i, by omega⟩
    let y : Fin (n + 1) := ⟨i + 1, by omega⟩
    let z : Fin (n + 1) := ⟨i + 2, hi⟩
    have hh := h x y z rfl rfl
    simpa only [← qj f x, ← qj f y, ← qj f z] using hh

def qF {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) : Prop :=
  ∀ c ∈ P.parts, ∀ x y z : Fin (n + 1), x.val + 1 = y.val → y.val + 1 = z.val →
    x ∈ c → z ∈ c → y ∈ c

lemma qG {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    WordB (n + 1) (qi P.part) ↔ qF P := by
  rw [qE]
  constructor
  · intro h c hc x y z hxy hyz hx hz
    have hex := P.part_eq_of_mem hc hx
    have hez := P.part_eq_of_mem hc hz
    have hey := h x y z hxy hyz (hex.trans hez.symm)
    exact (P.part_eq_iff_mem hc).mp (hey.symm.trans hex)
  · intro h x y z hxy hyz he
    have hc := P.part_mem.mpr (Finset.mem_univ x)
    have hz : z ∈ P.part x := by rw [he]; exact P.mem_part (Finset.mem_univ z)
    have hy := h (P.part x) hc x y z hxy hyz (P.mem_part (Finset.mem_univ x)) hz
    exact (P.part_eq_of_mem hc hy).symm

lemma qH {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y) (hf : Function.Bijective f) (p : X → Prop) (q : Y → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ x, q (f x) ↔ p x) :
    Fintype.card {x // p x} = Fintype.card {y // q y} := by
  let g : {x // p x} → {y // q y} := fun x => ⟨f x, (h x).mpr x.property⟩
  apply Fintype.card_congr (Equiv.ofBijective g ?_)
  constructor
  · intro x y he
    apply Subtype.ext
    exact hf.1 (congrArg Subtype.val he)
  · intro y
    obtain ⟨x, hx⟩ := hf.2 y.val
    have hp : p x := (h x).mp (hx.symm ▸ y.property)
    exact ⟨⟨x, hp⟩, Subtype.ext hx⟩

theorem card_eq (n : ℕ) : a n = b n := by
  classical
  let X := Σ s : Finset (Fin n),
    {P : Finpartition s // ∀ c ∈ P.parts, ∀ i j : Fin n,
      i ∈ c → j ∈ c → i.val + 1 ≠ j.val}
  let e : X ≃ {P : qq n // qB P} :=
    { toFun := fun P => ⟨⟨P.1, P.2.val⟩, P.2.property⟩
      invFun := fun P => ⟨P.val.1, ⟨P.val.2, P.property⟩⟩
      left_inv := by rintro ⟨s, P, hP⟩; rfl
      right_inv := by rintro ⟨⟨s, P⟩, hP⟩; rfl }
  have ha : a n = Fintype.card {P : qq n // qB P} := by
    calc
      a n = Fintype.card X := by rw [Fintype.card_sigma]; rfl
      _ = _ := Fintype.card_congr e
  rw [ha]
  have ht : Function.Bijective (@ql n) :=
    ⟨qn n, Finite.surjective_of_injective (qn n)⟩
  have he : Function.Bijective (@qs n) := ⟨qt n, qv n⟩
  trans Fintype.card {P : Finpartition (Finset.univ : Finset (Fin (n + 1))) // qF P}
  · apply qH (fun P => ql (qs P)) (ht.comp he)
    intro P
    exact (qG _).symm.trans ((qo _).trans (qD P))
  · unfold b
    exact Fintype.card_congr (Equiv.refl _)

end OMA.A261041Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a261041.main := by
  intro n
  exact OMA.A261041Proof.card_eq n
