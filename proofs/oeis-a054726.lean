import OMAStatements.S_oeis_a054726
namespace TerraGraph

def q0 {α : Type*} [LinearOrder α] (s : Finset α) (x : s) : s :=
  let e := s.orderIsoOfFin rfl
  e (Fin.rev (e.symm x))

theorem q1 {α : Type*} [LinearOrder α] (s : Finset α) (x : s) :
    q0 s (q0 s x) = x := by
  simp [q0]

theorem q2 {α : Type*} [LinearOrder α] (s : Finset α) (x y : s) :
    q0 s x < q0 s y ↔ y < x := by
  simp [q0]

noncomputable def flip {α : Type*} [LinearOrder α] (s : Finset α) (A : Finset s) : Finset s :=
  A.image (q0 s)

theorem flip_union {α : Type*} [LinearOrder α] (s : Finset α) (A B : Finset s) :
    flip s (A ∪ B) = flip s A ∪ flip s B := by
  simp [flip, Finset.image_union]

theorem flip_flip {α : Type*} [LinearOrder α] (s : Finset α) (A : Finset s) :
    flip s (flip s A) = A := by
  simp only [flip, Finset.image_image, Function.comp_def, q1,
    Finset.image_id']

def q3 {α : Type*} [LinearOrder α] (s : Finset α) (x : α) : α :=
  if h : x ∈ s then (q0 s ⟨x, h⟩).val else x

theorem q4 {α : Type*} [LinearOrder α] (s : Finset α) (x : α) :
    q3 s x ∈ s ↔ x ∈ s := by
  by_cases hx : x ∈ s
  · simp [q3, hx, (q0 s ⟨x, hx⟩).property]
  · simp [q3, hx]

theorem q5 {α : Type*} [LinearOrder α] (s : Finset α) :
    Function.Involutive (q3 s) := by
  intro x
  by_cases hx : x ∈ s
  · simp only [q3, hx, dite_true]
    have hr := (q0 s ⟨x, hx⟩).property
    simp only [hr, dite_true]
    exact congrArg Subtype.val (q1 s ⟨x, hx⟩)
  · simp [q3, hx]

noncomputable def q6 {α : Type*} [LinearOrder α] (s A : Finset α) : Finset α :=
  A.image (q3 s)

theorem q7 {α : Type*} [LinearOrder α] (s A : Finset α) :
    q6 s (q6 s A) = A := by
  simp only [q6, Finset.image_image, Function.comp_def]
  have h : (fun x => q3 s (q3 s x)) = (fun x => x) :=
    funext (q5 s)
  rw [h]
  exact Finset.image_id'

theorem q8 {α : Type*} [LinearOrder α] (s A B : Finset α) :
    q6 s (A ∪ B) = q6 s A ∪ q6 s B := by
  simp [q6, Finset.image_union]

theorem q9 {α : Type*} [LinearOrder α] (s C : Finset α) (h : s ⊆ C) :
    q6 s C = C := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    by_cases ys : y ∈ s
    · exact h ((q4 s y).2 ys)
    · simpa [q3, ys] using hy
  · intro hx
    apply Finset.mem_image.mpr
    refine ⟨q3 s x, ?_, q5 s x⟩
    by_cases xs : x ∈ s
    · exact h ((q4 s x).2 xs)
    · simpa [q3, xs] using hx

theorem qa {α : Type*} [LinearOrder α] (s A B : Finset α) :
    q6 s (A ∩ B) = q6 s A ∩ q6 s B := by
  exact Finset.image_inter A B (q5 s).injective

def qb {α : Type*} [LinearOrder α] (C A B : Finset α) : Finset α :=
  (A ∪ B) ∩ C

theorem qc {α : Type*} [LinearOrder α] (C A B : Finset α) :
    let s := qb C A B
    qb C (q6 s B) (q6 s A) = s := by
  dsimp only
  let s := qb C A B
  have hs : s ⊆ C := Finset.inter_subset_right
  change (q6 s B ∪ q6 s A) ∩ C = s
  rw [Finset.union_comm, ← q8, ← q9 s C hs, ← qa]
  exact q9 s s (Finset.Subset.rfl)

theorem qd {α : Type*} [LinearOrder α] (C A B : Finset α) :
    let s := qb C A B
    let A' := q6 s B
    let B' := q6 s A
    let s' := qb C A' B'
    q6 s' B' = A ∧ q6 s' A' = B := by
  dsimp only
  rw [qc]
  exact ⟨q7 _ _, q7 _ _⟩

theorem qe {α : Type*} [LinearOrder α] (s : Finset α) {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) :
    q3 s x < q3 s y ↔ y < x := by
  simp only [q3, hx, hy, dite_true]
  change q0 s ⟨x, hx⟩ < q0 s ⟨y, hy⟩ ↔ (⟨y, hy⟩ : s) < ⟨x, hx⟩
  exact q2 s ⟨x, hx⟩ ⟨y, hy⟩

theorem qf {α : Type*} [LinearOrder α] (s A : Finset α) (x : α) :
    x ∈ q6 s A ↔ q3 s x ∈ A := by
  constructor
  · intro hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
    subst x
    simpa only [q5 s y] using hy
  · intro hx
    exact Finset.mem_image.mpr ⟨q3 s x, hx, q5 s x⟩

def qg {α : Type*} [LinearOrder α] (A B : Finset α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ¬ x < y

theorem qh {α : Type*} [LinearOrder α] (s A B : Finset α)
    (hA : A ⊆ s) (hB : B ⊆ s) :
    qg A B → qg (q6 s B) (q6 s A) := by
  intro h x hx y hy hxy
  have hx' : q3 s x ∈ B := (qf s B x).1 hx
  have hy' : q3 s y ∈ A := (qf s A y).1 hy
  have hxs : x ∈ s := (q4 s x).1 (hB hx')
  have hys : y ∈ s := (q4 s y).1 (hA hy')
  exact h _ hy' _ hx' ((qe s hys hxs).2 hxy)

theorem qi {α : Type*} [LinearOrder α] (C A B : Finset α) :
    let s := qb C A B
    q6 s B ∪ q6 s A = A ∪ B := by
  dsimp only
  rw [Finset.union_comm, ← q8]
  exact q9 _ _ Finset.inter_subset_left

theorem qj {α : Type*} [LinearOrder α] (s A : Finset α) {x : α}
    (hx : x ∉ s) : x ∈ q6 s A ↔ x ∈ A := by
  rw [qf]
  simp [q3, hx]

theorem qk {α : Type*} [LinearOrder α] (s : Finset α) (x y : α)
    (hx : ∀ z ∈ s, x < z) : x < q3 s y ↔ x < y := by
  by_cases hy : y ∈ s
  · have hr := (q4 s y).2 hy
    exact iff_of_true (hx _ hr) (hx _ hy)
  · simp [q3, hy]

theorem ql {α : Type*} [LinearOrder α] (s A : Finset α) (x : α)
    (hx : ∀ z ∈ s, x < z) :
    (∃ y ∈ q6 s A, x < y) ↔ ∃ y ∈ A, x < y := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨q3 s y, (qf s A y).1 hy,
      (qk s x y hx).2 hxy⟩
  · rintro ⟨y, hy, hxy⟩
    refine ⟨q3 s y, (qf s A _).2 ?_, ?_⟩
    · simpa only [q5 s y] using hy
    · exact (qk s x y hx).2 hxy

theorem qm {α : Type*} [LinearOrder α] (s A C : Finset α) (h : s ⊆ C) :
    q6 s A ∩ C = q6 s (A ∩ C) := by
  rw [qa, q9 s C h]

theorem qn {α : Type*} [LinearOrder α] (C A B : Finset α)
    (h : qg (A ∩ C) (B ∩ C)) :
    let s := qb C A B
    qg (q6 s B ∩ C) (q6 s A ∩ C) := by
  dsimp only
  let s := qb C A B
  have hs : s ⊆ C := Finset.inter_subset_right
  rw [qm s B C hs, qm s A C hs]
  apply qh s (A ∩ C) (B ∩ C) ?_ ?_ h
  · intro x hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left B (Finset.mem_inter.mp hx).1,
      (Finset.mem_inter.mp hx).2⟩
  · intro x hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_right A (Finset.mem_inter.mp hx).1,
      (Finset.mem_inter.mp hx).2⟩

theorem qo {α : Type*} [LinearOrder α]
    (C A B D U : Finset α) (hA : qg (A ∩ D) U) (hB : qg (B ∩ D) U) :
    let s := qb C A B
    qg (q6 s B ∩ D) U ∧ qg (q6 s A ∩ D) U := by
  dsimp only
  let s := qb C A B
  have hu : q6 s B ∪ q6 s A = A ∪ B := qi C A B
  have aux : ∀ R, R ⊆ A ∪ B → qg (R ∩ D) U := by
    intro R hR x hx y hy hxy
    have hxR := (Finset.mem_inter.mp hx).1
    have hxD := (Finset.mem_inter.mp hx).2
    rcases Finset.mem_union.mp (hR hxR) with hxA | hxB
    · exact hA x (Finset.mem_inter.mpr ⟨hxA, hxD⟩) y hy hxy
    · exact hB x (Finset.mem_inter.mpr ⟨hxB, hxD⟩) y hy hxy
  exact ⟨aux _ (hu ▸ Finset.subset_union_left),
    aux _ (hu ▸ Finset.subset_union_right)⟩

theorem qp {α : Type*} [LinearOrder α]
    (SA SB A B U : Finset α)
    (hSA : ∀ x y, x ∈ SA → x ≤ y → y ∈ SA)
    (hA : qg (U ∩ SA) A) (hB : qg (U ∩ SB) B) :
    let C := SA ∩ SB
    let s := qb C A B
    qg (U ∩ SB) (q6 s B) := by
  dsimp only
  let C := SA ∩ SB
  let s := qb C A B
  intro x hx y hy hxy
  have hxU := (Finset.mem_inter.mp hx).1
  have hxSB := (Finset.mem_inter.mp hx).2
  by_cases hxC : x ∈ C
  · have hxSA := (Finset.mem_inter.mp hxC).1
    have hu : q6 s B ∪ q6 s A = A ∪ B := qi C A B
    have hyAB : y ∈ A ∪ B := hu ▸ Finset.mem_union_left _ hy
    rcases Finset.mem_union.mp hyAB with hyA | hyB
    · exact hA x (Finset.mem_inter.mpr ⟨hxU, hxSA⟩) y hyA hxy
    · exact hB x hx y hyB hxy
  · have hxSA : x ∉ SA := by
      intro hxSA
      exact hxC (Finset.mem_inter.mpr ⟨hxSA, hxSB⟩)
    have hlow : ∀ z ∈ s, x < z := by
      intro z hz
      have hzC : z ∈ C := (Finset.mem_inter.mp hz).2
      have hzSA : z ∈ SA := (Finset.mem_inter.mp hzC).1
      exact lt_of_not_ge (fun hzx => hxSA (hSA z x hzSA hzx))
    have hex : ∃ y ∈ q6 s B, x < y := ⟨y, hy, hxy⟩
    obtain ⟨z, hz, hxz⟩ := (ql s B x hlow).1 hex
    exact hB x hx z hz hxz

structure Row (α : Type*) [LinearOrder α] where
  shape : Finset α
  cells : Finset α

def Row.Well {α : Type*} [LinearOrder α] (r : Row α) : Prop :=
  (∀ x y, x ∈ r.shape → x ≤ y → y ∈ r.shape) ∧ r.cells ⊆ r.shape

def Row.Compat {α : Type*} [LinearOrder α] (r t : Row α) : Prop :=
  qg (r.cells ∩ t.shape) t.cells

noncomputable def qq {α : Type*} [LinearOrder α] (r t : Row α) : Row α × Row α :=
  let s := qb (r.shape ∩ t.shape) r.cells t.cells
  (⟨t.shape, q6 s t.cells⟩, ⟨r.shape, q6 s r.cells⟩)

theorem qr {α : Type*} [LinearOrder α] {r t : Row α}
    (hr : r.Well) (ht : t.Well) : (qq r t).1.Well ∧ (qq r t).2.Well := by
  let s := qb (r.shape ∩ t.shape) r.cells t.cells
  have hsr : s ⊆ r.shape := (Finset.inter_subset_right).trans Finset.inter_subset_left
  have hst : s ⊆ t.shape := (Finset.inter_subset_right).trans Finset.inter_subset_right
  constructor
  · refine ⟨ht.1, ?_⟩
    change q6 s t.cells ⊆ t.shape
    calc
      q6 s t.cells ⊆ q6 s t.shape := Finset.image_subset_image ht.2
      _ = t.shape := q9 _ _ hst
  · refine ⟨hr.1, ?_⟩
    change q6 s r.cells ⊆ r.shape
    calc
      q6 s r.cells ⊆ q6 s r.shape := Finset.image_subset_image hr.2
      _ = r.shape := q9 _ _ hsr

theorem qs {α : Type*} [LinearOrder α] {r t : Row α}
    (hr : r.Well) (ht : t.Well) (hc : r.Compat t) :
    (qq r t).1.Compat (qq r t).2 := by
  let C := r.shape ∩ t.shape
  let s := qb C r.cells t.cells
  have hc' : qg (r.cells ∩ C) (t.cells ∩ C) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_inter.mp hx
    have hxC := Finset.mem_inter.mp hx'.2
    exact hc x (Finset.mem_inter.mpr ⟨hx'.1, hxC.2⟩) y (Finset.mem_inter.mp hy).1 hxy
  have hnew := qn C r.cells t.cells hc'
  have hw := qr hr ht
  change qg (q6 s t.cells ∩ r.shape) (q6 s r.cells)
  intro x hx y hy hxy
  have hxB := (Finset.mem_inter.mp hx).1
  have hxr := (Finset.mem_inter.mp hx).2
  have hxt : x ∈ t.shape := hw.1.2 hxB
  have hyr : y ∈ r.shape := hw.2.2 hy
  have hyt : y ∈ t.shape := ht.1 x y hxt (le_of_lt hxy)
  exact hnew x (Finset.mem_inter.mpr ⟨hxB, Finset.mem_inter.mpr ⟨hxr, hxt⟩⟩)
    y (Finset.mem_inter.mpr ⟨hy, Finset.mem_inter.mpr ⟨hyr, hyt⟩⟩) hxy

theorem qt {α : Type*} [LinearOrder α] {r t u : Row α}
    (hr : r.Well) (ht : t.Well) (h1 : u.Compat r) (h2 : u.Compat t) :
    u.Compat (qq r t).1 ∧ u.Compat (qq r t).2 := by
  constructor
  · exact qp r.shape t.shape r.cells t.cells u.cells hr.1 h1 h2
  · have h := qp t.shape r.shape t.cells r.cells u.cells ht.1 h2 h1
    change qg (u.cells ∩ r.shape) (q6 (qb (r.shape ∩ t.shape) r.cells t.cells) r.cells)
    simpa only [qb, Finset.inter_comm r.shape t.shape,
      Finset.union_comm r.cells t.cells] using h

theorem qu {α : Type*} [LinearOrder α] {r t u : Row α}
    (h1 : r.Compat u) (h2 : t.Compat u) :
    (qq r t).1.Compat u ∧ (qq r t).2.Compat u := by
  exact qo (r.shape ∩ t.shape) r.cells t.cells u.shape u.cells h1 h2

theorem qv {α : Type*} [LinearOrder α] (r t : Row α) :
    qq (qq r t).1 (qq r t).2 = (r, t) := by
  have h := qd (r.shape ∩ t.shape) r.cells t.cells
  simp only [qq]
  simp only [Finset.inter_comm t.shape r.shape]
  cases r
  cases t
  simp_all only

noncomputable def qw {α : Type*} [LinearOrder α] : ℕ → List (Row α) → List (Row α)
  | 0, r :: t :: xs => (qq r t).1 :: (qq r t).2 :: xs
  | k + 1, r :: xs => r :: qw k xs
  | _, xs => xs

def qx {α : Type*} : ℕ → List α → List α
  | 0, r :: t :: xs => t :: r :: xs
  | k + 1, r :: xs => r :: qx k xs
  | _, xs => xs

theorem qy {α : Type*} [LinearOrder α] (k : ℕ) (xs : List (Row α)) :
    (qw k xs).map Row.shape = qx k (xs.map Row.shape) := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons r ys =>
      cases ys with
      | nil => rfl
      | cons t zs => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons r ys => simp only [qw, qx, List.map_cons, ih]

theorem qz {α : Type*} [LinearOrder α] (k : ℕ) :
    Function.Involutive (qw (α := α) k) := by
  intro xs
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons r ys =>
      cases ys with
      | nil => rfl
      | cons t zs =>
        simp only [qw]
        have h := qv r t
        exact congrArg (fun p : Row α × Row α => p.1 :: p.2 :: zs) h
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons r ys => simp only [qw, ih]

theorem qA {α : Type*} [LinearOrder α] (k : ℕ) (xs : List (Row α))
    (h : ∀ r ∈ xs, r.Well) : ∀ r ∈ qw k xs, r.Well := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simpa only [qw] using h
    | cons r ys =>
      cases ys with
      | nil => simpa only [qw] using h
      | cons t zs =>
        have hr : r.Well := h r (by simp)
        have ht : t.Well := h t (by simp)
        have hw := qr hr ht
        intro z hz
        simp only [qw, List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · exact hw.1
        · exact hw.2
        · exact h z (by simp [hz])
  | succ k ih =>
    cases xs with
    | nil => simpa only [qw] using h
    | cons r ys =>
      intro z hz
      simp only [qw, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact h z (by simp)
      · exact ih ys (fun q hq => h q (by simp [hq])) z hz

theorem qB {α : Type*} [LinearOrder α] (k : ℕ) (xs : List (Row α))
    (u : Row α) (hw : ∀ r ∈ xs, r.Well) (h : ∀ r ∈ xs, u.Compat r) :
    ∀ r ∈ qw k xs, u.Compat r := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simpa only [qw] using h
    | cons r ys =>
      cases ys with
      | nil => simpa only [qw] using h
      | cons t zs =>
        have hswap := qt (hw r (by simp)) (hw t (by simp))
          (h r (by simp)) (h t (by simp))
        intro z hz
        simp only [qw, List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · exact hswap.1
        · exact hswap.2
        · exact h z (by simp [hz])
  | succ k ih =>
    cases xs with
    | nil => simpa only [qw] using h
    | cons r ys =>
      intro z hz
      simp only [qw, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact h z (by simp)
      · exact ih ys (fun q hq => hw q (by simp [hq]))
          (fun q hq => h q (by simp [hq])) z hz

theorem qC {α : Type*} [LinearOrder α] (k : ℕ) (xs : List (Row α))
    (hw : ∀ r ∈ xs, r.Well) (h : xs.Pairwise Row.Compat) :
    (qw k xs).Pairwise Row.Compat := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simpa only [qw] using h
    | cons r ys =>
      cases ys with
      | nil => simpa only [qw] using h
      | cons t zs =>
        have hrt := List.pairwise_cons.mp h
        have ht := List.pairwise_cons.mp hrt.2
        have hrw := hw r (by simp)
        have htw := hw t (by simp)
        have hcomp := qs hrw htw (hrt.1 t (by simp))
        simp only [qw, List.pairwise_cons]
        refine ⟨?_, ?_, ht.2⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hcomp
          · exact (qu (hrt.1 z (by simp [hz])) (ht.1 z hz)).1
        · intro z hz
          exact (qu (hrt.1 z (by simp [hz])) (ht.1 z hz)).2
  | succ k ih =>
    cases xs with
    | nil => simpa only [qw] using h
    | cons r ys =>
      have hp := List.pairwise_cons.mp h
      have hy : ∀ q ∈ ys, q.Well := fun q hq => hw q (by simp [hq])
      simp only [qw, List.pairwise_cons]
      exact ⟨qB k ys r hy hp.1, ih ys hy hp.2⟩

noncomputable def swaps {α : Type*} [LinearOrder α] : List ℕ → List (Row α) → List (Row α)
  | [], xs => xs
  | k :: ks, xs => swaps ks (qw k xs)

def qD {α : Type*} : List ℕ → List α → List α
  | [], xs => xs
  | k :: ks, xs => qD ks (qx k xs)

theorem qE {α : Type*} (ks : List ℕ) (a : α) (xs : List α) :
    qD (ks.map Nat.succ) (a :: xs) = a :: qD ks xs := by
  induction ks generalizing xs with
  | nil => rfl
  | cons k ks ih => simp only [List.map_cons, qD, qx, ih]

theorem qF {α : Type*} (is js : List ℕ) (xs : List α) :
    qD (is ++ js) xs = qD js (qD is xs) := by
  induction is generalizing xs with
  | nil => rfl
  | cons k ks ih => simp only [List.cons_append, qD, ih]

theorem qG {α : Type*} {xs ys : List α} (h : xs.Perm ys) :
    ∃ ks, qD ks xs = ys := by
  induction h with
  | nil => exact ⟨[], rfl⟩
  | cons a h ih =>
    obtain ⟨ks, hks⟩ := ih
    exact ⟨ks.map Nat.succ, by simp only [qE, hks]⟩
  | swap a b l => exact ⟨[0], rfl⟩
  | trans h1 h2 ih1 ih2 =>
    obtain ⟨ks, hks⟩ := ih1
    obtain ⟨ls, hls⟩ := ih2
    exact ⟨ks ++ ls, by simpa only [qF, hks] using hls⟩

theorem qH {α : Type*} [LinearOrder α] (ks : List ℕ) (xs : List (Row α)) :
    (swaps ks xs).map Row.shape = qD ks (xs.map Row.shape) := by
  induction ks generalizing xs with
  | nil => rfl
  | cons k ks ih => simp only [swaps, qD, ih, qy]

theorem qI {α : Type*} [LinearOrder α] (ks : List ℕ) (xs : List (Row α))
    (hw : ∀ r ∈ xs, r.Well) : ∀ r ∈ swaps ks xs, r.Well := by
  induction ks generalizing xs with
  | nil => exact hw
  | cons k ks ih => exact ih _ (qA k xs hw)

theorem qJ {α : Type*} [LinearOrder α] (ks : List ℕ) (xs : List (Row α))
    (hw : ∀ r ∈ xs, r.Well) (hc : xs.Pairwise Row.Compat) :
    (swaps ks xs).Pairwise Row.Compat := by
  induction ks generalizing xs with
  | nil => exact hc
  | cons k ks ih => exact ih _ (qA k xs hw) (qC k xs hw hc)

theorem qK {α : Type*} [LinearOrder α] (is js : List ℕ) (xs : List (Row α)) :
    swaps (is ++ js) xs = swaps js (swaps is xs) := by
  induction is generalizing xs with
  | nil => rfl
  | cons k ks ih => simp only [List.cons_append, swaps, ih]

theorem qL {α : Type*} [LinearOrder α] (ks : List ℕ) (xs : List (Row α)) :
    swaps ks.reverse (swaps ks xs) = xs := by
  induction ks generalizing xs with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.reverse_cons, swaps, qK, ih]
    exact qz k xs

theorem qM {α : Type*} (k : ℕ) :
    Function.Involutive (qx (α := α) k) := by
  intro xs
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons r ys => cases ys <;> rfl
  | succ k ih => cases xs <;> simp only [qx, ih]

theorem qN {α : Type*} (ks : List ℕ) (xs : List α) :
    qD ks.reverse (qD ks xs) = xs := by
  induction ks generalizing xs with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.reverse_cons, qD, qF, ih]
    exact qM k xs

def qO {α : Type*} [LinearOrder α] (shape : List (Finset α)) : Set (List (Row α)) :=
  {xs | xs.map Row.shape = shape ∧ (∀ r ∈ xs, r.Well) ∧ xs.Pairwise Row.Compat}

theorem qP {α : Type*} [LinearOrder α] (shape target : List (Finset α))
    (hp : shape.Perm target) : (qO shape).ncard = (qO target).ncard := by
  obtain ⟨ks, hks⟩ := qG hp
  apply Set.BijOn.ncard_eq (f := swaps ks)
  refine ⟨?_, ?_, ?_⟩
  · intro xs hx
    refine ⟨?_, qI ks xs hx.2.1, qJ ks xs hx.2.1 hx.2.2⟩
    rw [qH, hx.1, hks]
  · intro xs hx ys hy h
    have := congrArg (swaps ks.reverse) h
    simpa only [qL] using this
  · intro ys hy
    refine ⟨swaps ks.reverse ys, ?_, ?_⟩
    · refine ⟨?_, qI ks.reverse ys hy.2.1,
        qJ ks.reverse ys hy.2.1 hy.2.2⟩
      rw [qH, hy.1, ← hks, qN]
    · simpa only [List.reverse_reverse] using qL ks.reverse ys

def qQ {α : Type*} [LinearOrder α] (shape : List (Finset α)) : Set (List (Row α)) :=
  {xs | xs.map Row.shape = shape ∧ (∀ r ∈ xs, r.Well) ∧
    xs.Pairwise (fun r t => t.Compat r)}

theorem qR {α : Type*} [LinearOrder α]
    (shape : List (Finset α)) (xs : List (Row α)) :
    xs ∈ qQ shape ↔ xs.reverse ∈ qO shape.reverse := by
  simp only [qQ, qO, Set.mem_ofPred_eq, List.map_reverse,
    List.reverse_inj, List.mem_reverse, List.pairwise_reverse]

theorem qS {α : Type*} [LinearOrder α] (shape : List (Finset α)) :
    (qQ shape).ncard = (qO shape).ncard := by
  calc
    (qQ shape).ncard = (qO shape.reverse).ncard := by
      apply Set.BijOn.ncard_eq (f := List.reverse)
      refine ⟨?_, ?_, ?_⟩
      · intro xs hx
        exact (qR shape xs).1 hx
      · intro xs hx ys hy hxy
        simpa only [List.reverse_inj] using hxy
      · intro ys hy
        refine ⟨ys.reverse, ?_, List.reverse_reverse ys⟩
        apply (qR shape ys.reverse).2
        simpa only [List.reverse_reverse] using hy
    _ = (qO shape).ncard := qP shape.reverse shape (List.reverse_perm shape)

noncomputable def qT {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => i < j)

noncomputable def qU {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : Row (Fin n) :=
  by
    classical
    exact ⟨qT i, (qT i).filter (G.Adj i)⟩

noncomputable def qV {n : ℕ} (G : SimpleGraph (Fin n)) : List (Row (Fin n)) :=
  List.ofFn (qU G)

noncomputable def qW (n : ℕ) : List (Finset (Fin n)) := List.ofFn qT

@[simp] theorem qX {n : ℕ} (i j : Fin n) : j ∈ qT i ↔ i < j := by
  simp [qT]

@[simp] theorem qY {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    j ∈ (qU G i).cells ↔ i < j ∧ G.Adj i j := by
  simp [qU]

theorem qZ {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    (qU G i).Well := by
  constructor
  · intro x y hx hxy
    exact qX i y |>.2 (lt_of_lt_of_le ((qX i x).1 hx) hxy)
  · intro x hx
    exact (qX i x).2 ((qY G i x).1 hx).1

theorem z0 {n : ℕ} (G : SimpleGraph (Fin n)) :
    (qV G).map Row.shape = qW n := by
  simp [qV, qU, qW, List.map_ofFn, Function.comp_def]

theorem z1 {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ r ∈ qV G, r.Well := by
  simp only [qV, List.forall_mem_ofFn_iff]
  exact qZ G

theorem z2 {n : ℕ} (G : SimpleGraph (Fin n)) :
    OMA.S_oeis_a054726.NonCrossing G ↔ (qV G).Pairwise Row.Compat := by
  rw [qV, List.pairwise_ofFn]
  constructor
  · intro h i j hij x hx y hy hxy
    have hx1 := Finset.mem_inter.mp hx
    have hix := (qY G i x).1 hx1.1
    have hjx := (qX j x).1 hx1.2
    have hjy := (qY G j y).1 hy
    exact h i x j y hix.1 hjy.1 hix.2 hjy.2 (Or.inl ⟨hij, hjx, hxy⟩)
  · intro h a b c d hab hcd habg hcdg hbad
    rcases hbad with ⟨hac, hcb, hbd⟩ | ⟨hca, had, hdb⟩
    · exact h hac b (Finset.mem_inter.mpr ⟨(qY G a b).2 ⟨hab, habg⟩,
        (qX c b).2 hcb⟩) d ((qY G c d).2 ⟨hcd, hcdg⟩) hbd
    · exact h hca d (Finset.mem_inter.mpr ⟨(qY G c d).2 ⟨hcd, hcdg⟩,
        (qX a d).2 had⟩) b ((qY G a b).2 ⟨hab, habg⟩) hdb

theorem z3 {n : ℕ} (G : SimpleGraph (Fin n)) :
    OMA.S_oeis_a054726.NonNesting G ↔
      (qV G).Pairwise (fun r t => t.Compat r) := by
  rw [qV, List.pairwise_ofFn]
  constructor
  · intro h i j hij x hx y hy hxy
    have hx1 := Finset.mem_inter.mp hx
    have hjx := (qY G j x).1 hx1.1
    have hiy := (qY G i y).1 hy
    exact h i y j x hiy.1 hjx.1 hiy.2 hjx.2 (Or.inl ⟨hij, hxy⟩)
  · intro h a b c d hab hcd habg hcdg hbad
    rcases hbad with ⟨hac, hdb⟩ | ⟨hca, hbd⟩
    · exact h hac d (Finset.mem_inter.mpr ⟨(qY G c d).2 ⟨hcd, hcdg⟩,
        (qX a d).2 (lt_trans hac hcd)⟩)
        b ((qY G a b).2 ⟨hab, habg⟩) hdb
    · exact h hca b (Finset.mem_inter.mpr ⟨(qY G a b).2 ⟨hab, habg⟩,
        (qX c b).2 (lt_trans hca hab)⟩)
        d ((qY G c d).2 ⟨hcd, hcdg⟩) hbd

noncomputable def rowAt {n : ℕ} (xs : List (Row (Fin n))) (h : xs.length = n)
    (i : Fin n) : Row (Fin n) := xs.get ⟨i.val, by simp [h]⟩

noncomputable def z4 {n : ℕ} (xs : List (Row (Fin n))) (h : xs.length = n) :
    SimpleGraph (Fin n) where
  Adj i j := (i < j ∧ j ∈ (rowAt xs h i).cells) ∨ (j < i ∧ i ∈ (rowAt xs h j).cells)
  symm := ⟨by intro i j h; exact h.symm⟩
  loopless := ⟨by intro i h; rcases h with h | h <;> exact (lt_irrefl i) h.1⟩

theorem z5 {n : ℕ} (xs : List (Row (Fin n))) (h : xs.length = n)
    (hshape : xs.map Row.shape = qW n) (i : Fin n) :
    (rowAt xs h i).shape = qT i := by
  have hi : i.val < xs.length := by simp [h]
  have he := congrArg (fun l : List (Finset (Fin n)) => l[i.val]?) hshape
  simpa [qW, rowAt, hi, i.isLt] using he

theorem z6 {α : Type*} [LinearOrder α] {r t : Row α}
    (hs : r.shape = t.shape) (hc : r.cells = t.cells) : r = t := by
  cases r
  cases t
  simp_all

theorem z7 {n : ℕ} (xs : List (Row (Fin n))) (h : xs.length = n)
    (hshape : xs.map Row.shape = qW n) (hw : ∀ r ∈ xs, r.Well) (i : Fin n) :
    qU (z4 xs h) i = rowAt xs h i := by
  apply z6
  · exact (z5 xs h hshape i).symm
  · ext j
    rw [qY]
    constructor
    · rintro ⟨hij, hadj⟩
      rcases hadj with ⟨_, hj⟩ | ⟨hji, _⟩
      · exact hj
      · exact (lt_asymm hij hji).elim
    · intro hj
      have hi := hw (rowAt xs h i) (List.get_mem xs ⟨i.val, by simp [h]⟩)
      have hij : i < j := (qX i j).1 (by
        rw [← z5 xs h hshape i]
        exact hi.2 hj)
      exact ⟨hij, Or.inl ⟨hij, hj⟩⟩

theorem z8 {n : ℕ} (xs : List (Row (Fin n))) (h : xs.length = n)
    (hshape : xs.map Row.shape = qW n) (hw : ∀ r ∈ xs, r.Well) :
    qV (z4 xs h) = xs := by
  apply List.ext_get_iff.mpr
  refine ⟨by simp [qV, h], ?_⟩
  intro k hk1 hk2
  let i : Fin n := ⟨k, by simpa [qV] using hk1⟩
  simpa [qV, rowAt, i] using z7 xs h hshape hw i

theorem z9 {n : ℕ} : Function.Injective (qV (n := n)) := by
  intro G H h
  have hrow : qU G = qU H := List.ofFn_injective h
  ext i j
  obtain hij | rfl | hji := lt_trichotomy i j
  · have he := congrArg Row.cells (congrFun hrow i)
    have hm := congrArg (fun s : Finset (Fin n) => j ∈ s) he
    simpa [hij] using hm
  · simp
  · have he := congrArg Row.cells (congrFun hrow j)
    have hm := congrArg (fun s : Finset (Fin n) => i ∈ s) he
    simpa [hji, G.adj_comm, H.adj_comm] using hm

theorem za {n : ℕ} :
    Set.BijOn (qV (n := n)) {G | OMA.S_oeis_a054726.NonCrossing G}
      (qO (qW n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G hG
    exact ⟨z0 G, z1 G, (z2 G).1 hG⟩
  · exact z9.injOn
  · intro xs hxs
    have hl : xs.length = n := by
      have he := congrArg List.length hxs.1
      simpa [qW] using he
    let G := z4 xs hl
    have he := z8 xs hl hxs.1 hxs.2.1
    refine ⟨G, (z2 G).2 ?_, he⟩
    rw [show qV G = xs from he]
    exact hxs.2.2

theorem zb {n : ℕ} :
    Set.BijOn (qV (n := n)) {G | OMA.S_oeis_a054726.NonNesting G}
      (qQ (qW n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G hG
    exact ⟨z0 G, z1 G, (z3 G).1 hG⟩
  · exact z9.injOn
  · intro xs hxs
    have hl : xs.length = n := by
      have he := congrArg List.length hxs.1
      simpa [qW] using he
    let G := z4 xs hl
    have he := z8 xs hl hxs.1 hxs.2.1
    refine ⟨G, (z3 G).2 ?_, he⟩
    rw [show qV G = xs from he]
    exact hxs.2.2

end TerraGraph

theorem OMA.solution : type_of% @OMA.S_oeis_a054726.main := by
  intro n
  calc
    _ = (TerraGraph.qO (TerraGraph.qW n)).ncard := TerraGraph.za.ncard_eq
    _ = (TerraGraph.qQ (TerraGraph.qW n)).ncard :=
      (TerraGraph.qS _).symm
    _ = _ := TerraGraph.zb.ncard_eq.symm

