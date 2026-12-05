import OMAReductions.R_oeis_a146126_R1

-- Credit: @altock

/-! The nine window totals determine a sparse recurrence on connected binary sets.
A connected collection of six labeled cells fits in one window. As a result,
only single components and conflicting ordered pairs contribute to the recurrence. -/

/-! A weighted independence recurrence under a forbidden conflicting triple.
The relation may be reflexive: independence only tests distinct elements.
All vectors have natural entries and all sums are finite.
-/
namespace WeightedIndependent

open Finset
noncomputable section
variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
variable (w : V → ι → ℕ) (K : V → V → Prop)

def mass (F : Finset V) (i : ι) : ℕ := ∑ a ∈ F, w a i
def Independent (F : Finset V) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ¬K a b
def Family (q : ι → ℕ) := {F : Finset V // Independent K F ∧ mass w F = q}
def Eligible (q : ι → ℕ) := {a : V // ∀ j, w a j ≤ q j}
def BadAtom (q : ι → ℕ) (a : V) :=
  {b : V // K a b ∧ ∀ j, w a j + w b j ≤ q j}
def Marked (q : ι → ℕ) (a : V) := {F : Family w K q // a ∈ F.val}

instance familyFintype (q) : Fintype (Family w K q) := by
  classical
  unfold Family
  infer_instance
instance eligibleFintype (q) : Fintype (Eligible w q) := by
  classical
  unfold Eligible
  infer_instance
instance badAtomFintype (q a) : Fintype (BadAtom w K q a) := by
  classical
  unfold BadAtom
  infer_instance
instance markedFintype (q a) : Fintype (Marked w K q a) := by
  classical
  unfold Marked
  infer_instance

def A (q : ι → ℕ) : ℕ := Fintype.card (Family w K q)

lemma mass_mem_le {F : Finset V} {a : V} (ha : a ∈ F) (j : ι) :
    w a j ≤ mass w F j := by
  exact single_le_sum (fun b _ => Nat.zero_le (w b j)) ha

lemma mass_erase {F : Finset V} {a : V} (ha : a ∈ F) (j : ι) :
    mass w (F.erase a) j + w a j = mass w F j := by
  exact sum_erase_add _ _ ha

lemma mass_insert {F : Finset V} {a : V} (ha : a ∉ F) (j : ι) :
    mass w (insert a F) j = w a j + mass w F j := by
  exact sum_insert ha

lemma independent_mono {F G : Finset V} (h : Independent K F) (hG : G ⊆ F) :
    Independent K G := by
  intro a ha b hb hab
  exact h a (hG ha) b (hG hb) hab

lemma independent_insert (symm : Symmetric K) {F : Finset V} {a : V}
    (hF : Independent K F) (ha : ∀ b ∈ F, ¬K a b) : Independent K (insert a F) := by
  intro b hb c hc hbc
  by_cases hba : b = a
  · subst b
    have hcF : c ∈ F := (mem_insert.mp hc).resolve_left hbc.symm
    exact ha c hcF
  · have hbF : b ∈ F := (mem_insert.mp hb).resolve_left hba
    by_cases hca : c = a
    · subst c
      exact fun h => ha b hbF (symm h)
    · have hcF : c ∈ F := (mem_insert.mp hc).resolve_left hca
      exact hF b hbF c hcF hbc

variable {w K}

/-- Every pair of successive conflicts has combined weight outside the target.
The three atoms need not be distinct. -/
def TripleFree (w : V → ι → ℕ) (K : V → V → Prop) (target : ι → ℕ) : Prop :=
  ∀ a b c, K a b → K b c → ¬(∀ j, w a j + w b j + w c j ≤ target j)

lemma remainder_safe {target q : ι → ℕ} (symm : Symmetric K)
    (triple : TripleFree w K target) (hq : q ≤ target)
    (a : V) (b : BadAtom w K q a) (G : Family w K (q - w a - w b.val)) :
    ∀ c ∈ G.val, ¬K a c ∧ ¬K b.val c := by
  intro c hc
  have bound (j : ι) : w a j + w b.val j + w c j ≤ target j := by
    have hmem := mass_mem_le w hc j
    have hmass := congrFun G.property.2 j
    have hab : w a j + w b.val j ≤ q j := b.property.2 j
    have ht : q j ≤ target j := hq j
    change mass w G.val j = q j - w a j - w b.val j at hmass
    omega
  constructor
  · intro hac
    apply triple b.val a c (symm b.property.1) hac
    intro j
    have := bound j
    omega
  · exact fun hbc => triple a b.val c b.property.1 hbc bound

variable (w K)

/-- The source of the insertion/erasure partition for a distinguished atom. -/
def Decomposition (q : ι → ℕ) (a : V) :=
  Marked w K q a ⊕ ((b : BadAtom w K q a) × Family w K (q - w a - w b.val))

instance decompositionFintype (q a) : Fintype (Decomposition w K q a) := by
  classical
  unfold Decomposition
  infer_instance

def decomposeMap {target q : ι → ℕ} (symm : Symmetric K)
    (triple : TripleFree w K target) (hq : q ≤ target) (a : Eligible w q) :
    Decomposition w K q a.val → Family w K (q - w a.val)
  | .inl F => ⟨F.val.val.erase a.val,
      independent_mono K F.val.property.1 (erase_subset _ _), by
        funext j
        have h := mass_erase w F.property j
        have hm := congrFun F.val.property.2 j
        change mass w (F.val.val.erase a.val) j = q j - w a.val j
        omega⟩
  | .inr ⟨b,G⟩ => ⟨insert b.val G.val, by
      have safe := remainder_safe symm triple hq a.val b G
      have fresh : b.val ∉ G.val := fun hb => (safe b.val hb).1 b.property.1
      refine ⟨independent_insert K symm G.property.1 (fun c hc => (safe c hc).2), ?_⟩
      funext j
      rw [mass_insert w fresh]
      have hm := congrFun G.property.2 j
      have hab := b.property.2 j
      change mass w G.val j = q j - w a.val j - w b.val j at hm
      change w b.val j + mass w G.val j = q j - w a.val j
      omega⟩

lemma decomposeMap_injective {target q : ι → ℕ} (symm : Symmetric K)
    (triple : TripleFree w K target) (hq : q ≤ target) (a : Eligible w q) :
    Function.Injective (decomposeMap w K symm triple hq a) := by
  intro x y hxy
  have he := congrArg Subtype.val hxy
  cases x with
  | inl F =>
    cases y with
    | inl G =>
      congr 1
      apply Subtype.ext
      apply Subtype.ext
      have hf := insert_erase F.property
      have hg := insert_erase G.property
      change F.val.val.erase a.val = G.val.val.erase a.val at he
      rw [←hf, ←hg, he]
    | inr bg =>
      obtain ⟨b,G⟩ := bg
      have hb : b.val ∈ F.val.val.erase a.val := by
        change F.val.val.erase a.val = insert b.val G.val at he
        rw [he]
        exact mem_insert_self _ _
      have hbF := mem_erase.mp hb
      exact (F.val.property.1 a.val F.property b.val hbF.2 hbF.1.symm b.property.1).elim
  | inr bg =>
    obtain ⟨b,G⟩ := bg
    cases y with
    | inl F =>
      have hb : b.val ∈ F.val.val.erase a.val := by
        change insert b.val G.val = F.val.val.erase a.val at he
        rw [←he]
        exact mem_insert_self _ _
      have hbF := mem_erase.mp hb
      exact (F.val.property.1 a.val F.property b.val hbF.2 hbF.1.symm b.property.1).elim
    | inr bg' =>
      obtain ⟨b',G'⟩ := bg'
      have safe := remainder_safe symm triple hq a.val b G
      have safe' := remainder_safe symm triple hq a.val b' G'
      change insert b.val G.val = insert b'.val G'.val at he
      have bb : b.val = b'.val := by
        have hb : b.val ∈ insert b'.val G'.val := he ▸ mem_insert_self _ _
        rcases mem_insert.mp hb with hb | hb
        · exact hb
        · exact ((safe' b.val hb).1 b.property.1).elim
      have bbe : b = b' := Subtype.ext bb
      subst b'
      have fresh : b.val ∉ G.val := fun hb => (safe b.val hb).1 b.property.1
      have fresh' : b.val ∉ G'.val := fun hb => (safe' b.val hb).1 b.property.1
      have gg : G = G' := by
        apply Subtype.ext
        have ee := congrArg (fun F : Finset V => F.erase b.val) he
        simpa [erase_insert fresh, erase_insert fresh'] using ee
      subst G'
      rfl

lemma decomposeMap_surjective {target q : ι → ℕ} (symm : Symmetric K)
    (refl : Reflexive K) (triple : TripleFree w K target) (hq : q ≤ target)
    (a : Eligible w q) : Function.Surjective (decomposeMap w K symm triple hq a) := by
  classical
  intro F
  by_cases bad : ∃ b ∈ F.val, K a.val b
  · obtain ⟨b,hb,hab⟩ := bad
    have eligible (j : ι) : w a.val j + w b j ≤ q j := by
      have hm := congrFun F.property.2 j
      have hmem := mass_mem_le w hb j
      have ha := a.property j
      change mass w F.val j = q j - w a.val j at hm
      omega
    let b' : BadAtom w K q a.val := ⟨b,hab,eligible⟩
    let G : Family w K (q - w a.val - w b) := ⟨F.val.erase b,
      independent_mono K F.property.1 (erase_subset _ _), by
        funext j
        have he := mass_erase w hb j
        have hm := congrFun F.property.2 j
        change mass w (F.val.erase b) j = q j - w a.val j - w b j
        change mass w F.val j = q j - w a.val j at hm
        omega⟩
    refine ⟨.inr ⟨b',G⟩, ?_⟩
    apply Subtype.ext
    exact insert_erase hb
  · have clean : ∀ b ∈ F.val, ¬K a.val b := by
      intro b hb hab
      exact bad ⟨b,hb,hab⟩
    have fresh : a.val ∉ F.val := fun ha => clean a.val ha (refl a.val)
    let G : Family w K q := ⟨insert a.val F.val,
      independent_insert K symm F.property.1 clean, by
        funext j
        rw [mass_insert w fresh]
        have hm := congrFun F.property.2 j
        have ha := a.property j
        change mass w F.val j = q j - w a.val j at hm
        omega⟩
    let M : Marked w K q a.val := ⟨G,mem_insert_self _ _⟩
    refine ⟨.inl M, ?_⟩
    apply Subtype.ext
    exact erase_insert fresh

def decompositionEquiv {target q : ι → ℕ} (symm : Symmetric K)
    (refl : Reflexive K) (triple : TripleFree w K target) (hq : q ≤ target)
    (a : Eligible w q) : Decomposition w K q a.val ≃ Family w K (q - w a.val) :=
  Equiv.ofBijective (decomposeMap w K symm triple hq a)
    ⟨decomposeMap_injective w K symm triple hq a,
      decomposeMap_surjective w K symm refl triple hq a⟩

lemma local_count {target q : ι → ℕ} (symm : Symmetric K)
    (refl : Reflexive K) (triple : TripleFree w K target) (hq : q ≤ target)
    (a : Eligible w q) :
    A w K (q - w a.val) = Fintype.card (Marked w K q a.val) +
      ∑ b : BadAtom w K q a.val, A w K (q - w a.val - w b.val) := by
  have h := Fintype.card_congr (decompositionEquiv w K symm refl triple hq a)
  simpa only [Decomposition, Fintype.card_sum, Fintype.card_sigma, A] using h.symm

lemma marked_weight_sum (q : ι → ℕ) (i : ι) :
    (∑ a : Eligible w q, w a.val i * Fintype.card (Marked w K q a.val)) =
      q i * A w K q := by
  classical
  have marked_card (a : V) : Fintype.card (Marked w K q a) =
      ∑ F : Family w K q, if a ∈ F.val then 1 else 0 := by
    change Fintype.card {F : Family w K q // a ∈ F.val} = _
    rw [Fintype.card_subtype]
    exact card_filter _ _
  simp_rw [marked_card, mul_sum]
  rw [sum_comm]
  have each (F : Family w K q) :
      (∑ a : Eligible w q, w a.val i * (if a.val ∈ F.val then 1 else 0)) = q i := by
    calc
      _ = ∑ a ∈ (univ : Finset (Eligible w q)).filter (fun a => a.val ∈ F.val),
          w a.val i := by simp [sum_filter]
      _ = mass w F.val i := by
        apply sum_bij (fun a _ => a.val)
        · intro a ha
          exact (mem_filter.mp ha).2
        · intro a ha b hb hab
          exact Subtype.ext hab
        · intro b hb
          have he (j : ι) : w b j ≤ q j := by
            have := mass_mem_le w hb j
            rw [F.property.2] at this
            exact this
          exact ⟨⟨b,he⟩,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩
        · intro a ha
          rfl
      _ = q i := congrFun F.property.2 i
  simp_rw [each]
  simp [A, mul_comm]

/-- Weighted recurrence, with eligibility written as finite subtype indices.
Thus the double sum runs over ordered conflicting atom pairs of total weight ≤ q.
No separate positivity assumption is needed: the triple hypothesis includes repetitions.
-/
theorem recurrence {target q : ι → ℕ} (symm : Symmetric K)
    (refl : Reflexive K) (triple : TripleFree w K target) (hq : q ≤ target) (i : ι) :
    q i * A w K q +
      (∑ a : Eligible w q, ∑ b : BadAtom w K q a.val,
        w a.val i * A w K (q - w a.val - w b.val)) =
      ∑ a : Eligible w q, w a.val i * A w K (q - w a.val) := by
  classical
  simp_rw [local_count w K symm refl triple hq, mul_add, mul_sum]
  rw [sum_add_distrib, marked_weight_sum]

end
end WeightedIndependent

/-! Signed histograms keyed by an arbitrary natural profile code. Sorting and
adjacent-key combination preserve evaluation against every function of the key.
Thus a concrete event-to-histogram equality is checked only once, independently
of all residual states in a recurrence certificate. -/
namespace SignedHistogram

abbrev Event (ι : Type*) := ℕ × (ι → ℤ)

def eval {ι : Type*} (events : List (Event ι)) (i : ι) (f : ℕ → ℤ) : ℤ :=
  (events.map fun e => e.2 i * f e.1).sum

@[simp] theorem eval_nil {ι : Type*} (i : ι) (f : ℕ → ℤ) :
    eval [] i f = 0 := rfl

@[simp] theorem eval_cons {ι : Type*} (e : Event ι) (es : List (Event ι))
    (i : ι) (f : ℕ → ℤ) : eval (e :: es) i f = e.2 i * f e.1 + eval es i f := rfl

theorem eval_append {ι : Type*} (xs ys : List (Event ι)) (i : ι) (f : ℕ → ℤ) :
    eval (xs ++ ys) i f = eval xs i f + eval ys i f := by
  simp [eval]

theorem eval_flatMap {α ι : Type*} (xs : List α) (events : α → List (Event ι))
    (i : ι) (f : ℕ → ℤ) :
    eval (xs.flatMap events) i f = (xs.map fun x => eval (events x) i f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, eval_append, ih]

theorem eval_filterMap {α ι : Type*} (xs : List α) (ok : α → Bool)
    (event : α → Event ι) (i : ι) (f : ℕ → ℤ) :
    eval (xs.filterMap fun x => if ok x then some (event x) else none) i f =
      (xs.map fun x => if ok x then (event x).2 i * f (event x).1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : ok x <;> simp [List.filterMap_cons, hx, eval_cons, ih]

/-- A constant-work update of a stack of consecutive grouped keys. -/
def push {ι : Type*} (stack : List (Event ι)) (e : Event ι) : List (Event ι) :=
  match stack with
  | [] => [e]
  | h :: rest =>
    if h.1 = e.1 then (h.1, fun i => h.2 i + e.2 i) :: rest
    else e :: stack

theorem eval_push {ι : Type*} (stack : List (Event ι)) (e : Event ι)
    (i : ι) (f : ℕ → ℤ) :
    eval (push stack e) i f = eval stack i f + e.2 i * f e.1 := by
  cases stack with
  | nil => simp [push]
  | cons h rest =>
    by_cases he : h.1 = e.1
    · simp [push, he, add_mul]
      ring
    · simp [push, he]
      ring

theorem eval_foldl {ι : Type*} (events stack : List (Event ι))
    (i : ι) (f : ℕ → ℤ) :
    eval (events.foldl push stack) i f = eval stack i f + eval events i f := by
  induction events generalizing stack with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih, eval_push, eval_cons]
    ring

theorem eval_perm {ι : Type*} {xs ys : List (Event ι)} (h : xs.Perm ys)
    (i : ι) (f : ℕ → ℤ) : eval xs i f = eval ys i f := by
  exact (h.map (fun e => e.2 i * f e.1)).sum_eq

/-- Executable O(m log m) sorting followed by a linear adjacent-key fold. -/
def group {ι : Type*} (events : List (Event ι)) : List (Event ι) :=
  ((events.mergeSort (fun a b => a.1 ≤ b.1)).foldl push []).reverse

theorem eval_group {ι : Type*} (events : List (Event ι)) (i : ι) (f : ℕ → ℤ) :
    eval (group events) i f = eval events i f := by
  unfold group
  rw [eval_perm (List.reverse_perm _), eval_foldl]
  simp only [eval_nil, zero_add]
  exact eval_perm (List.mergeSort_perm _ _) i f

theorem eval_of_group_eq {ι : Type*} {events hist : List (Event ι)}
    (h : group events = hist) (i : ι) (f : ℕ → ℤ) :
    eval events i f = eval hist i f := by
  rw [←h, eval_group]

/-- Grouping may be staged to keep large event certificates small. -/
theorem eval_group_append {ι : Type*} (xs ys : List (Event ι)) (i : ι) (f : ℕ → ℤ) :
    eval (group (group xs ++ group ys)) i f = eval (xs ++ ys) i f := by
  rw [eval_group, eval_append, eval_group, eval_group, eval_append]

/-- Stable binary partition. This definition is structurally recursive through
`List.filter`, so the kernel can execute it without well-founded proof terms. -/
def radixStep {ι : Type*} (bit : ℕ) (events : List (Event ι)) : List (Event ι) :=
  (events.filter fun e => !(e.1.testBit bit)) ++
    (events.filter fun e => e.1.testBit bit)

theorem eval_partition {ι : Type*} (p : Event ι → Bool) (events : List (Event ι))
    (i : ι) (f : ℕ → ℤ) :
    eval (events.filter fun e => !(p e)) i f + eval (events.filter p) i f =
      eval events i f := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    cases hp : p e <;> simp [List.filter_cons, hp, eval_cons] at * <;> linarith

theorem eval_radixStep {ι : Type*} (bit : ℕ) (events : List (Event ι))
    (i : ι) (f : ℕ → ℤ) : eval (radixStep bit events) i f = eval events i f := by
  rw [radixStep, eval_append]
  exact eval_partition _ _ _ _

def radixAux {ι : Type*} : ℕ → ℕ → List (Event ι) → List (Event ι)
  | 0, _, events => events
  | fuel+1, bit, events => radixAux fuel (bit+1) (radixStep bit events)

theorem eval_radixAux {ι : Type*} (fuel bit : ℕ) (events : List (Event ι))
    (i : ι) (f : ℕ → ℤ) : eval (radixAux fuel bit events) i f = eval events i f := by
  induction fuel generalizing bit events with
  | zero => rfl
  | succ fuel ih => rw [radixAux, ih, eval_radixStep]

/-- All base-six profiles in this application fit in 24 bits. Semantic
preservation is unconditional even for larger keys. -/
def radixGroup {ι : Type*} (bits : ℕ) (events : List (Event ι)) : List (Event ι) :=
  ((radixAux bits 0 events).foldl push []).reverse

theorem eval_radixGroup {ι : Type*} (bits : ℕ) (events : List (Event ι))
    (i : ι) (f : ℕ → ℤ) : eval (radixGroup bits events) i f = eval events i f := by
  unfold radixGroup
  rw [eval_perm (List.reverse_perm _), eval_foldl, eval_radixAux]
  simp

/-- Delete precisely the entries whose entire coefficient vector is zero. -/
def prune {ι : Type*} [Fintype ι] (events : List (Event ι)) : List (Event ι) :=
  events.filter fun e => decide (∃ i, e.2 i ≠ 0)

theorem eval_prune {ι : Type*} [Fintype ι] (events : List (Event ι))
    (i : ι) (f : ℕ → ℤ) : eval (prune events) i f = eval events i f := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    by_cases he : ∃ j, e.2 j ≠ 0
    · simpa [prune, he] using congrArg (fun z : ℤ => e.2 i * f e.1 + z) ih
    · have hz : e.2 i = 0 := by
        by_contra hi
        exact he ⟨i,hi⟩
      simpa [prune, he, hz] using ih

def normalize {ι : Type*} [Fintype ι] (events : List (Event ι)) : List (Event ι) :=
  prune (radixGroup 24 events)

theorem eval_normalize {ι : Type*} [Fintype ι] (events : List (Event ι))
    (i : ι) (f : ℕ → ℤ) : eval (normalize events) i f = eval events i f := by
  rw [normalize, eval_prune, eval_radixGroup]

theorem eval_of_normalize_eq {ι : Type*} [Fintype ι]
    {events hist : List (Event ι)} (h : normalize events = hist) (i : ι) (f : ℕ → ℤ) :
    eval events i f = eval hist i f := by
  rw [←h, eval_normalize]

end SignedHistogram

namespace WeightedIndependent
open Finset
noncomputable section
variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
variable (w : V → ι → ℕ) (K : V → V → Prop)

/-- The recurrence over integers, with ordered conflicting pairs contributing
negative coefficients. Eligibility remains explicit in the finite indices. -/
theorem recurrence_int {target q : ι → ℕ} (symm : Symmetric K)
    (refl : Reflexive K) (triple : TripleFree w K target) (hq : q ≤ target) (i : ι) :
    (q i : ℤ) * (A w K q : ℤ) =
      (∑ a : Eligible w q, (w a.val i : ℤ) * (A w K (q - w a.val) : ℤ)) +
      ∑ a : Eligible w q, ∑ b : BadAtom w K q a.val,
        -(w a.val i : ℤ) * (A w K (q - w a.val - w b.val) : ℤ) := by
  have hn := recurrence w K symm refl triple hq i
  have hz : (q i : ℤ) * (A w K q : ℤ) +
      (∑ a : Eligible w q, ∑ b : BadAtom w K q a.val,
        (w a.val i : ℤ) * (A w K (q - w a.val - w b.val) : ℤ)) =
      ∑ a : Eligible w q, (w a.val i : ℤ) * (A w K (q - w a.val) : ℤ) := by
    exact_mod_cast hn
  have hneg : (∑ a : Eligible w q, ∑ b : BadAtom w K q a.val,
        -(w a.val i : ℤ) * (A w K (q - w a.val - w b.val) : ℤ)) =
      -(∑ a : Eligible w q, ∑ b : BadAtom w K q a.val,
        (w a.val i : ℤ) * (A w K (q - w a.val - w b.val) : ℤ)) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    exact neg_mul _ _
  rw [hneg]
  linarith

/-- Enumeration and profile encoding enter only through two sum identities.
These can be proved once from complete, duplicate-free single/pair event lists.
The grouping certificate thereafter applies simultaneously to every state. -/
theorem recurrence_histogram {target q : ι → ℕ} (symm : Symmetric K)
    (refl : Reflexive K) (triple : TripleFree w K target) (hq : q ≤ target) (i : ι)
    (singles pairs hist : List (SignedHistogram.Event ι)) (kernel : ℕ → ℤ)
    (single_sum : SignedHistogram.eval singles i kernel =
      ∑ a : Eligible w q, (w a.val i : ℤ) * (A w K (q - w a.val) : ℤ))
    (pair_sum : SignedHistogram.eval pairs i kernel =
      ∑ a : Eligible w q, ∑ b : BadAtom w K q a.val,
        -(w a.val i : ℤ) * (A w K (q - w a.val - w b.val) : ℤ))
    (certificate : SignedHistogram.normalize (singles ++ pairs) = hist) :
    (q i : ℤ) * (A w K q : ℤ) = SignedHistogram.eval hist i kernel := by
  rw [←SignedHistogram.eval_of_normalize_eq certificate, SignedHistogram.eval_append,
    single_sum, pair_sum]
  exact recurrence_int w K symm refl triple hq i

end
end WeightedIndependent

open private SquareWindows.Connected SquareWindows.linked SquareWindows.goodNeighbours
  from OMAReductions.R_oeis_a146126_R1

namespace A146126Shapes
abbrev P := ℤ × ℤ
abbrev Shape := List P
abbrev Board (n : ℕ) := Finset (Fin n × Fin n)
def xy {n} (p : Fin n × Fin n) : P := ((p.1.val : ℤ), (p.2.val : ℤ))

def von : List P := [(1,0),(-1,0),(0,1),(0,-1)]
def offsets : List P := von ++ von.flatMap (fun a => von.map (a + ·))
def adjacent (x y : P) : Bool := von.contains (y-x)
def clean (s : Shape) : Bool := s.all fun x => s.any (adjacent x)

theorem adj_mem {n} {p q : Fin n × Fin n} (h : OMA.S_oeis_a146126.Adj p q) :
    xy q - xy p ∈ von := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp only [OMA.S_oeis_a146126.Adj, Prod.fst, Prod.snd] at h
  rcases h with ⟨he,hs|hs⟩|⟨he,hs|hs⟩ <;> subst_vars <;>
    simp only [xy,von, List.mem_cons,List.not_mem_nil,or_false, Prod.mk_sub_mk,Prod.mk.injEq] <;>
    omega

theorem linked_offset {n} {p q : Fin n × Fin n} (h : SquareWindows.linked p q)
    (hne : q ≠ p) : xy q - xy p ∈ offsets := by
  rcases h with rfl|ha|⟨z,hz,hq⟩
  · exact (hne rfl).elim
  · exact List.mem_append_left _ (adj_mem ha)
  · apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨_, adj_mem hz, List.mem_map.mpr ⟨_, adj_mem hq, ?_⟩⟩
    abel

def shift (s : Shape) (v : P) := s.map (· + v)
def layout (s : Shape) (v : P) : Finset P := (shift s v).toFinset
def Represents {n} (s : Shape) (F : Board n) : Prop :=
  ∃ v, layout s v = F.image xy

def lower (s : Shape) : P :=
  ((s.map Prod.fst).min?.getD 0, (s.map Prod.snd).min?.getD 0)

def norm (s : Shape) : Shape :=
  (shift s (-lower s)).insertionSort (fun a b => a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 ≤ b.2)

theorem norm_layout (s : Shape) (v : P) :
    layout (norm s) (v + lower s) = layout s v := by
  ext p
  simp only [layout,shift,norm,List.mem_toFinset,List.mem_map,List.mem_insertionSort]
  constructor
  · rintro ⟨x,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y,hy,by abel⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x + -lower s,⟨x,hx,rfl⟩,by abel⟩

theorem clean_of_good {n} {s : Shape} {F : Board n} (h : Represents s F)
    (hg : SquareWindows.goodNeighbours F) : clean s = true := by
  obtain ⟨v,hv⟩ := h
  apply List.all_eq_true.mpr
  intro x hx
  have hx' : x+v ∈ F.image xy := by
    rw [←hv]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
  obtain ⟨p,hp,eqp⟩ := Finset.mem_image.mp hx'
  obtain ⟨q,ha,hq⟩ := hg p
  have hy' := Finset.mem_image_of_mem xy (hq.mpr hp)
  rw [←hv] at hy'
  obtain ⟨y,hy,eqy⟩ := List.mem_map.mp (List.mem_toFinset.mp hy')
  apply List.any_eq_true.mpr
  refine ⟨y,hy,?_⟩
  have hz := adj_mem ha
  rw [eqp, ←eqy] at hz
  simpa [adjacent] using hz

def neighbours (s : Shape) : List P :=
  s.flatMap fun x => offsets.map (x + ·)

def grow (s : Shape) : List Shape :=
  ((neighbours s).filter (fun q => !(s.contains q))).map (fun q => norm (q::s))

theorem grow_rep {n} {s : Shape} {F : Board n} (h : Represents s F)
    {q : Fin n × Fin n} (hf : q ∉ F) (hl : ∃ p ∈ F, SquareWindows.linked p q) :
    ∃ t ∈ grow s, Represents t (insert q F) := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨p,hp,hl⟩ := hl
  have hxy : Function.Injective (@xy n) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    simp [xy, Prod.mk.injEq,Fin.ext_iff] at e ⊢
    exact e
  have hp' := Finset.mem_image_of_mem xy hp
  rw [←hv] at hp'
  obtain ⟨x,hx,eqx⟩ := List.mem_map.mp (List.mem_toFinset.mp hp')
  let u := xy q-v
  have eqv : u+v=xy q := by dsimp [u]; abel
  have fresh : u ∉ s := by
    intro hu
    have hmem : xy q ∈ layout s v := List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,eqv⟩)
    rw [hv] at hmem
    obtain ⟨z,hz,ez⟩ := Finset.mem_image.mp hmem
    exact hf (hxy ez ▸ hz)
  have hu : u ∈ neighbours s := by
    have hd := linked_offset hl (fun e => hf (e ▸ hp))
    apply List.mem_flatMap.mpr
    refine ⟨x,hx,List.mem_map.mpr ⟨_,hd,?_⟩⟩
    rw [←eqx]
    dsimp [u]; abel
  refine ⟨norm (u::s),List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,by simpa⟩,rfl⟩,
    v + lower (u::s),?_⟩
  rw [norm_layout]
  simpa only [layout,shift,List.map_cons,List.toFinset_cons,eqv,Finset.image_insert] using
    congrArg (insert (xy q)) hv

/-- Remove consecutive repeats after sorting; membership is preserved even for a partial order. -/
def trim {α} [DecidableEq α] : List α → List α
  | [] => []
  | a::xs => match xs with
    | [] => [a]
    | b::ys => if a=b then trim (b::ys) else a::trim (b::ys)

theorem mem_trim {α} [DecidableEq α] (z : α) (xs : List α) :
    z ∈ trim xs ↔ z ∈ xs := by
  induction xs using trim.induct with
  | case1 => simp [trim]
  | case2 => simp [trim]
  | case3 a b ih => simpa only [trim,if_pos rfl,if_true,List.mem_cons,or_self_left] using ih
  | case4 a b ys h ih => simp [trim,h,ih]

def code (s : Shape) := s.foldl (fun k p => k*256+(16*p.1+p.2).toNat+1) 0
def compact (L : List Shape) := trim (L.mergeSort (fun a b => code a ≤ code b))
theorem mem_compact (s : Shape) (L : List Shape) : s ∈ compact L ↔ s ∈ L := by
  simp [compact, mem_trim]

def layer : ℕ → List Shape
  | 0 => []
  | 1 => [[(0,0)]]
  | k+2 => compact ((layer (k+1)).flatMap grow)

theorem covered {n} {F : Board n} (hg : SquareWindows.Connected F) :
    ∃ s ∈ layer F.card, Represents s F := by
  induction hg with
  | one p =>
    refine ⟨[(0,0)],by simp [layer],xy p,?_⟩
    simp [layout,shift]
  | @add F q _ hf hl ih =>
    obtain ⟨s,hs,hr⟩ := ih
    obtain ⟨t,ht,hrt⟩ := grow_rep hr hf hl
    refine ⟨t,?_,hrt⟩
    rw [Finset.card_insert_of_notMem hf]
    obtain ⟨p,hp,_⟩ := hl
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨p,hp⟩)
    rw [hk] at hs ⊢
    exact (mem_compact ..).2 (List.mem_flatMap.mpr ⟨s,hs,ht⟩)

def templates : List Shape :=
  (List.range 6).flatMap fun k => (layer k).filter clean

theorem templates_complete {n} {F : Board n} (h : SquareWindows.Connected F)
    (hc : F.card ≤ 5) (hg : SquareWindows.goodNeighbours F) :
    ∃ s ∈ templates, Represents s F := by
  obtain ⟨s,hs,r⟩ := covered h
  exact ⟨s,List.mem_flatMap.mpr ⟨F.card,List.mem_range.mpr (by omega),
    List.mem_filter.mpr ⟨hs,clean_of_good r hg⟩⟩,r⟩

end A146126Shapes

namespace A146126Shapes
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def unpackAux : Nat → Nat → Shape → Shape
  | 0, _, s => s
  | d+1,k,s => if k=0 then s else
    let p := k%256-1
    unpackAux d (k/256) (((p/16:ℕ),(p%16:ℕ))::s)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def unpack (k : Nat) : Shape := unpackAux 5 k []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lookup (t : Array Nat) (k : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => t.size
  | fuel+1,lo,hi =>
    let m := (lo+hi)/2
    let u := t[m]?.getD 0
    if k=u then m else if k<u then lookup t k fuel lo m else lookup t k fuel (m+1) hi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def listed (t : Array Nat) (s : Shape) : Bool :=
  match t[lookup t (code s) 12 0 t.size]? with
  | none => false
  | some k => unpack k == s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def items (t : Array Nat) := t.toList.map unpack
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem listed_mem {t s} (h : listed t s = true) : s ∈ items t := by
  unfold listed at h
  split at h
  · contradiction
  · rename_i k hk
    exact List.mem_map.mpr ⟨k,by simpa using Array.mem_of_getElem? hk,beq_iff_eq.mp h⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab1 : Array Nat := #[
  1
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab2 : Array Nat := #[
  258,259,273,274,289,529
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab3 : Array Nat := #[
  66051,66052,66065,66066,66067,66081,66082,66308,66309,66321,66322,66323,66324,66337,66339,69906,
  69907,69921,69922,69937,70163,70164,70177,70178,70179,70194,74018,74019,74033,74034,74049,131857,
  132113,135442,135443,135457,135458,135473,135713,139554,139825,200978,200979,201249,205091,266515
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab4 : Array Nat := #[
  16909060,16909061,16909073,16909074,16909075,16909076,16909089,16909090,16909091,16909317,16909318,16909329,16909330,16909331,16909332,16909333,
  16909345,16909346,16909348,16912658,16912659,16912673,16912674,16912689,16912915,16912916,16912929,16912930,16912931,16912946,16913172,16913173,
  16913185,16913186,16913187,16913188,16913203,16916770,16916771,16916785,16916786,16916801,16917027,16917028,16917041,16917042,16917043,16917058,
  16974853,16974854,16974865,16974866,16974867,16974868,16974869,16974881,16974883,16974884,16975110,16975111,16975121,16975122,16975123,16975124,
  16975125,16975126,16975137,16975139,16975141,16978194,16978195,16978196,16978209,16978210,16978211,16978225,16978451,16978452,16978465,16978466,
  16978467,16978482,16978708,16978709,16978721,16978722,16978723,16978724,16978739,16978965,16978966,16978977,16978979,16978980,16978981,16978996,
  16982306,16982307,16982321,16982322,16982337,16982563,16982820,16982821,16982834,16982835,16982836,16982851,17043731,17043987,17043988,17109524,
  17895955,17895956,17895969,17895970,17895971,17895985,17895986,17896212,17896213,17896225,17896226,17896227,17896228,17896241,17896243,17899810,
  17899811,17899825,17899826,17899841,17900067,17900068,17900081,17900082,17900083,17900098,17903922,17903923,17903937,17903938,17903953,17961748,
  17961749,17961761,17961762,17961763,17961764,17961778,17961779,17962005,17962006,17962017,17962018,17962019,17962020,17962021,17962034,17962036,
  17965346,17965347,17965361,17965362,17965377,17965603,17965604,17965617,17965618,17965619,17965634,17965860,17965861,17965874,17965875,17965876,
  17965891,17969458,17969715,17969716,17969729,17969730,17969731,17969746,18030882,18030883,18096419,18948643,18948644,18948657,18948658,18948659,
  18948673,18948674,18948900,18948901,18948913,18948914,18948915,18948916,18948929,18948931,18952498,18952499,18952513,18952514,18952529,18952755,
  18952756,18952769,18952770,18952771,18952786,18956610,18956611,18956625,18956626,18956641,33752081,33752337,33755410,33755411,33755412,33755425,
  33755426,33755427,33755441,33755681,33759522,33759523,33759793,33817873,33818129,33820946,33820947,33820948,33820949,33820961,33820962,33820964,
  33820977,33821217,33825058,33825329,34673171,34673172,34673185,34673186,34673187,34673201,34673202,34673428,34673429,34673441,34673442,34673443,
  34673444,34673457,34673459,34677026,34677027,34677041,34677042,34677057,34677283,34677284,34677297,34677298,34677299,34677314,34681138,34681139,
  34681153,34681154,34681169,34738977,34739233,34742562,34742563,34742577,34742578,34742593,34742833,34746674,34746945,34808098,34808099,34808369,
  34812211,35725859,35725860,35725873,35725874,35725875,35725889,35725890,35791665,35791921,35795250,35795251,35795265,35795266,35795281,35795521,
  35799362,35799633,50598162,50598163,50598433,50602275,50663698,50663699,50663969,50667811,51450387,51450388,51450401,51450402,51450403,51450417,
  51450418,51450644,51450645,51450657,51450658,51450659,51450660,51450673,51450675,51454243,51454499,51516193,51516449,51519778,51519779,51519793,
  51519794,51519809,51520049,51523890,51524161,51585314,51585315,51585585,51589427,51650851,52503075,52503332,52503333,52503345,52503346,52503347,
  52503348,52503361,52503363,52568881,52638002,52638003,52638273,52642115,67440915,67506451,68227603,68227604,68227860,68227861,68227873,68227874,
  68227875,68227876,68227889,68227891,68231716,68293409,68293665,68362530,68362531,68362801,68366643,68428067,69280292,69280548,69346353,69480755,
  85004820,85005076,85005077,85070881,85205283,86057765,101782293
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab5 : Array Nat := #[
  4328719365,4328719377,4328719378,4328719379,4328719380,4328719622,4328719637,4328722706,4328722707,4328722721,4328722963,4328722978,4328723220,4328723235,4328723477,4328723492,
  4328726818,4328726833,4328727075,4328727090,4328727332,4328727347,4328785158,4328785169,4328785170,4328785172,4328785173,4328788244,4328788500,4328788756,4328789013,4328789028,
  4329640467,4329640481,4329640482,4329640724,4329640739,4329644322,4329644337,4329644579,4329644594,4329648434,4329648449,4329706260,4329706274,4329706275,4329706517,4329706532,
  4329709858,4329709873,4329710115,4329710130,4329710372,4329710387,4329713970,4329714227,4329714242,4329772053,4329772067,4329772068,4329775651,4329775908,4329775923,4330693155,
  4330693169,4330693170,4330697010,4330697025,4330758948,4330758962,4330758963,4330762546,4330762803,4330762818,4345562385,4345565458,4345565459,4345565460,4345565473,4346417683,
  4346417940,4346417953,4346417955,4363194900,4363195156,4581364500,4581364513,4581364514,4581364515,4581364757,4581364772,4581368098,4581368113,4581368355,4581368370,4581368612,
  4581368627,4581372210,4581372225,4581372467,4581372482,4581430293,4581430305,4581430307,4581430308,4581433635,4581433891,4581434148,4581434163,4582351395,4582351409,4582351410,
  4582351652,4582351667,4582355250,4582355265,4582355507,4582355522,4582359362,4582359377,4582417188,4582417202,4582417203,4582420786,4582421043,4582421058,4583404083,4583404097,
  4583404098,4583407938,4583407953,8640532754,8640532769,8640536866,8641384979,8641384993,8641384994,8641385249,8641388834,8641388849,8641454370,8641454385,8641458482,8641519906,
  8642437667,8642437681,8642437682,8642507058,8657375506,8658162196,8876331796,8876331809,8876331810,8876331811,8876332053,8876332068,8876335394,8876335409,8876335651,8876335666,
  8876335908,8876335923,8876339506,8876339521,8876339763,8876339778,8893178146,8893178161,8893182258,8894095907,8894095921,8894095922,8894099762,8894099777,8894165298,8894165313,
  8894169410,8895148595,8895148609,8895148610,8895217986,12952342802,12953129491,12953129492,12953129505,12953129506,12953129761,12953198882,12953264418,12954182179,13171299092,13171299105,
  13171299106,13171299107,13171364897,13171368226,13171368227,13171368241,13188145442,13188145457,13188149554,13204988194,13205840419,13205840433,13205840434,13205840689,13205909810,13205975346,
  13206893107,17264874003,17264874004,17466266388,17466266645,17466266657,17466266658,17466266660,17466332193,17483178274,17499955490,17517584931,17517584932,21761233685,21761233941
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tabAll : Array Nat := #[
  258,273,66051,66065,66066,69906,69921,135442,16909060,16909073,16909074,16909075,16909317,16909332,16912658,16912673,
  16912915,16912930,16913172,16913187,16916770,16916785,16917027,16917042,16974865,16978195,17895955,17895969,17895970,17896212,17896227,17899810,
  17899825,17900067,17900082,17903922,17903937,33755410,33755425,33759522,34673171,34673185,34673186,34742562,34742577,34746674,50598162,51450387,
  51450657,51585314,68227604,4328719365,4328719377,4328719378,4328719379,4328719380,4328719622,4328719637,4328722706,4328722707,4328722721,4328722963,4328722978,4328723220,
  4328723235,4328723477,4328723492,4328726818,4328726833,4328727075,4328727090,4328727332,4328727347,4328785158,4328785169,4328785170,4328785172,4328785173,4328788244,4328788500,
  4328788756,4328789013,4328789028,4329640467,4329640481,4329640482,4329640724,4329640739,4329644322,4329644337,4329644579,4329644594,4329648434,4329648449,4329706260,4329706274,
  4329706275,4329706517,4329706532,4329709858,4329709873,4329710115,4329710130,4329710372,4329710387,4329713970,4329714227,4329714242,4329772053,4329772067,4329772068,4329775651,
  4329775908,4329775923,4330693155,4330693169,4330693170,4330697010,4330697025,4330758948,4330758962,4330758963,4330762546,4330762803,4330762818,4345562385,4345565458,4345565459,
  4345565460,4345565473,4346417683,4346417940,4346417953,4346417955,4363194900,4363195156,4581364500,4581364513,4581364514,4581364515,4581364757,4581364772,4581368098,4581368113,
  4581368355,4581368370,4581368612,4581368627,4581372210,4581372225,4581372467,4581372482,4581430293,4581430305,4581430307,4581430308,4581433635,4581433891,4581434148,4581434163,
  4582351395,4582351409,4582351410,4582351652,4582351667,4582355250,4582355265,4582355507,4582355522,4582359362,4582359377,4582417188,4582417202,4582417203,4582420786,4582421043,
  4582421058,4583404083,4583404097,4583404098,4583407938,4583407953,8640532754,8640532769,8640536866,8641384979,8641384993,8641384994,8641385249,8641388834,8641388849,8641454370,
  8641454385,8641458482,8641519906,8642437667,8642437681,8642437682,8642507058,8657375506,8658162196,8876331796,8876331809,8876331810,8876331811,8876332053,8876332068,8876335394,
  8876335409,8876335651,8876335666,8876335908,8876335923,8876339506,8876339521,8876339763,8876339778,8893178146,8893178161,8893182258,8894095907,8894095921,8894095922,8894099762,
  8894099777,8894165298,8894165313,8894169410,8895148595,8895148609,8895148610,8895217986,12952342802,12953129491,12953129492,12953129505,12953129506,12953129761,12953198882,12953264418,
  12954182179,13171299092,13171299105,13171299106,13171299107,13171364897,13171368226,13171368227,13171368241,13188145442,13188145457,13188149554,13204988194,13205840419,13205840433,13205840434,
  13205840689,13205909810,13205975346,13206893107,17264874003,17264874004,17466266388,17466266645,17466266657,17466266658,17466266660,17466332193,17483178274,17499955490,17517584931,17517584932,
  21761233685,21761233941
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def catalogue : List Shape := items tabAll
end A146126Shapes

open private SquareWindows.linked SquareWindows.linked_sym SquareWindows.linked_near
  SquareWindows.Near SquareWindows.Connected SquareWindows.goodNeighbours
  SquareWindows.connected_nonempty SquareWindows.connected_in_closed
  SquareWindows.window SquareWindows.axis_set from OMAReductions.R_oeis_a146126_R1

namespace A146126Cert

abbrev Point (n : ℕ) := Fin n × Fin n

def AtomOK {n : ℕ} (s : Finset (Point n)) : Prop :=
  SquareWindows.Connected s ∧ s.card ≤ 5 ∧ SquareWindows.goodNeighbours s

def conflict {n : ℕ} (a b : Finset (Point n)) : Prop :=
  ∃ p ∈ a, ∃ q ∈ b, SquareWindows.linked p q

def weight {n : ℕ} (s : Finset (Point n)) (j : Fin 3 × Fin 3) : ℕ :=
  (s ∩ SquareWindows.window n j.1.val j.2.val).card

theorem conflict_symm {n : ℕ} {a b : Finset (Point n)} :
    conflict a b → conflict b a := by
  rintro ⟨p,hp,q,hq,h⟩
  exact ⟨q,hq,p,hp,SquareWindows.linked_sym h⟩

theorem atom_card_two {n : ℕ} {a : Finset (Point n)} (ha : AtomOK a) :
    2 ≤ a.card := by
  obtain ⟨p,hp⟩ := SquareWindows.connected_nonempty ha.1
  obtain ⟨q,hq,he⟩ := ha.2.2 p
  have hqa : q ∈ a := he.mpr hp
  have hne : p ≠ q := by
    rintro rfl
    rcases hq with ⟨_, h|h⟩ | ⟨_,h|h⟩ <;> omega
  have hsub : ({p,q} : Finset (Point n)) ⊆ a := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  simpa [hne] using Finset.card_le_card hsub

section Labeled
variable {n : ℕ} {α : Type*} [DecidableEq α] (pos : α → Point n)

/-- Labels are kept distinct even when their geometric positions coincide. -/
inductive Grown : Finset α → Prop
  | one (p : α) : Grown {p}
  | add {s : Finset α} {q : α} (hs : Grown s) (hq : q ∉ s)
      (hlink : ∃ p ∈ s, SquareWindows.linked (pos p) (pos q)) : Grown (insert q s)

theorem grown_spread {s : Finset α} (hs : Grown pos s) :
    ∀ p ∈ s, ∀ q ∈ s,
      (pos p).1.val ≤ (pos q).1.val + 2*(s.card-1) ∧
      (pos p).2.val ≤ (pos q).2.val + 2*(s.card-1) := by
  induction hs with
  | one => simp
  | @add s z hs hz hl ih =>
    obtain ⟨u,hu,hl⟩ := hl
    have hb := SquareWindows.linked_near hl
    change (pos u).1.val ≤ (pos z).1.val+2 ∧
      (pos z).1.val ≤ (pos u).1.val+2 ∧
      (pos u).2.val ≤ (pos z).2.val+2 ∧
      (pos z).2.val ≤ (pos u).2.val+2 at hb
    have hp : 0 < s.card := Finset.card_pos.mpr ⟨u,hu⟩
    rw [Finset.card_insert_of_notMem hz]
    intro p hps q hqs
    simp only [Finset.mem_insert] at hps hqs
    rcases hps with rfl | hps <;> rcases hqs with rfl | hqs
    · omega
    · have := ih u hu q hqs
      omega
    · have := ih p hps u hu
      omega
    · have := ih p hps q hqs
      omega

theorem grown_six {s : Finset α} (hs : Grown pos s) (hsize : 6 ≤ s.card) :
    ∃ t ⊆ s, t.card = 6 ∧ Grown pos t := by
  induction hs with
  | one => simp at hsize
  | @add s q hs hq hl ih =>
    by_cases h : 6 ≤ s.card
    · obtain ⟨t,ht,hcard,hgrown⟩ := ih h
      exact ⟨t,ht.trans (Finset.subset_insert _ _),hcard,hgrown⟩
    · refine ⟨insert q s,Finset.Subset.rfl,?_,.add hs hq hl⟩
      rw [Finset.card_insert_of_notMem hq] at hsize ⊢
      omega

def CutConnected (s : Finset α) : Prop :=
  s.Nonempty ∧ ∀ t : Finset α, t.Nonempty → t ⊆ s →
    (∀ p ∈ t, ∀ q ∈ s, SquareWindows.linked (pos p) (pos q) → q ∈ t) → t = s

private theorem extend_grown {s t : Finset α} (hst : t ⊆ s) (ht : Grown pos t) :
    ∃ u, t ⊆ u ∧ u ⊆ s ∧ Grown pos u ∧
      ∀ p ∈ u, ∀ q ∈ s, SquareWindows.linked (pos p) (pos q) → q ∈ u := by
  classical
  by_cases done : ∀ p ∈ t, ∀ q ∈ s, SquareWindows.linked (pos p) (pos q) → q ∈ t
  · exact ⟨t,Finset.Subset.rfl,hst,ht,done⟩
  · push Not at done
    obtain ⟨p,hp,q,hq,hl,hfresh⟩ := done
    have sub : insert q t ⊆ s := Finset.insert_subset hq hst
    obtain ⟨u,hu,hus,hgu,hclosed⟩ := extend_grown sub (.add ht hfresh ⟨p,hp,hl⟩)
    exact ⟨u,(Finset.subset_insert _ _).trans hu,hus,hgu,hclosed⟩
termination_by s.card - t.card
decreasing_by
  have hle := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem hfresh] at hle ⊢
  omega

theorem cut_grown {s : Finset α} (hs : CutConnected pos s) : Grown pos s := by
  obtain ⟨p,hp⟩ := hs.1
  obtain ⟨u,hpu,hus,hgu,hclosed⟩ := extend_grown pos
    (Finset.singleton_subset_iff.mpr hp) (.one p)
  have heq := hs.2 u ⟨p,hpu (Finset.mem_singleton_self p)⟩ hus hclosed
  exact heq ▸ hgu

theorem grown_window {s : Finset α} (hn : 13 ≤ n) (hs : Grown pos s)
    (hsize : 6 ≤ s.card) :
    ∃ j : Fin 3 × Fin 3, 6 ≤ (s.filter fun p =>
      pos p ∈ SquareWindows.window n j.1.val j.2.val).card := by
  classical
  obtain ⟨t,ht,hcard,hgrown⟩ := grown_six pos hs hsize
  have hne : t.Nonempty := Finset.card_pos.mp (by omega)
  let u := t.image pos
  have une : u.Nonempty := hne.image pos
  have hb : ∀ p ∈ u, ∀ q ∈ u,
      p.1.val ≤ q.1.val+10 ∧ p.2.val ≤ q.2.val+10 := by
    intro p hp q hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
    have h := grown_spread pos hgrown a ha b hb
    simpa [hcard] using h
  obtain ⟨r,hr,hrow⟩ := SquareWindows.axis_set hn u une Prod.fst
    (fun p hp q hq => (hb p hp q hq).1)
  obtain ⟨c,hc,hcol⟩ := SquareWindows.axis_set hn u une Prod.snd
    (fun p hp q hq => (hb p hp q hq).2)
  refine ⟨(⟨r,by omega⟩,⟨c,by omega⟩),?_⟩
  have inc : t ⊆ s.filter (fun p => pos p ∈ SquareWindows.window n r c) := by
    intro p hp
    have him : pos p ∈ u := Finset.mem_image.mpr ⟨p,hp,rfl⟩
    have hrp := hrow (pos p) him
    have hcp := hcol (pos p) him
    exact Finset.mem_filter.mpr ⟨ht hp,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hrp.1,hrp.2,hcp.1,hcp.2⟩⟩
  simpa [hcard] using Finset.card_le_card inc

end Labeled

section Families
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

def labels (A : ι → Finset (Point n)) : Finset (Σ _ : ι, Point n) :=
  Finset.univ.sigma A

theorem labels_mem (A : ι → Finset (Point n)) (i : ι) (p : Point n) :
    Sigma.mk i p ∈ labels A ↔ p ∈ A i := by
  simp [labels]

/-- A closed labeled set that contains one point of an atom contains that whole atom. -/
theorem closed_absorbs (A : ι → Finset (Point n))
    (hA : ∀ i, SquareWindows.Connected (A i))
    (d : Finset (Σ _ : ι, Point n))
    (hsub : d ⊆ labels A)
    (hclosed : ∀ p ∈ d, ∀ q ∈ labels A,
      SquareWindows.linked p.2 q.2 → q ∈ d)
    (i : ι) (p : Point n) (hp : Sigma.mk i p ∈ d) :
    ∀ q ∈ A i, Sigma.mk i q ∈ d := by
  classical
  let fiber := (A i).filter fun q => Sigma.mk i q ∈ d
  have hpin : p ∈ A i := (labels_mem A i p).mp (hsub hp)
  have hpF : p ∈ fiber := Finset.mem_filter.mpr ⟨hpin,hp⟩
  have hfclosed : ∀ q ∈ fiber, ∀ r ∈ A i,
      SquareWindows.linked q r → r ∈ fiber := by
    intro q hq r hr hlink
    exact Finset.mem_filter.mpr ⟨hr,hclosed ⟨i,q⟩
      (Finset.mem_filter.mp hq).2 ⟨i,r⟩ ((labels_mem A i r).mpr hr) hlink⟩
  have hfull := SquareWindows.connected_in_closed (hA i) Finset.Subset.rfl
    hfclosed p hpin hpF
  intro q hq
  exact (Finset.mem_filter.mp (hfull hq)).2

theorem labels_window (A : ι → Finset (Point n)) (j : Fin 3 × Fin 3) :
    ((labels A).filter fun p => p.2 ∈ SquareWindows.window n j.1.val j.2.val).card =
      ∑ i, weight (A i) j := by
  classical
  have heq : (labels A).filter (fun p => p.2 ∈ SquareWindows.window n j.1.val j.2.val) =
      Finset.univ.sigma (fun i => A i ∩ SquareWindows.window n j.1.val j.2.val) := by
    ext ⟨i,p⟩
    simp [labels]
  rw [heq,Finset.card_sigma]
  rfl

theorem family_window (hn : 13 ≤ n) (A : ι → Finset (Point n))
    (hconn : CutConnected Sigma.snd (labels A))
    (hcard : 6 ≤ ∑ i, (A i).card) :
    ∃ j : Fin 3 × Fin 3, 6 ≤ ∑ i, weight (A i) j := by
  classical
  have hcard' : 6 ≤ (labels A).card := by
    simpa [labels,Finset.card_sigma] using hcard
  have hgrown : Grown (fun p : Σ _ : ι, Point n => p.2) (labels A) :=
    cut_grown (fun p : Σ _ : ι, Point n => p.2) hconn
  obtain ⟨j,hj⟩ := grown_window (fun p : Σ _ : ι, Point n => p.2) hn hgrown hcard'
  exact ⟨j,(labels_window A j) ▸ hj⟩

theorem family_cut (A : ι → Finset (Point n))
    (hA : ∀ i, SquareWindows.Connected (A i))
    (hne : (labels A).Nonempty)
    (hjoin : ∀ D : Finset ι, D.Nonempty →
      (∀ i ∈ D, ∀ j, conflict (A i) (A j) → j ∈ D) → D = Finset.univ) :
    CutConnected Sigma.snd (labels A) := by
  classical
  refine ⟨hne,?_⟩
  intro d hd hsub hclosed
  let D := d.image Sigma.fst
  have hD : D.Nonempty := hd.image Sigma.fst
  have hprop : ∀ i ∈ D, ∀ j, conflict (A i) (A j) → j ∈ D := by
    intro i hi j hij
    obtain ⟨⟨i',p⟩,hp,heq⟩ := Finset.mem_image.mp hi
    dsimp at heq
    subst i'
    obtain ⟨q,hq,r,hr,hl⟩ := hij
    have hqD := closed_absorbs A hA d hsub hclosed i p hp q hq
    have hrD := hclosed ⟨i,q⟩ hqD ⟨j,r⟩ ((labels_mem A j r).mpr hr) hl
    exact Finset.mem_image.mpr ⟨⟨j,r⟩,hrD,rfl⟩
  have hDU := hjoin D hD hprop
  apply Finset.Subset.antisymm hsub
  rintro ⟨i,p⟩ hp
  have hi : i ∈ D := hDU ▸ Finset.mem_univ i
  obtain ⟨⟨i',q⟩,hq,heq⟩ := Finset.mem_image.mp hi
  dsimp at heq
  subst i'
  exact closed_absorbs A hA d hsub hclosed i q hq p ((labels_mem A i p).mp hp)

end Families

theorem pair_conflict_window {n : ℕ} (hn : 13 ≤ n)
    {a b : Finset (Point n)} (ha : AtomOK a) (hb : AtomOK b)
    (hab : conflict a b) (hcard : 6 ≤ a.card+b.card) :
    ∃ j : Fin 3 × Fin 3, 6 ≤ weight a j + weight b j := by
  classical
  let A : Fin 2 → Finset (Point n) := ![a,b]
  have hA : ∀ i, SquareWindows.Connected (A i) := by
    intro i
    fin_cases i <;> simp [A,ha.1,hb.1]
  have hne : (labels A).Nonempty := by
    obtain ⟨p,hp⟩ := SquareWindows.connected_nonempty ha.1
    exact ⟨⟨0,p⟩,(labels_mem A 0 p).mpr (by simpa [A] using hp)⟩
  have hcut : CutConnected Sigma.snd (labels A) := by
    apply family_cut A hA hne
    intro D hD hclosed
    obtain ⟨i,hi⟩ := hD
    have h0 : (0 : Fin 2) ∈ D := by
      fin_cases i
      · exact hi
      · exact hclosed 1 hi 0 (by simpa [A] using conflict_symm hab)
    have h1 : (1 : Fin 2) ∈ D := hclosed 0 h0 1 (by simpa [A] using hab)
    apply Finset.eq_univ_iff_forall.mpr
    intro j
    fin_cases j <;> assumption
  have hc : 6 ≤ ∑ i, (A i).card := by
    simpa [A,Fin.sum_univ_succ] using hcard
  obtain ⟨j,hj⟩ := family_window hn A hcut hc
  exact ⟨j,by simpa [A,Fin.sum_univ_succ] using hj⟩

theorem triple_conflict_window {n : ℕ} (hn : 13 ≤ n)
    {a b c : Finset (Point n)} (ha : AtomOK a) (hb : AtomOK b) (hc : AtomOK c)
    (hab : conflict a b) (hbc : conflict b c) :
    ∃ j : Fin 3 × Fin 3, 6 ≤ weight a j + weight b j + weight c j := by
  classical
  let A : Fin 3 → Finset (Point n) := ![a,b,c]
  have hA : ∀ i, SquareWindows.Connected (A i) := by
    intro i
    fin_cases i <;> simp [A,ha.1,hb.1,hc.1]
  have hne : (labels A).Nonempty := by
    obtain ⟨p,hp⟩ := SquareWindows.connected_nonempty ha.1
    exact ⟨⟨0,p⟩,(labels_mem A 0 p).mpr (by simpa [A] using hp)⟩
  have hcut : CutConnected Sigma.snd (labels A) := by
    apply family_cut A hA hne
    intro D hD hclosed
    obtain ⟨i,hi⟩ := hD
    have h1 : (1 : Fin 3) ∈ D := by
      fin_cases i
      · exact hclosed 0 hi 1 (by simpa [A] using hab)
      · exact hi
      · exact hclosed 2 hi 1 (by simpa [A] using conflict_symm hbc)
    have h0 : (0 : Fin 3) ∈ D := hclosed 1 h1 0 (by simpa [A] using conflict_symm hab)
    have h2 : (2 : Fin 3) ∈ D := hclosed 1 h1 2 (by simpa [A] using hbc)
    apply Finset.eq_univ_iff_forall.mpr
    intro j
    fin_cases j <;> assumption
  have hc6 : 6 ≤ ∑ i, (A i).card := by
    have ha2 := atom_card_two ha
    have hb2 := atom_card_two hb
    have hc2 := atom_card_two hc
    have hsum : (∑ i, (A i).card) = a.card+b.card+c.card := by
      simp [A,Fin.sum_univ_succ,Nat.add_assoc]
    rw [hsum]
    omega
  obtain ⟨j,hj⟩ := family_window hn A hcut hc6
  refine ⟨j,?_⟩
  simpa [A,Fin.sum_univ_succ,Nat.add_assoc] using hj

theorem pair_conflict_not_small {n : ℕ} (hn : 13 ≤ n)
    {a b : Finset (Point n)} (ha : AtomOK a) (hb : AtomOK b)
    (hab : conflict a b) (hcard : 6 ≤ a.card+b.card) :
    ¬ ∀ j, weight a j + weight b j ≤ 5 := by
  obtain ⟨j,hj⟩ := pair_conflict_window hn ha hb hab hcard
  intro h
  have := h j
  omega

theorem triple_conflict_not_small {n : ℕ} (hn : 13 ≤ n)
    {a b c : Finset (Point n)} (ha : AtomOK a) (hb : AtomOK b) (hc : AtomOK c)
    (hab : conflict a b) (hbc : conflict b c) :
    ¬ ∀ j, weight a j + weight b j + weight c j ≤ 5 := by
  obtain ⟨j,hj⟩ := triple_conflict_window hn ha hb hc hab hbc
  intro h
  have := h j
  omega

end A146126Cert

open private SquareWindows.linked SquareWindows.cutConnected SquareWindows.Connected
  SquareWindows.window SquareWindows.goodNeighbours SquareWindows.has_neighbour
  from OMAReductions.R_oeis_a146126_R1
namespace A146126Shapes

def inside (n : ℕ) (p : P) : Bool :=
  decide (0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n)
def fits (n : ℕ) (s : Shape) := s.all (inside n)
def board (n : ℕ) (s : Shape) : Board n := Finset.univ.filter (fun p => xy p ∈ s)
def near (x y : P) := y-x ∈ offsets
instance (x y : P) : Decidable (near x y) := inferInstanceAs (Decidable (_ ∈ _))
def confB (s t : Shape) := s.any fun x => t.any fun y => decide (near x y)
def weakConn (s : Shape) : Bool :=
  decide (s.toFinset.Nonempty ∧ ∀ d ∈ s.toFinset.powerset, d.Nonempty →
    (∀ x ∈ d, ∀ y ∈ s.toFinset, near x y → y ∈ d) → d = s.toFinset)
def wt (n : ℕ) (s : Shape) (j : Fin 3 × Fin 3) := (s.filter fun p =>
  decide ((j.1.val:ℤ) ≤ p.1 ∧ p.1 < ((j.1.val+(n-2):ℕ):ℤ) ∧
    (j.2.val:ℤ) ≤ p.2 ∧ p.2 < ((j.2.val+(n-2):ℕ):ℤ))).length
def watch (s : Shape) := s ++ s.flatMap fun p => von.map (p + ·)
def goodB (n : ℕ) (s : Shape) := (watch s).all fun x =>
  !inside n x || von.any fun d => inside n (x+d) && (s.contains (x+d) == s.contains x)

theorem xy_inj {n} : Function.Injective (@xy n) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  simpa [xy,Prod.mk.injEq,Fin.ext_iff] using e

@[simp] theorem inside_xy {n} (p : Fin n × Fin n) : inside n (xy p) = true := by
  simp [xy,inside,p.1.isLt,p.2.isLt]

theorem inside_iff {n} {x : P} : inside n x = true ↔ ∃ p : Fin n × Fin n, xy p = x := by
  constructor
  · intro h
    simp [inside] at h
    refine ⟨(⟨x.1.toNat, by omega⟩,⟨x.2.toNat, by omega⟩),?_⟩
    ext <;> simp [xy,Int.toNat_of_nonneg,h.1,h.2.2.1]
  · rintro ⟨p,rfl⟩
    exact inside_xy p

@[simp] theorem mem_board {n s} {p : Fin n × Fin n} : p ∈ board n s ↔ xy p ∈ s := by
  simp [board]

theorem board_image {n s} (hf : fits n s = true) : (board n s).image xy = s.toFinset := by
  ext x
  simp only [Finset.mem_image,List.mem_toFinset,mem_board]
  constructor
  · rintro ⟨p,hp,rfl⟩; exact hp
  · intro hx
    obtain ⟨p,rfl⟩ := inside_iff.mp (List.all_eq_true.mp hf x hx)
    exact ⟨p,hx,rfl⟩

theorem adj_iff {n} (p q : Fin n × Fin n) : OMA.S_oeis_a146126.Adj p q ↔ xy q-xy p ∈ von := by
  refine ⟨adj_mem,?_⟩
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp only [OMA.S_oeis_a146126.Adj,xy,von,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk_sub_mk,Prod.mk.injEq,Fin.ext_iff]
  omega

theorem near_iff {n} (p q : Fin n × Fin n) : near (xy p) (xy q) ↔ SquareWindows.linked p q := by
  constructor
  · intro h
    rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    have hb := b.isLt
    have ha := a.isLt
    have hc := c.isLt
    have hd := d.isLt
    have edges : (a=c ∧ (b.val+2=d.val ∨ d.val+2=b.val)) ∨
        (b=d ∧ (a.val+2=c.val ∨ c.val+2=a.val)) ∨
        ((a.val+1=c.val ∨ c.val+1=a.val) ∧ (b.val+1=d.val ∨ d.val+1=b.val)) ∨
        (a=c ∧ b=d) ∨ OMA.S_oeis_a146126.Adj (a,b) (c,d) := by
      simp [near,xy,offsets,von,Prod.mk.injEq,Prod.mk_add_mk,Prod.mk_sub_mk,
        Int.reduceNeg,Int.reduceAdd] at h
      simp only [Fin.ext_iff,OMA.S_oeis_a146126.Adj,Prod.mk.injEq]
      omega
    rcases edges with ⟨rfl,he|he⟩|⟨rfl,he|he⟩|⟨ha,hb⟩|⟨rfl,rfl⟩|h
    · refine Or.inr (Or.inr ⟨(a,⟨b.val+1,by omega⟩),Or.inl ⟨rfl,Or.inl rfl⟩,Or.inl ⟨rfl,Or.inl ?_⟩⟩)
      exact he
    · refine Or.inr (Or.inr ⟨(a,⟨d.val+1,by omega⟩),Or.inl ⟨rfl,Or.inr ?_⟩,Or.inl ⟨rfl,Or.inr rfl⟩⟩)
      exact he
    · refine Or.inr (Or.inr ⟨(⟨a.val+1,by omega⟩,b),Or.inr ⟨rfl,Or.inl rfl⟩,Or.inr ⟨rfl,Or.inl ?_⟩⟩)
      exact he
    · refine Or.inr (Or.inr ⟨(⟨c.val+1,by omega⟩,b),Or.inr ⟨rfl,Or.inr ?_⟩,Or.inr ⟨rfl,Or.inr rfl⟩⟩)
      exact he
    · exact Or.inr (Or.inr ⟨(c,b),Or.inr ⟨rfl,ha⟩,Or.inl ⟨rfl,hb⟩⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h)
  · intro h
    by_cases he : q=p
    · subst q; simp [near,offsets,von,Prod.ext_iff]
    · exact linked_offset h he

theorem conflict_iff {n} (s t : Shape) (hs : fits n s = true) (ht : fits n t = true) :
    A146126Cert.conflict (board n s) (board n t) ↔ confB s t = true := by
  simp only [confB,List.any_eq_true,decide_eq_true_eq,A146126Cert.conflict,mem_board]
  constructor
  · rintro ⟨p,hp,q,hq,hl⟩
    exact ⟨_,hp,_,hq,(near_iff p q).2 hl⟩
  · rintro ⟨x,hx,y,hy,hl⟩
    obtain ⟨p,rfl⟩ := inside_iff.mp (List.all_eq_true.mp hs x hx)
    obtain ⟨q,rfl⟩ := inside_iff.mp (List.all_eq_true.mp ht y hy)
    exact ⟨p,hx,q,hy,(near_iff p q).1 hl⟩

theorem good_iff {n} (hn : 2 ≤ n) (s : Shape) :
    SquareWindows.goodNeighbours (board n s) ↔ goodB n s = true := by
  have test (p : Fin n × Fin n) :
      (von.any fun d => inside n (xy p+d) && (s.contains (xy p+d) == s.contains (xy p))) = true ↔
      ∃ q, OMA.S_oeis_a146126.Adj p q ∧ (q ∈ board n s ↔ p ∈ board n s) := by
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,mem_board]
    constructor
    · rintro ⟨d,hd,hi,he⟩
      obtain ⟨q,hq⟩ := inside_iff.mp hi
      refine ⟨q,(adj_iff ..).2 ?_,?_⟩
      · rw [hq]; simpa using hd
      · rw [hq]; exact (by simpa using congrArg (· = true) he : (xy p + d ∈ s) ↔ xy p ∈ s)
    · rintro ⟨q,hq,he⟩
      have h : xy p + (xy q - xy p) = xy q := by abel
      refine ⟨_,adj_mem hq,by rw [h]; exact inside_xy _,?_⟩
      rw [h]; exact Bool.eq_iff_iff.mpr (by simpa using he)
  constructor
  · intro h
    apply List.all_eq_true.mpr; intro x _
    by_cases hi : inside n x = true
    · obtain ⟨p,rfl⟩ := inside_iff.mp hi
      simpa only [hi,Bool.not_true,Bool.false_or] using (test p).mpr (h p)
    · simp [Bool.eq_false_iff.mpr hi]
  · intro h p
    have enough (hp : xy p ∈ watch s) := List.all_eq_true.mp h (xy p) hp
    by_cases hw : xy p ∈ watch s
    · apply (test p).mp
      simpa using enough hw
    · obtain ⟨q,ha⟩ := SquareWindows.has_neighbour hn p
      refine ⟨q,ha,iff_of_false ?_ ?_⟩
      · intro hq
        have ha' : OMA.S_oeis_a146126.Adj q p := by
          rcases ha with ⟨he,hl⟩|⟨he,hl⟩
          · exact Or.inl ⟨he.symm,hl.symm⟩
          · exact Or.inr ⟨he.symm,hl.symm⟩
        apply hw
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨_,mem_board.mp hq,List.mem_map.mpr ⟨_,adj_mem ha',by abel⟩⟩
      · exact fun hp => hw (List.mem_append_left _ (mem_board.mp hp))

theorem conn_iff {n} (s : Shape) (hf : fits n s = true) :
    SquareWindows.Connected (board n s) ↔ weakConn s = true := by
  rw [SquareWindows.connected_iff_cut]
  simp only [weakConn,decide_eq_true_eq,Finset.mem_powerset,SquareWindows.cutConnected]
  let S := board n s
  have hs : S.image xy = s.toFinset := board_image hf
  have hn : S.Nonempty ↔ s.toFinset.Nonempty := by rw [←hs,Finset.image_nonempty]
  apply and_congr
  · exact hn
  · constructor
    · intro h d hsub hd hclosed
      let D := S.filter (fun p => xy p ∈ d)
      have he : D.image xy = d := by
        ext x
        simp only [D,Finset.mem_image,Finset.mem_filter]
        constructor
        · rintro ⟨p,⟨_,hx⟩,rfl⟩; exact hx
        · intro hx
          have hm := hsub hx
          rw [←hs] at hm
          obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
          exact ⟨p,⟨hp,hx⟩,rfl⟩
      have dne : D.Nonempty := Finset.image_nonempty.mp (he ▸ hd)
      have ee := h D dne (Finset.filter_subset _ _) (by
        intro p hp q hq hl
        exact Finset.mem_filter.mpr ⟨hq,hclosed _ (Finset.mem_filter.mp hp).2 _
          (List.mem_toFinset.mpr (mem_board.mp hq)) ((near_iff p q).2 hl)⟩)
      rw [←he,ee]; exact hs
    · intro h D hd hsub hclosed
      have sub : D.image xy ⊆ s.toFinset := by rw [←hs]; exact Finset.image_mono xy hsub
      have he := h _ sub (hd.image _) (by
        intro x hx y hy hl
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        rw [←hs] at hy
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_image_of_mem _ (hclosed p hp q hq ((near_iff ..).1 hl)))
      exact Finset.image_injective xy_inj (he.trans hs.symm)

theorem card_board {n s} (hf : fits n s = true) (hd : s.Nodup) :
    (board n s).card = s.length := by
  have he := congrArg Finset.card (board_image hf)
  simpa [Finset.card_image_of_injective _ xy_inj,List.toFinset_card_of_nodup hd] using he

theorem atomOK_iff {n} (hn : 2 ≤ n) (s : Shape) (hf : fits n s = true) (hd : s.Nodup) :
    A146126Cert.AtomOK (board n s) ↔ weakConn s = true ∧ s.length ≤ 5 ∧ goodB n s = true := by
  simp only [A146126Cert.AtomOK,conn_iff s hf,card_board hf hd,good_iff hn s]

theorem weight_eq {n} (s : Shape) (hf : fits n s = true) (hd : s.Nodup) (j : Fin 3 × Fin 3) :
    A146126Cert.weight (board n s) j = wt n s j := by
  let pred (p : P) := decide ((j.1.val:ℤ) ≤ p.1 ∧ p.1 < ((j.1.val+(n-2):ℕ):ℤ) ∧
    (j.2.val:ℤ) ≤ p.2 ∧ p.2 < ((j.2.val+(n-2):ℕ):ℤ))
  have he : ((board n s ∩ SquareWindows.window n j.1 j.2).image xy) = (s.filter pred).toFinset := by
    ext x
    simp only [Finset.mem_image,Finset.mem_inter,mem_board,List.mem_toFinset,List.mem_filter]
    constructor
    · rintro ⟨p,⟨hp,hw⟩,rfl⟩
      exact ⟨hp,by simp [SquareWindows.window,xy,pred] at hw ⊢; omega⟩
    · rintro ⟨hp,hw⟩
      obtain ⟨p,rfl⟩ := inside_iff.mp (List.all_eq_true.mp hf x hp)
      exact ⟨_,⟨hp,by simp [SquareWindows.window,xy,pred] at hw ⊢; omega⟩,rfl⟩
  have := congrArg Finset.card he
  rw [Finset.card_image_of_injective _ xy_inj,List.toFinset_card_of_nodup (hd.filter _)] at this
  exact this
end A146126Shapes

open private SquareWindows.admissible SquareWindows.separated SquareWindows.cutConnected
  SquareWindows.Connected SquareWindows.goodNeighbours
  SquareWindows.window SquareWindows.linked from OMAReductions.R_oeis_a146126_R1

namespace A146126Cert
noncomputable section

abbrev Atom (n : ℕ) := {s : Finset (Point n) // AtomOK s}

instance atomFintype (n : ℕ) : Fintype (Atom n) := by
  classical
  unfold Atom
  infer_instance

instance atomDecidableEq (n : ℕ) : DecidableEq (Atom n) := Classical.decEq _

def atomWeight {n : ℕ} (a : Atom n) : (Fin 3 × Fin 3) → ℕ := weight a.val
def atomConflict {n : ℕ} (a b : Atom n) : Prop := conflict a.val b.val
def target : (Fin 3 × Fin 3) → ℕ := fun _ => 5

theorem atomConflict_symm {n : ℕ} : Symmetric (@atomConflict n) := by
  intro a b h
  exact conflict_symm h

theorem atomTripleFree {n : ℕ} (hn : 13 ≤ n) :
    WeightedIndependent.TripleFree (@atomWeight n) atomConflict target := by
  intro a b c hab hbc
  exact triple_conflict_not_small hn a.property b.property c.property hab hbc

def eraseFamily {n : ℕ} (G : Finset (Atom n)) : Finset (Finset (Point n)) :=
  G.image Subtype.val

def liftFamily {n : ℕ} (F : Finset (Finset (Point n)))
    (hF : ∀ s ∈ F, AtomOK s) : Finset (Atom n) :=
  F.attach.image fun x => ⟨x.val,hF x.val x.property⟩

theorem mem_liftFamily {n : ℕ} (F : Finset (Finset (Point n)))
    (hF : ∀ s ∈ F, AtomOK s) (a : Atom n) :
    a ∈ liftFamily F hF ↔ a.val ∈ F := by
  classical
  constructor
  · intro ha
    obtain ⟨x,hx,heq⟩ := Finset.mem_image.mp ha
    exact heq ▸ x.property
  · intro ha
    exact Finset.mem_image.mpr ⟨⟨a.val,ha⟩,Finset.mem_attach _ _,Subtype.ext rfl⟩

theorem mem_eraseFamily {n : ℕ} (G : Finset (Atom n)) (s : Finset (Point n)) :
    s ∈ eraseFamily G ↔ ∃ a ∈ G, a.val = s := by
  simp only [eraseFamily,Finset.mem_image]

theorem erase_liftFamily {n : ℕ} (F : Finset (Finset (Point n)))
    (hF : ∀ s ∈ F, AtomOK s) : eraseFamily (liftFamily F hF) = F := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨a,ha,rfl⟩ := (mem_eraseFamily _ _).mp hs
    exact (mem_liftFamily F hF a).mp ha
  · intro hs
    exact (mem_eraseFamily _ _).mpr ⟨⟨s,hF s hs⟩,
      (mem_liftFamily F hF _).mpr hs,rfl⟩

theorem atomOK_eraseFamily {n : ℕ} (G : Finset (Atom n)) :
    ∀ s ∈ eraseFamily G, AtomOK s := by
  intro s hs
  obtain ⟨a,ha,rfl⟩ := (mem_eraseFamily _ _).mp hs
  exact a.property

theorem lift_eraseFamily {n : ℕ} (G : Finset (Atom n))
    (hF : ∀ s ∈ eraseFamily G, AtomOK s) : liftFamily (eraseFamily G) hF = G := by
  classical
  ext a
  rw [mem_liftFamily]
  constructor
  · intro ha
    obtain ⟨b,hb,heq⟩ := (mem_eraseFamily _ _).mp ha
    exact Subtype.ext heq ▸ hb
  · intro ha
    exact (mem_eraseFamily _ _).mpr ⟨a,ha,rfl⟩

theorem independent_iff_separated {n : ℕ} (G : Finset (Atom n)) :
    WeightedIndependent.Independent atomConflict G ↔ SquareWindows.separated (eraseFamily G) := by
  constructor
  · intro h a ha b hb p hp q hq hl
    obtain ⟨a',ha',rfl⟩ := (mem_eraseFamily _ _).mp ha
    obtain ⟨b',hb',rfl⟩ := (mem_eraseFamily _ _).mp hb
    by_cases heq : a' = b'
    · exact congrArg Subtype.val heq
    · exact (h a' ha' b' hb' heq ⟨p,hp,q,hq,hl⟩).elim
  · intro h a ha b hb hab hconf
    obtain ⟨p,hp,q,hq,hl⟩ := hconf
    apply hab
    apply Subtype.ext
    exact h a.val ((mem_eraseFamily _ _).mpr ⟨a,ha,rfl⟩)
      b.val ((mem_eraseFamily _ _).mpr ⟨b,hb,rfl⟩) p hp q hq hl

theorem mass_eraseFamily {n : ℕ} (G : Finset (Atom n)) (j : Fin 3 × Fin 3) :
    WeightedIndependent.mass atomWeight G j = ∑ s ∈ eraseFamily G, weight s j := by
  classical
  rw [eraseFamily,Finset.sum_image]
  · rfl
  · intro a ha b hb heq
    exact Subtype.ext heq

theorem admissible_eraseFamily {n : ℕ} (G : Finset (Atom n)) :
    SquareWindows.admissible (eraseFamily G) ↔
      WeightedIndependent.Independent atomConflict G ∧
      WeightedIndependent.mass atomWeight G = target := by
  constructor
  · intro h
    refine ⟨(independent_iff_separated G).mpr h.2.1,?_⟩
    funext j
    rw [mass_eraseFamily]
    exact h.2.2 j.1.val (by omega) j.2.val (by omega)
  · rintro ⟨hI,hM⟩
    refine ⟨?_,(independent_iff_separated G).mp hI,?_⟩
    · intro s hs
      have h := atomOK_eraseFamily G s hs
      exact ⟨SquareWindows.connected_iff_cut.mp h.1,h.2⟩
    · intro r hr c hc
      have hj := congrFun hM (⟨r,by omega⟩,⟨c,by omega⟩)
      rw [mass_eraseFamily] at hj
      exact hj

def sourceFamilyEquiv {n : ℕ} :
    {F : Finset (Finset (Point n)) // SquareWindows.admissible F} ≃
      WeightedIndependent.Family (@atomWeight n) atomConflict target where
  toFun F :=
    let hF : ∀ s ∈ F.val, AtomOK s := fun s hs =>
      ⟨SquareWindows.connected_iff_cut.mpr (F.property.1 s hs).1,
        (F.property.1 s hs).2⟩
    ⟨liftFamily F.val hF,(admissible_eraseFamily _).mp
      (by rw [erase_liftFamily]; exact F.property)⟩
  invFun G := ⟨eraseFamily G.val,(admissible_eraseFamily _).mpr G.property⟩
  left_inv F := by
    apply Subtype.ext
    dsimp only
    apply erase_liftFamily
  right_inv G := by
    apply Subtype.ext
    dsimp only
    apply lift_eraseFamily

theorem source_count_eq_A {n : ℕ} (hn : 13 ≤ n) :
    OMA.S_oeis_a146126.a n = WeightedIndependent.A (@atomWeight n) atomConflict target := by
  rw [SquareWindows.source_admissible_count hn]
  exact (Nat.card_congr sourceFamilyEquiv).trans Nat.card_eq_fintype_card

end
end A146126Cert

open private SquareWindows.Connected SquareWindows.connected_in_closed
  SquareWindows.connected_nonempty SquareWindows.goodNeighbours SquareWindows.linked
  SquareWindows.linked_sym from OMAReductions.R_oeis_a146126_R1

namespace A146126Cert
noncomputable section
open A146126Shapes

theorem connected_union {n : ℕ} {a b : Finset (Point n)}
    (ha : SquareWindows.Connected a) (hb : SquareWindows.Connected b)
    (hab : conflict a b) : SquareWindows.Connected (a ∪ b) := by
  classical
  apply SquareWindows.connected_iff_cut.mpr
  refine ⟨(SquareWindows.connected_nonempty ha).mono Finset.subset_union_left,?_⟩
  intro d hd hsub hclosed
  have absorbA (p : Point n) (hp : p ∈ a) (hpd : p ∈ d) : a ⊆ d :=
    SquareWindows.connected_in_closed ha Finset.subset_union_left hclosed p hp hpd
  have absorbB (p : Point n) (hp : p ∈ b) (hpd : p ∈ d) : b ⊆ d :=
    SquareWindows.connected_in_closed hb Finset.subset_union_right hclosed p hp hpd
  obtain ⟨q,hqa,r,hbr,hl⟩ := hab
  obtain ⟨p,hpd⟩ := hd
  rcases Finset.mem_union.mp (hsub hpd) with hpa | hpb
  · have haD := absorbA p hpa hpd
    have hrD := hclosed q (haD hqa) r (Finset.mem_union_right _ hbr) hl
    have hbD := absorbB r hbr hrD
    exact Finset.Subset.antisymm hsub (Finset.union_subset haD hbD)
  · have hbD := absorbB p hpb hpd
    have hqD := hclosed r (hbD hbr) q (Finset.mem_union_left _ hqa)
      (SquareWindows.linked_sym hl)
    have haD := absorbA q hqa hqD
    exact Finset.Subset.antisymm hsub (Finset.union_subset haD hbD)

theorem clean_of_occupied_good {n : ℕ} {s : Shape} {F : Board n}
    (h : Represents s F)
    (hg : ∀ p ∈ F, ∃ q ∈ F, OMA.S_oeis_a146126.Adj p q) : clean s = true := by
  obtain ⟨v,hv⟩ := h
  apply List.all_eq_true.mpr
  intro x hx
  have hx' : x+v ∈ F.image xy := by
    rw [←hv]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
  obtain ⟨p,hp,eqp⟩ := Finset.mem_image.mp hx'
  obtain ⟨q,hq,ha⟩ := hg p hp
  have hy' := Finset.mem_image_of_mem xy hq
  rw [←hv] at hy'
  obtain ⟨y,hy,eqy⟩ := List.mem_map.mp (List.mem_toFinset.mp hy')
  apply List.any_eq_true.mpr
  refine ⟨y,hy,?_⟩
  have hz := adj_mem ha
  rw [eqp,←eqy] at hz
  simpa [adjacent] using hz

theorem occupied_templates_complete {n : ℕ} {F : Board n}
    (h : SquareWindows.Connected F) (hc : F.card ≤ 5)
    (hg : ∀ p ∈ F, ∃ q ∈ F, OMA.S_oeis_a146126.Adj p q) :
    ∃ s ∈ templates, Represents s F := by
  obtain ⟨s,hs,hr⟩ := covered h
  exact ⟨s,List.mem_flatMap.mpr ⟨F.card,List.mem_range.mpr (by omega),
    List.mem_filter.mpr ⟨hs,clean_of_occupied_good hr hg⟩⟩,hr⟩

abbrev PairAtom (n : ℕ) :=
  {p : Atom n × Atom n // atomConflict p.1 p.2 ∧ p.1.val.card+p.2.val.card ≤ 5}

instance pairAtomFintype (n : ℕ) : Fintype (PairAtom n) := by
  classical
  unfold PairAtom
  infer_instance

theorem atom_represents {n : ℕ} (a : Atom n) :
    ∃ s ∈ templates, Represents s a.val :=
  templates_complete a.property.1 a.property.2.1 a.property.2.2

theorem pair_union_represents {n : ℕ} (ab : PairAtom n) :
    ∃ s ∈ templates, Represents s (ab.val.1.val ∪ ab.val.2.val) := by
  let a := ab.val.1
  let b := ab.val.2
  apply occupied_templates_complete
    (connected_union a.property.1 b.property.1 ab.property.1)
  · exact (Finset.card_union_le _ _).trans ab.property.2
  · intro p hp
    rcases Finset.mem_union.mp hp with hpa | hpb
    · obtain ⟨q,hq,he⟩ := a.property.2.2 p
      exact ⟨q,Finset.mem_union_left _ (he.mpr hpa),hq⟩
    · obtain ⟨q,hq,he⟩ := b.property.2.2 p
      exact ⟨q,Finset.mem_union_right _ (he.mpr hpb),hq⟩

theorem xy_injective {n : ℕ} : Function.Injective (@xy n) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp [xy,Prod.mk.injEq,Fin.ext_iff] at h ⊢
  exact h

def restrictShape {n : ℕ} (s : Shape) (v : P) (A : Board n) : Shape :=
  s.filter fun p => decide (p+v ∈ A.image xy)

theorem restrictShape_sublist {n : ℕ} (s : Shape) (v : P) (A : Board n) :
    List.Sublist (restrictShape s v A) s := List.filter_sublist

theorem layout_restrictShape {n : ℕ} {s : Shape} {v : P} {F A : Board n}
    (h : layout s v = F.image xy) (hA : A ⊆ F) :
    layout (restrictShape s v A) v = A.image xy := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  · intro hz
    have hzF : z ∈ F.image xy := (Finset.image_mono xy hA) hz
    rw [←h] at hzF
    obtain ⟨p,hp,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hzF)
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    exact ⟨p,List.mem_filter.mpr ⟨hp,by simpa [heq] using hz⟩,heq⟩

theorem layout_card (s : Shape) (v : P) : (layout s v).card = s.toFinset.card := by
  classical
  have heq : layout s v = s.toFinset.image (·+v) := by
    ext p
    constructor
    · intro hp
      obtain ⟨x,hx,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
      exact Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,heq⟩
    · intro hp
      obtain ⟨x,hx,heq⟩ := Finset.mem_image.mp hp
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,List.mem_toFinset.mp hx,heq⟩)
  rw [heq,Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)]

theorem mem_layout_add (s : Shape) (v p : P) : p+v ∈ layout s v ↔ p ∈ s := by
  constructor
  · intro h
    obtain ⟨q,hq,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    have he : q = p := add_right_cancel heq
    exact he ▸ hq
  · intro h
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,h,rfl⟩)

theorem filter_mem_sublist {s a : Shape} (hd : s.Nodup) (ha : List.Sublist a s) :
    s.filter (fun p => decide (p ∈ a)) = a := by
  let pred := fun p : P => decide (p ∈ a)
  have hself : a.filter pred = a := List.filter_eq_self.mpr (by
    intro p hp
    simpa [pred] using hp)
  have hsub := ha.filter pred
  rw [hself] at hsub
  have hset : (s.filter pred).toFinset = a.toFinset := by
    ext p
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,pred]
    exact ⟨fun h => h.2,fun h => ⟨ha.subset h,h⟩⟩
  have hlen : a.length = (s.filter pred).length := by
    rw [←List.toFinset_card_of_nodup (hd.sublist ha),
      ←List.toFinset_card_of_nodup (hd.filter pred),hset]
  exact (hsub.eq_of_length hlen).symm

theorem layout_sublist_inj {s a b : Shape} (hd : s.Nodup)
    (ha : List.Sublist a s) (hb : List.Sublist b s) (v : P)
    (heq : layout a v = layout b v) : a = b := by
  have hmem : ∀ p, p ∈ a ↔ p ∈ b := by
    intro p
    rw [←mem_layout_add a v p,←mem_layout_add b v p,heq]
  rw [←filter_mem_sublist hd ha,←filter_mem_sublist hd hb]
  apply List.filter_congr
  intro p hp
  simp only [hmem]

theorem restrictShape_length {n : ℕ} {s : Shape} {v : P} {F A : Board n}
    (h : layout s v = F.image xy) (hA : A ⊆ F) (hd : s.Nodup) :
    (restrictShape s v A).length = A.card := by
  have heq := congrArg Finset.card (layout_restrictShape h hA)
  have hd' : (restrictShape s v A).Nodup := hd.filter _
  rw [layout_card,List.toFinset_card_of_nodup hd',
    Finset.card_image_of_injective _ xy_injective] at heq
  exact heq

theorem restrictShape_cover {n : ℕ} {s : Shape} {v : P} {A B : Board n}
    (h : layout s v = (A ∪ B).image xy) :
    ∀ p ∈ s, p ∈ restrictShape s v A ∨ p ∈ restrictShape s v B := by
  classical
  intro p hp
  have hmem : p+v ∈ layout s v :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)
  rw [h,Finset.image_union] at hmem
  rcases Finset.mem_union.mp hmem with ha | hb
  · exact Or.inl (List.mem_filter.mpr ⟨hp,by simpa using ha⟩)
  · exact Or.inr (List.mem_filter.mpr ⟨hp,by simpa using hb⟩)

def origins (n : ℕ) : List P :=
  (List.range n).flatMap fun (r : ℕ) => (List.range n).map fun (c : ℕ) => ((r : ℤ),(c : ℤ))

theorem origins_nodup (n : ℕ) : (origins n).Nodup := by
  have hcast : Function.Injective (fun p : ℕ × ℕ => ((p.1 : ℤ),(p.2 : ℤ))) := by
    intro a b h
    apply Prod.ext
    · exact Int.ofNat_inj.mp (congrArg Prod.fst h)
    · exact Int.ofNat_inj.mp (congrArg Prod.snd h)
  have h := ((List.nodup_range (n:=n)).product (List.nodup_range (n:=n))).map hcast
  change (((List.range n).product (List.range n)).map (fun p : ℕ × ℕ => ((p.1 : ℤ),(p.2 : ℤ)))).Nodup at h
  simpa [origins,List.product,List.map_flatMap,List.map_map,Function.comp_def] using h

def decorations (s : Shape) : List (Shape × Shape) :=
  s.sublists.flatMap fun a => s.sublists.filterMap fun b =>
    if a.length+b.length ≤ 5 ∧ ∀ p ∈ s, p ∈ a ∨ p ∈ b then some (a,b) else none

theorem mem_decorations (s : Shape) (ab : Shape × Shape) :
    ab ∈ decorations s ↔ List.Sublist ab.1 s ∧ List.Sublist ab.2 s ∧
      ab.1.length+ab.2.length ≤ 5 ∧ ∀ p ∈ s, p ∈ ab.1 ∨ p ∈ ab.2 := by
  simp only [decorations,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨a,ha,b,hb,heq⟩
    split_ifs at heq with h
    · cases Option.some.inj heq
      exact ⟨List.mem_sublists.mp ha,List.mem_sublists.mp hb,h⟩
  · rintro ⟨ha,hb,h⟩
    exact ⟨ab.1,List.mem_sublists.mpr ha,ab.2,List.mem_sublists.mpr hb,if_pos h⟩

theorem layout_decoration {s : Shape} {ab : Shape × Shape} (h : ab ∈ decorations s)
    (v : P) : layout s v = layout ab.1 v ∪ layout ab.2 v := by
  have hd := (mem_decorations s ab).mp h
  ext z
  constructor
  · intro hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    rcases hd.2.2.2 p hp with ha | hb
    · exact Finset.mem_union_left _ ((mem_layout_add _ _ _).mpr ha)
    · exact Finset.mem_union_right _ ((mem_layout_add _ _ _).mpr hb)
  · intro hz
    rcases Finset.mem_union.mp hz with ha | hb
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact (mem_layout_add _ _ _).mpr (hd.1.subset hp)
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      exact (mem_layout_add _ _ _).mpr (hd.2.1.subset hp)

theorem pair_restrict_mem_decorations {n : ℕ} {s : Shape} {v : P} {A B : Board n}
    (h : layout s v = (A ∪ B).image xy) (hd : s.Nodup)
    (hcard : A.card+B.card ≤ 5) :
    (restrictShape s v A,restrictShape s v B) ∈ decorations s := by
  classical
  have ha := restrictShape_length h Finset.subset_union_left hd
  have hb := restrictShape_length h Finset.subset_union_right hd
  apply List.mem_flatMap.mpr
  refine ⟨restrictShape s v A,List.mem_sublists.mpr (restrictShape_sublist s v A),?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨restrictShape s v B,List.mem_sublists.mpr (restrictShape_sublist s v B),?_⟩
  have hvalid : (restrictShape s v A).length+(restrictShape s v B).length ≤ 5 ∧
      ∀ p ∈ s, p ∈ restrictShape s v A ∨ p ∈ restrictShape s v B := by
    exact ⟨by omega,restrictShape_cover h⟩
  exact if_pos hvalid

def singleEvents (C : List Shape) (n : ℕ) (ok : Shape → Bool) : List Shape :=
  C.flatMap fun s => (origins n).filterMap fun v =>
    let a := shift s v
    if ok a then some a else none

def pairEvents (C : List Shape) (n : ℕ) (ok : Shape → Bool) (conf : Shape → Shape → Bool) :
    List (Shape × Shape) :=
  C.flatMap fun s => (decorations s).flatMap fun ab =>
    (origins n).filterMap fun v =>
      let a := shift ab.1 v
      let b := shift ab.2 v
      if ok a && ok b && conf a b then some (a,b) else none

theorem filterMap_if_eq {α β : Type*} (L : List α) (f : α → β) (ok : β → Bool) :
    L.filterMap (fun x => if ok (f x) then some (f x) else none) = (L.map f).filter ok := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h : ok (f a) = true <;> simp [h,ih]

theorem singleEvents_eq (C : List Shape) (n : ℕ) (ok : Shape → Bool) :
    singleEvents C n ok =
      ((C.product (origins n)).map fun p => shift p.1 p.2).filter ok := by
  simp [singleEvents,List.product,List.map_flatMap,List.filter_flatMap,
    List.map_map,Function.comp_def,filterMap_if_eq]

theorem singleEvents_nodup (C : List Shape) (n : ℕ) (ok : Shape → Bool)
    (hd : C.Nodup)
    (hinj : ∀ s ∈ C, ∀ t ∈ C, ∀ v w,
      layout s v = layout t w → s = t ∧ v = w) :
    (singleEvents C n ok).Nodup := by
  rw [singleEvents_eq]
  apply List.Nodup.filter
  apply List.Nodup.map_on
  · intro p hp q hq heq
    have hpC := (List.mem_product.mp hp).1
    have hqC := (List.mem_product.mp hq).1
    have hl : layout p.1 p.2 = layout q.1 q.2 := congrArg List.toFinset heq
    obtain ⟨hs,hv⟩ := hinj p.1 hpC q.1 hqC p.2 q.2 hl
    exact Prod.ext hs hv
  · exact hd.product (origins_nodup n)

theorem decorations_eq (s : Shape) : decorations s =
    (s.sublists.product s.sublists).filter (fun ab =>
      decide (ab.1.length+ab.2.length ≤ 5 ∧ ∀ p ∈ s, p ∈ ab.1 ∨ p ∈ ab.2)) := by
  unfold decorations List.product
  rw [List.filter_flatMap]
  congr 1
  funext a
  simpa only [decide_eq_true_eq] using filterMap_if_eq s.sublists (fun b => (a,b))
    (fun ab => decide (ab.1.length+ab.2.length ≤ 5 ∧ ∀ p ∈ s, p ∈ ab.1 ∨ p ∈ ab.2))

theorem decorations_nodup {s : Shape} (hd : s.Nodup) : (decorations s).Nodup := by
  rw [decorations_eq]
  exact (hd.sublists.product hd.sublists).filter _

def rawPairs (C : List Shape) (n : ℕ) : List (Shape × ((Shape × Shape) × P)) :=
  C.flatMap fun s => ((decorations s).product (origins n)).map fun d => (s,d)

def pairOutput (p : Shape × ((Shape × Shape) × P)) : Shape × Shape :=
  (shift p.2.1.1 p.2.2,shift p.2.1.2 p.2.2)

theorem rawPairs_nodup (C : List Shape) (n : ℕ) (hd : C.Nodup)
    (hentry : ∀ s ∈ C, s.Nodup) : (rawPairs C n).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro s hs
    exact ((decorations_nodup (hentry s hs)).product (origins_nodup n)).map
      (fun _ _ h => congrArg Prod.snd h)
  · exact hd.imp (fun {s t} hne p hp hq => by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
      obtain ⟨b,hb,heq⟩ := List.mem_map.mp hq
      exact hne (congrArg Prod.fst heq).symm)

theorem pairEvents_eq (C : List Shape) (n : ℕ) (ok : Shape → Bool)
    (conf : Shape → Shape → Bool) :
    pairEvents C n ok conf = ((rawPairs C n).map pairOutput).filter
      (fun ab => ok ab.1 && ok ab.2 && conf ab.1 ab.2) := by
  simp only [pairEvents,rawPairs,pairOutput,List.product,List.map_flatMap,List.filter_flatMap,
    List.map_map,Function.comp_def]
  apply congrArg (fun g => C.flatMap g)
  funext s
  apply congrArg (fun g => (decorations s).flatMap g)
  funext ab
  exact filterMap_if_eq (origins n) (fun v => (shift ab.1 v,shift ab.2 v))
    (fun d => ok d.1 && ok d.2 && conf d.1 d.2)

theorem pairOutput_inj (C : List Shape) (n : ℕ)
    (hentry : ∀ s ∈ C, s.Nodup)
    (hcanon : ∀ s ∈ C, ∀ t ∈ C, ∀ v w,
      layout s v = layout t w → s = t ∧ v = w) :
    ∀ p ∈ rawPairs C n, ∀ q ∈ rawPairs C n,
      pairOutput p = pairOutput q → p = q := by
  intro p hp q hq heq
  obtain ⟨s,hs,hz⟩ := List.mem_flatMap.mp hp
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hz
  obtain ⟨t,ht,hz⟩ := List.mem_flatMap.mp hq
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
  have hd' := List.mem_product.mp hd
  have he' := List.mem_product.mp he
  have ha : layout d.1.1 d.2 = layout e.1.1 e.2 :=
    congrArg (fun a : Shape × Shape => a.1.toFinset) heq
  have hb : layout d.1.2 d.2 = layout e.1.2 e.2 :=
    congrArg (fun a : Shape × Shape => a.2.toFinset) heq
  have hl : layout s d.2 = layout t e.2 := by
    rw [layout_decoration hd'.1,layout_decoration he'.1,ha,hb]
  obtain ⟨rfl,hv⟩ := hcanon s hs t ht d.2 e.2 hl
  have hdm := (mem_decorations s d.1).mp hd'.1
  have hem := (mem_decorations s e.1).mp he'.1
  have hda : d.1.1 = e.1.1 := by
    apply layout_sublist_inj (hentry s hs) hdm.1 hem.1 d.2
    simpa only [hv] using ha
  have hdb : d.1.2 = e.1.2 := by
    apply layout_sublist_inj (hentry s hs) hdm.2.1 hem.2.1 d.2
    simpa only [hv] using hb
  exact Prod.ext rfl (Prod.ext (Prod.ext hda hdb) hv)

theorem pairEvents_nodup (C : List Shape) (n : ℕ) (ok : Shape → Bool)
    (conf : Shape → Shape → Bool) (hd : C.Nodup)
    (hentry : ∀ s ∈ C, s.Nodup)
    (hcanon : ∀ s ∈ C, ∀ t ∈ C, ∀ v w,
      layout s v = layout t w → s = t ∧ v = w) :
    (pairEvents C n ok conf).Nodup := by
  rw [pairEvents_eq]
  exact ((rawPairs_nodup C n hd hentry).map_on (pairOutput_inj C n hentry hcanon)).filter _

theorem mem_singleEvents (C : List Shape) (n : ℕ) (ok : Shape → Bool) (a : Shape) :
    a ∈ singleEvents C n ok ↔
      ∃ s ∈ C, ∃ v ∈ origins n, ok (shift s v) = true ∧ shift s v = a := by
  simp only [singleEvents,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨s,hs,v,hv,heq⟩
    split_ifs at heq with h
    · exact ⟨s,hs,v,hv,h,Option.some.inj heq⟩
  · rintro ⟨s,hs,v,hv,h,rfl⟩
    exact ⟨s,hs,v,hv,by simp [h]⟩

theorem mem_pairEvents (C : List Shape) (n : ℕ) (ok : Shape → Bool)
    (conf : Shape → Shape → Bool) (ab : Shape × Shape) :
    ab ∈ pairEvents C n ok conf ↔
      ∃ s ∈ C, ∃ d ∈ decorations s, ∃ v ∈ origins n,
        (ok (shift d.1 v) && ok (shift d.2 v) && conf (shift d.1 v) (shift d.2 v)) = true ∧
          (shift d.1 v,shift d.2 v) = ab := by
  simp only [pairEvents,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨s,hs,d,hd,v,hv,heq⟩
    split_ifs at heq with h
    · exact ⟨s,hs,d,hd,v,hv,h,Option.some.inj heq⟩
  · rintro ⟨s,hs,d,hd,v,hv,h,rfl⟩
    exact ⟨s,hs,d,hd,v,hv,by simp [h]⟩

/-- A generic finite placement parametrization. Completeness and uniqueness are
the only obligations needed to replace the intrinsic atom sum. -/
def placementEquiv {n : ℕ} {I : Type*} (decode : I → Atom n)
    (hinj : Function.Injective decode) (hcomplete : Function.Surjective decode) :
    I ≃ Atom n := Equiv.ofBijective decode ⟨hinj,hcomplete⟩

theorem atom_sum_placements {n : ℕ} {I : Type*} [Fintype I]
    {M : Type*} [AddCommMonoid M] (decode : I → Atom n)
    (hinj : Function.Injective decode) (hcomplete : Function.Surjective decode)
    (f : Atom n → M) :
    ∑ a, f a = ∑ i, f (decode i) := by
  exact (Equiv.sum_comp (placementEquiv decode hinj hcomplete) f).symm

theorem pair_sum_placements {n : ℕ} {I : Type*} [Fintype I]
    {M : Type*} [AddCommMonoid M] (decode : I → PairAtom n)
    (hinj : Function.Injective decode) (hcomplete : Function.Surjective decode)
    (f : PairAtom n → M) :
    ∑ ab, f ab = ∑ i, f (decode i) := by
  classical
  exact (Equiv.sum_comp (Equiv.ofBijective decode ⟨hinj,hcomplete⟩) f).symm

theorem atom_sum_list {n : ℕ} {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (L : List α) (hd : L.Nodup) (decode : α → Finset (Point n))
    (hsound : ∀ x ∈ L, AtomOK (decode x))
    (hinj : ∀ x ∈ L, ∀ y ∈ L, decode x = decode y → x = y)
    (hcomplete : ∀ a : Atom n, ∃ x ∈ L, decode x = a.val)
    (f : Finset (Point n) → M) :
    (∑ a : Atom n, f a.val) = (L.map fun x => f (decode x)).sum := by
  classical
  let d : ↥L.toFinset → Atom n := fun x =>
    ⟨decode x.val,hsound x.val (List.mem_toFinset.mp x.property)⟩
  have hdi : Function.Injective d := by
    intro x y h
    apply Subtype.ext
    exact hinj x.val (List.mem_toFinset.mp x.property)
      y.val (List.mem_toFinset.mp y.property) (congrArg Subtype.val h)
  have hds : Function.Surjective d := by
    intro a
    obtain ⟨x,hx,heq⟩ := hcomplete a
    exact ⟨⟨x,List.mem_toFinset.mpr hx⟩,Subtype.ext heq⟩
  calc
    (∑ a : Atom n, f a.val) = ∑ i : ↥L.toFinset, f (decode i.val) :=
      atom_sum_placements d hdi hds (fun a => f a.val)
    _ = ∑ x ∈ L.toFinset, f (decode x) :=
      Finset.sum_coe_sort L.toFinset (fun x => f (decode x))
    _ = (L.map fun x => f (decode x)).sum := List.sum_toFinset _ hd

theorem pair_sum_list {n : ℕ} {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (L : List α) (hd : L.Nodup) (decode : α → Finset (Point n) × Finset (Point n))
    (hsound : ∀ x ∈ L, AtomOK (decode x).1 ∧ AtomOK (decode x).2 ∧
      conflict (decode x).1 (decode x).2 ∧ (decode x).1.card+(decode x).2.card ≤ 5)
    (hinj : ∀ x ∈ L, ∀ y ∈ L, decode x = decode y → x = y)
    (hcomplete : ∀ ab : PairAtom n, ∃ x ∈ L,
      decode x = (ab.val.1.val,ab.val.2.val))
    (f : Finset (Point n) × Finset (Point n) → M) :
    (∑ ab : PairAtom n, f (ab.val.1.val,ab.val.2.val)) =
      (L.map fun x => f (decode x)).sum := by
  classical
  let d : ↥L.toFinset → PairAtom n := fun x =>
    let h := hsound x.val (List.mem_toFinset.mp x.property)
    ⟨(⟨(decode x.val).1,h.1⟩,⟨(decode x.val).2,h.2.1⟩),h.2.2⟩
  have hdi : Function.Injective d := by
    intro x y h
    apply Subtype.ext
    apply hinj x.val (List.mem_toFinset.mp x.property)
      y.val (List.mem_toFinset.mp y.property)
    exact congrArg (fun a : PairAtom n => (a.val.1.val,a.val.2.val)) h
  have hds : Function.Surjective d := by
    intro a
    obtain ⟨x,hx,heq⟩ := hcomplete a
    refine ⟨⟨x,List.mem_toFinset.mpr hx⟩,?_⟩
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  calc
    (∑ ab : PairAtom n, f (ab.val.1.val,ab.val.2.val)) =
        ∑ i : ↥L.toFinset, f (decode i.val) :=
      pair_sum_placements d hdi hds (fun ab => f (ab.val.1.val,ab.val.2.val))
    _ = ∑ x ∈ L.toFinset, f (decode x) :=
      Finset.sum_coe_sort L.toFinset (fun x => f (decode x))
    _ = (L.map fun x => f (decode x)).sum := List.sum_toFinset _ hd

end
end A146126Cert

namespace A146126Hist
open A146126Shapes A146126Cert

def atomB (n : ℕ) (s : Shape) : Bool :=
  clean s && fits n s && decide (s.length ≤ 5) && weakConn s && goodB n s

def coord (i : Fin 9) : Fin 3 × Fin 3 :=
  (⟨i.val / 3, by omega⟩, ⟨i.val % 3, by omega⟩)

def profile (n : ℕ) (s : Shape) (i : Fin 9) : ℕ := wt n s (coord i)

/-- Least-significant-first base-six encoding; i=3*r+c. -/
def code (p : Fin 9 → ℕ) : ℕ :=
  ((List.finRange 9).map p).foldr (fun d acc => d + 6*acc) 0

def singleEvent (n : ℕ) (s : Shape) : SignedHistogram.Event (Fin 9) :=
  (code (profile n s), fun i => profile n s i)

def pairEvent (n : ℕ) (ab : Shape × Shape) : SignedHistogram.Event (Fin 9) :=
  (code (fun i => profile n ab.1 i + profile n ab.2 i), fun i => -(profile n ab.1 i : ℤ))

def rawEvents (C : List Shape) (n : ℕ) : List (SignedHistogram.Event (Fin 9)) :=
  ((singleEvents C n (atomB n)).map (singleEvent n)) ++
  ((pairEvents C n (atomB n) confB).map (pairEvent n))

def histogram (C : List Shape) (n : ℕ) : List (SignedHistogram.Event (Fin 9)) :=
  SignedHistogram.normalize (rawEvents C n)

def extent (s : Shape) (axis : P → ℤ) : ℕ :=
  (s.map fun p => (axis p).toNat).foldl max 0

def axisClasses (n h : ℕ) : List (ℤ × ℕ) :=
  [(0,1),(1,1),(2,n-h-4),((n-h-2 : ℕ),1),((n-h-1 : ℕ),1)]

def originClasses (n : ℕ) (s : Shape) : List (P × ℕ) :=
  (axisClasses n (extent s Prod.fst)).flatMap fun rm =>
    (axisClasses n (extent s Prod.snd)).map fun cm => ((rm.1,cm.1),rm.2*cm.2)

def scale (m : ℕ) (e : SignedHistogram.Event (Fin 9)) :
    SignedHistogram.Event (Fin 9) := (e.1,fun i => (m : ℤ)*e.2 i)

def factoredSingles (C : List Shape) (n : ℕ) : List (SignedHistogram.Event (Fin 9)) :=
  C.flatMap fun s => (originClasses n s).filterMap fun vm =>
    let a := shift s vm.1
    if atomB n a then some (scale vm.2 (singleEvent n a)) else none

def factoredPairs (C : List Shape) (n : ℕ) : List (SignedHistogram.Event (Fin 9)) :=
  C.flatMap fun s => ((decorations s).filter fun ab => clean ab.1 && clean ab.2).flatMap fun ab =>
    (originClasses n s).filterMap fun vm =>
      let a := shift ab.1 vm.1
      let b := shift ab.2 vm.1
      if atomB n a && atomB n b && confB a b then
        some (scale vm.2 (pairEvent n (a,b))) else none

def factoredRaw (C : List Shape) (n : ℕ) : List (SignedHistogram.Event (Fin 9)) :=
  factoredSingles C n ++ factoredPairs C n

def factoredHistogram (C : List Shape) (n : ℕ) : List (SignedHistogram.Event (Fin 9)) :=
  SignedHistogram.normalize (factoredRaw C n)

theorem histogram_sound (C : List Shape) (n : ℕ) (i : Fin 9) (f : ℕ → ℤ) :
    SignedHistogram.eval (histogram C n) i f =
      SignedHistogram.eval (rawEvents C n) i f := by
  exact SignedHistogram.eval_normalize _ _ _

end A146126Hist

namespace ClusterNumeric
open Finset

def maskedSum (length mask : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ h ∈ Finset.range length, if mask.testBit h then f h else 0

lemma maskedSum_zero (length : ℕ) (f : ℕ → ℤ) : maskedSum length 0 f = 0 := by
  simp [maskedSum]

lemma maskedSum_remove {length mask h : ℕ} (f : ℕ → ℤ)
    (hh : h < length) (hb : mask.testBit h = true) :
    maskedSum length mask f = f h + maskedSum length (mask ^^^ 2 ^ h) f := by
  have hm : h ∈ Finset.range length := Finset.mem_range.mpr hh
  have hrest :
      (∑ j ∈ (Finset.range length).erase h, if mask.testBit j then f j else 0) =
      ∑ j ∈ (Finset.range length).erase h,
        if (mask ^^^ 2 ^ h).testBit j then f j else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hne : h ≠ j := by
      have := (Finset.mem_erase.mp hj).1
      exact Ne.symm this
    simp [Nat.testBit_xor, Nat.testBit_two_pow, hne]
  unfold maskedSum
  rw [← Finset.sum_erase_add _ _ hm, ← Finset.sum_erase_add _ _ hm]
  rw [hrest]
  simp [hb, Nat.testBit_xor, Nat.testBit_two_pow]
  ring

structure Catalog (α : Type) where
  size : ℕ
  get : ℕ → α

structure Entry where
  key : ℕ
  coeff : ℕ → ℕ → ℤ
  deriving Inhabited
def digit (q i : ℕ) : ℕ := q / 6^i % 6

def eligibleMask (bounds active : Array ℕ) (q pivot : ℕ) : ℕ :=
  (List.range 9).foldl (fun m i => m &&& bounds[i*6+digit q i]!) active[pivot]!


def boundsCheck (hist : Catalog Entry) (bounds : Array ℕ) : Bool :=
  (List.range 9).all fun i => (List.range 6).all fun d =>
    (List.range hist.size).all fun h =>
      bounds[i*6+d]!.testBit h == decide (digit (hist.get h).key i ≤ d)

def activeCheck (hist : Catalog Entry) (active : Array ℕ) : Bool :=
  (List.range 9).all fun i => (List.range hist.size).all fun h =>
    active[i]!.testBit h == ((List.range 6).any fun j => (hist.get h).coeff j i != 0)

lemma bounds_spec {hist : Catalog Entry} {bounds : Array ℕ}
    (hc : boundsCheck hist bounds = true) {i d h : ℕ}
    (hi : i < 9) (hd : d < 6) (hh : h < hist.size) :
    bounds[i*6+d]!.testBit h = decide (digit (hist.get h).key i ≤ d) := by
  have hx := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  have hy := List.all_eq_true.mp hx d (List.mem_range.mpr hd)
  have hz := List.all_eq_true.mp hy h (List.mem_range.mpr hh)
  simpa using hz

lemma active_spec {hist : Catalog Entry} {active : Array ℕ}
    (hc : activeCheck hist active = true) {i h : ℕ}
    (hi : i < 9) (hh : h < hist.size) :
    active[i]!.testBit h = true ↔ ∃ j < 6, (hist.get h).coeff j i ≠ 0 := by
  have hx := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  have hy := List.all_eq_true.mp hx h (List.mem_range.mpr hh)
  have heq : active[i]!.testBit h = ((List.range 6).any fun j => (hist.get h).coeff j i != 0) := by
    simpa using hy
  rw [heq]
  simp

lemma foldland_testBit (xs : List ℕ) (f : ℕ → ℕ) (mask h : ℕ) :
    (xs.foldl (fun m i => m &&& f i) mask).testBit h =
      (mask.testBit h && xs.all (fun i => (f i).testBit h)) := by
  induction xs generalizing mask with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, Nat.testBit_land, List.all_cons,
      Bool.and_assoc]

lemma eligibleMask_spec {hist : Catalog Entry} {bounds active : Array ℕ}
    (hb : boundsCheck hist bounds = true) (ha : activeCheck hist active = true)
    {q pivot h : ℕ} (hp : pivot < 9) (hh : h < hist.size) :
    (eligibleMask bounds active q pivot).testBit h = true ↔
      (∃ j < 6, (hist.get h).coeff j pivot ≠ 0) ∧
      ∀ i < 9, digit (hist.get h).key i ≤ digit q i := by
  unfold eligibleMask
  rw [foldland_testBit, Bool.and_eq_true, active_spec ha hp hh]
  constructor
  · rintro ⟨hac, hx⟩
    refine ⟨hac, ?_⟩
    intro i hi
    have ht := List.all_eq_true.mp hx i (List.mem_range.mpr hi)
    rw [bounds_spec hb hi (show digit q i < 6 from Nat.mod_lt _ (by decide)) hh] at ht
    exact of_decide_eq_true ht
  · rintro ⟨hac, hx⟩
    refine ⟨hac, ?_⟩
    apply List.all_eq_true.mpr
    intro i hi
    have hit := List.mem_range.mp hi
    rw [bounds_spec hb hit (show digit q i < 6 from Nat.mod_lt _ (by decide)) hh]
    exact decide_eq_true (hx i hit)

def semanticRHS (hist : Catalog Entry) (q pivot : ℕ) (actual : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ h ∈ Finset.range hist.size,
    if ∀ i < 9, digit (hist.get h).key i ≤ digit q i then
      (hist.get h).coeff j pivot * actual (q-(hist.get h).key) else 0

lemma masked_eq_semantic {hist : Catalog Entry} {bounds active : Array ℕ}
    (hb : boundsCheck hist bounds = true) (ha : activeCheck hist active = true)
    {q pivot j : ℕ} (hp : pivot < 9) (hj : j < 6) (actual : ℕ → ℤ) :
    maskedSum hist.size (eligibleMask bounds active q pivot)
      (fun h => (hist.get h).coeff j pivot * actual (q-(hist.get h).key)) =
      semanticRHS hist q pivot actual j := by
  apply Finset.sum_congr rfl
  intro h hh
  have hs := eligibleMask_spec (q := q) hb ha hp (Finset.mem_range.mp hh)
  by_cases hc : (hist.get h).coeff j pivot = 0
  · simp [hc]
  · have hn : ∃ t < 6, (hist.get h).coeff t pivot ≠ 0 := ⟨j, hj, hc⟩
    have he : (eligibleMask bounds active q pivot).testBit h = true ↔
      ∀ i < 9, digit (hist.get h).key i ≤ digit q i := by simpa [hn] using hs
    by_cases hle : ∀ i < 9, digit (hist.get h).key i ≤ digit q i
    · simp only [if_pos hle, if_pos (he.mpr hle)]
    · have hm : (eligibleMask bounds active q pivot).testBit h = false := by
        cases hm : (eligibleMask bounds active q pivot).testBit h
        · rfl
        · exact False.elim (hle (he.mp hm))
      simp [hle, hm]




end ClusterNumeric

open private SquareWindows.window from OMAReductions.R_oeis_a146126_R1

namespace A146126Cert
noncomputable section

theorem atom_positive_weight {n : ℕ} (hn : 13 ≤ n) (a : Atom n) :
    ∃ j, 0 < atomWeight a j := by
  have hcard := atom_card_two a.property
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < a.val.card by omega)
  let r := min 2 p.1.val
  let c := min 2 p.2.val
  have hr : r ≤ 2 := Nat.min_le_left _ _
  have hc : c ≤ 2 := Nat.min_le_left _ _
  let j : Fin 3 × Fin 3 := (⟨r,by omega⟩,⟨c,by omega⟩)
  refine ⟨j,Finset.card_pos.mpr ⟨p,Finset.mem_inter.mpr ⟨hp,?_⟩⟩⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  change r ≤ p.1.val ∧ p.1.val < r+(n-2) ∧
    c ≤ p.2.val ∧ p.2.val < c+(n-2)
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  dsimp [r,c]
  omega

def emptyFamily (n : ℕ) :
    WeightedIndependent.Family (@atomWeight n) atomConflict 0 :=
  ⟨∅,by
    constructor
    · intro a ha
      simp at ha
    · funext j
      simp [WeightedIndependent.mass]⟩

theorem zero_family_empty {n : ℕ} (hn : 13 ≤ n)
    (F : WeightedIndependent.Family (@atomWeight n) atomConflict 0) : F.val = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨j,hpos⟩ := atom_positive_weight hn a
  have hle := WeightedIndependent.mass_mem_le (@atomWeight n) ha j
  have hz := congrFun F.property.2 j
  change WeightedIndependent.mass atomWeight F.val j = 0 at hz
  rw [hz] at hle
  omega

theorem A_zero {n : ℕ} (hn : 13 ≤ n) :
    WeightedIndependent.A (@atomWeight n) atomConflict 0 = 1 := by
  let e : WeightedIndependent.Family (@atomWeight n) atomConflict 0 ≃ Unit := {
    toFun := fun _ => Unit.unit
    invFun := fun _ => emptyFamily n
    left_inv := fun F => by
      apply Subtype.ext
      exact (zero_family_empty hn F).symm
    right_inv := fun x => by cases x; rfl }
  exact (Fintype.card_congr e).trans (by simp)

end
end A146126Cert

open private SquareWindows.window from OMAReductions.R_oeis_a146126_R1
namespace A146126Hist
open A146126Cert ClusterNumeric WeightedIndependent

def idx (j : Fin 3 × Fin 3) : Fin 9 := ⟨3*j.1.val+j.2.val,by have := j.1.isLt; have := j.2.isLt; omega⟩
theorem coord_idx (j : Fin 3 × Fin 3) : coord (idx j) = j := (by decide : ∀ j, coord (idx j) = j) j
theorem idx_coord (i : Fin 9) : idx (coord i) = i := (by decide : ∀ i, idx (coord i) = i) i
def decodeQ (q : ℕ) (j : Fin 3 × Fin 3) := digit q (idx j).val
theorem decodeQ_le (q : ℕ) : decodeQ q ≤ target := by
  intro j; have := Nat.mod_lt (q / 6^(idx j).val) (by decide : 0 < 6); exact Nat.le_of_lt_succ this

def readDigits : List ℕ → ℕ → ℕ
  | [],k => k
  | a::t,k => a + 6*readDigits t k
theorem read_zero (p : Fin 9 → ℕ) : readDigits ((List.finRange 9).map p) 0 = code p := by
  rfl

theorem digit_cons_zero (a k : ℕ) (ha : a < 6) : digit (a+6*k) 0=a := by
  simp [digit,Nat.add_mod,Nat.mod_eq_of_lt ha]
theorem digit_cons_succ (a k i : ℕ) (ha : a < 6) : digit (a+6*k) (i+1) = digit k i := by
  have hd : (a+6*k)/6=k := by omega
  simp only [digit, Nat.pow_succ', ←Nat.div_div_eq_div_mul,hd]

theorem read_digit (xs : List ℕ) (k i : ℕ) (hi : i<xs.length)
    (hx : ∀ x ∈ xs, x<6) : digit (readDigits xs k) i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    have ha := hx a (by simp)
    cases i with
    | zero => exact digit_cons_zero a _ ha
    | succ i =>
      rw [readDigits,digit_cons_succ _ _ _ ha]
      exact ih _ (by simpa using hi) (fun x h => hx _ (List.mem_cons_of_mem _ h))

theorem code_digit (p : Fin 9 → ℕ) (hp : ∀ i, p i ≤ 5) (i : Fin 9) :
    digit (code p) i = p i := by
  rw [←read_zero]
  have hn (x : ℕ) (hx : x ∈ (List.finRange 9).map p) : x<6 := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx; exact Nat.lt_succ_of_le (hp z)
  simpa using read_digit ((List.finRange 9).map p) 0 i.val (by simp) hn

theorem read_add (xs : List ℕ) (k : ℕ) :
    readDigits xs k = readDigits xs 0 + 6^xs.length * k := by
  induction xs with
  | nil => simp [readDigits]
  | cons a xs ih =>
    simp only [readDigits,List.length_cons,ih,Nat.pow_succ]; ring

theorem reconstruct (q : ℕ) :
    readDigits ((List.finRange 9).map fun i => digit q i.val) (q/6^9) = q := by
  change digit q 0 + 6*(digit q 1+6*(digit q 2+6*(digit q 3+6*(digit q 4+
    6*(digit q 5+6*(digit q 6+6*(digit q 7+6*(digit q 8+6*(q/6^9))))))))) = q
  have step (i : ℕ) : digit q i + 6*(q/6^(i+1)) = q/6^i := by
    rw [digit,pow_succ,←Nat.div_div_eq_div_mul]
    exact Nat.mod_add_div _ _
  rw [step 8,step 7,step 6,step 5,step 4,step 3,step 2,step 1,step 0]
  simp

theorem code_add (p t : Fin 9 → ℕ) :
    code (fun i => p i+t i) = code p+code t := by
  change readDigits ((List.finRange 9).map (fun i => p i+t i)) 0 =
    readDigits ((List.finRange 9).map p) 0 + readDigits ((List.finRange 9).map t) 0
  let L := List.finRange 9
  suffices ∀ (l : List (Fin 9)), readDigits (l.map fun i => p i+t i) 0 =
      readDigits (l.map p) 0 + readDigits (l.map t) 0 from this L
  intro l; induction l with
  | nil => rfl
  | cons a l ih => simp [readDigits,ih]; ring

theorem sub_digit (q : ℕ) (p : Fin 9 → ℕ) (h : ∀ i, p i ≤ digit q i.val) (i : Fin 9) :
    digit (q - code p) i.val = digit q i.val - p i := by
  let d (i : Fin 9) := digit q i.val - p i
  have e : (fun i : Fin 9 => d i + p i) = fun i => digit q i.val := by
    funext i; exact Nat.sub_add_cancel (h i)
  have hr : code (fun i : Fin 9 => digit q i.val) + 6^9*(q/6^9) = q := by
    have hr := reconstruct q
    rw [read_add] at hr
    simpa only [List.length_map, List.length_finRange, read_zero] using hr
  have hecode : code d + code p = code (fun i : Fin 9 => digit q i.val) :=
    (code_add d p).symm.trans (congrArg code e)
  rw [←hecode] at hr
  have eqn : q-code p = readDigits ((List.finRange 9).map d) (q/6^9) := by
    have hd := read_add ((List.finRange 9).map d) (q/6^9)
    rw [read_zero] at hd
    simp only [List.length_map, List.length_finRange] at hd
    have heq : q = code d + 6^9*(q/6^9) + code p := hr.symm.trans (Nat.add_right_comm (code d) (code p) (6^9*(q/6^9)))
    exact (congrArg (fun t => t-code p) heq).trans ((Nat.add_sub_cancel (code d + 6^9*(q/6^9)) (code p)).trans hd.symm)
  rw [eqn]
  have hn (x : ℕ) (hx : x ∈ (List.finRange 9).map d) : x<6 := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact lt_of_le_of_lt (Nat.sub_le (digit q z.val) (p z))
      (Nat.mod_lt (q / 6^z.val) (by decide))
  have hread := read_digit ((List.finRange 9).map d) (q/6^9) i.val
    (by simp only [List.length_map, List.length_finRange]; exact i.isLt) hn
  have hget : ((List.finRange 9).map d)[i.val]'(by
      simp only [List.length_map, List.length_finRange]; exact i.isLt) = d i := by simp
  exact hread.trans hget

noncomputable def actual (q j : ℕ) : ℤ :=
  (A (@atomWeight (13+j)) atomConflict (decodeQ q) : ℤ)
noncomputable def kernel (q j k : ℕ) : ℤ :=
  if ∀ i : Fin 9, digit k i.val ≤ digit q i.val then actual (q-k) j else 0

theorem kernel_code (q j : ℕ) (p : Fin 9 → ℕ) (hp : ∀ i, p i ≤ 5) :
    kernel q j (code p) =
      if ∀ i : Fin 9, p i ≤ digit q i.val then
        (A (@atomWeight (13+j)) atomConflict (fun u => decodeQ q u - p (idx u)) : ℤ) else 0 := by
  classical
  simp only [kernel,code_digit _ hp]
  split <;> rename_i h
  · have heq : decodeQ (q-code p) = fun u => decodeQ q u - p (idx u) := by
      funext i; exact sub_digit q p h (idx i)
    simp only [actual, heq]
  · rfl

theorem base (j : ℕ) : actual 0 j = 1 := by
  have hz : decodeQ 0 = 0 := by funext x; simp [decodeQ,digit]
  unfold actual
  rw [hz,A146126Cert.A_zero (by omega : 13 ≤ 13+j)]
  rfl
end A146126Hist

namespace ClusterNumeric
def coeffColumn (i : ℕ) : ℕ :=
  let a : ℕ := (if i < 40 then (if i < 16 then (if i < 8 then 0x7efe9fc4f7f291fcf97f539fda37ee61fbf27f131fca67f401fd5a7edb9fbcd7f0b1fc8b7f3a9fd497e2a1f93e7e751fa6a7ec01fb967d1d1f6187de71f9007e911fb687dd01f7f07e281f9507e801fab07d441f5ec7db21f7a47e201f95c2d940e93b45f91424b5a1c18a53 else 0x7f6d1fde47f851fe447f9d1fea47f6f1fde97f859fe437f9c1fe9d7f641fdc07f7c1fe207f941fe807f5b1fda37f769fe117f921fe7f7f5d9fda87f769fe0c7f8f9fe707f4e9fd717f6a1fddf7f859fe4d7f3d1fd307f5b1fda87f791fe207f0b1fc7c7f331fd1c7f5b1fdbc) else (if i < 24 then 0x7fa91febf7fb69fef57fc41ff2b7fa11fea27fb01fede7fbf1ff1a7f9e9fe987fad9fed47fbc9ff107f991fe867faa1feca7fbb1ff0e7f8b1fe527f9e1fe9e7fb11feea7f7c1fe1c7f921fe747fa81fecc7f7e1fe207f921fe707fa61fec07f721fdf47f881fe4c7f9e1fea4 else (if i < 32 then 0x7fe31ff957fe79ffa77fec1ffb97fdf1ff877fe49ff9d7fea1ffb37fdc9ff7d7fe21ff937fe79ffa97fda1ff747fe01ff8c7fe61ffa47fc71ff2e7fd01ff527fd91ff767fc19ff1a7fcb9ff427fd59ff6a7fba1ff017fc69ff337fd31ff657fb21fee07fbe1ff107fca1ff40 else 0x7ff21ffcc7ff41ffd47ff61ffdc7ff65ffd97ff65ffd97ff65ffd97ff61ffd87ff61ffd87ff61ffd87fed9ffbc7ff09ffc87ff39ffd47fec1ffb67fef1ffc27ff21ffce7ff31ffcc7ff31ffcc7ff31ffcc7fe71ffa47feb1ffb47fef1ffc47fefdffbf7fefdffbf7fefdffbf))) else (if i < 64 then (if i < 48 then 0x7ffa1ffe87ffa1ffe87ffa1ffe87ff9dffe77ff9dffe77ff9dffe77ff61ffdb7ff79ffe17ff91ffe77ff59ffd97ff71ffdf7ff89ffe57ff91ffe47ff91ffe47ff91ffe47ff89ffe27ff89ffe27ff89ffe27ff39ffd27ff59ffda7ff79ffe27ff75ffdd7ff75ffdd7ff75ffdd else (if i < 56 then 0x7ffc9fff37ffd1fff57ffd9fff77ffd9fff67ffd9fff67ffd9fff67ffd1fff47ffd1fff47ffd1fff47ffc9fff27ffc9fff27ffc9fff27ffc5fff17ffc5fff17ffc5fff17ffc1fff07ffc1fff07ffc1fff07ffb9ffee7ffb9ffee7ffb9ffee7ffb1ffec7ffb1ffec7ffb1ffec else 0x7fffdffff7fffdffff7fffdffff7fff9fffe7fff9fffe7fff9fffe7fff5fffd7fff5fffd7fff5fffd7fff1fffc7fff1fffc7fff1fffc7ffedfffb7ffedfffb7ffedfffb7ffe9fffa7ffe9fffa7ffe9fffa7ffe1fff87ffe1fff87ffe1fff87ffddfff77ffddfff77ffddfff7)) else (if i < 72 then 0x8006a00188005a00148004a00108003a000d80032000b8002a000980032000b8002a00098002200078001200048001200048001200048000e00038000e00038000e00038000a00028000a00028000a0002800060001800060001800060001800020000800020000800020000 else (if i < 80 then 0x801e2006f8019a005d80152004b80142004a80112003e800e200328013a00488010a003c800da0030800d20030800b20028800920020800c2002c800a2002480082001c800aa00278009200218007a001b8009200218007a001b80062001580072001a800620016800520012 else 0x82f720a1a821f20702816b2047a80b6202708084201b8805a20120))))
  (a >>> (108*(i%8))) &&& 0xfffffffffffffffffffffffffff
def histWord (i : ℕ) : ℕ :=
  let a : ℕ := (if i < 648 then (if i < 312 then (if i < 144 then (if i < 72 then (if i < 24 then 0x810204081019306000016702040810202448900002b2040810204078f1e800055c0810204080f9f3f0000aa81020408101e3d7e00014702040810203e7f0000027204081020407aedd800047c0810204080e9cb600008981020408101ebc7800011102040810204993240002060408102040870e1000040408102040810e14100007981020408101e396c0000cb02040810203f7cf80001920408102040850e180002ec08102040811e3c700005681020408102142820000ab020408102042830000013a04081020407ef5d80001dc0810204080fdebc00003a810204081020c28600006702040810204185080000ca040810204080fdf00000840810204081020c2000008 else (if i < 48 then 0x81020407cf9e366c000ca70204080f5ebd6acc0018a60408101fbf7ef1e00031440810204183061c4000622810204083060c386000c430204080fdfc07aec0017fe0408101fbf80f5e0002ff40810204183021430005f78102040830604284000bed020408101f407eec0006ee040810203f8101f0000da4081020407ef9ebb000137810204080fdfbd76000227020408101fbf7cec000436040810203f80f9d800074c081020407f01fbc0000e281020408106041860001c30204081020c0810800036a04081020403264c80006bc0810204080c18320000d681020408101dbb7a0001ab02040810203672e800033e04081020406ce5e00006740810204080edebf0000c7 else 0x810203f8101e3f80003ded0204083020438300007b4a040810604085020000f5440810203e7901f3b000d9181020407efa03f7c001b210204080f9ebf78ec0033a60408101e3a80e9b00065fc0810203e7b01ebc000cbe81020407cf9fbb7600182f0204080f9f4078ec002fb60408101fbf80f9f0005f640810203f7b01f3b0007a981020407ef603f76000f470204080fdec07ef0001e8a0408101fbe7cf1d800392c0810203f7cf9ebb00071f81020407cf1f3a6c000df70204080fdf3f7af0001bea0408101fbe80f5d80036bc0810203e7901e360006d181020407efa03e78000da1020408106140830c001b2604081020c28106100036440810203e7ce9b36000677)) else (if i < 96 then 0x810203f7efddbc7c004a2d0204074e9d2f54a80093ee04080ddbb74e9d380127a408101fbf7ef5dbb0024d7810203e7cf9d396c0049a3020408f1e3cd9b3400932604081060c1870e1001264408101fbf7ef9e3b0024ad810204183061438600494b020408d1a348912000927a04080f9f406cd9d001222c08101f3e80d9b3c002444810203d7b019b57a00487b020407efe03b7b000090da04080fdfc078f1f80120cc081020c181121c1002413810203f7f01e3d800048250204083060438704008fbe04081060c0870a00011f44081020c1810a1400023c4810203f8101dbd7c003e51020407f0203b7afc007c9e04080fe04076f9f800f90c08101fc080edf40001f20 else (if i < 120 then 0x810203e74e9e366c006107020407ef5ebf76ec00c17e04080fdebd7ef1d80182cc08101fbd7afde3c003058810203f7cf1fbe7600582b020407ef9ebd78ec00ae4604080f9e3a78e5b0015b6c08101f3c74f1d36002b67810203e78e9f3a6c00568702040830a1c1850c00acee04080f9e3c72d9b001571c08101d356ac552a002abf810203e78f1e366c005537020407cf1e3c72d800aa5604080fdf3e7cf1e00154a4081020c2850a1c3002a8d810203f7cf9fbc760054e302040830a141870c00a9a60408106142830a1001531408101fbf7cf9ebb00257f810201e3c7860c18004a3f0204074e9d2a54bc00947a04080fdfbf76ede80128ec08101f3e7cd9cba002517 else 0x810203e7cfde3c7c0090c502040850a0c387080120e2040810a141870e080241bc08102142830a14100480d810203e7d01dbb7e008f67020407cfa03b7900011eb204080fdfc07cfa00023c4408101f3f7eedebe004370810203e7f01dbc7c00853d020407cfe03b7af8010a6204080f1f406ce9f00214bc08101f3f80edec0004296810203c7d01b3c80008521020407cfe03c7afc0109ce04080f9fc078fa0002136408102141810e0c0004242810204283021418000843d020407d0203b7f0000f5ea04080fe0407d020001ea8408101fbd76fdebb003203810203f7af1f3c760062ab020407ce9cbe72d800c4c604080fdebc7ef5d801895c08101fbd78fdebc00312a))) else (if i < 216 then (if i < 168 then 0x810203d7f01e3f8000c18d0204078e5b3c72d801567604080f9e3c7aedd802a77c08101e3972f1b360054cb810203f7cf9fbe7c00a9890204078e9cba72d8013f6604080f9ebc7cf5d8027d7c08101b3366c172e004f2b810203562c58aa54009e0f020407cf5ebe78ec013b76040810a1c3850e180276ac08100a14281c38700496781020356ad552a5e0092cd0204078f1e3672e801257e04080d5ab55ea950024a1c081016ad5a8d1a300493c810203c78f1d396c00923302040993264d9b34012446040811e3c78f1e3802473408101e3c7cd9b3900488e81020356ae952a6200911b0204078f1f366cf001223204080f1e3e6ce5e002443408101f3e7eede3f004885 else (if i < 192 then 0x810203d78f1ebc7800e691020401e3c788102001b6be04080e9d3a6cd9c8036d7408101d3a74e5b36006d8b810202c58b13a74e00db090204093264c9932401b56604080cd9b65cb9800366b4081018b16aa9531006cd5810203d7af9dbc7c00d99d02040870e143870801b20204080e9d3e6cd9e0035fe408101ebd7eeddbf006bfb810203d7afddbc7e00d7eb020407af5fbc78fc01af4604080f5f3f76f1e803373c08101d3c7cd9cbc0066e6810203a78f9b3a7800cdc10204074f1f3674f8019b7e040810e141870a0803348c08101ebe80ede3f00660d810203a7901b3a8000cc0d020407afa03c7b0001978a04080f5fc076fa0003078408101ebf80edfc00060ea else 0x810203672f1b3978015d3d0204076f5fbb7afc02a2be04080c983064c18004bddc08100912243060c0091f78102024489122448012399020405ebd8aa54bc02447a04080e5cba6cd9d00488ec08101e3c7af1e3d0090f3810203c78f9dbb7a01208b0204072e5e366cf002411204080f9f3f7cf9f80480d408101cba78d9cba008b2f810203c7af9dbd7c0116510204078f5fbb78f802295a04080e5d3e6ce5f00452ac08101e3d7eedebf008a4f810203c7afde3d7e0114570204078f9fbb7cfc0214e604080f1f4076fa0004230408101f3f80f9fc000843c810203d76edebb7600f26f0204074e5b3a72d801d08604080c57af5ea950039b9c08101d3972e9b3600734f)) else (if i < 264 then (if i < 240 then 0x8101fbf7cf1fbd7601c4b70203f7efdebe7aec03725e0407f01f3b80f9d806254c080fe03e7901ebb00c3d78101ec07ad603d66017d770203f80fde407ef002faea0407d01f3a7ce9b005f09c080fa03e7501e3600bde98101fc07ef603e78017bd10204181061c0831002f78a04083020c381061805ef0c080fe0407b01fbb00b8d38101fc080f60407601719b0203f8101ec080f002e3320407f0203e7cf5d805c27c080fe0407cfdf3b00b8258101fc080f9fbe780170490203f8101f407eec02dfee040830204281021805bf9c08106040850204200b7f281020193264c9932016c7f0204060c193060c802d59a04080eddbd76ede805a46c08101b3974d9cba00af77 else 0x8101f4080fe0408005b5610203a80f9b407cd808b04e0407b0203b8101d81137ec080ea04073020360226258101ec080f204078044c490204981024c0812408952e0408702043810210112a540810e04085020410224718101f3f7cedfbe760332db0203c80f9b407cd805d74e0407d01fbc80f9d80ba80c080fa03f7b01f3b0174298101e4080e60406c02dfcb0203f8101f4080f805bf920407d0203d7ef9d80b79ec080fa0407b01fbb016f138102140810e0408602de170204781023c0811c05b8ca04085020428102080b718c0810a0408302040016d588101fbe7aedf3d76020d8f0203f7ef5dbf7aec03a10e0407efdf3b7ef9d807196c080fdfbe78f9ebb00e27f) else (if i < 288 then 0x80fdfc07af5fbb760a1b7f01fbf80f5ec076ec14366e03f7f01ebd80f1d8286cac07efe03d7b01e3c050d9480fdfc07cf203e760a12a301fbf80f9ebf78ec1422a603e7d01e3a80e9b02843fc08306042870214305087780fdfc07cf9f3b760a0ff701fbf80f9f3f76ec141f5e03f7f01f3e80f1d8283d6c0830604285021c30507a581060c0850a042840a0f3d020198100cc080640e4df604061020308101901c9be4080ee040770203d03937b8101b4080e604074072547020368101cc080f00e4a8a040770203d8101f81c8e4c080ca040610203002dd3d810124080920404805b8c90203c8101e4080f40b718e0407d0203e8101f816e314080f20407b0203f02db89 else 0x8106140850e042860b7d6f01fbe80fde407eec16e9ee03f7d01fbd7ef5d82dce9c07efa03f7b01f3b05b9a98106140830e041860b734302348811a4408d2016e32204185020c28102002dc6040830a040810204005b20080f9f3a6cd9d366c0ae9ef01f3e78d9b3c6cd81559ce03e7cf1cb974d9b02a857c07af5eb566f5ab30532d980fdfbf78f1f3b760a645701ebd7ad5abd66cc14c81e03f7efde3c7ef1e0299004083060c389061c4052cea80fdfbf7af5ebb760a58cf01f3e7ce9d3c6cd814b10e04183061c38312202960c4083060c387061c3052c1180fdfc07aee03d760a1e7f01f3e80e9cc072d81439b603f7f01ebc80f5d828733c07efe03d7901ebc050e66)))) else (if i < 480 then (if i < 384 then (if i < 336 then 0x80fde407ef6040800e4c3101fbc8101fc081001c7d6203f7afdebb7ef5d834d21c074c60355501aaa0676a980fdec07cf203d760cebaf01fbd80fddc07eec19c64e03e7501f3980f9b03385dc08f360479b023cd066fe181061c0830e041840cdfc1020c381061c0810419bf6604187020c28102003378040830e040830204006691880fdf3e78edf3c760c0f3b01fbe7ef1dbf78ec17a46603e78f9d367ce9b02f201c07ef9fbd78f9e3b05e35580f9e4074da03a6c0b8aff01fbe80f5e4078ec1712b603e7901e3680f1b02e034c07cf203c7301d3605bf9780f9e4078e603c6c0b7f2301fbe80f9e407cf016fe4203f7d01f3d7ef1d82df74c07cf203c7501d3605bebf else (if i < 360 then 0x80f9f407af5fbb761412ff01f3e80f5ec078ec28255604285021c3810e18504a6c08f1e0478f023c70a035e810a140850a041821406af0214281060c0810027f5a201e1900f0c8078603ef09c074aa03a5501d2f07de1280fddc07eee03f7a0fbc2301f3680f9b4080e81f782e03e6d01f368101e03ef05407cda03e7301f3a07dd3980fddc07ef203f7c0fba7101eb380f5ac080f41f74c603f7701fbd8102003ee2c407eee0407b0203e07d74a80fddc080f60407e0fae9301fbb8101f4080fc1f59c603f770203e8102003eb38407ce603c6d01e36072ce980e97c074aa03a540e4fa701ba780dd3c06e9c1c9bea03f7901fbc8101f839378c083120418702041072619 else 0x80d984066ba0335c16eeff01aaf80d55406aa82dc9a602d47016a380b5185b8c8407cf203e7901fbe0b718880fdf407efa0408016e30101f3c80fdec080fc2dae6603e7901fbe8102005b560407efa04081020400b640080f1d3e72d9f396c15c9b301f3d80f1dc078ec2b195603563018aa80c5505609fc078ea03a7301cb60ac06d80f1d4078e603c6c1576a30264d81326c099342ae9de042870214381061055d3840850e04287020c10aba6f810a1c083060408015675101f3e7ceddbe76ec2948ce03c78f9b367cd9b0519d7c07cf9fbc78f9dbb0a2deb80f1e4072da0396c14202b01e3c80e5cc06cd8283d0e03f7f01f3e80f9f05079e407cfa03d7901ebb0a0a27)) else (if i < 432 then (if i < 408 then 0x80f5ec076ee03b761e21d701d3a80e5b4072d83c2f5603a7501cb980d9b078581c07af603c7901e3c0f0afc81264c09326049921e0a1b021c3810e1c085083c141a043870214281060877f8bc0281e0140f00a070c28a980d55406aaa0355e18515101e3680f1b407ce430a28a0355501aaa80e98861450c078da03c6d01f3c0c28a080f9dc07cee0407e18513301e3680f1cc078e8309f3e03c6d01e3980f9e0613e4407cee03e7901fbf0c27c780f9dc07cf204080184f8101f3b80fde4080f8308aca03e7701fbd80fdf0610f0407cee03f7b0203e0c21da80f1b407cea0407c1843b301f3b80fdec0810030876203c6d01f3c81020061080407cee0407f020400c1b18 else 0x80f9f407efe0408027f5a100788803c4401e2041ccfe03a6d01d3680e9c88399f4066ba0335d01b3010733880c554062aa0356220e66f01d3680e9b407cf041ccc203d7701ebb80fdf883997c07aee03d7901f3e10725e80f5dc07af203f7e20e4af01ebb80f9e407ef441b52603a6d01e3980f9e0836a4407aee03e790203f106d4180e9b4078ea03e7820d8e101d3680f1d407cf841b1be03a6d01e3a81020083634407aee03f7d0204010668080f5dc07efe0408020cb51018af80bd5405ea83f085603a7301d3680e9b07de7fc0589e02c4f016270fbc2680f5e407af203f7e1f782f01ebc80f9ec081003ed8a203d7901fbf8102007d7b44074e9f366cf9b360f2f6f) else (if i < 456 then 0x830204281021408033bc1100c998064cc032646421ae030610183080c990c84324076ee03b7701ebd19085d80d9b4072e603a743204eb01b3680e5cc078f06409ba03b7701ebd80fdf8c7e3fc02432012190090c14bdd580bd5405eaa0315e297b9d01cb680e5b4074e852f73603c7701e3b80f9e8a5ee3c072da0396d01e3c14bdc680e5b4074e603c74296fbf01e3b80f5e407ef852df620396d01d3980f9f0a5bebc078ee03d7b01f3e14b70680f1dc07af603f7e296dff01e3b80f9f407efc52c45e03c7701f3e810200a58884064ca0306101830140cab8091240489202448280d7901e3c80f1e407af4501ad603e7d01f3e80fdf8a03574078f203d7b01fbf1400bf else 0x83060428502142803c5b68fe04076f5f3b7af8692a21fc080edebf76f5f8d24d7bf8101dbe7eedf3f1a44997f0203b7d01dbe80348780fe04078f9fbb7af8689901fc080f1f3f76f5f8d131fbf8101e3e80edec01a25667b020357b019bd80344094fe04078fe03c7f00688099fc080f5fbf76f5f0d01683e8101d3e80d9d3e1a01f77d0203a7d01b3c803403e0fe0407afe03c7d006807320c0810e0c0890600d00e34181021c1810e0c01a01a27f0203d8101dbf8033f9b4fe0407b0203b810067f351fc080f6040790200cfe583f8101f4080edebe19de887f0203e8101dbe7e33bd02fe0407d0203b7f006779e9fc080fa04078f9f8cef2ec18102140810e04019de2c))) else (if i < 552 then (if i < 504 then 0x7cfa03972f1b36743ced8afdfc078f1fbb76f879d7b1ebd80d5abd66cde8f3af5bf7f01e3c7ef1e3f1e75c183060448706243823ce156f9f4072ea036730079bff1fbf80f1ec076f600f37fb3f7f01e3d80f1ec01e6fd27efe03c7d01dbe803cd5c0fdfc07af5fbb76f47949f5f3e80e9d3e6cd9e0f293e4183021c383122411e5251830604387061c3823ca44efdfc07af603b76fc79468dfbf80f5ec076ee00f28d13f7f01ebd80ede401e519c7efe03d7b01e3c803ca2f0fdfc07afa03b78fc793235f3e80e9e406cea00f26434183021c2810e1401e4c387efe03e7d01dbb7c3c5c68fdfc07cfa03b76fc78b8cdfbf80f9f4076f200f1716418302142810e1c01e2dde else (if i < 528 then 0x8b162c993265cb963e14891e3c79b366cd9b347c2865f3e7ce9d3c6cd9d0f84cabf7efdebd7cede3e1f098e83060c3870a244863e12d7060c1870e14387087c2501fbf7ef9e3b7cf1d8f792ebf7efdf3c78f9dbb1ef18b7efdfbe7af1f3d763dd8def9f3e78e9d3a6cd87baf1e0c1830a1c3871220f75e03f7efdf3d7af9e3b1eeb9d83060c2870e143863dd72aa54a9428509a34687b989df3e7cf1e3c6cd9c8f73133f7efdf3e7cede3d1ee61f7cf9f3c78f1cb66c3dcc06fdfbf7cf9f3d78ec7b97663468d22448952a50f72e8c68d1a44891224481ee5a67cfa0366ce9b36743d361af9f406cd9e366cf07a68d1ebd80cdabd66d5e8f4a22bf7f01dbd80edec01e8e56 else 0x830a141870e0c3864791a31a4488d2244691208f0b8a0c285061428102011e15841850a04081020402398807efdf3e7aedf3d763f470e78f1e183060c18307d4bfdd3a74a952f54a978fa9133f7efddbb7aeddbd1f514d7cf9f3672e9b39743e986efdfbf76f1f3b78f87d2d79d3a74bd52a5ea950f9a3d9d3a74810202850a1f2eb76eddba74e9d3a74e3e5d18f9f3e72e5d366ce47cb779f3e7ce5cba6cd9d0f96eebf7efde3c7ceddbe1f2d047efdfbc7af9dbd7c3e4fd0fdfbf7aeddbd76ec7c57ddf3e7ce9cb674e5b0f8870be7cf9d3972e5b361f10337cf9f3a72e5d366c3e201e7cf9f2e5cb8e1c387c29bdf3e7ce9d3a6cd9c8f85373e7cf9d3a74e5b361f0a4b)) else (if i < 600 then (if i < 576 then 0x7ef9ebe7aedf3d76493e8efdf3d7cf5e3d78ec927a65f3c74f9d367ce9b124061c1850e0c389061c4247fea7ef9ebf7cf1fbe7648f5ab1a44a8d22546912891e7ee0c2870614381020123ce441850e0408102040244ec07cf1e396cd9cb66c486076edb3666b97335cb89046ddf3c78e9cb972d9b1205f9be78f1e366cf1b3623f3337cf1e3c72d9e396c47dc3af9e3c78e5cba6cd88fb5bdf3c78f1cb978d9b11f6a5bf7cf9f3c78f9e3c23ed447ef9f3e7af5e3b7647cf56fdf3e7cf5ebd76ec8f9e1e0c2850a1c3850e191f3aabf7cf9fbc76fde3b23cf997ef9f3f78f1fbb76479d8efdf3e7ef5e3f7aec8f26adfbe7cfdebd7cedd91e481bf7cf9fbd7afde3b23c8d9 else 0x76cd9b65cb9b2e5c51dde6fdebd7cf1e3d76eca3a4bdfbd7afddbb7eedd946837be74e9f396cf9cb628cb597ce9d3e72e5f366c51950f1e6cd8f366c79b34a312460c387061c3830a114624541870e0c387020c128c45f830e1c1850a04080517ce1061c381060c08100a268a14a134a509a5284d12f416be78d9f3c6cf9e3925e82c7ef9dbf7cee0407c4bcff4fdf3b7ef9dc080fc979fe5fbe76fdf3c7ef9e92f3a9bf7cedfbe790204025e7207ef9dc080f60407c4b7b94fdf3b8101f4080fc96f3c5fbe770203f8102012de0c3f7cf1f3d76f9ebb2555877cf1cbe78d9f3c6c4a63dafdf3c8101f4080fc941ac5fbe7af5e3b7af1d926170be78e9e396cf1cb624a45d) else (if i < 624 then 0x7ef5dbf7aee03f7a546522f9d367ce9b407cf0a8ca41fbd76fdebb8101f951944bf7aedfbd77020402a32887ef5dbf7af1fbe7c5463c4fdebb7ef5e408100a8c6c1fbd76fdf3c8101f951650be74d9f3c75020402a2bc87ef5dc07ef603f7c5410c0f9d3680f9d4080f8a82165f3a6d01f3c810201503c03f7aee0407f020402a01987ef5dc0810204080540180f9d3978e5b3c72d8a68075f3a72f9cb67ce5b14c0ccbe74e5f3a6cf9d36297c838b265c5932e2c99652f755061c4830e241850ca5ee8e0c389061c48106094bdbbbf7af1fbd7902040297b707ef5e407efa0408052a281061c481060c08100a541a1fbd79020408102014a5403f7af5ebb76f5dbb290d77 else 0x7ce5b3e72d9f3a725cfaa4f9cb67ce5b3e74e8b9f545fbc76fde3b7ef9f173ea53e72d9f396d01e3a2e7d277ef1dbf78ee03f7c5cfa40f5ab37ad59c07af4b9f47df396cf9d3981020173b983f78edfbd7afdf3e2e768a7ef1dbf7af6040805cecb0fde3b7ef9f408100b9c1c1fbc7701f3d80fdf1729783f78ee03e7b01fbf2e52ef7ef1dc07cf6040805ca5d0f5ab380f5ec08100b930a1f3972f1b3678d9b16f559ba5ebdd2a54e952a2dcc2f6e9d3b74e9dba74e5b8c80fde3c7ef1e407efcb7181e0c489061c38106096e00fbf78f1fbd7b020402dc0187ef1e407efe040805b2bd07cb8e3e5c71f2e38a8cb0df3a6cf9d367ce9c9519613e74d9f3a6cf9e3a2a32bb))))) else (if i < 960 then (if i < 792 then (if i < 720 then (if i < 672 then 0x7d0203c7f01dbe806782a0f204073020368100cef0d1fc080fa0407d02019de083e8101ebf80edf4033a2f07d0203d8101dbe7e673bc2fa0407b0203b7f00ce776a140810e0408702019cec64781023c0811e040337f08850204281020c08066fdc90a04083020408100cd8180f0c187860c3c3061963f7ba54a9d2a54e97af32c7e87eeddbf76edfbd7a658fc2f9b367cd9b4074e8cb1ef5f366cf9b3680f1e1963db3e6cd9f3972f9d3a32c1f97eeddbf78f1fbe7c6583e4f59b37ad5ac07af4cb071dfbb76fdebd81020195dec3f76ee03d7b01f3e329d867eeddc07af603f7e653afefddbb80f9f407efcca5e5dfbb7701f3e81020194bc81d2028e90147480a2e7d59 else (if i < 696 then 0x850a04183020408077e0e0f9fbf76f5f3b7af8e39d21f3f80ede3e76f1f1c1b0f3e7f01dbc7eede3f38354578fa03674f9b3a7c70605ef1f406cea0367500e0bd59e3e80d9e406cf201c15203e7f01e3d7eede3e3811d67cfe03c7b01dbc807021f8f1f4072f20367500e02f99e3e80e5e406cf201c05f03e7f01e3e80f1f40380bbc7cfe03c7f01dbf80700d94f9fc07afa03b78fcdfb635e3e80e9e406cea01bf6c34283021c2810e14037ed387cfe03d7f01dbd7e6fd0eef9fc07afe03b7d00dfa1c2141810e0c0870601bf411488d02446812234037c99e85060428302040806f92a10a0c081020408100de1e01f4080edf3f76f9f99f2ccbc8101b3e80d9f4033dfaa else 0x7cf9fbc78f9e3c7c7a26b4f9f3f78f1fbb76fcf44aadf3e7ef1ebf76f5f9e86c7be7cfdebd7ceddbc3cf0167cf9fbd7af9dbb7a79e02b0a141870e1438708f3bf01f3e7ef5ebf76edf1e779e3e7cfdebd7eede3f3cef35850a0c387061c38279ddcf2244691223489118f32d36142830a141810201e657c42850604081020403c83407cfa03b76f9dbb7c790168f1e406cd9f366cf8f1ff6de3c80d9cc06ce601e3cf63e7d01e3c7eeddbe3c5c6c78f20397301b368078b724fdfc07cfa03e7d00f16da1f3e80f1ec076f601e2b3b3e7d01ebd80eddbf3c38237cfa03d7b01dbc807870390a140870e0438700f0df3a3c7811e3c08f1e01e0a1a42850214281060c03c140a)) else (if i < 744 then 0x78f1e3672e9b39747bd1eed1a3456a142b50a0f744ecc18303468d122449ee5bbad5ab51a3468d1a33dcb4c78f1e3972e9b36747b953af1e3c74e5b3a72d8f6b685e3c78e9cb974d9b1ed6679c3870d9b3658b163da72f78f1e3a74e9b36727b4e5cf1e3c74e9d396cd8f69c2e74e9d3e7cf9f3e79ed36cd0a142850a1428503d8266912244891223468c7b04771e3c78f1e3c08100f60842448911a346810201eaee4478f1e04081020403d398078f1f366ce5b36727a714cd9b3b5cb99ae5cccf4df35e3c7cd9b3c6cd9e1e9b7a3c78f9b3978d9cbc3d31de7cf9fbb78fddbc7e7a620af1e3e72e5d366ce4f45179e3c7ce5cbc6cd9d1e89c2bc78f9cb978d9b3c3d1384 else (if i < 768 then 0x7cf5dbf7cf20407e879b42f1d367cf1d4081010f3321f3d76fdfbd8101fa1e3dcbe7aedfbf7d0204043c6e07cf5dc07efa04080875100f9ebb8101f4080fd0e8dc5f3d770203f8102021d14c3a70d5c3566e1ab3435fa178e9cbc74d9e3a6c86780ed58b15ea952f54a90b33ed92f5ebd2a55e952a1573bba70e1c356ad59b342a8b3850e1c389121c488855110f1d3a78e5b3c72d90a2b75e3a74f1cb978d9b214505ce9f3e74f9f3a7cf428415850e1c2870e0c2848507d50a1c3850e1c183050a0f8e143870a1c3810202141dc42870e0c28502040425f70850e1c183060408084b3110a1c38102040810108d50099326142850a1429ef7dfb468d142856a142b3deee6 else 0x7cf1dbe7af5fbf7e906bc6f9e3b7cf5ec0810120d6e1f3c76fdebc80fdf240c1c3e78edfbd790204048183078e5b3e78ea04080902490f1cb67cf1e4081012045c1f3c76fdfbf810202405c43e78ee03f7d0204047ee0078e5b408102040808fce80d57af62a953154a91ea8dda2b56d142868a1423c5d9ad468d6a346b51a34785c47cf1e3e78f1fbe7c8f0b24fdf3e7ef9f4081011e1581f3c78fdf3e8102023ad983f7cfa0408102040473100386cb1c3658e1b2c87e48ef1d3678e9b3c74e50fc919f3d76f9ebb7ef9e21f90e3e7aedf3d76fdf3d43f21b7cf5dbe7aedfbf7c87e428f9ebb7cf5dc080fd0fc7a5f3d76f9ebc7efdfa1f89dbe7aedf3d790204043f110))) else (if i < 864 then (if i < 816 then 0x6cb97365cb9db366990e82f1b3678d9b3e78f1321ce9f3b76f9dbb80f9f26438b3c6cd9e366d01f3e4c870f78d9b3c72e5e3a749902faf1b3678e5cbe78f1320549f3b76f9e3c7efdfa640a5bc6cd9e3973020404c81207ceddbf78f203e7c98c59cf9dbb7ef1e407efd318b1df3b76fdebd7ef9f262e853c6cd9f3a7501f3e4c5cdf78d9b3e74ea0408098b9b0f1b367cf1e408101315bc1f3b7701f3e80fdfa61c4bbc6cda03e7d020404c32a830344981a24c0d129079baf1cb678e5b3c74e920f355e396cf1cb67ce9ca41e593c72d9e396cf9e3a483cab78e5b3c72d9f3c78907954f9e3b7cf1dbf7efd20f28df3c76f9e3b80fdf241e403c72d9e396d02040483c78 else (if i < 840 then 0x9b3204d99026cc80aba7710e140870a0428301574e3a1c2810e140830602ae9b54385020c181020405591707afe03b7afddbd7ea3a25ec5d4054d602a6b01472d01ebf80edfc076fe028e3153d7f01e3e80edec051ace674fa0397d01b3e80a34f95363c09b1e04d8f0146248a1c1810e0c08506028c47f4383021c181060405188d48706042830204080a2d4a10e0c083020408101451b81d4080d9f406cfa026c0553d8101dc080ee0404d7b9475020398101b40809aba68f6040790203c81013574424c0812604093020269f464381021c0810a0404d3e68870204281020c0809a3fc84c28526142930a15321dcda2850d142868ad5a643b63c6cd9e366cf9cb94c8748 else 0x870e0c1830204080b51a60e9d406cd9f366cf969996debd80eddc076ee02d32c13a7501b3980d9cc05a606c74ea0397301b3680b48424f5ec078f203c79016907a24c981264c0932602d0f274387021c3810a1405a1e24870e04285020c180b3f514f5f3f76f1ebb78f55b4eddd3c7cd9cbc6ce5e2b696f3d7cfddbd7cedebe56cdc874f1f3674f9b3a7cad99def5f3f78f5f3b78f55abdbe1c283121c1890e0ab5735bd7cfde3e7eedf3f56a979952234a911a5488cad15a30e141870a0c081015a29621c28302040810202b12203a7901b397cd9cbe561bc57afa03b7901dbc80ac35d8c5ac054c602a6301585759d3c80e5d406ce602afbbe3a7901cbc80d9e4055f260)) else (if i < 912 then (if i < 888 then 0x93264c0810204080b7ac80c58b554a97aa54bd6f55997af64952af4a957adea46ba74f1b3978d9cbc5bce9e70e1d356ae19b36ab7623d0e1c289121c4890d6ec3cdd3a78e5cbc6cd9e2dd8224f9f3a7cf9d3e7ce5b8c80870e143870a14282b718ab0e1c2870e14183056e30ae1c3850e1c2810202dc60043870a14283020405b67b8870e141830604080b688910e1c2810204081016c8001ebd7eeddbd76edead8f26b366ed72e6cb97365b1d747af5fbb76fddbb7eb63936e9d3e6ce5f3672f96c5e15ebd7ef1e3e76edead7d02ba74f9cb97cd9b3e5af92b9b363cd9b1e6cd8eb5aacf0e1c1870e0c285056b54f61c3830e1c1830602d6a8943870614283020405ab178 else 0x7af1dbe7cf9fbf7ec3a1f6e9cb678f1e408101874341ebc76fdf3d8102030d9a43a72d9f3e7d0204061ac8874e5b40810204080c31080991224481022408185a6ed8af5ec552a62a9530a59bba72e5d3972e9cb96145488712243891214386c28a3af5e3c7af1e4081018513021c4890a1c383060b09051bd78f2040810204060d2000c18304081020408b918fec58b154a97aa54bd722e998b162bd52a5ea952e36fd952a54891222c58b5c683774e9d3972e5cb972b8d019468d1a3468d1a345710e667cf9f3e7cf9d3a72e21b74d9b366cd9b1e3c75c434393264c9932604080b886312a54a91224468d19707bee6cd9b3264c810202e0f684d9b363c78f020405bfa88) else (if i < 936 then 0x7aeddbd76ee04080cc8cd0e9b3674e5cbc78f1990359d366ce9cb97cf9f332055ba6cd9d3973020406640807aeddbe78f1fbd7acc44b2e9b3678e5cbe78f1988949d366cf1cb980f9f331113bd76edf3c79020406622207aeddbe7af5fbe7ccc38d4e9b3678e9d3e7cf998718d8aa54d58b181020330e1c3d76edfbd7b01fbf65fddf62a953a6ad604080cbefe0f5dbb7efdfc0810197c821d366d01f3e8102032e9d43d76ee040810204065cdc02a44595222ca9116c3f8c2e1ab370d59ba70d587f0d9d396ce9cb678f1e30fe173d78edebc76fdf3d61fc0b74e5b3a72d9f3e7cc3f806e9cb674e5b40810187ef61ebc76f9ebc7ef9eb0ebe1ba72d9e3a730204061d790 else 0x78fa03d7f01fc080dedea8f1f407cfe0408101bd4341f3f810204081020378780397d01b3c80d9e406b6c405eea02a750153a80d6ce549dbc04ede0276f01ad2299e3f80f1fc07f02035a41a4483021c181060406b29d478fe03d7f0204080d65360f1fc07f020408101ab9f8194080c204061020338e4a248101240809204066fe10790203c8101ec080cdfbd8fa0407d0203f81019bf721e4080f60407f020336fa23e8101fc0810204066c0c00c10206081030408cc8deec552a62a95315ebd991bc18aa54c552a6abd7b323662f4a957a54ac97af6646c57aeddbd76edfbd7acc8d42cd72e66b973b6cd9991a69ebb76f5dbb7efdfb32349ba6cd9d366d01f3e66466f)))) else (if i < 1128 then (if i < 1032 then (if i < 984 then 0x72e9f3672f1b3978e972bce5d3e6ce5f3672f9d2e215cba7cd9d3e6ce9f3a59b7cb93165c98b2e4c57494eb890e0c487061c282e92983121c1890e0c18301d251c9e3d7ef1ebf810203a4a243c7afdf3f8102040744c90890e0c1830204080e85c60f1ebf81020408101d02b017b180a97c054be03a00b6397501b3a80d9d4073fc564eb202759013ac80e7bba4f1ec078f603f7f01cf7569e3d80f5f408102039dce03c7b01fbf81020407377f078f9fbb7af9dbd7ce0dd90e5e3e6cf1f3678f9c1a365e3e7efa0407f020380112306d0173380b99c06fb6d65ed602a6b0153580df63808d6c046b60235b01be4cf1e3e80f1f407cfe037c9773e7f01f3f81020406f92a0 else (if i < 1008 then 0x89121c3870a0c182f451d6f1e3d81020408101e6f3017af6aa953154a98bcdd86ab56d142868a143479ba34468d6a346b51a35af32d34f1e3e78f1f3e7cfde65915f3e7ef9f3f810203ccaf83c78f9f3e7f02040794e387cf9fc0810204080f20d00e5cbe6cd9e366cf1e40fd17af74a953a54a9d3c818da74edd3a76e9d3b778df8178f1fbc78fdfbf80f1be0512241870e0c18301e2ee49e3c7ef5ebf810203c5db43c78fdfbf81020407873b064ca030610183080f098049124048920244901e0a1a1e3c80f1e407af603c141f3e7d01f3e80fdfc078281478f203d7b01fbf80f008f4f9f407efe0408101df8381ab874cdab866d5c3ab83bb974f1b3a78d9d3c756a88 else 0x72d9b3a74ea04080ffb730f1dbb7cf5ebf7cf9fef5a982e5cd99b3810203fde9c396cd9e3c78f9f3e7fb77b5ea95356ad604080ff6ea0e5b367cf1e408101fe63c17aa54e9d3a810203fc9843260c204081020407f6ec00408101020408102f6527e0c183060c183060dec1331cb972e5cb974e9d3d8250a3468d1a346b56ad7b04764e9d3a74e9dbb76ef608969122448912408101ec10825cb97264c98b162bd7001a74e9d62c59020407adfd8468d1ad5ab604080f577209d3a76eddbc08101ea5d212244902040810203d398022449902044810227a72265ebd8aa54c552a62f4e29ae5cba72e5d3972e9e936ce2448712243870e13d26c43c78f5e3c7b020407a4d08)) else (if i < 1080 then (if i < 1056 then 0x76fe03d8101f4081098bd0edfc07b0203f8102131711dbf80fa0407f0204253b23b7f01f40810204084a74033020198100cc081017b28c20406102032810202f5c1dc080ee0407b020405ea6368101cc080ea040809eec6d020398101e4081013d90ee0407b0203f8102020110101020808104040c0033da2408112040991228006505ea952f54a98b163000c92bd52a5ea953562c60018955a850ad42868d1a40030f396cd9cb66cf9e3c8005fa5ea952f54a9d3a75000be6c983064c18408102001721ab366e1ab574e1c3ff0eeb96cd9d3972f9e3c7fe1b272d9b3a72e5f3e7cffc356bd52a62bd7c08101ff8601cb66ce9d3a78f1e3fedf7396cd9d3a74f9f3e7fdbc3 else 0x6cf20367901cbe8112a52ca9ac054d603175022549c9b3c80d9e4078fa044a9273b7d01dbe80fe0408952246cf20397901d3c81126830d9e4072f203c7d0224cfb9dbe80f1f407efe04499e53b7d01e3e81020408933a076fa03c7f01f4081125db0edf407afe03e7f022441f9dbe80f5fc07d02044883c367901d3e80fa04089105476fa03d7f0204081122060d9e4078fa040810223c741dbe80fe040810204467300c3d0061e8030f4085082a54ea02a75017ba810a100cedfc076fe03d7f02141f89b3e80d9f40750204283ee367d01b3e80f20408507b86cfa0397d01d3e8109d304edfc078fe03e7f0213a5799bd80d5ec07b02042749a3b7f01ebf810204084cab0) else (if i < 1104 then 0x54c602a63018b5811b3a10d9d406cea03c7d02367379dbd80edec07efe046ce5d3b7b01e3d80f9f408d7e8476f603c7b01fbf811afcb4edec078fa03d7f0235e649b3a80e5e4078fa046bcb73b7b01e3e80fe0408d79446cea03a7901e3e811ab61cd9d4074f203e7d02356ba9b3a80e9e408102046ad603b7b01f3f81020408d375076f603f7f02040811a31e0690a9348549a42a6282765b3c7cd9e3e72f1f4504dabb7cfddbe7efa0408a096076f9fbb7cfdfc081141278edf3f78f9fbd7cfe27acc5dbe7ef1f3f8102044f55c3b7cfdec080fa04089c1a876f9fbe8101fc081134648edf3f7f020408102261280394801ca400e52044a9602a6b0153580bdac089529c else 0x76f5f3d7efdfc0811d8658edebe7cfdfc081023a92a1dbd7cf9fc0810204751e83b7af9f4080fe0408e9ee476f5f3f8102040811d00c038b9f1c5cf8e2e7e3951bdb3a7cd9d3e72e9f472a25b674f9b3a7ce9e3e8e542176f5fbb7afdebf811ca834d9d3e6ce9f3c7d02394fd9dbd7eedebf7f0204729e63b7afddbd7f020408e53a876f5fbc7afdf3e7f1c6b3aedebf78f5fc0810238d521dbd7ef1f3f7f02047182e3674f9d3c7d020408e11d876f5fbd7f01f3f811c187cd9d3e74fa03e8102383051b3a7cf1f408102046f6c83b7afdfc081020408dca2076f5fc08102040811b5780207c0103e0081f02367559b3a80d9d4072ea046ce992e670173380c1b408d9d2c))) else (if i < 1200 then (if i < 1152 then 0x76f1fbe7cfe040812471f0cdabd7af604081024852c06128030940184a048f3f62a5f0152f80bd8c091e7c26ce60367301d3a8123cf3cede4076f203d7d02479e61b3980d9cc078f2048f3ba367301cba80e9e4091c42876f203c7b01f3f812387fcd9cc072ea03e7d02470f69dbc80f5ec07cfa048d2d23b7901ebd80fdfc091a57a76f203e7d01fbf81230414ede407cfa0408102460780b1b3858d9c2c6ce4785c43674f1b3a78e5d3c8f0b6476f5f3b7af9e3e7f1e16baedebe76f5f3d7cfe3c2ce5dbd7cedebe7cfdfc78587bb7af9dbd7cfe0408f0ae476f5f3c7af9fbf7f1dd916edebe78f5f4081023bb181dbd7cf1f3f7f02047734e3674f1d3c7d020408ec818 else (if i < 1176 then 0x76f1f3b78f9fbf7f26aaf6d9cbc6ce5e4081024d5541dbc7cf1ebf7cfe04998ab3b78f9e3d7f0204093310876f1f3d7af9fbf7f262756ede3e7af5f4081024c4e01b3978e9e3e810204986cc3672f1e3c7d0204092ef3876f1f3e7f020408125d2a0ede3e7efdfc081024b2f21b397902040810204953c00a20745103a2881d929f056ce5f3672f9cba7d253db6d9cbe6ce5f3a74fa4a7addb397cd9cbe74f20494f583b78fddbc7ef9f3f929e8d76f1fbb78fdf3f81253d0ccdabd66d5ebd7b024a7989b397ce5d3e81020493d643b78fdebd7ef9f3f925cbd76f1fbd7afe0408124b8d0ede3f7afa03e7f02495b39dbc7ef5f407efe0492b553b78fdebe8102040925680 else 0x60c20306101932812c64b0eddc076ee03d7b0258c8b9b3680e5cc074ea04b075f366d01cb980f1e40960e9476ee03d7b01fbf812bd5f42c8951644a8b22565034dd9b570cdab86ae1d4a06863b78f5dbc7af5f3f940ce16ce5d3672e9e3c7928197cd9cba6ce5d3e7cfa50324db3974d9cba810204a06343b78f5e3d7cf5f3f93e8996ce5d3974f20408127d040ede3d7af9fc081024f0f61dbc7af9f3e7efdfc9d33db672e9e3c790204093a6506ce5d3e7cfa04081270410d9cba810204081024d770048d30246981234c49ab0f3672f1b3978e5d3e9355f36ce5e3672f1d3a7926aba0d9cbc6ce5e3a78fa4d5725b3978d9cbc78f1f49aad2bb78f9dbc7cf9fc093559e)) else (if i < 1248 then (if i < 1224 then 0x76edf3c78f9fbf7f2ef936d9b3c72e5e4081025df1c1dbb7cf1e3f7cfa04bbdf63b76f9e3c7efdfc0977bc276edf3d7afdf3e7f2eb0fad9b3c74e9f3e7d025d6149b3678e9d3e810204bac14366cf1e3c7d020409734b876edf3e7d01fbf812e6814d9b3c7cfa04081025c41c060c3c3061e1830f4b74cdaa54e952a74bd7ba96e97176edfbb76fdebd7f2dd28ed9b3e6cd9f3a75025ba519b367cd9b3e78f204b748e366cf9cb97ce9d3e96c5d776edfbc78fdf3e7f2d8b5acd9bd6ad5ebd7b025b1609dbb7ef5ebf810204b50f43b76fdebd80f9f4096a16476edfbd7b01fbf812d4274eddbf7cfa03f7f0259f729dbb7ef9f40810204b3ed0193300c998064cc0963282 else 0x6cd9d3972e9e3c793067bcd9b3a72e5d3e7cfa60cecdb3674e5cba810204c19c43b76f5e3c7cf5ebf98332f6cd9d3972f1e3c7d30660ad9b3a72e5e3e7d0260cb69dbb7af1e3e810204c19583b76f5ebd7cf9f3f980f956cd9d3a74f1f3e7d301ed6a953162c5ac08102603d01dbb7af5ebf7efe04c07492a54c5ab5750204097eaf876edebf7efe040812f8f10d9b3a7cfa04081025f1ac1dbb7b02040810204bd1a0050a4c285261429397a0b450a1a2850d15ab692f4114d9b3c6cd9e3972fa5e822572e6cb973666cddcbd02fb66cf1b3678f1e3e97a03576edf3b76f9f3e812f4068d9b3c6cd9e3e7d025e8029b3678e5cbc74e9e4bbe78366cf1cb978f1e3e977cc5) else (if i < 1272 then 0x60c193060ca04081321c20cd9b56ad5c3870ea63a921b3672e5cba78f1f4c750eb66ce5cb974f9f3e98e9f354a97af5ec60408131d390d9b3974e9d3c78f2631ab9b3672e9d3a7cf9f4c6341b66ce5d3a750204098c65876ede3d7af9f3e7f318baab973066cdb408102631601b3672f1e3c7cf9f4c511daa54bdab56b0204098a2106cd9cbc78fa04081314270a952f74e9d40810261f7218306502040810204c2cc00408182040c102069857cd54a98aa54c57af6330af46a953154a98af5ed6615e892a55e952af5ebd94c2bbc3b76f5dbb7af5ebf9857775cb99ae5ccdb367730ae9aeddbd76edebf7efe615c8db3674d9b3a7cfa04c2b913b76f5dbb7b020409856f8 else 0x1338bfe040810204082040a67175020408102040c1834ce2d4850a142850a4c99399c57e183060c1830f1e3d338aa664c993264cc081026714a058b16448912a54accd0b089122468d1a60c1899a13614285102040e9d3b3342163060c24489408102668380b162c6cd9b3870e4cbe770e1c38b972e7cf9f997cc3102040f1e3e0408132f93068d1a42850a952a66561ec3870e50a14810204cac280c1830f1e3d020409934083264cc0810204081321f80040820204101020a643b990204481022448934c875daa54bd52a5ec58b1990e9154a97aa54bd8b16b321d20a142b50a15b468d2643999b3672d9b3978f1f4c8732aa54bd52a5ee9d3a990e3b))))))
  (a >>> (87*(i%24))) &&& 0x7fffffffffffffffffffff

def hist : Catalog Entry := ⟨1296, fun h =>
  let v := histWord h
  ⟨v &&& 0xffffff, fun j i =>
    let c := coeffColumn ((v >>> (24+7*i)) &&& 127)
    (((c >>> (18*j)) &&& 262143 : ℕ) : ℤ)-131072⟩⟩

def quickBounds (i : ℕ) : ℕ := (if i<27 then (if i<13 then (if i<6 then (if i<3 then (if i<1 then 0x44b80895e03267e0c77c67ff82dc177e2effffc17f8f7fffff9bfffffffffc044af05e1438ffc07ff3fffff00912f0578500b803c03bf806ff7fff8010d015f87015a003c0007000032ef86fb7df7c02202cc1815381e00c1200300003000000000010783b389cfe58000208003860000870b0080040220c0300003000000000080001000000000003000000f800000061be00000000004b1e00000000000040040 else (if i<2 then 0xcdf83bbfe1f7ffe7dfffffff97fd7fffffffffcffffffffffffffffffffffc0cdbf0fe1c7bffc7fff7fffff03b37f0df8701f80fcdfff8bfffffff8135f05df8707fe007c000f0861f6ff9effffffc06e06dc7837783e01c5640300003000000000033f9ff7bbdfef8202e182978e02098f0f01800c06e3c070000300000000218100300000004003f0001c7f8000013e3fe0000000000ff7e000000000010c10c0 else 0x1dff8ffffe7ffffffffffffffbffffffffffffffffffffffffffffffffffffc3dfff1fe3dffffdffffffffff07f7ff2df8703f93fddfffbbfffffff877ff0fff8f0ffe00fc001f39e7ffffffffffffc2fe2ffc787ff83e03cde40300007041801400177fbfffffffff8617e387bf8e061bff1f03801c2fe3c0f000070000000863830070000010c06ff000fdff800027ffffe0000020825fffe000020080431c31c5)) else (if i<4 then 0x3fffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffcfffff3fefffffffffffffffff1fffff3ff8f07fb7fffffffffffffff8ffff5fff8f1ffe01fc883f7befffffffffffffcffe7ffc79fff87e07cfe4070020f1c3807c093fffffffffffff9e7fe78fff8e0e3fff1f07803cffe3c1f0008f00100119e78700f0002033c3fff005ffff80246fffffe000416386ffffe000060980cf3c73cd else (if i<5 then 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffff7fffffffffffffffffff7fffff7ff9f4fffffffffffffffffffbffff7fff9f7ffe09fd98bfffffffffffffffffdffefffcfbfff8fe07dfe4170120f3cf82fc2b3fffffffffffffbeffefbfff9e1effff3f07823dffe7c1f0048f0331111bef8f04f004e4b7cffff0afffff882d7fffffe1104367a6ffffe9244e3ba1df7cf7df else 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff))) else (if i<9 then (if i<7 then 0x44b80895e01225e00434022002dc057e029c00417f837780139bc11be33ffc044af05e143830403c321e3ff00912f0578500b803c01800060101df8010d015f8705fe003c00070000300080000c63c02202cc1837781e00cde40300003000000000000000000000618000208013860008df0f00800467e3c070000300000007ffbf0cf0000c30000000000000000000000020000000000000200000002040000000 else (if i<8 then 0xcdf819b7e0766fe04d7c06e086fc1ffe0efc0dc3ff8f7f86ff9bcf7ffffffc0cdbf0fe1c38f0c07c723efff03b37f0df8701f807c0380806072fff8135f07ff870ffe007c000f0000300180083d67c06e0efc78f7f83e01cde403000030000000000000000000c3e58206e186ff8e027bff1f03800fffefc7f0004f00000007ffff4df00c7c700000000000018000000001e0000000000000e00c060061c0000041 else 0x1dff87bffe0feffe1dffc2fe19ffc7ffe3ffc7fcfff9fff9ffffffffffffffc3dfff1fe1c78f1c0fc76fffff07f7ff3ff8703f80fc078181e1f6fff877ff1fff8f3ffe00fc001f0000700382397fffc2fe3ffc79fff87e03ffec0f000070000000001000801098cfef863fe39fff8e07ffff7f0f801fffffd7f02cdf0000090ffffffff22dfdf0000070000023800020100be0084020004033f81c1e01e7c00411cf)) else (if i<11 then (if i<10 then 0x3fff9ffffe3ffffe3fffcffe7bffdfffefffdfffffffffffffffffffffffffcfffff3fe3c78f3d3fdfffffff1fffff7ff8f07f81fc0f839be5fffff8ffff7fff8ffffe81fc003f0024f027ce7bffffcffefffc7ffff9fe07fffcbf0024f800804488310b8831ffffff9effe7ffffbe0fffffff2f813ffffffff2bdff011b0b1ffffffffffffff04009f00440ef822060717ff309c17006c5fffb1dfe1fffc10c73ff else 0x7fffbffffefffffeffffdffeffffffffffffffffffffffffffffffffffffffdfffff7fe7cf9f7fffffffffff7ffffffff9f0ff95fc4f97fffffffffbffffffff9fffff8dfc943f18a5f26fffffffffdffffffcfffffffe17ffffff0935f8c8a0deb9731f99f3ffffffbfffeffffffe5fffffffff8b7fffffffffffff133f3f3ffffffffffffff1c93ff48ccfffce65e3f7ffff3fc7f1afcfffff7ffe7fffc77dffff) else (if i<12 then 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff else 0x44b80895e01225e00434022002dc057e029c00405681538003824010e01100044af05e143830403c30160c101933f0578500b803c01800060100c0031df037f8705fe003c00070000300080000c00467e1efc78f7f83e01cde40300003000000000000000000000007ffffffffffeffffffff7f8f7fffffdff0fddf000f7b3fffff7df03dfc700000000000000000000000000000000000001b7c3e07e3c0000003)))) else (if i<20 then (if i<16 then (if i<14 then 0xcdf819b7e0766fe04d7c06e086fc0dfe06bc05c1ff837782978ac131e037041ddff0fe1c38f0c07c721e3c30fbfff1ff8701f807c03808060301c09f7ff3fff8f3ffe00fc000f0000300180000c00fffffffdfffffbfe3fffec3f001df000000000000000000000007fffffffffffffffffffffaffffffffff6ffff173fff7ffffffff6bffdf000000000000000000000001778c0e00000001ffcfe7fefc000003f else (if i<15 then 0x1dff87bffe0feffe1dffc2fe18efc3ffe1ffc2fc3ff87ff87bf9bc37fe17f0c7ffff1fe1c78f1c07c723e3c73fffff7ff8f03f80fc07818060703c1fffffffffbffffe87fc001f0000700380001c01fffffffffffffffebffffdbf1b3ff80000039810000000800000ffffffffffffffffffffffffffffffffffffff5f7ffffffffffffffffff00000000000005a602010009ffbcff001c0103ffffeffffc0000fff else 0x3fff9ffffe3ffffe3fffcffe79ffcfffe7ffcffc7ff9fff8fff9fc7ffe7ff3dfffff3fe3c78f3c0fc723e3cffffffffffbf07f81fc0f8380e0f07c3fffffffffffffffaffc063f0004f00780013c03ffffffffffffffffffffffff5f7ff8006847f870000811800101fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000d8440207ee0e070019fffdff01fc0707fffffffffc003ffff)) else (if i<18 then (if i<17 then 0x7fffbffffefffffeffffdffefbffdfffefffdffdfffbfffbfffbfdfffefff7ffffff7fe7cf9f7c1fcf27e7dffffffffffff2ff85fc0f8782e0f07c7ffffffffffffffffffc567f0084f04780113c23fffffffffffffffffffffffffffff82879cff8f0191891804723fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff029209f9c4424ffe3e0f207bffffff07fc3f0ffffffffffc0ffffff else 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) else (if i<19 then 0x8000020000060000c01ff8004000a0077ffc003800fffff81fffffffffc0000100204081fc01ff3fffff00000100081000800400bf802ff7fff80000000081000000040001000012ff86fffdffc0000000000008020000000100001000000000010787ff89dfff80000000000000000001000000000000000001000000000000000000000000003000001f8000000effe0000000003fffe0000000003fffffff else 0x180000e00003e003ffffff804c033fffffffc03ffffffffffffffffffffc00003006041bffc7fff7fffff00000700181001801cdfff8bfffffff800010002810002000c00030863f7ff9fffffffc0000004080018060040200100001000000000037fffffbfffff8000000000820000010100800400004010000100000000000000100000004007f0003fff80001fffffe000000fffffffe00001ff9fffffffff))) else (if i<23 then (if i<21 then 0x78000fe001ffffffffffff81fffffffffffffffffffffffffffffffffffc0001f00e0dffffdffffffffff00000f00d8100793fdffffbffffffff80007000783001e001c001f3bffffffffffffffc00600440800380e00c0640100007041803c07f7ffffffffffff8000608001820200030300801c006040300007000000f8008100700003f0c0fff003ffff801fffffffe0003fffffffffe0e3ffffffffffffff else (if i<22 then 0x3f807fffffffffffffffffffffffffffffffffffffffffffffffffffffffc003ff03efffffffffffffffff0000ff00f8307fbffffffffffffffff8003f00cf83007e01fc89ff7fffffffffffffffc03e01fc3801f80e07c0e40700e3f1c787fc7fffffffffffffff8201e1800f860e003f070780fc03e1c1f003bf00f0f7f8218713f043fff3c7fff07fffff81ffffffffe0f7ffffffffffe7ffffffffffffffff else 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc03fff7fffffffffffffffffff007fff03f9f5fffffffffffffffffff80fff00ff9f03fe1bfdbbffffffffffffffffffc1fe03fcf80ff8fe4fc3e45f27eff3df9ffdffffffffffffffff8e0fef81ff9e3e07ff3f1f97fc1fe7cbf15fff2ff7fff8ef9f3ff1dffff7dffff3ffffffbfffffffffefffffffffffffffffffffffffffffff)) else (if i<25 then (if i<24 then 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff else 0x8000020000020000000000004000200000000018001800001c000200ffc000010020408000004020207f000001000810008004000000200005f80000000081000600040001000010000000046fc0000000000018020000e40100001000000000000000000000ff8000000000000000010100000001e04010000100000007ffbf0ff0001ff000000000000000000000006000000000000fe00000007fffffffff) else (if i<26 then 0x180000600000e000040000000c000e000400000f800f800181c00ffffffc00003006040810001c120efff00000700181001800c0080002012fff80001000381003e000c0003000010008008fdffc00000040800f80e0040e401000010000000000000000000ffff80000000018200007f07008007ffefc7f0007f00000007ffff7ff04ffff000000000000380000001ffe000001fffffffe01fffffffffffffff else 0x780003e00001e0001c0060007c003e007c00c03f803f807ffffffffffffc0001f00e041810401c36fffff00000f00f81007801c018081e1f7fff80007000f8300fe001c001f00007003827fffffc006007c0803f80e00ffec0f00007000000007f000807f9fffff800060807f8603ffff7f0f801fffffdff03fff00000ffffffffff3fffff00000700003ff801fffffffe00fffffffffffffffffffffffffffff))))) else (if i<40 then (if i<33 then (if i<30 then (if i<28 then 0x3f8007fe0001fe000fc03e081fc03fe03fc1ffffffffffffffffffffffffc003ff03e0c1870d3fdfffffff0000ff03f8307f81fc0f839fe7fffff8003f00ff83fffe81fc01ff003ff03fcfffffffc03e03fc3ffff9fe07fffcff00e7f80087fcfff10fffffffffff820fe1ffffbe0fffffff3f81fffffffff3ffff01fffffffffffffffffff0401ff07fffff87ffffffffffffffffffffffffffffffffffffffff else (if i<29 then 0x3ff807ffe00fffe03ffc1fe3fffffffffffffffffffffffffffffffffffffc03fff7fe7cf9f7fffffffffff007ffffff9f1ff9ffc7f9ffffffffff80fffffff9fffff9ffcbfff1ffff3ffffffffffc1fffffcfffffffe5fffffff2ffff8dfbffffff3ffffffffffff8fffeffffffe7fffffffff9fffffffffffffff3ffffffffffffffffffff1dffff7ffffffffffffffffffffffffffffffffffffffffffffffff else 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)) else (if i<31 then 0x800002000002000000000000400020000000000000080000000000000000000100204080000040002000000003000810008004000000200000000003000181000e000400010000100000000400001e003c0800f80e0040e40100001000000000000000000000007ffffffffffeffffffff7f8fffffffdff0ffff000fffffffff7ff03ffff00000000000000000000000000000000000001fffffffffffffffff else (if i<32 then 0x180000600000e000040000000c000600040000008001800080400020000000007006040810000c100204000001f00381001800c0080002010040000ff003f8300fe001c000300001000800004007ffffffdfffffbfe3fffec3f001ff000000000000000000000007fffffffffffffffffffffbffffffffff7ffff1ffffffffffffff7fffff000000000000000000000001fffffffffffffffffffffffffffffff else 0x780003e00001e0001c0060003c001e000c00c0078003800180c0006003000007f00e041810401c1206041000fff03f83007801c01808020100c0fffffffffbffffe87fc001f0000700380001c01fffffffffffffffefffffdff1ffff8000003fff000000f80001fffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffff00000000000007fffffffffffffffffffffffffffffffffffffffff))) else (if i<36 then (if i<34 then 0x3f8007fe0001fe000fc03e0807c00fe01fc03c01f801f800f81c007e01f0403fff03e0c1870c01c320e1c3fffffffffbf07f81fc0f8380e0f07c3fffffffffffffffbffc07ff001ff01f8007fc1fffffffffffffffffffffffff7ffff8007ffffff0007fff803ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000fffffffffffffffffffffffffffffffffffffffffffffffff else (if i<35 then 0x3ff807ffe00fffe03ffc1fe381fc03fe03fc1fc0ff80ff81ff87c0ffe0ff1ffffff7fe7cf9f7c1fcf27e7dffffffffffff3ff8ffc3f8f87e3f1fcfffffffffffffffffffc7fff07fff1ff81fffcfffffffffffffffffffffffffffffff83ffffffff0ffffff87fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff03fffffffffffffffffffffffffffffffffffffffffffffffffffff else 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)) else (if i<38 then (if i<37 then 0x1f800000000003ffc00000007fff803ffffffffc0000000000000fc003f1fffff000000000000000000007f801ffffff8000000000000000000000000000fffbfffffffc00000000000000000000000000000000000000fffffffffffff80000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffff else 0x3ffff80000001ffffffc0007ffffffffffffffffffc000000000007ffcffffffffff000000000000000003fffffffffffff80000000000000000000000ffffffffffffffffc00000000000000000000000000007ffffffffffffffffffffff80000000000000000000000000000000000000fffffff80000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) else (if i<39 then 0x1fffffffff8003fffffffffffffffffffffffffffffffffc0000000003fffffffffffffff000000000000007ffffffffffffffff8000000000000000003ffffffffffffffffffffc00000000000000000000000ffffffffffffffffffffffffffff80000000000000000000007ffc0000000ffffffffffff80000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff else 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffc00000001fffffffffffffffff00000000000ffffffffffffffffffff8000000000000007fffffffffffffffffffffffc000000000000001ffc003ffffffffffffffffffffffffffffff800000000001fe000000fffffc00003ffffffffffffff8007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)))) else (if i<47 then (if i<43 then (if i<41 then 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000ffffffffffffffffffff0000000007fffffffffffffffffffff8000000007f0001ffffffffffffffffffffffffc0000003f80007ffffc01fffffffffffffffffffffffffffffff80001f80007ffe0000fffffffc001ffffffffffffffff81fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff else (if i<42 then 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff else 0xfc000000000000000000000003f000000000000000000000000000003f8000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000007fffff8000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)) else (if i<45 then (if i<44 then 0x1ffffc0000000000000000000001fff000000000000000000000000000ffff80000000000000000000000000000007fffffffc0000000000000000000000000000fffffffffffffffffffffff80000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff else 0x7ffffffffffc0000000000000000000ffffff00000000000000000000007ffffffff8000000000000000003ffffffffffffffffffffc000000000000000003fffffffffffffffffffffffffffffffff80000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) else (if i<46 then 0x3ffffffffffffffffffffffc000000000000003ffffffffff00000000000ffffffffffffffffffff80000000000ffffffffffffffffffffffffffffc000000007ffffffffffffffffffffffffffffffffffffffffff8000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff else 0x7ffffffffffffffffffffffffffffffffffffc00000ffffffffffffffffffff000000fffffffffffffffffffffffff80000ffffffffffffffffffffffffffffffffffc001ffffffffffffffffffffffffffffffffffffffffffffffff81ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff))) else (if i<50 then (if i<48 then 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff else (if i<49 then 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff else 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)) else (if i<52 then (if i<51 then 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff else 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) else (if i<53 then 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff else 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff))))))
def quickActive (i : ℕ) : ℕ := (if i<4 then (if i<2 then (if i<1 then 0xfbb47f76a1fcd981f388398007d23e881d100003e8070800000640000000003fbb50fa1ebc7003f800c00000ff6ed0fa87aff47fc3fc407f90080007fef2fea078fea5ffc3fff8ffffcd10790482083fddfd33e7eac7e1ff3edffcffffcffffffffffef87c4c76301a7fffdf7ffc79ffff78f4ff7ffbfddf3fcffffcffffffffff7fffefffffffffffcffffff07ffffff9e41ffffffffffb4e1ffffffffffffbffbf else 0xfbb47f76a1fedda1ffbcbfddffd23fa81fd63ffbe807c887fec643ee41cc003fbb50fa1ebc7cfbfc3cde1c00ff6ed0fa87aff47fc3fe7fff9fefe207fef2fea078fa01ffc3fff8ffffcfff7ffff39c3fddfd33e7c887e1ff321bfcffffcfffffffffffffffffffff9e7fffdf7fec79fff720f0ff7ffb981c3f8ffffcfffffff80040f30ffff3cfffffffffffffffffffffffdfffffffffffffdfffffffdfbfffffff) else (if i<3 then 0xfbb47f76a1fedda1ffbcbfddffd23fa81fd63ffbfa97eac7ffc7dbfef1feefffbb50fa1ebc7cfbfc3cfe9f3efe6cc0fa87aff47fc3fe7fff9feff3ffce20fc8078fa01ffc3fff8ffffcfff7ffff3ffb981e103870807c1fe321bfcffffcfffffffffffffffffffffff800000000001000000008070800000200f0220fff084c00000820fc2038fffffffffffffffffffffffffffffffffffffe483c1f81c3ffffffc else 0xffff7ffffdfffff9ffff3fe007ffbfff5ff88003ffc7ff000007e0000000003ffffeffdfbf7e03fe00c00000fffffefff7efff7ffbff407fd0080007ffffffff7efffffffbfffeffffed00790002003ffffffffffff7fdfffffffeffffeffffffffffef878007620007ffffffffffffffffffefffffffffffffffffeffffffffffffffffffffffffffcfffffe07ffffff1001fffffffffc0001fffffffffc0000000)) else (if i<6 then (if i<5 then 0xffff7ffffdfffffdffffffffffffbfffdfffffffffe7ffe7ffffe3fffdff003ffffeffdfbf7fffffbfdfdf80fffffefff7efff7ffbffffffdffffa07ffffffff7efff9fffbfffeffffeffffffffb903fffffffffffe7fdffff1bfeffffefffffffffffffffffffff007ffffffffffffffffefefffffffe1fbfeffffefffffff80040f00fffe00fffffffffffffffffffffff9ffffffffffff01fffffff8000000000 else 0xffff7ffffdfffffdffffffffffffbfffdffffffffffffff7fffffffffffffffffffeffdfbf7fffffbfffdffffffffcfff7efff7ffbffffffdffffffffffcfffe7efff1fffbfffeffffeffffffffbffffe1ffc3f7ff07f1ffbf1bfeffffefffffffffffffffffffffff800000000001000000008070000000200f0000fff000000000800fc0000fffffffffffffffffffffffffffffffffffffe00000000000000000) else (if i<7 then 0xfffffffffffffffffffffffe07ffffffffffc003fffffff80007fc000000003fffffffffffff03ffc0e00000ffffffffffffffffffff807fe0000007fffffffffffffffffffffffffff000400000003ffffffffffffffffffffffffffffffffffffff00000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000 else (if i<8 then 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff03fffffffffffffffffffffffc0fffffffffffffffffffffffffffffc07fffffffffffffffffffffffffffffffffffc003fffffffffffffffffffffffffffffffffffffffffffff8000007ffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000 else 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))

def bounds : Array ℕ := Array.ofFn (fun i : Fin 54 => quickBounds i.val)
def active : Array ℕ := Array.ofFn (fun i : Fin 9 => quickActive i.val)

end ClusterNumeric

open private SquareWindows.window SquareWindows.Connected SquareWindows.linked
  SquareWindows.goodNeighbours from OMAReductions.R_oeis_a146126_R1
namespace A146126Sym
open A146126Cert WeightedIndependent OMA.S_oeis_a146126
abbrev W := Fin 3 × Fin 3
structure Symm (n : ℕ) where
  cell : Point n ≃ Point n
  inv : Function.Involutive cell
  coord : W ≃ W
  adj : ∀ {p q}, Adj p q → Adj (cell p) (cell q)
  window : ∀ p (j : W), cell p ∈ SquareWindows.window n j.1 j.2 ↔
    p ∈ SquareWindows.window n (coord j).1 (coord j).2

variable {n : ℕ} (g : Symm n)
def move (s : Finset (Point n)) := s.map g.cell.toEmbedding
@[simp] theorem mem_move (p : Point n) (s : Finset (Point n)) :
    g.cell p ∈ move g s ↔ p ∈ s := Finset.mem_map' ..
@[simp] theorem move_twice (s : Finset (Point n)) : move g (move g s) = s := by
  ext p
  conv_lhs => rw [←g.inv p,mem_move,mem_move]
@[simp] theorem link {p q : Point n} (h : SquareWindows.linked p q) :
    SquareWindows.linked (g.cell p) (g.cell q) := by
  rcases h with rfl|h|⟨z,h,h'⟩
  · exact .inl rfl
  · exact .inr (.inl (g.adj h))
  · exact .inr (.inr ⟨g.cell z,g.adj h,g.adj h'⟩)
theorem connected {s : Finset (Point n)} (h : SquareWindows.Connected s) :
    SquareWindows.Connected (move g s) := by
  induction h with
  | one p => simpa [move] using SquareWindows.Connected.one (g.cell p)
  | @add s q hs hq hl ih =>
    obtain ⟨p,hp,hh⟩ := hl
    have : g.cell q ∉ move g s := fun h => hq ((mem_move ..).mp h)
    simpa only [move,Finset.map_insert,Equiv.coe_toEmbedding] using
      SquareWindows.Connected.add ih this ⟨g.cell p,(mem_move ..).mpr hp,link g hh⟩
theorem atomOK {s : Finset (Point n)} (h : AtomOK s) : AtomOK (move g s) := by
  refine ⟨connected g h.1,by simpa [move] using h.2.1,?_⟩
  intro x
  obtain ⟨p,rfl⟩ := g.cell.surjective x
  obtain ⟨q,hq,hh⟩ := h.2.2 p
  exact ⟨g.cell q,g.adj hq,by simpa only [mem_move] using hh⟩
def onAtom : Atom n ≃ Atom n where
  toFun a := ⟨move g a.val,atomOK g a.property⟩
  invFun a := ⟨move g a.val,atomOK g a.property⟩
  left_inv a := Subtype.ext (move_twice g a.val)
  right_inv a := Subtype.ext (move_twice g a.val)
theorem conflict_move {a b : Atom n} (h : atomConflict a b) :
    atomConflict (onAtom g a) (onAtom g b) := by
  obtain ⟨p,hp,q,hq,hh⟩ := h
  exact ⟨g.cell p,(mem_move ..).mpr hp,g.cell q,(mem_move ..).mpr hq,link g hh⟩
theorem weight_move (a : Atom n) (j : W) :
    atomWeight (onAtom g a) j = atomWeight a (g.coord j) := by
  unfold atomWeight weight
  conv_rhs => rw [←Finset.card_map g.cell.toEmbedding]
  congr 1
  ext p
  obtain ⟨p,rfl⟩ := g.cell.surjective p
  change (g.cell p ∈ move g a.val ∩ _) ↔ g.cell p ∈ move g _
  simp only [Finset.mem_inter,mem_move,g.window]
def familyMap (F : Finset (Atom n)) := F.map (onAtom g).toEmbedding
@[simp] theorem twiceAtom (a : Atom n) : onAtom g (onAtom g a) = a :=
  Subtype.ext (move_twice g a.val)
@[simp] theorem twiceFamily (F : Finset (Atom n)) : familyMap g (familyMap g F) = F := by
  ext a
  conv_lhs => rw [←twiceAtom g a]
  exact (Finset.mem_map' ..).trans (Finset.mem_map' ..)
theorem family_indep {F : Finset (Atom n)} (h : Independent atomConflict F) :
    Independent atomConflict (familyMap g F) := by
  intro a ha b hb ne hc
  obtain ⟨a,rfl⟩ := (onAtom g).surjective a
  obtain ⟨b,rfl⟩ := (onAtom g).surjective b
  have haF : a ∈ F := (Finset.mem_map' ..).mp ha
  have hbF : b ∈ F := (Finset.mem_map' ..).mp hb
  have hc' := conflict_move g hc
  change atomConflict (onAtom g (onAtom g a)) (onAtom g (onAtom g b)) at hc'
  exact h a haF b hbF (fun eq => ne (congrArg (onAtom g) eq)) (by simpa only [twiceAtom] using hc')
theorem mass_move (F : Finset (Atom n)) (j : W) :
    mass atomWeight (familyMap g F) j = mass atomWeight F (g.coord j) := by
  simp only [mass,familyMap,Finset.sum_map,Equiv.coe_toEmbedding,weight_move]
theorem count_move (hi : Function.Involutive g.coord) (q : W → ℕ) :
    A (@atomWeight n) atomConflict (q ∘ g.coord) = A (@atomWeight n) atomConflict q := by
  symm
  apply Fintype.card_congr
  refine { toFun := fun F => ⟨familyMap g F.val,family_indep g F.property.1,
                                funext fun j => (mass_move g F.val j).trans (congrFun F.property.2 _)⟩
           invFun := fun F => ⟨familyMap g F.val,family_indep g F.property.1,?_⟩
           left_inv := fun F => Subtype.ext (twiceFamily g F.val)
           right_inv := fun F => Subtype.ext (twiceFamily g F.val) }
  funext j
  rw [mass_move,F.property.2,Function.comp_apply,hi]

def swap (n : ℕ) : Symm n where
  cell := Equiv.prodComm _ _
  coord := Equiv.prodComm _ _
  inv := fun _ => rfl
  adj := fun h => h.symm
  window := by intro p j; simp [SquareWindows.window,and_comm,and_left_comm,and_assoc]

def reflect (n : ℕ) (hn : 4 ≤ n) : Symm n where
  cell := Equiv.prodCongr Fin.revPerm (Equiv.refl _)
  coord := Equiv.prodCongr Fin.revPerm (Equiv.refl _)
  inv := by rintro ⟨a,b⟩; simp
  adj := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change Adj (a.rev,b) (c.rev,d)
    rcases h with ⟨h,h'⟩|⟨h,h'⟩
    · exact .inl ⟨congrArg Fin.rev h,h'⟩
    · refine .inr ⟨h,?_⟩
      simp only [Fin.val_rev]
      have := a.isLt
      have := c.isLt
      change a.val+1=c.val ∨ c.val+1=a.val at h'
      omega
  window := by
    rintro ⟨a,b⟩ ⟨i,j⟩
    simp only [SquareWindows.window,Finset.mem_filter,Finset.mem_univ,true_and]
    change (i.val ≤ a.rev.val ∧ a.rev.val < i.val+(n-2) ∧ j.val ≤ b.val ∧ b.val < j.val+(n-2)) ↔
      (i.rev.val ≤ a.val ∧ a.val < i.rev.val+(n-2) ∧ j.val ≤ b.val ∧ b.val < j.val+(n-2))
    simp only [Equiv.prodCongr_apply,Fin.revPerm_apply,Equiv.refl_apply,Fin.val_rev]
    have := a.isLt
    have := i.isLt
    omega
end A146126Sym

namespace A146126Sym
open A146126Hist ClusterNumeric A146126Cert
def transpose (q : ℕ) := digit q 0 + 6*(digit q 3 + 6*(digit q 6 + 6*(digit q 1 + 6*(digit q 4 + 6*(digit q 7 + 6*(digit q 2 + 6*(digit q 5 + 6*(digit q 8 + 6*(0)))))))))
def revRows (q : ℕ) := digit q 6 + 6*(digit q 7 + 6*(digit q 8 + 6*(digit q 3 + 6*(digit q 4 + 6*(digit q 5 + 6*(digit q 0 + 6*(digit q 1 + 6*(digit q 2 + 6*(0)))))))))
def revCols (q : ℕ) := digit q 2 + 6*(digit q 1 + 6*(digit q 0 + 6*(digit q 5 + 6*(digit q 4 + 6*(digit q 3 + 6*(digit q 8 + 6*(digit q 7 + 6*(digit q 6 + 6*(0)))))))))
def orient (q o : ℕ) : ℕ :=
  let q := if o.testBit 2 then revCols q else q
  let q := if o.testBit 1 then revRows q else q
  if o.testBit 0 then transpose q else q

private def perm (f : W → W) (q : ℕ) :=
  A146126Hist.code (fun i => digit q (idx (f (A146126Hist.coord i))).val)
private theorem perm_spec (f : W → W) (q : ℕ) (j : W) :
    decodeQ (perm f q) j = decodeQ q (f j) := by
  unfold decodeQ perm
  let p := fun i => digit q (idx (f (A146126Hist.coord i))).val
  have hp (i) : p i ≤ 5 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 6))
  rw [code_digit p hp (idx j)]
  simp only [p,coord_idx]
private theorem positions (q : ℕ) :
    (∀ j : W, decodeQ (transpose q) j = decodeQ q j.swap) ∧
    (∀ j : W, decodeQ (revRows q) j = decodeQ q (j.1.rev,j.2)) ∧
    (∀ j : W, decodeQ (revCols q) j = decodeQ q (j.1,j.2.rev)) :=
  ⟨perm_spec (fun j => j.swap) q, perm_spec (fun j => (j.1.rev,j.2)) q,
    perm_spec (fun j => (j.1,j.2.rev)) q⟩
private theorem swap_actual (q j : ℕ) : actual (transpose q) j = actual q j := by
  have h := count_move (swap (13+j)) (fun _ => rfl) (decodeQ q)
  have e : decodeQ (transpose q) = decodeQ q ∘ (swap (13+j)).coord := funext (positions q).1
  simpa only [actual,e,h]
private theorem rows_actual (q j : ℕ) : actual (revRows q) j = actual q j := by
  let g := reflect (13+j) (by omega)
  have hi : Function.Involutive g.coord := by rintro ⟨a,b⟩; simp [g,reflect]
  have h := count_move g hi (decodeQ q)
  have e : decodeQ (revRows q) = decodeQ q ∘ g.coord := funext (positions q).2.1
  simpa only [actual,e,h]
private theorem cols_actual (q j : ℕ) : actual (revCols q) j = actual q j := by
  have e : decodeQ (revCols q) = decodeQ (transpose (revRows (transpose q))) := by
    funext p
    rw [(positions q).2.2,(positions _).1,(positions _).2.1,(positions _).1]
    rfl
  unfold actual
  rw [e]
  change actual (transpose (revRows (transpose q))) j = actual q j
  rw [swap_actual,rows_actual,swap_actual]
theorem actual_orient (q o j : ℕ) : actual (orient q o) j = actual q j := by
  unfold orient
  split_ifs <;> simp only [swap_actual,rows_actual,cols_actual]

def fusedOrient (q o : ℕ) : ℕ :=
  match o%8 with
  | 0 => q
  | 1 => digit q 0 + 6*(digit q 3 + 6*(digit q 6 + 6*(digit q 1 + 6*(digit q 4 + 6*(digit q 7 + 6*(digit q 2 + 6*(digit q 5 + 6*(digit q 8 + 6*(0)))))))))
  | 2 => digit q 6 + 6*(digit q 7 + 6*(digit q 8 + 6*(digit q 3 + 6*(digit q 4 + 6*(digit q 5 + 6*(digit q 0 + 6*(digit q 1 + 6*(digit q 2 + 6*(0)))))))))
  | 3 => digit q 6 + 6*(digit q 3 + 6*(digit q 0 + 6*(digit q 7 + 6*(digit q 4 + 6*(digit q 1 + 6*(digit q 8 + 6*(digit q 5 + 6*(digit q 2 + 6*(0)))))))))
  | 4 => digit q 2 + 6*(digit q 1 + 6*(digit q 0 + 6*(digit q 5 + 6*(digit q 4 + 6*(digit q 3 + 6*(digit q 8 + 6*(digit q 7 + 6*(digit q 6 + 6*(0)))))))))
  | 5 => digit q 2 + 6*(digit q 5 + 6*(digit q 8 + 6*(digit q 1 + 6*(digit q 4 + 6*(digit q 7 + 6*(digit q 0 + 6*(digit q 3 + 6*(digit q 6 + 6*(0)))))))))
  | 6 => digit q 8 + 6*(digit q 7 + 6*(digit q 6 + 6*(digit q 5 + 6*(digit q 4 + 6*(digit q 3 + 6*(digit q 2 + 6*(digit q 1 + 6*(digit q 0 + 6*(0)))))))))
  | _ => digit q 8 + 6*(digit q 5 + 6*(digit q 2 + 6*(digit q 7 + 6*(digit q 4 + 6*(digit q 1 + 6*(digit q 6 + 6*(digit q 3 + 6*(digit q 0 + 6*(0)))))))))

theorem decode_fusedOrient (q o : ℕ) :
    decodeQ (fusedOrient q o) = decodeQ (orient q (o%8)) := by
  funext j
  unfold fusedOrient
  have hb : o%8 < 8 := Nat.mod_lt _ (by decide)
  generalize ho : o%8 = k at hb ⊢
  interval_cases k
  · rfl
  · change decodeQ (perm (fun j : W => j.swap) q) j = decodeQ (transpose (q)) j
    rw [perm_spec]
    rw [(positions _).1]
  · change decodeQ (perm (fun j : W => (j.1.rev,j.2)) q) j = decodeQ (revRows (q)) j
    rw [perm_spec]
    rw [(positions _).2.1]
  · change decodeQ (perm (fun j : W => (j.2.rev,j.1)) q) j = decodeQ (transpose (revRows (q))) j
    rw [perm_spec]
    rw [(positions _).1]
    rw [(positions _).2.1]
    rfl
  · change decodeQ (perm (fun j : W => (j.1,j.2.rev)) q) j = decodeQ (revCols (q)) j
    rw [perm_spec]
    rw [(positions _).2.2]
  · change decodeQ (perm (fun j : W => (j.2,j.1.rev)) q) j = decodeQ (transpose (revCols (q))) j
    rw [perm_spec]
    rw [(positions _).1]
    rw [(positions _).2.2]
    rfl
  · change decodeQ (perm (fun j : W => (j.1.rev,j.2.rev)) q) j = decodeQ (revRows (revCols (q))) j
    rw [perm_spec]
    rw [(positions _).2.1]
    rw [(positions _).2.2]
  · change decodeQ (perm (fun j : W => (j.2.rev,j.1.rev)) q) j = decodeQ (transpose (revRows (revCols (q)))) j
    rw [perm_spec]
    rw [(positions _).1]
    rw [(positions _).2.1]
    rw [(positions _).2.2]
    rfl

theorem actual_fusedOrient (q o j : ℕ) : actual (fusedOrient q o) j = actual q j := by
  unfold actual
  rw [decode_fusedOrient]
  change actual (orient q (o%8)) j = actual q j
  exact actual_orient q (o%8) j

end A146126Sym

namespace ClusterNumeric
open Finset
structure Graph where
  size : ℕ
  code : ℕ → ℕ
  pivot : ℕ → ℕ
  val : ℕ → ℕ → ℤ
  ref : ℕ → ℕ
  top : ℕ → ℕ
  zero : ℕ → Bool
  val_zero : ∀ c, zero c = true → ∀ j, val c j = 0
def strictN {α : Sort u} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | x+1 => f (x+1)
@[simp] theorem strictN_spec {α : Sort u} (x : ℕ) (f : ℕ → α) :
    strictN x f = f x := by cases x <;> rfl
def hashCompute (hist : Catalog Entry) (nodes : Graph) (orient : ℕ → ℕ → ℕ)
    (parent q pivot : ℕ) : ℕ → ℕ → Option (ℕ → ℤ)
  | 0, mask => if mask = 0 then some (fun _ => 0) else none
  | fuel+1, mask => strictN mask fun mask =>
      if mask = 0 then some (fun _ => 0) else
      strictN (nodes.top mask) fun h =>
      strictN (q-(hist.get h).key) fun raw =>
      strictN (nodes.ref raw) fun e =>
      strictN (e &&& 16383) fun c =>
      let o := e >>> 14
      if mask.testBit h = true ∧ h < hist.size ∧ c < parent ∧ orient (nodes.code c) o = raw then
        let rest := hashCompute hist nodes orient parent q pivot fuel (mask ^^^ (1 <<< h))
        if nodes.zero c then rest else rest.map
          (fun tail j => (hist.get h).coeff j pivot * (nodes.val c) j + tail j)
      else none

def hashCheck (hist : Catalog Entry) (nodes : Graph) (bounds active : Array ℕ)
    (orient : ℕ → ℕ → ℕ) (index : ℕ) : Bool :=
  strictN (nodes.code index) fun q => strictN (nodes.pivot index) fun p =>
  if q = 0 then (List.range 6).all (fun j => nodes.val index j == 1)
  else if p < 9 ∧ 0 < digit q p then
    match hashCompute hist nodes orient index q p hist.size
        (eligibleMask bounds active q p) with
    | none => false
    | some sums => (List.range 6).all (fun j =>
        (digit q p : ℤ) * nodes.val index j == sums j)
  else false

lemma hashCompute_sound {hist : Catalog Entry} {nodes : Graph} {orient : ℕ → ℕ → ℕ}
    {parent q pivot fuel mask : ℕ} {result : ℕ → ℤ} (actual : ℕ → ℤ) (j : ℕ)
    (hinv : ∀ q o, actual (orient q o) = actual q)
    (hprev : ∀ c < parent, actual (nodes.code c) = (nodes.val c) j)
    (hc : hashCompute hist nodes orient parent q pivot fuel mask = some result) :
    maskedSum hist.size mask
      (fun h => (hist.get h).coeff j pivot * actual (q-(hist.get h).key)) = result j := by
  induction fuel generalizing mask result with
  | zero =>
    by_cases hz : mask = 0
    · have heq : (fun _ : ℕ => (0 : ℤ)) = result := by simpa [hashCompute, hz] using hc
      rw [← heq]
      simp [hz, maskedSum_zero]
    · simp [hashCompute, hz] at hc
  | succ fuel ih =>
    by_cases hz : mask = 0
    · have heq : (fun _ : ℕ => (0 : ℤ)) = result := by simpa [hashCompute, hz] using hc
      rw [← heq]
      simp [hz, maskedSum_zero]
    · let h := nodes.top mask
      let e := nodes.ref (q-(hist.get h).key)
      let c := e &&& 16383
      let o := e >>> 14
      have hc' : (if mask.testBit h = true ∧ h < hist.size ∧ c < parent ∧ orient (nodes.code c) o = q-(hist.get h).key then
          if nodes.zero c then hashCompute hist nodes orient parent q pivot fuel (mask ^^^ 2^h)
          else (hashCompute hist nodes orient parent q pivot fuel (mask ^^^ 2^h)).map
            (fun tail t => (hist.get h).coeff t pivot * (nodes.val c) t + tail t)
        else none) = some result := by
        simpa only [hashCompute, strictN_spec, if_neg hz,Nat.shiftLeft_eq,one_mul] using hc
      by_cases hg : mask.testBit h = true ∧ h < hist.size ∧ c < parent ∧ orient (nodes.code c) o = q-(hist.get h).key
      · rw [if_pos hg] at hc'
        by_cases hv : nodes.zero c = true
        · rw [if_pos hv] at hc'
          rw [maskedSum_remove _ hg.2.1 hg.1, ih hc', ← hg.2.2.2, hinv _ _, hprev c hg.2.2.1,
            nodes.val_zero c hv j,mul_zero,zero_add]
        · rw [if_neg hv] at hc'
          cases ht : hashCompute hist nodes orient parent q pivot fuel (mask ^^^ 2^h) with
          | none => simp only [ht, Option.map_none, reduceCtorEq] at hc'
          | some tail =>
            have heq : (fun t => (hist.get h).coeff t pivot * (nodes.val c) t + tail t) = result := by
              simpa only [ht,Option.map_some,Option.some.injEq] using hc'
            rw [← heq, maskedSum_remove _ hg.2.1 hg.1,ih ht,←hg.2.2.2,hinv _ _,hprev c hg.2.2.1]
      · simp only [if_neg hg, reduceCtorEq] at hc'

theorem hash_sound
    (hist : Catalog Entry) (nodes : Graph) (bounds active : Array ℕ)
    (orient : ℕ → ℕ → ℕ)
    (checks : ∀ index < nodes.size, hashCheck hist nodes bounds active orient index = true)
    (hb : boundsCheck hist bounds = true) (ha : activeCheck hist active = true)
    (actual : ℕ → ℕ → ℤ)
    (hinv : ∀ q o, ∀ j, j < 6 → actual (orient q o) j = actual q j)
    (base : ∀ j < 6, actual 0 j = 1)
    (recurrence : ∀ q pivot, pivot < 9 → 0 < digit q pivot → ∀ j < 6,
      (digit q pivot : ℤ) * actual q j = semanticRHS hist q pivot (fun r => actual r j) j) :
    ∀ index < nodes.size, ∀ j < 6,
      actual (nodes.code index) j = (nodes.val index) j := by
  intro index
  induction index using Nat.strong_induction_on with
  | h index ih =>
    intro hi j hj
    have hc := checks index hi
    by_cases hz : (nodes.code index) = 0
    · have hv : (nodes.val index) j = 1 := by
        have hx : (List.range 6).all (fun t => (nodes.val index) t == 1) = true := by
          simpa [hashCheck, hz] using hc
        simpa using List.all_eq_true.mp hx j (List.mem_range.mpr hj)
      simpa [hz, hv] using base j hj
    · have hp : (nodes.pivot index) < 9 ∧
          0 < digit (nodes.code index) (nodes.pivot index) := by
        by_contra hn
        simp [hashCheck, hz, hn] at hc
      cases ht : hashCompute hist nodes orient index (nodes.code index) (nodes.pivot index)
          hist.size (eligibleMask bounds active (nodes.code index) (nodes.pivot index)) with
      | none => simp [hashCheck, hz, hp, ht] at hc
      | some sums =>
        have hv : (digit (nodes.code index) (nodes.pivot index) : ℤ) *
            (nodes.val index) j = sums j := by
          have hx : (List.range 6).all (fun t =>
              (digit (nodes.code index) (nodes.pivot index) : ℤ) *
                (nodes.val index) t == sums t) = true := by
            simpa [hashCheck, hz, hp, ht] using hc
          simpa using List.all_eq_true.mp hx j (List.mem_range.mpr hj)
        have hs := hashCompute_sound (fun q => actual q j) j
          (fun q o => hinv q o j hj)
          (fun c hci => ih c hci (by omega) j hj) ht
        rw [masked_eq_semantic (q := (nodes.code index)) hb ha hp.1 hj (fun r => actual r j)] at hs
        have hr := recurrence _ _ hp.1 hp.2 j hj
        have hn : (digit (nodes.code index) (nodes.pivot index) : ℤ) ≠ 0 := by
          exact_mod_cast Nat.ne_of_gt hp.2
        exact mul_left_cancel₀ hn (hr.trans (hs.trans hv.symm))

end ClusterNumeric


namespace ClusterNumeric
/-- The lowest set bit is recovered from a residue modulo 1301. Each transition checks the selected bit before removing it. -/
def lowBitPos (mask : ℕ) : ℕ :=
  strictN (((mask ^^^ (mask-1))+1)%1301) fun r =>
  (((if r < 640 then (if r < 320 then (if r < 160 then (if r < 64 then (if r < 32 then 0x1d4a74b8b226291c1959097ab10a1399739a83963803538c86379088826590680264041cca80120c00000000 else 0x343ae86a9e8c25c96a323186c5578c7179ccb09690a91af59d1c4385b0a21e1980c4739f720f96cb201a004) else (if r < 96 then 0x6c7238f8bd74f8e9015c444f10ba2ec296210f60d9992c018d271cf864fbd302108a12de6e2c97bc0d478805 else (if r < 128 then 0x3ba06e608ec05f439b7a9f1a9188b49730aeb56673249ea3110bb16890bc854c724e4f3cd632d2764ba6310b else 0x7f05848b06450093e6a9d08f10ce4f3f046898583a1173b144404b8751375a2aca954f7e770360ec3c810006))) else (if r < 224 then (if r < 192 then 0x804d9090c8f3ea7c8383d82009f518ba50e60b02a4452709e586c2f7b7179e5c2a966c44e543e207070f119a else 0x5cd3d9118c56ce86205b1715f12421af32482a87dc7319e9cc5f3d09246b672b2e16c4f12b12f3f131c0590c) else (if r < 256 then 0xa07798181c99530a0b8ed2520c161d0f01cdc0ffaa07cc35533c6321e5a9df1746aa160ac2d680b33c12b25 else (if r < 288 then 0x492e7a3545227e2056e4b95f0ea549cde4b2d19c1acb2ff2ad56be02653be438373161ddbf8f33f60847b807 else 0x13efe55e16236045dda865090a05bca509d1358c79d15671e51d43466327d213f11c68d554262172c203da12)))) else (if r < 480 then (if r < 384 then (if r < 352 then 0x4e04e5b0a7a4ecc38af43089cf700c45f182f3245c2b0c12d0743127a672d4d43f63c41143c1d92a78c1d99b else 0x6a700d7236515a48866c901687da001f31fc1c49b3d9962405fb27e8ec8c9cdba69501d0ed82d1a415679c46) else (if r < 416 then 0x94c341372748982fc2f3d163924c4e9ae08d39958b2f1c22dd2393d5ec95cbe9303127e4274c824e031f210d else (if r < 448 then 0x122b9ce0cf74368919d8c6820da047a1981d030c1b1830a2c25244a6341106faf430e495a88ab1643f257c74 else 0x386f9e7f8d69f29a1adc6443a440f596b44cefdc397567ad599b059190565d82d782501835cd06d409967b26))) else (if r < 544 then (if r < 512 then 0xda145e41df9a4c11a101d6d932c534c30510612e8ee5a24aa1c831650b110500012603ca43715d2801a52a1 else 0x6706006e4ac0b6ab8bd3e11944cdcc4f02b72214b8387646311f8785b2e02420f48287f1dd8228103e271008) else (if r < 576 then 0x3da92a84b9f2db1adc6453450500a8082782b757e4ba712be63f3aa2eea5240cdf67e96903b476b0e11d6acc else (if r < 608 then 0xa02ad282c7a1b08ede24359f6cc8deca04d490d703f26ba3915c2368ccaa57fa6343e2e88eb092241f25ea13 else 0x29428044bfa6e6af5159635d66c4d1118404ed8a1866698124eb282546de8a9a5138b3a4d3cd77d2640429d2))))) else (if r < 960 then (if r < 800 then (if r < 704 then (if r < 672 then 0x876185f6cb50663a4b8313654f52131cc58ca6e37440418c7cca105000a21c7c1e12b258db1e40220f22b19c else 0x1509c4d593a98ad88f827b0549de2e30f83457d26c314bf13e6dbdd1e0066864605a6309783cd259231d142c) else (if r < 736 then 0x7952c8e49023c2fdc8aa7f9a91de4ea3360ce703fba76892a67687503e7726002e6dc34cb405699b3d10b447 else (if r < 768 then 0x77ad50abc04048b95113668142b8211231f43385ec919c82d52a9f7015004901f40de3fd180720a64dd863da else 0x482389538b80f49223493e5b6bdd492587045f95613190c629bf1fa1ec13d814c982c4a16100d3fcf953310e))) else (if r < 864 then (if r < 832 then 0x73529ced0d19e49bdb02752bb1340b8c091417c73bd2532c75434940742795d9af76811dbc4e731cac91cb30 else 0x1bc619a80b195d29536c4b0bac6c4e045560381232f52f8620269267c6d49718ac1982cdff8fd26b2c1fac75) else (if r < 896 then 0x412248a3ae869270a7f4f86b4870f522570ccf19a8c775f0443536959c240e021a67503c4740d30461251b19 else (if r < 928 then 0x900cf903357758cdc6d85a2f2325cb95a52cec51f2d890704ddd4079c21b1e3cd1682dac528274b8b421c327 else 0x2a4710d33e8109402820d77873e8de2695bed715bc655fc8788e1119787b28416c71689ca7bc05f6e223e976)))) else (if r < 1120 then (if r < 1024 then (if r < 992 then 0xa16b497792b7430e9f60322deca612ac58da82cc980071c250da8108aa52444372454ba8d0a01284d2ceaaa2 else 0x23e1b917852616f24e41e022934e4e3050fcd0e7601e97edb4b3ccc42a29cd54c43de0a62dc1949897a6d0ef) else (if r < 1056 then 0x574ecdbb98d470901530798d0b6948b81557215be8f5603055609fd4caef0ab023443024208f917938d2a009 else (if r < 1088 then 0x37ece446981944375a7cad4d81704daaf48a5ec263e25c432dff1347e8e64eccf16be5700b4891cca6142839 else 0xa0ee28a72fa8f91fd02bab1b45e1cb29547b209dcce078cd005225b86e820a33489fad64f4b85668eb834acd))) else (if r < 1216 then (if r < 1152 then 0x3527ba2d24b9b3429773a07d65ba1246c324e34da45410e8a4d01413a8544d2883a06f08ddade56cbf48dcbb else (if r < 1184 then 0x3b0d780a8e5508ae5bb23754b19d482aa6f8c01602642aa880200bb4a64791730a38e44e4d87d9d72f8b3214 else 0x349408dd2b5235418a6c7b408365caa3c770f1451c3628b3f0f43330d06f8464a169c9ac4d244096b85febf3)) else (if r < 1248 then 0x116d344c84a7f875c0a2836eaa9147b7b57e5501fa5245a71a4d4ea2ca6a22ccd85dafaa11991366218cf9d3 else (if r < 1280 then 0x37052dc98a13cc2284c3fb026dd1472be07c8b24c9648b0bb2111b233c68cdc91929880dca3b7144510f3867 else 0x289514e4145c1f722259464978406ddc91e512e0494683d93115e1099d))))))) >>> (11*(r%32))) &&& 2047

end ClusterNumeric

namespace ClusterNumeric
def nodePack0 (i : ℕ) : ℕ := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x20100000000000000000000000000000000000000004000000000024444404440440000000000020000200101dba72e1bb466c98ad58ad2972c54a11203c70d18284880e18101007000000 else 0x20000000881a168001e0a0080014000000000000480800000500000666222222020004440404400440000055b514f4d4b4543413f3d3b2ce4d69c908e8c8280484644423c3a38362c2a1e008000041) else (if i < 3 then 0x10000012020000000000080000000000000000000002000000000000000000000000000666666664406404444444404440240471e3458301fbe7ae9cb86ecd931549119e3a70d9a2e58a94263c70d0070000ef else 0x28000000000000000000000000004000380c00000080000000000000000000012666666666666064666666666640604678b0db9d363458901fbe7ae1bb154a52234484e1b3464a942638686007000137)) else (if i < 6 then (if i < 5 then 0x64666440640444444444044042266667d77eedbb33e6cb9305fbd465ca93162438505ebc76e93a62a3838600700019a else 0x40444404444400666606046666440605c1b3b18b7b6d6b4337352725229e9c72666456544a482e2c1e1c12100e0c0200800021c) else (if i < 7 then 0x888888088080888888088802880202852d4b32a4a7294a32849925c9522c891b46b1845f1745b164531444f1344b114431043f0d43309800a0002fd else 0x80400000000000000000000000000000000000000248888888802888028802888888888894d413f33312f272523211f1d19171513110b0907046462561e1c1a18100e0c00800056c))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x48280200000040200000000000000000000000000000008040000000000000000000088888888668660688444844402440241ff5cf1be796385f5d54c91b8b2aa2681e71a61640e30a0806000613 else 0x50280000000000000000000000090080402000000000000000000000000088666888888668666888886688666669a71e2c36e4478d1603f7cf5cb86ec52233a70d9a3258a942638687007000653) else (if i < 11 then 0x200000000000000000000000000000000000000000000000008000000000000004444444440244024048888888880289325c47cf5e386ed9ab466c17ae5aa54274068c982e5099222407810070006bd else 0x5804000000804000000000000000000000000004000705804000000804000000000008888888866886606488888884886640705dba72e1a3364c582d58ad5254878e972c4480f1c284880e1810100700070e)) else (if i < 14 then (if i < 13 then 0x78000000000000e07048000000000000000000000044444402440488886668888888668667dbaf1e1bf76dd9a7467cd660b970c582a3a5cb15283c70d1820386007000756 else 0x6888888664060484444886440640444586a4e9b325c5890dfbe7ae1bb054a5223448501c3668c95284c3050070007cd) else (if i < 15 then 0x224844440444444440488668888866102406fea90621404d132459143b0ea380de370da340ce330ca19062150520b01c068100380c02800a00082f else 0x88888802880280228880800880288029cbc9c3c1bfbdbbb9b3b1afada5a3a194a862605e5452461a1816140e0c0a08008000a34))))
def nodePack1 (i : ℕ) : ℕ := (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0x88866688888666668444444024020289af564c78ae488f1a0c07ef9cb864952234478e9c3668b15283c701007000b1a else 0x6444444440240202888888888028802708eee2e0dedcd4d2d0ceccc4c2c0b6b4a69a9896948e8c8a8886847e7c7a78008000ba0) else (if i < 19 then 0x402048888888888866666888888886675f5d5b514f413f3533312e7472706462605e5452462c2a281e1c1a100e0c0a008000c25 else 0x86686664444888866064444444444403427ce952644276d5a2e5ab13a64a90f9e305c8901628488080c101007000cd8)) else (if i < 22 then (if i < 21 then 0x886440604444444444402404888888895d5b59514f4d4b413f312523191715130b09070502faf8f6e8641c100e0c0a008000d29 else 0x44444044444444048888448886664445036fb61a2d064b2176b55a2b95aac53295487f2d9546e31158a4502210880340d03818009000dd8) else (if i < 23 then 0x80280202666440202288028020200203b2d8ec359abd56974927934820b0481c09fafc7b385c0df6f369b2d869b48560703004009000f48 else 0x88888888802886664444402022888889c1bfb5b3b1afa7a5a3a19e9c9a8c8a7e5654524846444238362a100e0c0a020080010fb))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x2844444444402028848864444442023b1d84f633137abbdd0e773385c0df6f365b0d1659047238180742c150a03c1c0c038180090011e2 else 0xaa06484844288882020220202284444574374173f73ca4aa0289a8526e66e46d469e69c69269068c6826805325305244ea4e84de4dc4d00ba06601e012002000c00139a) else (if i < 27 then 0x20000002010000000000000400010000000000000000000000000000000000aaaa6aaa6aaaaaa60a4444440aaaaaabb1afad5344fefcf0eeb6aaa8a69c9a988c62565452504644421a0e0c0a0802008001f3c else 0xaaaaaaa0888028806606a00444444aab1422544988910e214418810f61e43b8750e61b4358690cc378680ce130228440540a41402304408403005000b002015)) else (if i < 30 then (if i < 29 then 0x4940000420d0086c000000000140200000020c0000000000000000000000000000000000a6aaaa6aaaaaa6aa68aaaaaaaa0440411d0ed4c8c6bab88c807e7472706e66646256382c2a28201e1c1a18100e0c0200800246d else 0x19006aaaaaa444024404aaaaaaaa08880672a4bc76d9ab466bd72d58ad4274c94c12224060b1424405080c10100700251f) else (if i < 31 then 0xd800020000000000000858040000804000000000000a00000000b0000002010000000aaa666066aaaaa68066aaaaaaaaa8069a71e2b75294d9919fb970dd8b054a54223654a131e3868c0e1828400700256a else 0x480000000000000aaa8806aa444440aaaa88880a6666667c37e9d18b0e09b323c68afdf3d528d1213a70d9a325c80f12201010070025e0))))
def nodePack2 (i : ℕ) : ℕ := (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 0xaaaaaaaa02aa0280264a88a6aaa86ab99655926479163d8ee398de358ce2d8ae2989e1f8761b8395c45108418a81e854148440d82603000a002651 else 0x200008040100000000000804000000000000000000000000000002aa028066aa66aaaaa6a6aaaaaaaa0a167615f5d5b53514f02bcbab8ac74727066646258562c201e1c1a12100e0c02008002989) else (if i < 35 then 0x80400000000400000000000000000000000000000000000000066aaaaaaaaaaaa0240204aaaaaaaaa10a0bb74d19b262b96ac569d325488cf9e3a60b901e284880e0c101007002a3d else 0x3000000000000cc000c01800020200000000000000000a0580000000100400000000000666666aaaa6a6666666aaaaaaaa6aa675eb509f3a43b6ad19b25ab15aa4c9521e2e4480f1c284880e0c101007002a84)) else (if i < 38 then (if i < 37 then 0xb0000000000000000000c40202404aaaaaaaaaa028806666666666ab5eb52a3421c27af1dba6ed9ab466c97ae5ab1529508d121406cd07007002adc else 0x13008000100800000000000120a0000000000000000000000400000000402000000000aaaaaa666aaaaaaaa8066aaaaaaaa4458eedcaf5aace8d01cb866c98ac56a92234470a8f1c344880e18101007002b34) else (if i < 39 then 0xb0000b0502c000000000006aaa444444aaaaaaa88880a6aaa6666714faeeece2e0dedcd0ccb2a6a4a29a98968e8c8a888682723a2e2c1e1c100c008002b9e else 0xaaaaaaa0202aaa44aa888aaaaaaaaaa92d4b32c4a929ca5264972548b222167097a5b96c49924469184590e2e872198640a81e0481003800a002c30))) else (if i < 44 then (if i < 42 then (if i < 41 then 0x2022aaaaaaaaaaa02a0202a66aaaaa1b1afa5a397898785837d7b79776f6d6b69675f5d5b514e6462561e1c1a100e008002e9f else 0x666aa666666aaaaaa66a666aaaaaaaabe7c70ad56a4e9b323c666c98b056a94a8488d11c1e3868c101c301007002f78) else (if i < 43 then 0xaaaaaaaa0224aaaaaaaaaaa02a026667325ca8d1623f7cf5e3660bd4a84e8d1214070d9a3260a13243038600700300c else 0xaaa028666666aaa666aaaaaaa6a666ab43413f3d3b332f292716c4c29c8e8c8a7a6e54484644423836322a28261a0c008003059)) else (if i < 46 then (if i < 45 then 0xaaaaaaaaaaaa6aaaaaaaa424aaaaaaaba9a7934b02f6baaea2a09e908072665a58564c4a483c382c1e12100e0604020080030fe else 0xaaa002666666aaaaaaaaaaaaaaaaaaabb86dfb4ed1b16c38460f80dc971dbb615835dd3d4ed314b9983f0b42a06c18054148180300a02000a0031d3) else (if i < 47 then 0xaaaaaaaa2a66aa666aaaaaaa022aaaab037eb7db2d268b2d94c2389c0d04d261107e3e158a8522811888381b0d0500e0602810009003544 else 0x68a444440aaa88880aaaaaaaaaaaaaabacbabfa95a89a87a85a79a77a75a41a3fa3da35a33a31a2fa2cb88b401f81b01a416815c14e1201141081060fa0f8000c00366b))))
def nodePack3 (i : ℕ) : ℕ := (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 0xa4400aaaaaaaaa0288064a88aaa6aaab3c6764eb9d53926b4d59a133e674cd99332263cc698b30a60cc097e2d84908c1160c81882b05402003806000b0043d1 else 0x7e9184a9e0009414030c00400000002c00000000814000000000000000000888066aa6aaaa66aaaaa6aa6a6aaaaab53514f4d4b4900f4f2b8acaa9e9c906462585654524a48463c3a1c100e0c020080048c3) else (if i < 51 then 0x240000048000000000000000000000000000000000000000000000000000000000066aaaaa6a606806aaaa4440404aaaaabab257ad4684f9d264478d0a0c066b562b4c952233c74e09100c101007004970 else 0x2c00000005800010000000000b00000010000000aaaa44aaa8888a6666aa6666aaa666617d7b35332926ece0ded4d2d0cec8baac9e8e74726456463a2c201e1c100e020080049db)) else (if i < 54 then (if i < 53 then 0xaaaaaaa0aa00aaaaaaaa0aa02a0206aba1683a067f9de759ce719a667996599263d8ee398de2f8b62b8a62187e1d86e138460f8160212000a004a9f else 0x4020200800000000000000080400000000000aaaaaa0aaa028066aa6a6aaa6aa6a66b4f4d4543413f3d373533312f272522d6908e8c8280484644423a38362c2a1e008004de7) else (if i < 55 then 0x28120000004040000000000000000000000000000000000000000000000000000006aaaaaaa6a666066aaaaaaaa040204ab6ea4e9b324478d1603f7cf5c3762a94a44688e9c3668a942638686007004e8f else 0xa0d80000002a008060000000002e0083404000000000000000000aaa88806a6666aa66666aaa666666667ab4e8c98f161c17ef5db951db466c95aa485c8901e384880e18101007004ef0))) else (if i < 60 then (if i < 58 then (if i < 57 then 0x210000000000000012090000000000000000000000000000000000000000000000000000aaa666aaaaaa666aaaaaa44404aaaaabfbc77edbf3daa94e74d992e1bd6cc17aa52a11a24280c8c1618284007004f5b else 0x2a0502400a0aaaaaaaa0202aaaaaaa4aaa888aaab84e1179de578ddb765d7735cb725c76f5ba7b19854144508fc3e8ee2d0a82989a26096240480f000a004fdf) else (if i < 59 then 0xa02a022aaaaaaaa0aa020266a66aaaaba5a3a1999795897b6f6d6b69615f5d5b53514f4d4341349e565448100e0c020080052ee else 0x6666a6666666aaa6aa6666666aaaaab413ef0eedeaaa8a69c9a968c8a6462605e5654524e46444238361c100e0c0a0080053c1)) else (if i < 62 then (if i < 61 then 0xaaaaaaaaaa66aaaaaaa24aaaaaaaaa03c7c5c3b9b75b12cabeaea09082766a68665a58483c3a2e22201e1412100402008005466 else 0x888aaaaaaaaaaaaaaaaaaaaaaaaaaaab27e93ec9f0aca54129d9474a2e51028791a488a43f1c78e386d636a1b28d9013a079039815409e049015809404801e0038004000d00554e) else (if i < 63 then 0x30500000000000000000000000000000000000000000000000000000000000000000000a6aaaa66aa44040aaaaa08806aaa844b61ec3563ac5576ae55baab4e29bd32a634c295d2aa2b45287d0ea1b43284507a0d4143c04e08c0fc1101b000b0067d3 else 0x1c0000000000000000000000000000000000000000003fc3a273c82c0064a8aaaaaaaaaa4444aaaa88806aa6ab220ab93325849c7e8d31a42bc548a814e2144207f0fc1f43b0610b61682c8540a61482884f05609412001000b006d60))))
def nodePack4 (i : ℕ) : ℕ := (if i < 72 then (if i < 68 then (if i < 66 then (if i < 65 then 0x4000080000000000000000000000000000000000000000aaaaaa2806aaa6aaaaa6aaaaaaaa0a03c7c5c3c1b7b5b1a9a7a55b130502cabebab0aea06866582e201e12100e04020080071ee else 0x51241e020000000000000000000000000000000000000000000000000000aaaaaaaaa666aaaaa666aaaaaa024aabb3a7a5a397833af2e6d6c8b8aa9e908e82807064564a48463c382a281c0e020080072d6) else (if i < 67 then 0x1e0f0000000aaaaaaaaaaaaaaaa6a6a0aaa002aaaab51ea0d3aa7348e8b4f99e53ae49c6f8970fa10c1a826ee5cab946c8d8da3b46680cfd9cb3814615418807000b0073cc else 0x170000000000000000000000000000000000000000000000aaaaaa4aa886a6aaa6aa40aaaa8806abd08ca264832338f6c7ae3bf1a58cbc62630f18186cc356123083840c1fe07b03b817c0a5feafe77f2bf8dfb2fd77eabf48090000d007937)) else (if i < 70 then (if i < 69 then 0x2200000000000000000000000000000000ccccc0ccccc02402466aaaaaaaaaaaab02dc0b502b40ab02a409f027407301c406701940630184059015c0550123ffe0cf82ae096821206f81bc06c01ae03f80aa018800e0030000e009640 else 0xcc4402cccccccccccccccccccccccccd5f5d53514f4cf2f0e4e2e0d6d49e9c9a98908e8c8056544a4846443a382c0200800b69c) else (if i < 71 then 0xcccc6cc66064cccccccc66c0604ccccd5274d992e3c68b11fbe70c582b54a5223448501c3668a941a1c30500700b74c else 0x10482c02010080000000000400000000000000000000000000000000000000000000000cccc440404444cccc66cccccc66c666d5d514f4d413f3d33312f0907049c8e8c7e7a6e54484644383634322a28261a00800b7a1))) else (if i < 76 then (if i < 74 then (if i < 73 then 0x1c00000000000000002c020100000008888080202c4c44cc6ccc6064cccc465a769199e6598e5995e5592e487798a6217a5b0ba2b09c2087219062158541203a0b82c0781003000a00b85c else 0x6cccccccc0202888888888888888888997897d7b796f6d6b5f5d5b514ef0eee2a8a69a6462565452461c1a100e0c0a00800bbab) else (if i < 75 then 0xcc6ccc6666cccc66c666ccccc6cc66670300f0bab8acaaa89e9c767466646260585654482e2c201e1c1a12100e0c0200800bc7c else 0xccccccc66c666ccccccc66064cccc4417ac57ad5684f9d364c88f05d3466b562b4a9119e3a5c80a122010100700bd31)) else (if i < 78 then (if i < 77 then 0x4800000100804000b0080402000000000000000000000000000888cc44ccccccccccc4c44c44ccccc6795e559232eb9adab6226779d2741c26297e5f1424d9344a126461083e8ee3b02e0801e0701003000a00bd9c else 0xc44cc6cccc666cc0202666cc66666023c0dd6e66b3496446210b85422070277ba1bede6cb60b65a2a0e470371b0c4602a0381800900c168) else (if i < 79 then 0xc0c0a4020a02004ccc4cccc4cccccccd1c78e347163811a98d1c68a34319c8bfc5fa2fb1798bc2f58dc86122f717a0a2c1ce07e03d81b004e015009004601c00d8018000d00c329 else 0xaaa0ccccccccccccccccccccc0cccccd110f0d0af4f2f0e8e6e4dad8a2a09e9c949290845a584c4a483e3c1206040200800d4f4))))
def nodePack5 (i : ℕ) : ℕ := (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then 0xccccc0606cccccc06c06440404aaaaabeba73e5b35eacb92bd6a13e4c88f1a14180952233c74e09100c10100700d580 else 0x10000000000000000000000000000000000000000000000000000000000000000000000406444aaaaaccccc6c666ccccc66066d3f3d3b04f8f6c0b4b2b0aea89a988c8a867e7c7a6e5452464436343228261a00800d5fb) else (if i < 83 then 0x2000000002010000000ccccccc802280202a4cc066cc66ac407ba6e7b96d9a8693a468592e498f60580e017ddf4709b42e8ac2789c2406616054120120400400800a00d6bc else 0x40204aaaaaa880280ccccccccccccccdfff7df1df86ad38f161b96ed59ab5284f9d3644782952233c7410100700da35)) else (if i < 86 then (if i < 85 then 0xc6666ccccc6c666ccccccc66066aaa03d39f2dbb2fd8af4684f952644276d5a2e5ab1325487cf18122010100700dab8 else 0xa4402404aaaaaaa880ccccc66666cccd82ddab362a53a515fbe7ae1bb662c17ac56a92a44688e9c2c2410100700db32) else (if i < 87 then 0x90000400000000004020080402000000000000000000010000402000000000000000000ccccc66ccccc668066aacacc80606aabe7c72e3af4e3ad3e7488f1a2c180fdcb258ad2a44674e1b2c5438100700db93 else 0x180080400000002c140000800000000000000000000000000000000f0480000000000016acc86aaaaa86a4444aaaa888cccc66cd5d5b4d3f2f15090704f8f6e6beb2b0aea4786c6a685e5c5a5446443632260c00800dc0d))) else (if i < 92 then (if i < 90 then (if i < 89 then 0x500000a0202cccccccc2222aa44a888ccc6c676f5bb6e5af6b54f5354141d053ecf92945d1441502196508ee3b0a6268982588e1c8641503a03000a00dcc8 else 0xaaaaaa020666cc666ccc66666662022bb5b3a9a7a59997958b7f7d713b392b291cf2f0e4e2e0d6d48e8c80443a382c00800dfac) else (if i < 91 then 0xc666cccc66ccccc6c66aaaaa02024aab2719170af0e2e0d2c4c2a89c9a8c8a887e7a6e5246444236343228261a0c0a00800e087 else 0x80400000000000000000000000000000000000000000000000000000000000000000accccc866aaaa404aaaaaaa080ccc66d191715130906faf6eadcd0cec0b2b0a2887c7a786e6c6a685e5c545246423600800e11b)) else (if i < 94 then (if i < 93 then 0x2010000000000000000000002400090080000020080400000000400aaaccaaaa4aaaaa888cccc6ccccc66cda59b9997956b5f535145170b08fefcf0eeece6d69e9070564a3c3a2c281c0200800e1ac else 0x2c04010080014a02cc6662a226662aaa4aa888cccacabf3fc1eff1dc6f0bae6b798e2b86e0f5a56756c767e1a457150451083f0fa3e0f0270541204603000a00e27f) else (if i < 95 then 0xaaaaaaccccaaaaaaaaaaccaaaaaaaaabdceb6e365b1d5df2b13497442150481bb1cce06fb65b05c2a8e06431150501c0d0381800900e667 else 0xcccc0ccc00c0000ccaaaaaaaaaacccab6ef6ab6a96a769d66566365765564960f60d6015b9570abca74a2ca20a129e49d89ca9bc87c83482812c09004803c000c00e849))))
def nodePack6 (i : ℕ) : ℕ := (if i < 104 then (if i < 100 then (if i < 98 then (if i < 97 then 0xc00006a4cc066ccc0606c06c06cccccd28e4f47a8a0600bf9642ba3806c8d21a232c5b0b515e2b8568a814e22c420830c21802f80800e01802801000b00f3c1 else 0x208880cccccccccccccccccccccccccd5b5119170b0900fef2f0eee4e2d6acaaa89e9c9a908e585654524a48460e0200800f865) else (if i < 99 then 0xc6c6606ccccccc66c066ccc66c060641e7c73e5c766bbd76bd6ab427ce9b2644782c962b54a52a44678e8100700f913 else 0x80002010000000000000000000000000000000000000000000000000000000000000accac06806a44aa888ccccc6cc6666cd19171509070502faf8f6ceb2ae7c7a6e6c6a6462565452504846444238360e00800f98d)) else (if i < 102 then (if i < 101 then 0x80000000000000010080000000000002000000002000000000c6c8a84ccccc66cccc6c066ccccc0607047e385b4bd5b24cd6642e970ac54271047233190c0582b150902e160783810070300400900fa2c else 0xc6c66020202cccccccccccccccccc22d8e6378b62b87de578dd975d9163d7b5e5775ad2548d1737cdd36cd133c9725493224871ec32fa800a00fb37) else (if i < 103 then 0xaa0280ccc6cc66ccc6c66ccccc6c6ccd0b090704fcfaf2f0eeece4e2e0d49e9c9a988e8c805654524846443a380c0a00800fe54 else 0xcccc606cccccccc6c066aaaa40204aabc786bd5a7263ab3e74d99223c68b0603f72ad5244674e1b2c5438100700fedf))) else (if i < 108 then (if i < 106 then (if i < 105 then 0x4aaa880ccccccc6c6ccccccc6c6ccccdef0e0bf6acd8ad56a539d3664b8d1592b54a52234484e1b1c2038100700ff51 else 0x20000000000080804010080000000000004000000804000000000000000000000000000ccc66cccccccc66acccccac0686a444100fef2eee2c8bcbab8acaaa89e9a8e747270666462585654524a461e100e0200800ffcd) else (if i < 107 then 0x1214000241200000000000000a816000009c1402222cccccc4a88ccaaa4aa888cccccd75dd5725815d4cf334c121c851e26687a12841b257916429082d06e1b0601785c158481183a00800a010054 else 0x6c602022a202c6c66ccc6c66ccc6c6c7b1a7a56b695f5d5119150b08f2f0aaa89c666462605654481e1c1a180e0c02008010362)) else (if i < 110 then (if i < 109 then 0xa020cc66cccc66cccccc6c66ccccc6cd0b0906fcf2f0eee2acaa9e9c9a8e6664625856545248463a1c1a100e0c0a0200801043b else 0xccc6c6ccccccc6cc66aaa0224aaaaaabf7c77ebc37e2b96ed59ab528cd992e2b160a5427426ca0e1a1c3050070104c1) else (if i < 111 then 0x160b0100006000000402000000000000000000000000000000000000000000000a88cccccccccaaaaaaaccc6cccc66ccd3396cb251047f381b4bc5b2c15e924622cdc68339809e4e2691458241187036150400400901053f else 0x480000090000000cc6cccc6c6020222c66c6c66cccccaabf17c3ecf7ddef71dbf6bd875fc6717c370bb0eb78460f80dc971dbd6edae661443f0f02a09c03000a010673))))
def nodePack7 (i : ℕ) : ℕ := (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then 0x66cc0c00aaacccccaaaaaaaaccaaaaab07b032ee6ee4ed8e9ee90e3cc40bf8bec2f82b02a426825c2142082061cc1c01be1b21b01000b807006405601c00e000c010aaf else 0x66c6066c066c060cccccccccc0cc0007442854f49e73b6764e6995326644c294d27e4f47b89912e234458890fe1142183906e0abf87eefc5e6801000b0112f2) else (if i < 115 then 0xccccccccccccccc066c6cc806cccc66114227c4b89512621c2784d0961041f7f8fec730df1b035c688bc15a2484888b1142240a80e01a01c03005000b011803 else 0x6cc66ccccc6c66cccc66cc60660280cda199979589615f5d514f4d4341350b0906faf8ecb4b2b0a6a4985e5c180a02008011c54)) else (if i < 118 then (if i < 117 then 0xccccc6066ccccc066cc0606a0ccccccd615f5d53514f4543371b190d0b08fcfaeed2c4b4b2a8a67c601412100e0402008011d25 else 0x80000000000002010000000000000000000000000000000000ccccccccccc6c66ccc6ccccccc6c66cdc36b99ce719962b8a61c7e1ea771cc6c9845e15e539404c05615048118440e8380d02c0a01c00800a011ddc) else (if i < 119 then 0xc60602202cc6c6cc66cc6c66ccc6622d3298cb2570e86c1dc8e36cb61aed268abd5cad53a2d14894220cfa6733180be591a82c009012163 else 0x4aaa80ccccc6c6ccc6cc66cccc6c66cd4d251715090700fefcf0eeece2e0aaa8a6a49c9a988c62605452504644380c008012296))) else (if i < 124 then (if i < 122 then (if i < 121 then 0xcccc6c66ccccccc666ccccc0606a40210d0b00fefaf2eee2c8c6bab8b6aaa8a69a8e7270646256545248461c0e0c0a00801233d else 0x70000000001509800030180000000000000cc6c660222c66c66caa88ccccc6ccccdfa7ddf67cff37c1e1f85de7319fe7d9c6378d628c3aba87a1083a066c96a5795c4f0561505211800a0123c4) else (if i < 123 then 0x20000000000000000000000000000000000000000000000000000000000000000000000ccccccccc6c6ccc66ccc62c66cccc66d543f4eb364d634ad2288a1a76892227f1ec7a9da739b46918861932350d2318481183a0e0360a800a0127b9 else 0x14666cccccccc066066cccc0c00ccaaaad09983dc1d5ffeffe7febfe5ff0fd45e12eed768bb35d6ae41712b655752ba55c6ae256e2afd5705cc26412908e64562279120000d012aaf)) else (if i < 126 then (if i < 125 then 0xcccc6066c06666cccccccc6cc66ccc671285c2a09027ebf1ece06cb61a4ae4510474391c0dc6632188c0582b150901e0e03818009013b4e else 0xcccc6cc66cc6666ccc6cc6c6c666cccdb4d9ecb63b0d66af55a4c461f0d80bd571c2e06fb79b4d96c34da4af572a1080703004009013fbc) else (if i < 127 then 0xccc6c66ccc66c66c66cccccc6c66cccd7aaf4de8bc16dedb58ca2344287d0ea1137e6f4b486f0da180db1a834c668cc18c2f8548940e000c01001000b014174 else 0x3c00666ccc66ccc666c0666ccc6666cc0ccd85bc18e036f33798bc8de26ebf6bfb5f5ae2d6f6b1b46d79a4e9273936c9263551a38d146863371718a6c3461a0bb42f40360000d014837))))
def nodePack8 (i : ℕ) : ℕ := (if i < 136 then (if i < 132 then (if i < 130 then (if i < 129 then 0xccccc6c66c66ccccccc6c6c666c6c6cd8758697cb4674654554034013ad2b32b12a4bfaa4aa3a89689488888688487a8788328308247dc6e26e06d66d400e000c01609a else 0x90000000000500800000080000020002802000000400000000000000000000000000000c6666cc6c622ccc0202ccccccccccccd2793496411f8240e04fd7e3edeae06fb65b0d769344ee712a14c9a2b150a4460703014009016cd5) else (if i < 131 then 0x681e000025814090000000000c9b85002050040000000c4066f0c8040000000280044ccc6ccccc60cccccc624cc444c66cd7ab9415fcf77736db4d36933194c55bac560af54aa14ea04d235188642a10481c0b004009016e02 else 0x480414010785050180886424020002414010080000000000000000000000000001000ccc4ccccc44c8ccc888888c8888888c5420c34becbe0bdead8a90a3c9f49e89e689888885084484284083476271a6d66c669068e67e6725224dc4da4ce010000c016f83)) else (if i < 134 then (if i < 133 then 0x10000000000000000000000000000000000000000000000000000000000000000000000440240aaccccccccccccccc0c0202cc519b8bfc5fa2fb1798bc456e2ab1498a4451e28514189dc47e23d11d88c445e1f70f4879c3b61950c985342961050810150018000d017a65 else 0x9000000000018240200000000002000000001000000001000000044aaaaacc6666cc6606cc66064aaa0216b6935332725230afefaf0eee2b8aaa8a69c9a7062605e5452461c1a0e0c0a008018c01) else (if i < 135 then 0x1024000000000000e0b00400000000000180182802000000000020002802000000000accc6064aaaa064aaaa004aaaa404445695345373329271afef0eee2e0ded2b8aaa89a988c8a646254524644420e0c008018cb7 else 0x800000000000000000000000000000000000000000000000000000000000000000000680202a802ccccccc220202a4444aabd8f61d571bc670fc36d5b26c7b16afab6a19664d815b15a55d48d2145d142688c158461100e00800a018d6c))) else (if i < 140 then (if i < 138 then (if i < 137 then 0x120002400000500000010000002010000002aaa4224aaaaaa228ccc66c66666c66673327251917150aeeece0ded2d0ceccc4bab8aca89c646260565448100e0c02008019140 else 0x7c8b80000002d4380a0580000001e078520305004000000000001601804320000000008ccc66cccc668ccccc6688aaaaaa6889251f0f00fcf0c8c6bab8b4a89c8280727064626056543a382c2a1e1c180e0c0080191e8) else (if i < 139 then 0xe5e8ec0200000d00e870680402000000000000000000000000000000000000000000000aaac88aaaaa888aaa444444aaaaaaa890d00feeeded2b8acaaa89c9a988a706260565452484644281c1a100e0c0a0200801927b else 0x186400000000000000000000000000000490000000d4000000002224a888aaaa44444aa8888ccc8a6896edb96b414a7a5692a486f196509403e8ee3b0ea378dc298a4268982589423872190540e81803000a019308)) else (if i < 142 then (if i < 141 then 0x80400010000000000000000000000000000000000000000000000000000000000000aaaaa222aaaaaaaa2266622aaaa2226bd7eb7579fcee6f338db9d9ecb59abd569749a3d1642cd3c7a3b9c2d969b49a0cb652500090195ec else 0xb1186400000000016000500800000000000000000000000013c00510000028190100400aaaaaaaaaaaa2aaaaaaa88c6c6aaacabf9edebdfdddbb1a599979593835d514f4d43413f3532e4b69c6e54484638360080197c9) else (if i < 143 then 0xb0502800000500000000000096340016830aaacaaaaaaaaaaaaaaaaaaaaa88cc6ab5f6bbd76a3b3e66accf9912c655ca5949275febd97a640c6c8b515e244458670c21802d0590aa0ac0d007000b0198e2 else 0x6c6066cc060400cccccccc0c0aaaaaab8cf8a389f89589388785d84f84d84b84183f7f97b17477457437397376f36f16ef6e56ab69ca74a2ca2009004803c000c019e65))))
def nodePack9 (i : ℕ) : ℕ := (if i < 152 then (if i < 148 then (if i < 146 then (if i < 145 then 0x400000000000000000000000000000000000000000000000000000000000000000606020ccccccccc06606a4044ccc66072aa52ca49032023dc4b89511210c20834ff1fb3d21b2360690af15c24c4608b1141a00780e01001c03001000b01aad2 else 0x24040a008000000000000000008000e01000001600000000200008040200000040068aa80688244ac6c666c66666ccc6661ebdfb7b5a7a5a399975b535126f2f0e6e4e2d69e9c9a908e8258564a48463a00801af7d) else (if i < 147 then 0x90100000000000000071c808620b000000000118041a180080000000002416020002802aa844a88ccccc6c66cccc66068cccc817d6d5b2518e0d2d0c8bab8acaaa69e9a8e74726456545248463a201e100e0200801b073 else 0x14000003000000000400020000000c6c66c666c60202cccccc6c868aaa889e0f81cef39cb6e7b96d9a7693a464b925f77d5df775353b0ba2b09c19858150480b81e0481001000a01b144)) else (if i < 150 then (if i < 149 then 0x180b00004000001004000000000020000800000000000000000000000000000006c6cccc66cc6c66ccc606a2222a22cc7a59b996361555351450d0b08fefcf0c4b8b6b4aaa8706e6c62601c1a18040200801b50a else 0x2800804040000000001b0082c16000000000000000000000000000000000062330002800ccccc668accc8068aa44224aaa8ccccd19170d0b0906faeed2d0c4c2b6b4b2a67e7c706e6c6a603628261a12100e0200801b5dd) else (if i < 151 then 0x190000030143a82800000000000000000000000000001361a24dac190603000000014836cc6aaac8a4444aaaa888cccccccc66cdb1a1916b5f5d5b3d15090704f8cec2c0beb4b2b0aa9a56545246443834280e00801b66a else 0x280000000000023365686cc6a22aaa2c66cc666226aa4a888ccb0b61040a812fbdf2bdf7a4f2de23bb760ebdd4b636c4d85adb3161ab8d448d815c2103005a0b21602a02a000b01b743))) else (if i < 156 then (if i < 154 then (if i < 153 then 0x268d0a2091280000003d000a2010006000000000000000000004000000000020000400accccaaaac6ccccaaaaaaaacc6c6ccc761d049df37665cc89492864f0868f61d238c628bf1362544a0770e21c0350690ae1582702504804404808000b01bb76 else 0xcccccccccc0660604c0c0cccaaaaaaab8f78f58f38eb8e98e78a38a189506f06105f05301900afc4fc2ebceb0e76e682882402341de1a419819618a188048000c01c103) else (if i < 155 then 0xcca8cc068c068888cc6c666c660680691d2371b93644d49712724c480851032043f0700d91b01742e05b0ac1542a04e0640c41802b05409003806000b01cdf4 else 0x6c068062cccc6c6ccc66c66c662ccccd9dc0deaf373ab556630481bf5f8fb7b3d5b4d96934596a853a8508833e96454291208c00901d269)) else (if i < 158 then (if i < 157 then 0x164219800003605000000905000002c058284c000002402000002c020a0000400662cccc6cc68cc88cccccccc66ccccc7069fb3a2226430828fe1ec3a4708d21982fc5b8b01500ec1d0340660c81882c0560a81201001202003801000b01d40c else 0x6cc6682a2ccc66cc6c6c6c66222c66c77ab2d7ab956a84ca210e82c1207027e369b2d869b4960a846210fc602d0d8562a1200400901d850) else (if i < 159 then 0xb0100000000000108750000000009c2685219001505c00000081a090000000000000000cccaaaaccaa88cccc6ccc6cccc66ccc7b46ffddbb55636c357f3ca6ecc89432784ec9b90d1d23886905e0ba1702a0340660c81582a04802401001000b01d9d0 else 0x4a88cccc66c66cc0688cc66068088ccc0d1718a6c35e1ad0d1868433e1930a6852c27dffcffd646322d90ac615e12eed774bb95da2ecd75ab905c4ad955d2ae85711730000d01e0ef))))
def nodePack10 (i : ℕ) : ℕ := (if i < 168 then (if i < 164 then (if i < 162 then (if i < 161 then 0xcccc6c6c666c6c66cc688ccccc66cc0753ea7548a8f51aa0d40a3b4728b4f28eb1d237c6e8d042c820fc1a42b81d0390660c81602a04803c04001000b01f266 else 0x1f80a0000000000000000000002854091080000cc666c0688c6608cccc6c66c66cccccddb1ed5f68faf3cd1c4ae23b11b887c31def2f777b59534a7cde461a2a014fca6e50e286938c8cc46522f842806402b0150090000d01f85d) else (if i < 163 then 0x506c030000800010000000000000000000780000000000000020cccccc2c446cc4226c22cccccc6895cfd73d5ccd6d15b1567d59c5629575558c7b89e8e7a31d107369cd87331cca7321b6c6ca1b246c6197461d8ca603200ba02b009c0120000e021684 else 0x200000000200000000000000000000000000000000000000000000000000000044aaa2444444aac66c66666c6606a025198c40dfafc7d3d9ead96c349a2b557a7134943c1dcec71381a89c4d2611c8c2411888009024224)) else (if i < 166 then (if i < 165 then 0x50080000000000000000000009000000200000000000000040022226a4aa44a4444aaaaca6a66064a07f87998f5e87e1d26917e5b962581364a92846918388e0350d22b8a02405815854128480f00400800a024342 else 0x80002000000400000000000000000000000000000000000000000000000a8c66c686a8688a22422a2266666060388c1d4a974a9449e43207f3f5f8f77b369b2d86a34da4b057ab9387839138902512004009024738) else (if i < 167 then 0xc0000000201580800000000028040c80800000000000000000000000000000000000000cc68aa8868aaaaa888aaa442244aaaab3937271b00f2e2e0ded2b8acaa9c9a8e8c8a645654484644423a381c100e020080248c1 else 0x50000000000a4005d0000d1628008000000000000000000000000000000000342d8522a4a88a8a8aaaa8aa444444aaaa88cabc92ba99a1e84a106c9845793c4590a421063e0c2300b62d0b22c0a62907a1b86c1a8601785600800a024964))) else (if i < 172 then (if i < 170 then (if i < 169 then 0xa0000000000000000000006400010080002000000000000000000000000000000000000a444aaaaa6a8aaaaa2aaaaaa2222aa2346d0b424fb34cc7314c330438f2b9cddb74da366d9354cbb22c831ec4b10c3b0c6c1a46296c57000a024d20 else 0x22118d0026a444c666c60660600ccccaaaaaaaaab20d8f8c7aa3d31c78b6c59a2cb15f8a1c50627913b89ac46222f0ee865424e11b06a83494e8a2c4f227613948340720240090000d024fb3) else (if i < 171 then 0x800000000000000000000000000000000000000000000000000000000000000000008864244c666666666662cccccc066a2133e674cd9572a652ca48eb1d239c6e8db12a24c4384107e0cbf57a2e71cdb7168e0e01882a05208c07007000b0261c1 else 0x180000000000580004000002800000000000000000400000000000010000000000080000a6868aa808a8844448c66c6c666c60690b8441204fc77b9dc0df6c2f56cb54ca4d249137970b4541c0dc6431180a81c0d038180090266ac)) else (if i < 174 then (if i < 173 then 0x40c00000026622a22cc6c6c6c6666222c6662ccc6b2de58c8e91b1ae354698c117e2bc348670ba16c0b81300defbd9776ed5c8b8670adfd98ab90460700a80d000b0267c5 else 0xd8a400000e0301a0000000000000000000000000000005800000001004000000000026acc6aaa88a44444aaaa8cc66cccc66d1e82c11f8f470b69b2d268ad960af572a14e934622d14852a9509846158a8482311070009026c7e) else (if i < 175 then 0xa01000000000000000000000000000000000000109080000000000000000000000235beaaaaa2aaaaaaa22222aaa4444aa888cd682cd576add5b6b2d52a9952ea5545a8950e49c8d8d2eedc88ae1081802d0590a41441b0350600bc1702a000b026dad else 0xc03cccc66c0688c6666666c060660660cacd1f88fbc7c63df1e98e6c71a38b1bf8d1c47e23d11d88bc3d21e70ed864c115960caf60130057f6bde5eeaf5d768b302520138000d027371))))
def nodePack11 (i : ℕ) : ℕ := (if i < 184 then (if i < 180 then (if i < 178 then (if i < 177 then 0xb13000120b0500000000000000000000000000000000000000000000000000000000000cccccc6666ccc6ccc6662c66c62c88a95e6b9571ad753ea3d3ea714527849892f2464846e8db19e3343c830fd1dfbbe770e55ca31c0620a811007000b0285e6 else 0x540000000000000000000000000000000000000000000000000000000000000000000000c66662acc6ccc6c666222c66c66622695eea051ca2d3ca674ac9432824c4778ed1be374458890820d3fc7ecf49e3bc6780e75ce396690c917d02a000b028bcc) else (if i < 179 then 0x1c1841b0000000000000000000000000000000000c666c068866606cca6aaaaa444aaaa8978dbc2dd6ed6727793849be4d32458cf467632ec88640835015408003781700ac05502a00c405402901180380100070030004000d02914b else 0x24828000000000004466aa2aa22444a6666202cc2ccccc69425a84ad034a05d404a808d00a9fdd3fa27f3cfe69f893efa7decfa09ec53d7279c4f329e1d3bae7754e8a9cc1384860b862f008000e4019002a0000f02a978)) else (if i < 182 then (if i < 181 then 0x90000000000000000000000000000000000000000000000000000000480000090000000a88a422aaa226688a22a22264a2a44454fe9c537a394568a5139f13ca78cf09df2ce47c658bf10e20c3b83305db4b3f0de1a42684c05408c11006000b02fa0f else 0x5db244a000008d200a00000000000000000000000000000024000000000004aa88aaa88aaa88a44444aaaa6a8868b7fb258ebd5d9741206fb79b81b2d868b416aaf572b54ea64922d1489228a852221086c00902ff4f) else (if i < 183 then 0xe16048000000000000000000000000000000000000000000000011c0000000000caaaaaa4424aaaaaaa822aa222aa4455eeadba858a9c5482921470a3651628a944ca1c50027d13e49f04f327913c48be44121d90808324171b48cfc06400e004001c000d0300cf else 0x666a8444a668424662444a06a4446607bab726c0d4ba733de74ce795f1e5e8b8968ad059bad5592641ce312594820fd1f8368698af11813815801000b03170a))) else (if i < 188 then (if i < 186 then (if i < 185 then 0x3b00000000240000000000000000000000000000000000000044444aaaa8c666a8442aa66822266227602bfd7eaf35e2b1d5dab956eab551a2d3ca764d199129e534a490720a0d3f67e0f49e63a872cc797d2d0000b031ec6 else 0x240000000000000000000000000015cc30001c7a7300000006064066606aaaa2aaaaa222ca6aaaaab65891fc8fa4712158b6c5b22cd1438a11504a2e50f28714189e64ec27593949c843421710280f204f01f00ac04a0240118004000d03244c) else (if i < 187 then 0x44aaa66682a6226666882cc6a88c6c679cd9c19979899878fd8b58a98618197d56bd675620ed0d2cd20cd8c90ae0a983663583483123042f41b41a4160150000c033ace else 0xe442000000000000008844aa822aa2a4444a224462cc6aaaa5baaf754ee88dd0fb993731edd1db5bb62747768e7d1cba30f45e68a0d133a26340ae80dcfd39f1f3e0673bcdda02a80400045006400ac01500070000f0347b5)) else (if i < 190 then (if i < 189 then 0xf00000000000000000000000000023ae80000000000000000001e66668826aaaa2aaaaa222aaa4444aa8be9fee6f71fb47d7fe53f20efbe5f62e61710b865bb2d41684b4059a2cc93a49c64bf082036816c0af05702a014e08c045806c000d03b667 else 0x140000783c00000000000000000000000000000000000000040aaaa8888a6aaaa444aaa66682a623228b2281227f2263225722552253224b22492247224404ae043804120404040203bc03ae03ac03a003760368036602dc02940288024001f801b4009c00540001003d8ae) else (if i < 191 then 0xa088024eee444eeeeeeeeeeeeeee8a453ca78ced9d93ae751b325e414820da1b2348558871022002e8570ac1541c8330640b41602b05409003801000b0469f4 else 0xaeeeeeeeeeeeeeeeaaaaaaa040aaaaabaf494700f2f0e4b8acaaa89e9c9a908e625654524a4846443a381c100e0c02008046ee7))))
def nodePack12 (i : ℕ) : ℕ := (if i < 200 then (if i < 196 then (if i < 194 then (if i < 193 then 0xeee606eeeeeeee06eeeeee44020aaaabcb8ebd3931d6a13e749911e0c07eb15a64a9119e3a70d96101c101007046fbf else 0x20ee4eeeeeeeeeee4eeee6eeee6eeefe1f85deb62c3aba96a066f9b26c16a5795c48916451082a8a82989a2206215052110340680e03000a047032) else (if i < 195 then 0xe66eeeeeeee22aaaaaaaaeeea0aaaa0b208f462230a84c1207027ebf1f4f476b9dcce06fb79b2d8401709c2a118501c07030140090473f6 else 0xeeeee02aaaaeeeeee66eeeee66eeeeef6d6b615f5d5b4d33272522f2acaaa89e9c988c666458564844381e1c100e0200804751c)) else (if i < 198 then (if i < 197 then 0xaaeeeeeeeeeeeeeeeeeeee6eeeeee6ef04a061cf34a5bca59452423f47b8f61b234c668960e61ac278490901041d0320560941201e03a05807001000b0475d8 else 0xeeeeeeeeeeeaeeeeeeeeaaaaaeeeeaab7e5b16955d5449112400fd3b8eb364a5a5093a4290208819fa701b46c9b06909c158541200e00800a0479eb) else (if i < 199 then 0xa0ee44aaeeeeeeeeee444aaaaaaeeeef61db0e498246d20c905c7a23cf1dc8d9461e30d1648b1c5762b915b8aac4ce26512b88b445622110f88744349904a41e60bcc000d047d0b else 0xaaaaaaaeeeeeeeeeeeeeeeeeeaaaaaabcdc1bfbdb3b1af9d5553470d00fefcf0c4b8b6aaa8a69c9a52281c1a0e0c0a008049329))) else (if i < 204 then (if i < 202 then (if i < 201 then 0xeeeeaaaeeeeeeeee6eeeeee6eeeeeeef3585b9dc29949a490e863f98cba5c2d9549c461f8e47032188a84415078381a0803818009049448 else 0xeeeeeeeeeeeeeaaaaaeeeeeeeeaaaa0f04e093f07defa5f43cc796f15e23bf742e6dbf3776ecdc1b7b1762cc4179af25d8bad72aa553ca754ba96000b0495a7) else (if i < 203 then 0xeeeeeeaaeeeeeeeeeeeeeeeeeeaaaaef974ca5648323f8f6c7ae2a314e69c33c191cb885a0263928c93a1d40d806182c40fc06c02d015c09004500f007603501a0088000d0499bb else 0xccc0cc0000eeeeeeeeeeeeeeeeeeeeef8b23163e2c1c5818a9314ee29cc52d89e3139258c49681c2037206300c1817a02ab85330a1e142428105010288048007b006c0090009000e801c0000f04b7d3)) else (if i < 206 then (if i < 205 then 0xccccccc000cc06cc06c000ccccccccc13e67c4f39e535a67cce9912aa5210a2063f07d8e01b23606b8b51682b8450320620c01582a01c03403806000b051ab7 else 0xccc6606cccc668060aa402cccccccccdb1afa3a19f9593796b5d5b59574f4d4b411513070502a8a69a988c52464438008051fb1) else (if i < 207 then 0xee06ee06ee00cccccc66cccccc666ccdf7e9dbd9b1a193915b4d4b3eaaa89c9a988c887c6254524644383634280e0c00805208a else 0x6ccc66ccc666cccc666aa022cccceee712a1842985109a1040d80cff9febfc7ecfa5f13db7b4f65e9bd276cec1d7bae750de9bcb576ac07407808000b05219a))))
def nodePack13 (i : ℕ) : ℕ := (if i < 216 then (if i < 212 then (if i < 210 then (if i < 209 then 0x10000000000000004010000400000000000000080402000000000000000000000000000eee666eeeee666eeeeee606aaaaa0cc76361555351452b1d1b0f0d0afcf0d6d4cac8c6b8b4aaa88e828072706e06040080525ea else 0x24000a0080000000080402010000400000480000000002c126aaa6662eeeeeeee6eeeeeee6eee66ef2e255ca59390ea1a3e678458cae1031be3646c0d11943085a8ae15a22c450831041e8150290500800d007000b05269c) else (if i < 211 then 0x16020002800000000002260082c000b0000002010000402000000000eaeaaaeeeeeeeaeeeeeeeeeaaaaee66fb034e5e7b8970edea7c3f0750d81aa34868cc31432403f07a8d81a4344658ca15c2b4538a608c1141e813000b052b6b else 0xc00c00cccccccccccc000c0c0eaeeeef92791990d8d38d18c58138118057cd7cb7c97bf7bd7857837777757697216d8de6dd8d9ed90b88b401f81b016815c000c05324f)) else (if i < 214 then (if i < 213 then 0x80cccccccccccc0060600cccc66cc661206404768eb1be3744b89511213c21841069fb3d21f83ec6c0d715c2281c8320620ac1502901c01c03005000b053eff else 0x6c66cccccc6c6cccccc6cc60ccc60a014339372b110300fef2f0eee4e2c8bab8acaaa8a69e9c9a9062565452480e0c0080543a3) else (if i < 215 then 0x6eeee66eeec6e06eee0640aaaccccccd976f615f534f43190d0b0906fefcfac4c2b6b4b26e6c3628261412100e0402008054445 else 0xc66ccc666622acee6ee6eeeeeaeeeee70720d4147f2fe1f8bf07d4f31e33a8744e01a48db1a83305b8b01502344306a0d21880e01102002804802000b054516))) else (if i < 220 then (if i < 218 then (if i < 217 then 0x400000000000010000000000000000000000000000000000000000000000000000eee6eeeeec66aaa02aaaaaaaa0cc66cd5d535141271b0d0b0906f8ecc4c0b4a6a48a7e7c706e6c62605e4846443802008054938 else 0x8020101000000100804000000000000003804000000000020b0000400000080402eeeeeee6eeee6aaaaeeee66eeee66eefedc1b5b3a7a597876d5f5d4f3ed0c2c0b29e9c9a8e8a7e58564846362a10020080549e7) else (if i < 219 then 0x2000000200000040200000000000000000000058000001000b818000c82c04aaaeeeeeeeeeeeee662c6eeeeeeeeeef56aa9d4ca2f45a8acf49e73b275cd099f3260d41982702df0b99680ce4820e016c2bc4902c05609004001000b054ae3 else 0x480012000000000000109800090080000ccccc00eeaeaaaaaeeeeeeeaaeeeeeeb8bf8bd8b18af86985ae82c7ac32beabdebd0ba2b96b88b7a2ea2a224e2061fa1be1b216a15c0f20aa09e062056046000c05505a)) else (if i < 222 then (if i < 221 then 0xe0606ccccc6ccccc0cc00ccccccccc017bef45e7b8970ea8549a91506a053fa7547a8ed17a2d44279cf29d932237c6e8d11162243e8340c815824000b055d5f else 0xeee66e6accccc66ccc6cc6c00cceee6735e6b4d099d322564a48bd15229c5289912e2544485109e10c207fcff5fe3d375ee15bd37901e03804006000b05636a) else (if i < 223 then 0x6e666cc66eeeeeee6eee6eeeee6eee6745a7d4f29d932225c458890808990c216414740e11b43485f0bd16c2b81d83a0720cc1902a02003c04006000b05685c else 0x24000000000000000000000000012330b0001202000080402000080000000000000eeeeeeaaaaeeceeeeeeeeeeeeeeecdb31ae8f50f08ec0eb4ea6ea4e5ee24e16e08becbeaa385783c83803382162142121d01c018817a17801c01a00e00c000c056d73))))
def nodePack14 (i : ℕ) : ℕ := (if i < 232 then (if i < 228 then (if i < 226 then (if i < 225 then 0xeeeeeee666ccccccccccc06ccc0c0ccdbeb7cef3de5bb375ee5dc7b775ce22c4386b0ce18c2784b06541a814e8e71cd2083f47e0f61b234815824000b057ffd else 0x3e000000000000000000000000000000000000000000000000000000ccccc0ceeeeeeeeeeeee6666ccc66ee7cbee5ef2df7d9be5bd0db3d7dab1551da8e8c0a52d29614948a8453229113489844a222108083437b1bd0de46f03720078020000d0587b2) else (if i < 227 then 0x480002090080004000000000000000000000000000000000000000000000ee060ccccc0c0a0eeeeceeeecccccee7651d93964ad929638d7dd5f6d7955e257875ded7415ccd6f95ba97da58a162658914723028a582928a482918a3a22988a4225801e0040000e05a53a else 0x98360006800020a00000000000000001b008000000060000000000000000000000060eeee08eeae6666ee660e008c0eee6772ae2db1b616bed45a1b41636c6585a494728b4f39e535e684cf99d326564ab94b291fbbd301e03804006000b05d1f2)) else (if i < 230 then (if i < 229 then 0x510d83400010002832020600000010000000000000000000002830840101c004a0503812eee66eeeeaa02666666606eeeee6eeef4067d4f29e13aa6ecd79ad33e674c898f31a3646687907a0c4127e8fbdf70bd0720c81882b04403c07007000b05d7be else 0x2c1a98cb40a000d412090000000001c898191c5cb19b6200c0512a8509000004f0800000eeeeeaaeeeaeeeeeeeeeeeaaee66ee67f4fc2ed7d67ab747e89bb76ded85a94de7ace099732c44c778e818a2f45089b1340e81c83005405c07806000b05dccc) else (if i < 231 then 0x102c00000000000000000000000001c020b00000020000000000000000000000000006ee660ee004040ccccccc000c0c00eab9fb9c59b79b59b39a997d96f9619198d38d18c78c585b8598138118057cb7bd720fd0f88e2ce20de6dd8d901f81b0000c05e86b else 0xa000001600000040000010040000000040000000000000000000000000002c0a0000000e66eeee66ee6e6e6020ee06e064ee6e74768dd159f33e279cf29e33ae67cce99b32263ca49472023fc7a1c0364690d116a2b85683e01001c02801000b05f569))) else (if i < 236 then (if i < 234 then (if i < 233 then 0x10380000d9020a400000080068180c8041a000000002190000832000080000000000000ee66eee6e66eeeeee606eeee02a424ab8d817d71493b39352d291d0300f2f0e4e2e0d6d4acaa9e9c8e8c5448463a1000805fa98 else 0x505800002881016000085804000000000000000001172d8008626666ea4aeee6eee6eeea44444aaeeef1361dc35822f9cb213a2203b0700d219630c5b0ae14e27c458610c00f41b83606a0bc1701302402003806000b05fb5f) else (if i < 235 then 0x982c0108000000000000000000000000000000000000000000100004000000000006eeeeee2aaaa242aaaaaaaa6e6ee622b3c9acbe5d2893c82310481bf5f8fb7b3d5cee170369b2d869b497c9c4a1e0e46a2008800905ffae else 0xd04c1400000000099290c8ce0e0004c88000000000510cd7c031116014320800800aaeeeaaaaeeeeeeeeaaaaeeeeeeeeeef612be9e3372654c79472825009a91121639c700c317a2f03a86f0dc1a02e05b0720c81881501e03806807000b0600f2)) else (if i < 238 then (if i < 237 then 0x3d13402001a000000000000000000000060a000000000ccc00eaaaaaeeeeeeaaaaaaaaeeeaba8da458f78e98a3894ebcc6cc24c18bdcbd0bc22dc29428824c2402341f81ec1ea1b01a41a21961940e409c08003a000c06067d else 0x160005812000000000090000000000000000000002402000500002010000000000000000eeeee66eee06e06004ee6eeee0006ee77defb5f0bdf7a6f3de1b99716e25beb7b686cd599aed5c2a6517a2d45679cf29d93224f47a1a434404001000b0613c9) else (if i < 239 then 0xa82e0082800000480400000000800000000000000000000000000000a424aaaeeee66eee66e66e6266666ee7226414818f719a2fc5e8a914e26c4c895112144228430820d3fe7ecfc1e9bd275ede1b934e690c9007808000b061a82 else 0x4751834608b800140000262456003814000000032000080000000000000eeaaaaeeeeeeeaaeeeeee66eee6eee037c17bf77973f731722e92df6ce2c9ac522c221a1c612a1121020bc0ae0ac0a009c090066058056048020012010002000c061f26))))
def nodePack15 (i : ℕ) : ℕ := (if i < 248 then (if i < 244 then (if i < 242 then (if i < 241 then 0xe00000a8140910800120000024000000000000000000000000000000006800006eeee6eeeeee66e66ee06eeeec00eeef6579814bee5e92ed972c8aa4532239114886437219909c7de3d31478a134159fccfd61a30b5858c085ad9c58c7c04e0150018000d062b0d else 0x9000240000010000200002e81e0f0000000000000000348a028920f0100000000000000e6e06a02cceeee66e66eeeeeeee666671b5a36746ac8d4b1a9234446818d01174e2d7a6d5402a8034f9a1f2c3e046878d0b19ec328a21d414681b5036806cc0d680d401a4033005400a20000f06416a) else (if i < 243 then 0x5441275f69472944760000000000026190001c0200000000000000010000000000ceeeeaeea66266ea6ea2666606ee7d89eb2f45f96f1d585aafb5786b9f578ab3557ea3250427912c095a2ed96c4a384d7268133889444420d0ff07ee3f60078020000d06890a else 0x300a00000000c00000000000000040000000000700800000b0000002000000000004eee66e006e02a0444e666e60606014ea8b1ac2ec5d4b796d2ce52ca514428649c9011f1fa3f07b0d31a42744e09b12a1e43c0720e213826824000b06ab13)) else (if i < 246 then (if i < 245 then 0x2c00000582c02000080c02000080402000000000000000000000000000a424aae66eee66ee62e020a22266666765af576af429dca24d20823f9fafc7b369b2d2662c15eae54a31168a429509c481509000906b076 else 0x36170a000000043050a719030160000108101b01800000c0f02c022a62224aeaa4aaeeeeee66eeeee2aaa33c667cb587b065fa9902d8430710e116e250498881001742b05509e1342383a0660c81582a04603c04007000b06b1f7) else (if i < 247 then 0x1ed020b0c80000000000000000000000a689168d6cd000000000979a476000000000aaeeeeaaaaaaaaaaeeeeaaaaaeeaaa6373f732e3edf6daeda2d5ad4ed4cd12d06d04cf8cf6b62b464664123ca3be37636a2da2ce2cc2b621a1c4136128048000c06b70c else 0x160c00000090000000000000000000000000000000000000000000e6666266eee6e66e06e06e6ee066000b23f91ec8de42720d8d0c5ae2cae0970137edbe6d29693b4859fecf867bb36d960c55628313d84c813406202ce747103760890000d06c2cf))) else (if i < 252 then (if i < 250 then (if i < 249 then 0x4000000000009a1844c000043c443c138040066ee606e06eee00eeaaaaeeeaaeeeeebdc8e9363ab1c98e2c6ee3731818b9c5c60470177e797acb45812be55da2e5d720b893a09bcc3ba1b30b2856420808103c80ac000d06d56e else 0x1000001e00000000000000000000690e8002a0488400000000000000000000ee66a60eee6e6606eee6eeeee6eee66759028955058a0a52fca59e4b1956867d94faf1f563d187a10f2d196f32dc62743e986fb0a80044c086010b020a03f807b00e1006400b001500240000f06f33c) else (if i < 251 then 0x5800000100000000000800000900000000000800000000000000000000000000002522ee8a2444eeee08e004466060e40600fc09c35618f0b7815c0a5faaf917c6bc8de3ef13767bb05d7ee87742b8c5bbeddd6bdb5bda3acd3274939c80e3451a18bc44a8000d074b37 else 0x50ce00001fe0e001480056ad0500000000000000000003002000002c0000000000022aa4aee2eaaaa2a4444e2eea2a22ee3712d02b751a98d1fa334127c8ef1d63766d0d61ab320628c49883024808d1052083f47e0da1b02bc3c02a000b076764)) else (if i < 254 then (if i < 253 then 0x302c00000000279107b86146040c80000000000000000000000000000000e0000eaaaaaeeeaaaaaaa444aaaae2233b29d5cbf65b2dc337d9b5cd4c68934119ec4662090f287043761b40d9865c32018f0c486203041730b685b02cc12007e0360000d076d4c else 0x210000000000000000000db57800012d0000000000005000000000000000000000440eeeeee0e0eeaae22e22eeeeee660f2ea52e9722c6606a48ae48a0489046fc46ec3cc23cc03b1e193618e2188e17f217da156c152414641374132c0bee0be00bd00a3c0a380a2c0894088800020001007811a) else (if i < 255 then 0x1f16e00752440000000000000000000000000005c000000000000000000aaaaa2aaaaaaaa44444aae2a4422e4457bd7bb785777775606e90e3cdf4de8de6de4da0d9ed92d90d8ed84d82d58d4ccbec76c34be0bdea7ea360ee010002000c08193d else 0x1c90a000000000000000000000000000000e800aaaaeeeeeeeeaaaeeaaaa444ae222eab71477145713971376a59696968a9686167ff67b767b567a76729671b67183df83da43d083cfa3cf83cb23ca43ca23c963c6c3bd23b8a3992394a3002005400010082523))))
def nodePack16 (i : ℕ) : ℕ := (if i < 264 then (if i < 260 then (if i < 258 then (if i < 257 then 0xeeeeeeeeeeeeeeeeeeeeeeaeeeeeeeefb270d619bed5068ea2b40e774dc95225e4b89390b20a410818e71c23806c8930ac0cc1902c05602003801000b08de0c else 0xccccc00ccc0cccc0eeeeeeeeeeeeeeef498549834975492f492d492148d9482747d1477d3f493dfd3dfb3def3da73d507a583f483d983d503d083b9e3b5631c83180312c024001f801a4009000480001008e4db) else (if i < 259 then 0xeeee6eee66eee6ecccccccccce000ccd92320defbdd77ee65c4b7b6eedad9ab3364ec8d6fa2d45675ce49833025d43d7defa0538a00f814804001000b0989c7 else 0xeeeeeeeeeeeeeeeee6eee66cccceeeef465420c42bfaba6ad8a92a90a82a4aa3c9f69f48e08de8dc8d08c089888a88887886c72c6e66e46d80ba05604800e000c099032)) else (if i < 262 then (if i < 261 then 0x6ccceeeeeeeecccccccc0cc0c0eeeeef88dbf3df12f8747ca3aceca7633a39c04dfe6f32d99684b2a54f2a6950475639ce866da3645b14cb83d1075836418806d0004000d099a65 else 0xceeccccc0ceeeeeeeeeeeeeeeeee6eefdabcb7e5a312d895c47df12f7b3799539f14f426c92f817bcbdc5cc0ee841420810307e83841b202c01580a804801c0040004000d09b2fa) else (if i < 263 then 0x2c00000000000000000000000000000000000000000000000000000000000000000e0eee0ee00cc0eeeceeeeeeceeeeeccdbf7b7ebef30de53bc17770ea45d47da84f4f7e96cd283913d291244948908dc03cd86c20d821b002f485e80a2006cc06d80da01a6034800100010000f09d0ac else 0x1a838400e0080c00009116d9e0e0006032852000000330000000090580c141b0102c00aaeeeee66eeeeeeaee66ee66eeeaeee174973d6276255e15d35d146340ec50c08bfabecbdeba4b5ea9ea9ca8aa7ea58a3aa36a2aa109f29ac9aa07201c00e000c0a40a7))) else (if i < 268 then (if i < 266 then (if i < 265 then 0x123528f072290000000000b00000091602c4c0004828000000000000d170f02c2e69b141aeeeee6e6eeeeeeeeeeee00eeeaeeeeefeaeeeaf753b65daae79f3479938c6c5c62c712988dbf75fb6fcd7e5befdeeedc52c294f47c23985ee2e504982040d80150018000d0a4c69 else 0xdd550506e000000000000003c00006c05800001508400000000000b33b81400000000000eeea666a00eeeeeeeeeeeeeeeeeaaaab1b191b0b1ad11ab5199b19470f6f0ed70d2502f87b10795e795c40003e503c9e3c9c3280327030ce30c030be269224e002f802b0010000b80056001c000e000100a6f5f) else (if i < 267 then 0xca9500000000002400000500000000000000004fc2ccc8a0034248aa4aaaaaee6eeeee6eee0e00aeeee6ef4c653174c2d2ed4b852df4b4d2d12904891146bcc0f2c3c5cf13bafeebbbaaac34b07ec1c2f20bb324a05c40d8034e0b882d0081206c0000e0afd0f else 0x139ad000000000002082a108000000000000000411d000000000000e0aa0000ae66a00eeeeeeee0eeeaaaab49d949cb4991493b48273ff33e4f3dfb26931b0b17950d6902f90146f71a3dfa307a306a2eb8263e2630248c22da1a5218ae00f200aa0062005600480046000100b26a2)) else (if i < 270 then (if i < 269 then 0xd5a586c0133501000000000000015000000000acb5816000000000ceeeeceeeeaaaeeeee00aaaaaeaaaeef27c2465ad1959463b318ec46200beb7af8e670ab985ee5ec997ad24fc389d0e1813848921221046e00f2983b0208bf822b608950221a08830196e063480b4202bb001b200690000120bcbb8 else 0xfc7a3ae266b580000000000000000000000110ccccccc0ccccc0eaeaeeeeeeeeeeef87a2387a21879198790b878d3878d1878c5878c3878b5878a78787f8787d8787b8786f8786d8785e5b7165703644a9640d8e2a1562a10e16fe616e3416e32134d6132de1312c1312a001b4000020000140e1c14) else (if i < 271 then 0xc4441111111111111111110cd1111111d9debd75e7ae7d726662fe9608afe3721b74c2460c30597b8bd05e72b21574a8053928b143c88843d09003d81ea02400e8070000d1a592b else 0xccccaa011111111004440ccccccccccd50a92d1ea2d3ca764eb9ca52c9792120a36c6d0d31a432c580a915029c408570ac1401982c01202001001000b1a76ce))))
def nodePack17 (i : ℕ) : ℕ := (if i < 280 then (if i < 276 then (if i < 274 then (if i < 273 then 0x11111110aa44511111111111110aaa40dced268f017fbcde2ad55a7d3a9b207e3d5e8f36932d94c3572a14ea04fa0cfa7c3a9d00091a7c17 else 0x40000000000000000000000000000000000000000000000000000000000000000044d111111111111111111111111110b1cdde6bdfae0a0b5e59d2cd1560a8c534298932066c3211878aec5702a91530a8c4c8252127893a49723d11d08e63a104200d8000d1a7e0f) else (if i < 275 then 0x1000040000000000000000000110cd1110c511110d10111104d111110d86b0ce18c257defb5f0bdf7bae254fa914ae9251da2d3e6794eb216384700d915e21c2e83306402404007000b1a9b10 else 0x100000000000000000000000000000000000000000000000000000000000000000000011111111111111111111110d111110cd1e5a5eb2ec956c6e43601a58c245ee2f41728b885a02cd14589e44eb26083f01b00d2068832415c0a8053813804802300e006c000d1aa131)) else (if i < 278 then (if i < 277 then 0x1111110011111110d0cd11111110cd0d1b3e766b6cd5d99fb2af6556ca4d901546a81450049e653cb2795cf249a38a6b146a23c416982bf85160a080bd016f82b2050f08c210d8209840b0000f1ac063 else 0x11110aaa3111111111111111110a444515febf577ae1556a9d4ca8a368698b71602bc5488d1182144207e0d218c310610b61682c83e0700dc1b030000b1b2d86) else (if i < 279 then 0x5800000000000000000000000000000000000000000000000000000000000000000004c11111111111051110a51111110a4518efc47618d71e76f3a29a74cf267333617bcb9659a12c88bc3aa1ab0c086002ba15609383f41b20b505782b814e08403e81f0000d1b3328 else 0x482c0e0b008001e02048240401000040000058081451111111051111111050d1111100511191b8bb86781f8138118017cb7bd76965f65d608c96c42beebecbdeb8ab3ab2aae6ae4ad6a80a4aa3aa2a9e406400e000c1b4c3a))) else (if i < 284 then (if i < 282 then (if i < 281 then 0x900000003c0580c16250000000000000018381b80806010580814000000000000000000ccd110cccd1111110ccccccd111111117bdef785e1d8ebd05da04f4096770eee01d56a3c447348dd91b823163b6474b8e939d2039f87134b9f97142e1a147028b04f208dc112820c802a0000f1b58f1 else 0x90080000000000000000000000000000000000000014caa40d11111111051105050ab110505181c3e06c981b1e06bb81ae5fce23a8f0e9a02b3b0ac9828c20a2b42577095782550094dc22668660016f505b801688859ce162305838160a04ea8139504e44137c04c9213128000121bbdd7) else (if i < 283 then 0x711111100eeeeeeee0accccccccccccd7b2f3dd2ba3732e5dcab87708ac12e25a40c7d8df1b2360680b51001702a8380640c41582a01c03403806000b1ec15f else 0x111111111111111111111111111111111e6f79ecfd93a970ddf7be174ee6cfb36654c948fd1c236c6d0d217a2dc3c87809e1381982c01e02404001000b1ec74c)) else (if i < 286 then (if i < 285 then 0x180000800000580404000000000000580400b21aa24180c008300000000000000000000111111111110d1104f0ed0ed104111111999cc9e64b317975cb7e5a32cf943c60e27711d86aa29514684d3f99eacf3a7473809bccde26ab3549a74d343f21d507e8364000d1ed22e else 0x8418481080002000046936040d80000000000000000000000000b02814000509c031111111110cf0cd11111111111111111509d3df2a5c8e7227c857203c6a7197bec6f45bcc0f1b3c6af0516d63638d3a33c8caa3278b962d389e4267020606f816a04881140038000e1eebe4) else (if i < 287 then 0xc800454011111111111111111111111101010d0d19e033b8e38ac6c18b7316a62b2c5638ac3155628ec50f8a1b13fe264c4c7897312de1adc359860f0c15cbbb92f7242e3a5c6cb736f390f42189c0000f1f161b else 0x102802000000028010d800160006004000100804020000000000000000000000000011111102eeef010e6eeed111111111111e35f17789fc4de0af01f80b323966cafe57b289934c88e23711986ac31e0fe4f66c034e09f03f01ce0d503f01a40ca05702b4000d1f7dbf))))
def nodePack18 (i : ℕ) : ℕ := (if i < 294 then (if i < 291 then (if i < 289 then 0xa0b00002000002c301900134c01b0086030010002c080100000007d051bc3201008600111110511051111110f110104ed110d11a76fb5d2b896811b1b231061cae92e20840c7d8e01b2344680b515c2b45308a1061542a02b0540a411007000b1f9c11 else (if i < 290 then 0x26001d060f007224060d0002cb8d114014021c0e000000000000000005000140a0c0240311110d1110ceceeef111111111111111f56f967b4bcfbdfaef9773fb91da4ebcf3d702580bbf3df82fbf7d9bdaab68c245ee2f41710b7c5bd09003f01a40720270090000d1fa2b5 else 0x20100000000000000000000000005e028046c798084c74060781200000004e190a06c0111111111111110cd10cd0d0f111111110e1f039edd58d3c8d374d32cd320d31ed16cd16ad15cc58ec58c862878a878983f483d983be63be431c831b8316425860c180bd00b6e028801ec00900048000101fc62b)) else (if i < 292 then 0x552162dc00518602e020280000000c44a0a1894400e14c03d120074270360b07060371111111110f1111111051110511111113228e32c9c4c551854c4547053bc531247ec47883baa223c21f421921858181017c817bc0d900d3c0c880c340be00bde0b8a0b2c0ad60a800a2c0a2a006400010204de9 else (if i < 293 then 0x10000002010000000f54bab0588f00001ed0738850a8a14cb88a03417870011111111110cf111111111111111111111991c65ff169dc5a2f1643458c7162e4587f161c44e8b138d442666d9596f225bb396e865b9e16e765b8c090b612608492e030c8024e007e80146003c8009c00158004800118000122109f4 else 0x373c144272e418f84e262b9ac2c0024c18c420068001b1f6f05c521b0f00000000000002cd110cd11111111111111111111111116cc76cc56c816c7162a960f96093332132cd3171312930e128a1279925a12559253d23a9236123431a1919c319b519b3196d195e0d800bd009d6098e01b0000102354db))) else (if i < 297 then (if i < 295 then 0x1558b55dc6533500450025480a7af83f16c7e0400994001293c1602122f21800001d486051111111111111111110cd10cd11111116e796ddd60f960a36095604d5ff754b7546f31712f7925e9254d23a91a1919b517af0dd683e88236823448d83d083b563b540bd00b880b400ade01f8004800010240bf3 else (if i < 296 then 0x167a05e6e125ae4c2376400098020d0057a754ea3b5ea96a87398136581d3157521f800011111111111110f11111111111111111142cfabdebab5b1aa357a9f8728c8fa88bf288baa8806a71f7271dc271c1071c0e5af9030cda2c5a62c5522893a1e73a1a05a1639a162fe158d21587e157ca1572007aba03dfa0322a000aa0006200001424c7a2 else 0xfa1cc4682f07d3a07ccb018640002a8c25db4f05c35dc616017d7e2b0c1c830041880c0110eeeeee310aad10d11110d0c21111112317e462c486f090d8d21a72434dc867190ce1219a634f64681e8c603188a04500066660cc78196e023df0421e083e8107cc20e483c2f0780a0f0101ded03bd3046ec07a100f2d01d8700001334b167)) else (if i < 299 then (if i < 298 then 0x1499bd10da559f5a2c118aec79246663cacb2f10f011d36973bcae3286d026584e77d9a4d0d1101110f0f11104e2d1111111111111129e22504447d888f9111da223a8ff1e1b70836d686a770d4bc19d9a2f37058aa0b12a162442c3e058248ab330d89c1237812a20251a0492c0912012208069c001f80034400538004e000013393df1 else 0x17a625d2c7423b535c0481215b0383b6d5ae561c25fa76fb20b32d76cb1516dca8c05f2a711111111100cd1110ccd101111110cd1b75db5016ecd6e776e696e676e316e236cc36c6f628ada4c91bc56ac561054b4546c492c48d64880483a482c482a0e1c0c240bdc0b8601f801a2009c0046000103d8299) else (if i < 300 then 0x187c763f197fbae370d88becfedf77a1d6240fec2d6f157b8ce270576bc57e6b73a852a010cccc111111111111111111110d11111e9c66f16ef78265bbca9dde523ef27c2881f8babdc5431e2373f113fe889fac4444e2220e0ee0f873374399960b66a05b2181b45c0b66a05b2002d798124980475e0118b0074b8039f80058e002a00000a80000153e5ea1 else 0x192c8e4316000000000000000000000000000011100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e41a009f7800496800000165d42bf))))
def nodePack (i : ℕ) : ℕ := (if i < 144 then (if i < 64 then (if i < 32 then (if i < 16 then nodePack0 i else nodePack1 i) else (if i < 48 then nodePack2 i else nodePack3 i)) else (if i < 96 then (if i < 80 then nodePack4 i else nodePack5 i) else (if i < 112 then nodePack6 i else (if i < 128 then nodePack7 i else nodePack8 i)))) else (if i < 224 then (if i < 176 then (if i < 160 then nodePack9 i else nodePack10 i) else (if i < 192 then nodePack11 i else (if i < 208 then nodePack12 i else nodePack13 i))) else (if i < 256 then (if i < 240 then nodePack14 i else nodePack15 i) else (if i < 272 then nodePack16 i else (if i < 288 then nodePack17 i else nodePack18 i)))))
def valueBitsBlock0 (i : ℕ) : ℕ := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0xc00000b00000a000009000008000007000006000006000006000006000006000006000005000005000005000005000005000005000004000004000004000004000004000004000003000003000003000003000003000003000002000002000002000002000002000002000001000001000001000001000001000001000000000000000000000000000000000000 else 0x1700001500001300001100000f00000d00001200001100001000000f00000e00000d00001100001000000f00000e00000d00000c00001000000f00000e00000d00000c00000b00000f00000e00000d00000c00000b00000a00000e00000d00000c00000b00000a00000900000d00000c00000b00000a000009000008000008000008000008000008000008000008) else (if i < 3 then 0x1700001600001500001400001300001200001b00001900001700001500001300001100001600001500001400001300001200001100001a00001800001600001400001200001000001500001400001300001200001100001000001900001700001500001300001100000f00001800001600001400001200001000000e00001300001200001100001000000f00000e else 0x2500002200001f00001c00001900001600002000001e00001c00001a00001800001600002400002100001e00001b00001800001500001f00001d00001b00001900001700001500001e00001c00001a00001800001600001400002200001f00001c00001900001600001300001d00001b00001900001700001500001300001c00001a000018000016000014000012)) else (if i < 6 then (if i < 5 then 0x2a00002700002400002100001e00001b00002900002600002300002000001d00001a00002800002500002200001f00001c00001900001e00001d00001c00001b00001a00001900002700002400002100001e00001b00001800002200002000001e00001c00001a00001800002600002300002000001d00001a00001700002100001f00001d00001b000019000017 else 0x5100004500003a00003000002700001f00003300002f00002b00002700002300001f00005000004400003900002f00002600001e00003200002e00002a00002600002200001e00002d00002a00002700002400002100001e00003100002d00002900002500002100001d00002c00002900002600002300002000001d00002b00002800002500002200001f00001c) else (if i < 7 then 0x3900003500003100002d00002900002500003800003400003000002c00002800002400003700003300002f00002b00002700002300003600003200002e00002a00002600002200003500003100002d00002900002500002100003000002d00002a00002700002400002100003400003000002c00002800002400002000002f00002c000029000026000023000020 else 0x3e00003a00003600003200002e00002a00003c00003800003400003000002c00002800005e00005100004500003a00003000002700004000003b00003600003100002c00002700003b00003700003300002f00002b00002700003f00003a00003500003000002b00002600003a00003600003200002e00002a00002600003e00003900003400002f00002a000025))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x5000004900004200003b00003400002d00004b00004500003f00003900003300002d00004600004100003c00003700003200002d00008600007000005c00004a00003a00002c00004500004000003b00003600003100002c00004400003f00003a00003500003000002b00003f00003b00003700003300002f00002b00004300003e00003900003400002f00002a else 0x5000004a00004400003e00003800003200004b00004600004100003c00003700003200004f00004900004300003d00003700003100004900004400003f00003a00003500003000004d00004700004100003b00003500002f00004800004300003e00003900003400002f00004c00004600004000003a00003400002e00004700004200003d00003800003300002e) else (if i < 11 then 0x5c00005500004e00004700004000003900005700005100004b00004500003f00003900005600005000004a00004400003e00003800005a00005300004c00004500003e00003700005000004b00004600004100003c00003700005200004c00004600004000003a00003400005100004b00004500003f00003900003300006e00006000005300004700003c000032 else 0x6400005d00005600004f00004800004100006700005f00005700004f00004700003f00006200005b00005400004d00004600003f00006600005e00005600004e00004600003e00006500005d00005500004d00004500003d00006000005900005200004b00004400003d00005a00005400004e00004800004200003c00005d00005600004f00004800004100003a)) else (if i < 14 then (if i < 13 then 0x7300006a00006100005800004f00004600006e00006600005e00005600004e00004600007100006800005f00005600004d00004400006c00006400005c00005400004c00004400006b00006300005b00005300004b00004300006a00006200005a00005200004a00004200006500005e000057000050000049000042000069000061000059000051000049000041 else 0xc30000a800008f0000780000630000500000c20000a700008e00007700006200004f00007700006f00006700005f00005700004f00007f00007500006b00006100005700004d00007a00007100006800005f00005600004d00007500006d00006500005d00005500004d00007300006b00006300005b00005300004b00007c00007200006800005e00005400004a) else (if i < 15 then 0xcd0000b100009700007f00006900005500008100007800006f00006600005d0000540000c60000ab00009200007b00006600005300008500007b00007100006700005d0000530000c50000aa00009100007a0000650000520000c40000a90000900000790000640000510000a100008f00007e00006e00005f00005100008800007d00007200006700005c000051 else 0x9800008c00008000007400006800005c00009300008800007d00007200006700005c0000d30000b700009d00008500006f00005b0000d20000b600009c00008400006e00005a00009100008600007b00007000006500005a00009000008500007a00006f0000640000590000d00000b400009a00008200006c00005800008300007a00007100006800005f000056))))
def valueBitsBlock1 (i : ℕ) : ℕ := (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0xe00000c30000a800008f00007800006300009f00009300008700007b00006f0000630000df0000c20000a700008e0000770000620000dd0000c00000a500008c00007500006000009b00008f00008300007700006b00005f00009500008a00007f00007400006900005e00009400008900007e00007300006800005d0000d40000b800009e00008600007000005c else 0xf30000d40000b700009c00008300006c0000f20000d30000b600009b00008200006b0000b10000a300009500008700007900006b0000eb0000cd0000b100009700007f0000690000ea0000cc0000b000009600007e0000680000a300009700008b00007f0000730000670000e20000c50000aa00009100007a0000650000e10000c40000a9000090000079000064) else (if i < 19 then 0x10a0000e90000ca0000ad0000920000790001200000f80000d30000b10000920000760000fc0000dd0000c00000a500008c0000750000ae0000a200009600008a00007e0000720000f80000d90000bc0000a10000880000710000f30000d50000b900009f0000870000710000f70000d80000bb0000a00000870000700001130000ec0000c80000a700008900006e else 0xd20000c20000b20000a20000920000820001300001070000e10000be00009e0000810000d50000c40000b30000a200009100008000010b0000eb0000cd0000b100009700007f00010a0000ea0000cc0000b000009600007e0001090000e90000cb0000af00009500007d0001080000e80000ca0000ae00009400007c0001060000e60000c80000ac00009200007a)) else (if i < 22 then (if i < 21 then 0x14e0001230000fb0000d60000b40000950000f40000e10000ce0000bb0000a800009500012c0001090000e80000c90000ac00009100012b0001080000e70000c80000ab0000900001220001000000e00000c20000a600008c0001170000f60000d70000ba00009f00008600011a0000f80000d80000ba00009e0000840001590001260000f70000cc0000a5000082 else 0x18200014d00011c0000ef0000c60000a100018600015000011e0000f00000c60000a000018000014b00011a0000ed0000c400009f00017b0001460001150000e80000bf00009a0000ec0000db0000ca0000b90000a800009700014f0001240000fc0000d70000b50000960000f00000de0000cc0000ba0000a80000960000e10000d20000c30000b40000a5000096) else (if i < 23 then 0x19200015b0001280000f90000ce0000a700018d0001570001250000f70000cd0000a700018c0001560001240000f60000cc0000a600018b0001550001230000f50000cb0000a500014f0001290001050000e30000c30000a500018a0001540001220000f40000ca0000a400014300011f0000fd0000dd0000bf0000a300018700015100011f0000f10000c70000a1 else 0x1a200016a0001360001060000da0000b200016100013a0001150000f20000d10000b20001a10001690001350001050000d90000b10001a00001680001340001040000d80000b000019f0001670001330001030000d70000af0001df0001960001530001160000df0000ae00015600013000010c0000ea0000ca0000ac0001d600018e00014c0001100000da0000aa))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x1250001100000fb0000e60000d10000bc0001a900017100013d00010d0000e10000b90001ad00017400013f00010e0000e10000b80001170001040000f10000de0000cb0000b80001c900018800014c0001150000e30000b60001a600016e00013a00010a0000de0000b600016500013e0001190000f60000d50000b60001a300016b0001370001070000db0000b3 else 0x1f50001b10001720001380001030000d30001d700019b00016300012f0000ff0000d30001cc00019100015a0001270000f80000cd0001c400018a0001540001220000f40000ca0001c000018600015000011e0000f00000c60001b800017e0001480001160000e80000be0001d500019300015600011e0000eb0000bd0001f20001a80001640001260000ee0000bc) else (if i < 27 then 0x1ec0001ae00017400013e00010c0000de0002030001be00017e00014300010d0000dc0002220001d400018c00014a00010e0000d80001dc0001a00001680001340001040000d80001be00018a00015900012b0001000000d80002210001d300018b00014900010d0000d70001db00019f0001670001330001030000d70001d800019c0001640001300001000000d4 else 0x21e0001d70001950001580001200000ed00021d0001d600019400015700011f0000ec0001fc0001bd00018200014b0001180000e90001f30001b500017b0001450001130000e50001f20001b400017a0001440001120000e40001ed0001b00001770001420001110000e400020f0001c900018800014c0001150000e30002720002120001ba00016a0001220000e2)) else (if i < 30 then (if i < 29 then 0x21d0001dc00019f0001660001310001000001e10001b00001810001540001290001000002180001d700019a00016100012c0000fb0002970002340001d900018600013b0000f80002090001ca00018f0001580001250000f60002280001e000019d00015f0001260000f20002050001c600018b0001540001210000f20001680001500001380001200001080000f0 else 0x2780002240001d600018e00014c00011000027c0002270001d800018f00014c00010f0002750002210001d300018b00014900010d0002b100024c0001ef00019a00014d0001080002b000024b0001ee00019900014c0001070002a80002440001e80001940001480001040002260001e40001a600016c0001360001040002660002130001c600017f00013e000103) else (if i < 31 then 0x2b300025b0002090001bd0001770001370002a200024b0001fa0001af00016a00012b0002ea00028000021e0001c40001720001280002d90002710002110001b900016900012100029200023c0001ec0001a200015e00012000029100023b0001eb0001a100015d00011f00028400022f0001e000019700015400011700027d0002280001d900019000014d000110 else 0x3520002d50002620001f900019a0001450002ce00027300021e0001cf00018600014300034a0002ce00025c0001f400019600014200034d0002d000025d0001f40001950001400002c10002680002150001c80001810001400002c00002670002140001c700018000013f0003450002c90002570001ef00019100013d00027b0002330001ef0001af00017300013b))))
def valueBitsBlock2 (i : ℕ) : ℕ := (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 0x3260002bf00025f0002060001b40001690002c10002730002290001e30001a100016300038300030200028b00021e0001bb0001620003800002ff00028800021b0001b800015f00030b0002a700024a0001f40001a500015d00029a00024f0002080001c500018600014b0002d40002790002240001d500018c0001490002d30002780002230001d400018b000148 else 0x3bb0003360002bb00024a0001e30001860002ed00029d0002510002090001c50001850003730003000002950002320001d70001840003b000032c0002b20002420001dc0001800003490002df00027c0002200001cb00017d0003a70003230002a90002390001d30001770003320002ca00026900020f0001bc00017000039900031600029d00022e0001c900016e) else (if i < 35 then 0x43300039900030b0002890002130001a90003700003090002a800024d0001f80001a90003dc0003540002d60002620001f800019800041b0003820002f50002740001ff00019600039200031c0002ae0002480001ea0001940003670002fb0002960002380001e10001910003880003120002a400023e0001e000018a0003590002ee00028a00022d0001d7000188 else 0x45a0003bd00032c0002a700022e0001c10003cd0003540002e300027a0002190001c00004540003b70003260002a10002280001bb0004520003b500032400029f0002260001b90003d10003550002e10002750002110001b50004000003760002f60002800002140001b20003e20003600002e70002770002100001b20003be0003450002d400026b00020a0001b1)) else (if i < 38 then (if i < 37 then 0x4670003d500034d0002cf00025b0001f100041e00039e0003260002b600024e0001ee00039800033a0002e000028a0002380001ea0004d000041e00037a0002e400025c0001e20004cc00041a0003760002e00002580001de0004c70004160003730002de0002570001de00043d0003af00032b0002b10002410001db0003a10003360002d10002720002190001c6 else 0x5530004970003e90003490002b70002330005420004870003da00033b0002aa00022700053e0004830003d60003370002a60002230004be00042000038d0003050002880002160004920003fd0003720002f100027a00020d0005100004590003b00003150002880002090004c100041b0003810002f30002710001fb0004230003a300032b0002bb0002530001f3) else (if i < 39 then 0x5640004b40004100003780002ec00026c00062f00054a0004770003b600030700026a0005430004960003f50003600002d700025a0005900004cf00041c0003770002e00002570005580004a60004000003660002d80002560005c60004f50004340003830002e20002510005c20004f100043000037f0002de00024d0004370003c700035c0002f6000295000239 else 0x5000004890004160003a700033c0002d500067800059a0004cc00040e0003600002c20006770005990004cb00040d00035f0002c100067b00059c0004cd00040e00035f0002c000059c0004e90004420003a70003180002950005900004db00043200039500030400027f00053b0004990004010003730002ef00027500064300055c0004870003c4000313000274))) else (if i < 44 then (if i < 42 then (if i < 41 then 0x6f200060a00053200046a0003b200030a0006e900060200052b0004640003ad00030600071300061d0005390004670003a70002f900071200061c0005380004660003a60002f800066e0005a00004e000042e00038a0002f40006b70005d500050300044100038f0002ed0006ca0005df00050500043c0003840002dd00073700063000053d00045e0003930002dc else 0xa9c0009180007b200066a0005400004340009220007d40006a00005860004860003a00007950006a30005c10004ef00042d00037b00089f00076500064300053900044700036d0008890007510006310005290004390003610006f200061700054a00048b0003da00033700076d0006710005870004af0003e900033500073400063b00055400047f0003bc00030b) else (if i < 43 then 0xbd4000a380008ba00075a0006180004f4000bb0000a1700089c00073f0006000004df000b270009b10008550007130005eb0004dd000b7f0009e90008710007170005db0004bd000b6e0009d90008620007090005ce0004b1000af40009750008120006cb0005a0000491000af00009650007f80006a90005780004650008fb0007ee0006f100060400052700045a else 0xd4c000b870009e200085d0006f80005b3000d4d000b700009b70008220006b1000564000c59000ab300092b0007c1000675000547000cf0000b1a0009680007da00067000052a000c8e000acc00092c0007ae000652000518000c99000ad000092a0007a700064700050a000c92000ac90009230007a0000640000503000c6c000aac00090e000792000638000500)) else (if i < 46 then (if i < 45 then 0x10e0000e74000c38000a2c0008500006a4000fcb000d8d000b7b0009950007db00064d000edf000cd8000af700093c0007a7000638000e84000c85000aac0008f900076c000605000df2000c17000a5e0008c70007520005ff000e16000c2a000a620008be00073e0005e2000e11000c25000a5d0008b90007390005dd000d98000bc9000a1b00088e0007220005d7 else 0x12e2001082000e4a000c3a000a52000892001207000f93000d4d000b3500094b00078f001292000ff9000d92000b5d00095a000789001225000fa1000d4d000b29000935000771001228000f97000d38000b0b00091000074700110c000ec3000ca4000aaf0008e40007430010fe000e9c000c68000a6200088a0006e0000ffb000dd2000bd10009f80008470006be) else (if i < 47 then 0x283d0022a2001d730018b000145900106e00267f002127001c350017a9001383000fc3001ec0001aa20016d000134a001010000d22002003001b8300175a00138800100d000ce9001e130019f200161f00129a000f63000c7a001b960017cf00144f001116000e24000b790016ed0013b70010bf000e05000b8900094b0014d10011fb000f5a000cee000ab70008b5 else 0x77e2006214004f1c003ec70030e200253a006ae000569a004512003615002970001ef000442e003acb00321a002a1b0022ce001c33005a620048b5003982002c990021ca0018e5005104004219003525002a040020920018ab00301700297f002363001dc300189f0013f7002ed200283c002226001c9000177a0012e400295100239a001e50001973001503001100))))
def valueBitsBlock3 (i : ℕ) : ℕ := (if i < 49 then 0x117ad00e78600bd100097f40077db005c6e01366a00fb6f00c869009cc50077f00059570140a801017100cb25009d160076960056f7010b3e00d6a400a9720083180063060048ac0109f400d54800a8160081cb0061d400479e00c2c0009d7a007d4c0061d6004ab8003792009ec0007f0a0063de004ce20039bc002a12009470007671005cca00472400352800267f else (if i < 50 then 0x33a8e029b15021194019c6a0139f600e89703398e029897020e1001984901359200e43b02366a01c8380169580118a400d4f6009d280239b801c88e01678201155600d0cc0098a601bf0a017247012e8600f34000bfee00940901bf9b016779011bc600db8f00a5e10079c901b6d901602f0115c700d6b100a1fd0076bb015014010e7000d5f700a5f8007dc2005ca4 else 0xf726ccb839cb8630685f24434155fc2b2d3308bc6706fe16057fa0043c13032e7d0251ec068ceb0540510422fa03314402678d01c233))
def valueBitsBlock (i : ℕ) : ℕ := (if i < 32 then (if i < 16 then valueBitsBlock0 i else valueBitsBlock1 i) else (if i < 48 then valueBitsBlock2 i else valueBitsBlock3 i))
def valueBits (i : ℕ) := (valueBitsBlock (i/8) >>> (144*(i%8))) &&& 22300745198530623141535718272648361505980415
def scalarCode (i : ℕ) : ℕ :=
  let b := nodePack (i/32)
  let w := (b >>> 24) &&& 31
  (b &&& 0xffffff) + ((b >>> (29+w*(i%32))) &&& ((1 <<< w)-1))
def scalarPivot (i : ℕ) : ℕ :=
  let b := nodePack (i/32)
  let w := (b >>> 24) &&& 31
  (b >>> (29+32*w+4*(i%32))) &&& 15
def scalarValue (i : ℕ) : ℕ :=
  let b := nodePack (i/32)
  let w := (b >>> 24) &&& 31
  valueBits ((b >>> (157+32*w+9*(i%32))) &&& 511)
def nValue (i j : ℕ) : ℤ := ((scalarValue i >>> (24*j)) &&& 0xffffff : ℕ)
/-- Digit comparisons select a candidate symmetry. Each edge checks its reconstructed child code and its position in the recurrence. -/
def backOrientation (q : ℕ) : ℕ := (if digit q 6 < digit q 2 then (if digit q 0 < digit q 6 then (if digit q 1 < digit q 3 then (if digit q 1 < digit q 7 then (if digit q 8 < digit q 0 then 0 else (if digit q 1 < digit q 5 then 6 else (if digit q 0 < digit q 8 then 6 else 1))) else (if digit q 0 < digit q 8 then 6 else (if digit q 5 < digit q 7 then 1 else 0))) else (if digit q 0 < digit q 7 then (if digit q 8 < digit q 3 then (if digit q 1 < digit q 5 then (if digit q 7 < digit q 3 then (if digit q 0 < digit q 8 then 7 else 0) else (if digit q 0 < digit q 3 then 7 else 0)) else (if digit q 3 < digit q 7 then (if digit q 0 < digit q 3 then 7 else 0) else (if digit q 0 < digit q 5 then 0 else 1))) else 7) else (if digit q 8 < digit q 3 then (if digit q 5 < digit q 7 then 1 else 0) else (if digit q 1 < digit q 5 then (if digit q 8 < digit q 0 then 0 else (if digit q 7 < digit q 0 then 0 else 7)) else (if digit q 0 < digit q 8 then 7 else 0))))) else (if digit q 8 < digit q 6 then (if digit q 5 < digit q 7 then 1 else 0) else (if digit q 3 < digit q 5 then (if digit q 3 < digit q 7 then (if digit q 1 < digit q 7 then (if digit q 0 < digit q 7 then 7 else 3) else 3) else (if digit q 8 < digit q 0 then 4 else (if digit q 7 < digit q 3 then (if digit q 1 < digit q 7 then 6 else 4) else (if digit q 5 < digit q 1 then (if digit q 0 < digit q 8 then 3 else 4) else (if digit q 1 < digit q 3 then 6 else 3))))) else (if digit q 5 < digit q 3 then (if digit q 6 < digit q 8 then (if digit q 0 < digit q 7 then 6 else 4) else (if digit q 5 < digit q 7 then 1 else (if digit q 1 < digit q 7 then (if digit q 0 < digit q 2 then 6 else 0) else 0))) else (if digit q 0 < digit q 2 then (if digit q 1 < digit q 7 then (if digit q 0 < digit q 3 then (if digit q 0 < digit q 7 then 6 else 4) else 7) else (if digit q 7 < digit q 3 then 4 else (if digit q 7 < digit q 1 then (if digit q 3 < digit q 7 then 3 else (if digit q 0 < digit q 8 then 3 else 4)) else (if digit q 8 < digit q 0 then 4 else 3)))) else (if digit q 6 < digit q 8 then (if digit q 7 < digit q 0 then 4 else 3) else (if digit q 3 < digit q 7 then 1 else 0))))))) else (if digit q 7 < digit q 5 then (if digit q 7 < digit q 1 then (if digit q 3 < digit q 5 then (if digit q 8 < digit q 6 then (if digit q 0 < digit q 8 then (if digit q 1 < digit q 2 then 7 else 6) else (if digit q 0 < digit q 7 then (if digit q 0 < digit q 3 then (if digit q 1 < digit q 5 then 7 else 0) else 7) else (if digit q 1 < digit q 5 then (if digit q 8 < digit q 3 then 0 else (if digit q 0 < digit q 1 then 7 else 0)) else 0))) else (if digit q 2 < digit q 0 then 4 else (if digit q 0 < digit q 3 then 4 else (if digit q 5 < digit q 1 then 4 else (if digit q 0 < digit q 2 then 7 else 3))))) else (if digit q 2 < digit q 8 then (if digit q 1 < digit q 5 then 2 else 5) else (if digit q 0 < digit q 8 then (if digit q 1 < digit q 3 then 6 else 7) else 0))) else (if digit q 0 < digit q 2 then (if digit q 1 < digit q 3 then (if digit q 8 < digit q 0 then 0 else (if digit q 1 < digit q 7 then 6 else (if digit q 2 < digit q 6 then 6 else (if digit q 3 < digit q 5 then 6 else (if digit q 0 < digit q 8 then 6 else 0))))) else (if digit q 8 < digit q 0 then 0 else (if digit q 2 < digit q 6 then (if digit q 3 < digit q 1 then 7 else 6) else 7))) else (if digit q 3 < digit q 5 then (if digit q 8 < digit q 6 then (if digit q 8 < digit q 0 then (if digit q 2 < digit q 7 then (if digit q 1 < digit q 6 then 2 else 0) else (if digit q 5 < digit q 6 then (if digit q 0 < digit q 5 then 0 else 2) else 0)) else (if digit q 2 < digit q 0 then 2 else 6)) else (if digit q 1 < digit q 3 then 4 else (if digit q 8 < digit q 0 then 4 else (if digit q 0 < digit q 8 then (if digit q 0 < digit q 6 then 6 else 7) else 3)))) else (if digit q 2 < digit q 8 then (if digit q 2 < digit q 6 then 2 else 6) else (if digit q 0 < digit q 6 then (if digit q 8 < digit q 2 then 0 else 2) else (if digit q 1 < digit q 7 then (if digit q 8 < digit q 2 then 0 else 2) else 0)))))) else (if digit q 1 < digit q 7 then (if digit q 0 < digit q 2 then (if digit q 3 < digit q 1 then (if digit q 3 < digit q 5 then (if digit q 8 < digit q 0 then 1 else 7) else (if digit q 7 < digit q 6 then 1 else (if digit q 0 < digit q 8 then 7 else (if digit q 1 < digit q 6 then 1 else 7)))) else (if digit q 1 < digit q 5 then (if digit q 8 < digit q 0 then (if digit q 1 < digit q 3 then 1 else (if digit q 2 < digit q 6 then 1 else 0)) else 6) else (if digit q 3 < digit q 7 then (if digit q 8 < digit q 0 then 1 else (if digit q 5 < digit q 1 then 1 else 6)) else (if digit q 0 < digit q 8 then 6 else 1)))) else (if digit q 1 < digit q 5 then (if digit q 8 < digit q 2 then (if digit q 3 < digit q 2 then 0 else 1) else (if digit q 3 < digit q 5 then (if digit q 2 < digit q 0 then 2 else (if digit q 3 < digit q 1 then 7 else 6)) else (if digit q 6 < digit q 8 then (if digit q 5 < digit q 3 then 2 else 6) else 2))) else (if digit q 8 < digit q 2 then 1 else (if digit q 8 < digit q 0 then 5 else (if digit q 5 < digit q 1 then 5 else (if digit q 7 < digit q 3 then (if digit q 0 < digit q 8 then 2 else 5) else (if digit q 3 < digit q 1 then 7 else (if digit q 6 < digit q 8 then (if digit q 0 < digit q 3 then 2 else 6) else 2)))))))) else (if digit q 2 < digit q 8 then (if digit q 5 < digit q 0 then (if digit q 2 < digit q 6 then 5 else 4) else (if digit q 5 < digit q 1 then (if digit q 0 < digit q 6 then 5 else (if digit q 0 < digit q 7 then 7 else 3)) else (if digit q 2 < digit q 6 then 2 else 6))) else (if digit q 2 < digit q 6 then (if digit q 0 < digit q 6 then (if digit q 8 < digit q 2 then (if digit q 3 < digit q 5 then (if digit q 8 < digit q 0 then 1 else 7) else (if digit q 0 < digit q 8 then 6 else 1)) else (if digit q 7 < digit q 1 then (if digit q 3 < digit q 5 then 7 else 1) else (if digit q 5 < digit q 3 then 5 else (if digit q 3 < digit q 1 then (if digit q 3 < digit q 5 then (if digit q 2 < digit q 0 then 5 else 7) else (if digit q 0 < digit q 2 then 7 else 5)) else (if digit q 2 < digit q 0 then 5 else (if digit q 0 < digit q 2 then 6 else 2)))))) else 1) else (if digit q 1 < digit q 3 then (if digit q 0 < digit q 8 then 6 else 1) else (if digit q 5 < digit q 7 then (if digit q 3 < digit q 5 then 7 else (if digit q 0 < digit q 8 then (if digit q 3 < digit q 1 then 7 else 6) else 1)) else (if digit q 3 < digit q 5 then (if digit q 8 < digit q 0 then (if digit q 2 < digit q 0 then 3 else 0) else (if digit q 0 < digit q 2 then 7 else 3)) else (if digit q 0 < digit q 8 then 6 else 0)))))))))
def reverseOrientation (q o : ℕ) : ℕ :=
  match o with
  | 0 => q
  | 1 => 1*digit q 0 + 6*digit q 3 + 36*digit q 6 + 216*digit q 1 + 1296*digit q 4 + 7776*digit q 7 + 46656*digit q 2 + 279936*digit q 5 + 1679616*digit q 8
  | 2 => 1*digit q 6 + 6*digit q 7 + 36*digit q 8 + 216*digit q 3 + 1296*digit q 4 + 7776*digit q 5 + 46656*digit q 0 + 279936*digit q 1 + 1679616*digit q 2
  | 3 => 1*digit q 2 + 6*digit q 5 + 36*digit q 8 + 216*digit q 1 + 1296*digit q 4 + 7776*digit q 7 + 46656*digit q 0 + 279936*digit q 3 + 1679616*digit q 6
  | 4 => 1*digit q 2 + 6*digit q 1 + 36*digit q 0 + 216*digit q 5 + 1296*digit q 4 + 7776*digit q 3 + 46656*digit q 8 + 279936*digit q 7 + 1679616*digit q 6
  | 5 => 1*digit q 6 + 6*digit q 3 + 36*digit q 0 + 216*digit q 7 + 1296*digit q 4 + 7776*digit q 1 + 46656*digit q 8 + 279936*digit q 5 + 1679616*digit q 2
  | 6 => 1*digit q 8 + 6*digit q 7 + 36*digit q 6 + 216*digit q 5 + 1296*digit q 4 + 7776*digit q 3 + 46656*digit q 2 + 279936*digit q 1 + 1679616*digit q 0
  | _ => 1*digit q 8 + 6*digit q 5 + 36*digit q 2 + 216*digit q 7 + 1296*digit q 4 + 7776*digit q 1 + 46656*digit q 6 + 279936*digit q 3 + 1679616*digit q 0
def nodeBlockIndex (q : ℕ) : ℕ := (if q < 112234 then (if q < 48433 then (if q < 11060 then (if q < 3109 then (if q < 1619 then (if q < 410 then (if q < 239 then (if q < 65 then 0 else 1) else (if q < 311 then 2 else 3)) else (if q < 765 then (if q < 540 then 4 else 5) else (if q < 1388 then 6 else (if q < 1555 then 7 else 8)))) else (if q < 1997 then (if q < 1806 then (if q < 1725 then 9 else 10) else (if q < 1878 then 11 else 12)) else (if q < 2612 then (if q < 2095 then 13 else 14) else (if q < 2842 then 15 else (if q < 2976 then 16 else 17))))) else (if q < 8213 then (if q < 3912 then (if q < 3369 then (if q < 3288 then 18 else 19) else (if q < 3544 then 20 else 21)) else (if q < 4578 then (if q < 4347 then 22 else 23) else (if q < 5018 then 24 else (if q < 7996 then 25 else 26)))) else (if q < 9809 then (if q < 9503 then (if q < 9325 then 27 else 28) else (if q < 9578 then 29 else (if q < 9696 then 30 else 31))) else (if q < 10813 then (if q < 10633 then 32 else 33) else (if q < 10884 then 34 else (if q < 10972 then 35 else 36)))))) else (if q < 20315 then (if q < 13636 then (if q < 12152 then (if q < 11312 then (if q < 11166 then 37 else 38) else (if q < 11935 then 39 else 40)) else (if q < 12377 then (if q < 12300 then 41 else 42) else (if q < 12542 then 43 else (if q < 12755 then 44 else 45)))) else (if q < 18907 then (if q < 17361 then (if q < 13931 then 46 else 47) else (if q < 18627 then 48 else (if q < 18800 then 49 else 50))) else (if q < 19943 then (if q < 19103 then 51 else 52) else (if q < 20111 then 53 else (if q < 20208 then 54 else 55))))) else (if q < 29398 then (if q < 21606 then (if q < 21230 then (if q < 20447 then 56 else 57) else (if q < 21441 then 58 else 59)) else (if q < 26579 then (if q < 21838 then 60 else 61) else (if q < 28000 then 62 else (if q < 29166 then 63 else 64)))) else (if q < 46924 then (if q < 31031 then (if q < 29644 then 65 else 66) else (if q < 38464 then 67 else (if q < 46748 then 68 else 69))) else (if q < 47196 then (if q < 47009 then 70 else 71) else (if q < 48043 then 72 else (if q < 48252 then 73 else 74))))))) else (if q < 68271 then (if q < 57983 then (if q < 55992 then (if q < 54516 then (if q < 49512 then (if q < 48540 then 75 else 76) else (if q < 49961 then 77 else 78)) else (if q < 54779 then (if q < 54656 then 79 else 80) else (if q < 54972 then 81 else (if q < 55861 then 82 else 83)))) else (if q < 56520 then (if q < 56211 then (if q < 56114 then 84 else 85) else (if q < 56333 then 86 else 87)) else (if q < 57479 then (if q < 57260 then 88 else 89) else (if q < 57627 then 90 else (if q < 57772 then 91 else 92))))) else (if q < 65108 then (if q < 63589 then (if q < 59465 then (if q < 58983 then 93 else 94) else (if q < 62401 then 95 else 96)) else (if q < 63885 then (if q < 63763 then 97 else 98) else (if q < 64044 then 99 else (if q < 64311 then 100 else 101)))) else (if q < 66402 then (if q < 65361 then (if q < 65247 then 102 else 103) else (if q < 65485 then 104 else (if q < 65620 then 105 else 106))) else (if q < 66753 then (if q < 66619 then 107 else 108) else (if q < 66879 then 109 else (if q < 67187 then 110 else 111)))))) else (if q < 94083 then (if q < 74692 then (if q < 72997 then (if q < 71683 then (if q < 70386 then 112 else 113) else (if q < 72788 then 114 else 115)) else (if q < 74083 then (if q < 73180 then 116 else 117) else (if q < 74390 then 118 else (if q < 74557 then 119 else 120)))) else (if q < 82292 then (if q < 76463 then (if q < 75705 then 121 else 122) else (if q < 80718 then 123 else (if q < 81852 then 124 else 125))) else (if q < 90266 then (if q < 84023 then 126 else 127) else (if q < 93397 then 128 else (if q < 93698 then 129 else 130))))) else (if q < 103916 then (if q < 101740 then (if q < 101377 then (if q < 96869 then 131 else 132) else (if q < 101559 then 133 else 134)) else (if q < 102888 then (if q < 102720 then 135 else 136) else (if q < 103035 then 137 else (if q < 103176 then 138 else 139)))) else (if q < 110461 then (if q < 104674 then (if q < 104393 then 140 else 141) else (if q < 106085 then 142 else (if q < 109266 then 143 else 144))) else (if q < 110916 then (if q < 110707 then 145 else 146) else (if q < 111882 then 147 else (if q < 112093 then 148 else 149)))))))) else (if q < 362418 then (if q < 214965 then (if q < 150816 then (if q < 123119 then (if q < 118260 then (if q < 113526 then (if q < 112451 then 150 else 151) else (if q < 114947 then 152 else 153)) else (if q < 119820 then (if q < 119401 then 154 else 155) else (if q < 120912 then 156 else (if q < 121296 then 157 else 158)))) else (if q < 148004 then (if q < 129117 then (if q < 127590 then 159 else 160) else (if q < 136836 then 161 else 162)) else (if q < 149304 then (if q < 148290 then 163 else 164) else (if q < 149697 then 165 else (if q < 149860 then 166 else 167))))) else (if q < 166860 then (if q < 157637 then (if q < 156097 then (if q < 151475 then 168 else 169) else (if q < 157356 then 170 else 171)) else (if q < 159149 then (if q < 158846 then 172 else 173) else (if q < 160625 then 174 else (if q < 165350 then 175 else 176)))) else (if q < 196815 then (if q < 174456 then (if q < 168267 then 177 else 178) else (if q < 195087 then 179 else (if q < 196431 then 180 else 181))) else (if q < 204486 then (if q < 202506 then 182 else 183) else (if q < 205900 then 184 else (if q < 211662 then 185 else 186)))))) else (if q < 336010 then (if q < 292312 then (if q < 290535 then (if q < 252078 then (if q < 243303 then 187 else 188) else (if q < 289268 then 189 else 190)) else (if q < 290866 then (if q < 290751 then 191 else 192) else (if q < 291830 then 193 else (if q < 292124 then 194 else 195)))) else (if q < 300455 then (if q < 294155 then (if q < 293355 then 196 else 197) else (if q < 299817 then 198 else (if q < 300104 then 199 else 200))) else (if q < 309203 then (if q < 301499 then 201 else 202) else (if q < 334519 then 203 else (if q < 335793 then 204 else 205))))) else (if q < 345366 then (if q < 338795 then (if q < 337386 then (if q < 336282 then 206 else 207) else (if q < 337564 then 208 else 209)) else (if q < 343807 then (if q < 340559 then 210 else 211) else (if q < 344995 then 212 else (if q < 345157 then 213 else 214)))) else (if q < 351583 then (if q < 346599 then (if q < 346424 then 215 else 216) else (if q < 346851 then 217 else (if q < 348250 then 218 else 219))) else (if q < 354396 then (if q < 353130 then 220 else 221) else (if q < 355699 then 222 else (if q < 360445 then 223 else 224))))))) else (if q < 671911 then (if q < 438390 then (if q < 393134 then (if q < 384204 then (if q < 381426 then (if q < 369978 then 225 else 226) else (if q < 382910 then 227 else 228)) else (if q < 390505 then (if q < 387179 then 229 else 230) else (if q < 391832 then 231 else (if q < 392031 then 232 else 233)))) else (if q < 401190 then (if q < 394877 then (if q < 393458 then 234 else 235) else (if q < 398281 then 236 else (if q < 400002 then 237 else 238))) else (if q < 409962 then (if q < 404237 then 239 else 240) else (if q < 428298 then 241 else (if q < 437011 then 242 else 243))))) else (if q < 491802 then (if q < 447854 then (if q < 440076 then (if q < 438775 then 244 else 245) else (if q < 443087 then 246 else 247)) else (if q < 478007 then (if q < 455484 then 248 else 249) else (if q < 485220 then 250 else (if q < 486732 then 251 else 252)))) else (if q < 625095 then (if q < 533795 then (if q < 530749 then 253 else 254) else (if q < 581132 then 255 else (if q < 582875 then 256 else 257))) else (if q < 629349 then (if q < 626738 then 258 else 259) else (if q < 635642 then 260 else (if q < 643244 then 261 else 262)))))) else (if q < 2015583 then (if q < 1735703 then (if q < 730786 then (if q < 683871 then (if q < 674921 then 263 else 264) else (if q < 720143 then 265 else 266)) else (if q < 924692 then (if q < 773048 then 267 else 268) else (if q < 1726763 then 269 else (if q < 1734350 then 270 else 271)))) else (if q < 1781126 then (if q < 1743632 then (if q < 1736207 then 272 else 273) else (if q < 1745201 then 274 else (if q < 1753187 then 275 else 276))) else (if q < 1788986 then (if q < 1782568 then 277 else 278) else (if q < 1792241 then 279 else (if q < 1818071 then 280 else 281))))) else (if q < 2117097 then (if q < 2037275 then (if q < 2019886 then (if q < 2017100 then 282 else 283) else (if q < 2026468 then 284 else 285)) else (if q < 2071569 then (if q < 2063807 then 286 else 287) else (if q < 2073269 then 288 else (if q < 2082347 then 289 else 290)))) else (if q < 3453287 then (if q < 2315483 then (if q < 2165236 then 291 else 292) else (if q < 2362355 then 293 else (if q < 2410402 then 294 else 295))) else (if q < 4031129 then (if q < 3751409 then 296 else 297) else (if q < 4087457 then 298 else (if q < 6111935 then 299 else 300)))))))))
def indexInBlock (b w delta : ℕ) (i : ℕ) : ℕ :=
  (b >>> (29+w*i)) &&& ((1 <<< w)-1)
def seekInBlock (b w delta : ℕ) (pos : ℕ) : ℕ → ℕ
  | 0 => pos
  | k+1 =>
    let n := pos+(1 <<< k)
    if indexInBlock b w delta n ≤ delta then seekInBlock b w delta n k
    else seekInBlock b w delta pos k
def edgeFor (q : ℕ) : ℕ :=
  strictN (backOrientation q) fun o =>
  strictN (reverseOrientation q o) fun t =>
  strictN (nodeBlockIndex t) fun g =>
  strictN (nodePack g) fun b =>
  let base := b &&& 16777215
  let w := (b >>> 24) &&& 31
  let off := if g=300 then
    (if indexInBlock b w (t-base) 2 ≤ t-base then
      (if indexInBlock b w (t-base) 3 ≤ t-base then 3 else 2) else
      (if indexInBlock b w (t-base) 1 ≤ t-base then 1 else 0)) else seekInBlock b w (t-base) 0 5
  (o <<< 14) + 32*g + off
end ClusterNumeric

namespace ClusterNumeric
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quickBounds_eq (i : ℕ) (hi : i<54) : quickBounds i = bounds[i]! := by
 interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quickActive_eq (i : ℕ) (hi : i<9) : quickActive i = active[i]! := by
 interval_cases i <;> decide +kernel
def quickMask (q pivot : ℕ) : ℕ :=
 (List.range 9).foldl (fun m i => m &&& quickBounds (i*6+digit q i)) (quickActive pivot)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quickMask_eq (q pivot : ℕ) (hp : pivot<9) :
 quickMask q pivot = eligibleMask bounds active q pivot := by
 have fold_eq : ∀ xs : List ℕ, (∀ i ∈ xs, i<9) → ∀ m : ℕ,
     xs.foldl (fun a i => a &&& quickBounds (i*6+digit q i)) m =
     xs.foldl (fun a i => a &&& bounds[i*6+digit q i]!) m := by
  intro xs
  induction xs with
  | nil => intro _ m; rfl
  | cons i xs ih =>
   intro hxs m
   have hi : i<9 := hxs i (by simp)
   have hd : digit q i<6 := Nat.mod_lt _ (by decide)
   have hb : i*6+digit q i<54 := by omega
   simp only [List.foldl_cons]
   rw [quickBounds_eq _ hb]
   apply ih
   intro a ha
   exact hxs a (List.mem_cons_of_mem i ha)
 unfold quickMask eligibleMask
 rw [quickActive_eq _ hp]
 apply fold_eq
 intro i hi
 exact List.mem_range.mp hi
end ClusterNumeric

namespace ClusterNumeric
def certBoundsRow (i : ℕ) : Bool := (List.range 6).all (fun d => (List.range hist.size).all (fun h => bounds[i*6+d]!.testBit h == decide (digit (hist.get h).key i ≤ d)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def certBounds0 : certBoundsRow 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def certBounds1 : certBoundsRow 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def certBounds2 : certBoundsRow 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def certBounds3 : certBoundsRow 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def certBounds4 : certBoundsRow 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def certBounds5 : certBoundsRow 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def certBounds6 : certBoundsRow 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def certBounds7 : certBoundsRow 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def certBounds8 : certBoundsRow 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem concrete_bounds_ok : boundsCheck hist bounds = true := by
 change (List.range 9).all certBoundsRow = true
 apply List.all_eq_true.mpr
 intro i hi
 have hi' : i < 9 := List.mem_range.mp hi
 interval_cases i
 · exact certBounds0
 · exact certBounds1
 · exact certBounds2
 · exact certBounds3
 · exact certBounds4
 · exact certBounds5
 · exact certBounds6
 · exact certBounds7
 · exact certBounds8
end ClusterNumeric

namespace ClusterNumeric
def certActiveRow (i : ℕ) : Bool := (List.range hist.size).all (fun h => active[i]!.testBit h == ((List.range 6).any (fun j => (hist.get h).coeff j i != 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def certActive0 : certActiveRow 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def certActive1 : certActiveRow 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def certActive2 : certActiveRow 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def certActive3 : certActiveRow 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def certActive4 : certActiveRow 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def certActive5 : certActiveRow 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def certActive6 : certActiveRow 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def certActive7 : certActiveRow 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def certActive8 : certActiveRow 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem concrete_active_ok : activeCheck hist active = true := by
 change (List.range 9).all certActiveRow = true
 apply List.all_eq_true.mpr
 intro i hi
 have hi' : i < 9 := List.mem_range.mp hi
 interval_cases i
 · exact certActive0
 · exact certActive1
 · exact certActive2
 · exact certActive3
 · exact certActive4
 · exact certActive5
 · exact certActive6
 · exact certActive7
 · exact certActive8
end ClusterNumeric

namespace ClusterNumeric
def fastLogAux (n r : ℕ) : ℕ → ℕ
 | 0 => r
 | k+1 => if n >>> (2^k) = 0 then fastLogAux n r k else fastLogAux (n >>> (2^k)) (r+2^k) k
def fastLog2 (n : ℕ) : ℕ := fastLogAux n 0 11
def graph : Graph := ⟨9604,scalarCode,scalarPivot,nValue,edgeFor,lowBitPos,
  fun c => scalarValue c == 0, by
    intro c hc j
    have h : scalarValue c = 0 := eq_of_beq hc
    simp [nValue,h]⟩
def quickCheck (index : ℕ) : Bool :=
 strictN (scalarCode index) fun q => strictN (scalarPivot index) fun pivot =>
 if q=0 then (List.range 6).all (fun j => nValue index j == 1)
 else if pivot<9 ∧ 0<digit q pivot then
  match hashCompute hist graph A146126Sym.fusedOrient index q pivot hist.size (quickMask q pivot) with
  | none => false
  | some sums => (List.range 6).all (fun j => (digit q pivot : ℤ)*nValue index j == sums j)
 else false
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quickCheck_eq (index : ℕ) :
 quickCheck index = hashCheck hist graph bounds active A146126Sym.fusedOrient index := by
 simp only [quickCheck,hashCheck,strictN_spec,graph]
 split_ifs with hz hp
 · rfl
 · rw [quickMask_eq _ _ hp.1]
 · rfl

def HashGood (lo hi : ℕ) : Prop := ∀ i, lo ≤ i → i < hi → quickCheck i=true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hashGood_of_range (lo hi : ℕ)
 (hc : (List.range (hi-lo)).all (fun r => quickCheck (lo+r))=true) : HashGood lo hi := by
 intro i hlo hhi
 have hr : i-lo<hi-lo := by omega
 have h := List.all_eq_true.mp hc (i-lo) (List.mem_range.mpr hr)
 simpa only [Nat.add_sub_of_le hlo] using h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hashGood_join {lo mid hi : ℕ} (a : HashGood lo mid) (b : HashGood mid hi) : HashGood lo hi := by
 intro i hlo hhi
 by_cases hm : i < mid
 · exact a i hlo hm
 · exact b i (by omega) hhi
end ClusterNumeric

namespace ClusterNumeric
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem graphSection0 : HashGood 0 6746 := by
  have h000 : HashGood 0 240 := hashGood_of_range _ _ (by decide +kernel)
  have h001 : HashGood 240 417 := hashGood_of_range _ _ (by decide +kernel)
  have h002 : HashGood 417 600 := hashGood_of_range _ _ (by decide +kernel)
  have h003 : HashGood 600 686 := hashGood_of_range _ _ (by decide +kernel)
  have h004 : HashGood 686 805 := hashGood_of_range _ _ (by decide +kernel)
  have h005 : HashGood 805 1028 := hashGood_of_range _ _ (by decide +kernel)
  have h006 : HashGood 1028 1206 := hashGood_of_range _ _ (by decide +kernel)
  have h007 : HashGood 1206 1327 := hashGood_of_range _ _ (by decide +kernel)
  have h008 : HashGood 1327 1437 := hashGood_of_range _ _ (by decide +kernel)
  have h009 : HashGood 1437 1580 := hashGood_of_range _ _ (by decide +kernel)
  have h010 : HashGood 1580 1639 := hashGood_of_range _ _ (by decide +kernel)
  have h011 : HashGood 1639 1711 := hashGood_of_range _ _ (by decide +kernel)
  have h012 : HashGood 1711 1781 := hashGood_of_range _ _ (by decide +kernel)
  have h013 : HashGood 1781 1826 := hashGood_of_range _ _ (by decide +kernel)
  have h014 : HashGood 1826 1914 := hashGood_of_range _ _ (by decide +kernel)
  have h015 : HashGood 1914 1964 := hashGood_of_range _ _ (by decide +kernel)
  have h016 : HashGood 1964 2021 := hashGood_of_range _ _ (by decide +kernel)
  have h017 : HashGood 2021 2067 := hashGood_of_range _ _ (by decide +kernel)
  have h018 : HashGood 2067 2106 := hashGood_of_range _ _ (by decide +kernel)
  have h019 : HashGood 2106 2142 := hashGood_of_range _ _ (by decide +kernel)
  have h020 : HashGood 2142 2180 := hashGood_of_range _ _ (by decide +kernel)
  have h021 : HashGood 2180 2317 := hashGood_of_range _ _ (by decide +kernel)
  have h022 : HashGood 2317 2510 := hashGood_of_range _ _ (by decide +kernel)
  have h023 : HashGood 2510 2750 := hashGood_of_range _ _ (by decide +kernel)
  have h024 : HashGood 2750 2990 := hashGood_of_range _ _ (by decide +kernel)
  have h025 : HashGood 2990 3230 := hashGood_of_range _ _ (by decide +kernel)
  have h026 : HashGood 3230 3470 := hashGood_of_range _ _ (by decide +kernel)
  have h027 : HashGood 3470 3598 := hashGood_of_range _ _ (by decide +kernel)
  have h028 : HashGood 3598 3838 := hashGood_of_range _ _ (by decide +kernel)
  have h029 : HashGood 3838 4064 := hashGood_of_range _ _ (by decide +kernel)
  have h030 : HashGood 4064 4221 := hashGood_of_range _ _ (by decide +kernel)
  have h031 : HashGood 4221 4461 := hashGood_of_range _ _ (by decide +kernel)
  have h032 : HashGood 4461 4579 := hashGood_of_range _ _ (by decide +kernel)
  have h033 : HashGood 4579 4819 := hashGood_of_range _ _ (by decide +kernel)
  have h034 : HashGood 4819 4892 := hashGood_of_range _ _ (by decide +kernel)
  have h035 : HashGood 4892 5062 := hashGood_of_range _ _ (by decide +kernel)
  have h036 : HashGood 5062 5157 := hashGood_of_range _ _ (by decide +kernel)
  have h037 : HashGood 5157 5367 := hashGood_of_range _ _ (by decide +kernel)
  have h038 : HashGood 5367 5566 := hashGood_of_range _ _ (by decide +kernel)
  have h039 : HashGood 5566 5687 := hashGood_of_range _ _ (by decide +kernel)
  have h040 : HashGood 5687 5861 := hashGood_of_range _ _ (by decide +kernel)
  have h041 : HashGood 5861 6026 := hashGood_of_range _ _ (by decide +kernel)
  have h042 : HashGood 6026 6266 := hashGood_of_range _ _ (by decide +kernel)
  have h043 : HashGood 6266 6506 := hashGood_of_range _ _ (by decide +kernel)
  have h044 : HashGood 6506 6746 := hashGood_of_range _ _ (by decide +kernel)
  exact (hashGood_join (hashGood_join (hashGood_join (hashGood_join (hashGood_join (hashGood_join h000 h001) (hashGood_join h002 h003)) (hashGood_join (hashGood_join h004 h005) (hashGood_join h006 h007))) (hashGood_join (hashGood_join (hashGood_join h008 h009) (hashGood_join h010 h011)) (hashGood_join (hashGood_join h012 h013) (hashGood_join h014 h015)))) (hashGood_join (hashGood_join (hashGood_join (hashGood_join h016 h017) (hashGood_join h018 h019)) (hashGood_join (hashGood_join h020 h021) (hashGood_join h022 h023))) (hashGood_join (hashGood_join (hashGood_join h024 h025) (hashGood_join h026 h027)) (hashGood_join (hashGood_join h028 h029) (hashGood_join h030 h031))))) (hashGood_join (hashGood_join (hashGood_join (hashGood_join h032 h033) (hashGood_join h034 h035)) (hashGood_join (hashGood_join h036 h037) (hashGood_join h038 h039))) (hashGood_join (hashGood_join (hashGood_join h040 h041) (hashGood_join h042 h043)) h044)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem graphSection1 : HashGood 6746 9342 := by
  have h045 : HashGood 6746 6986 := hashGood_of_range _ _ (by decide +kernel)
  have h046 : HashGood 6986 7143 := hashGood_of_range _ _ (by decide +kernel)
  have h047 : HashGood 7143 7301 := hashGood_of_range _ _ (by decide +kernel)
  have h048 : HashGood 7301 7358 := hashGood_of_range _ _ (by decide +kernel)
  have h049 : HashGood 7358 7516 := hashGood_of_range _ _ (by decide +kernel)
  have h050 : HashGood 7516 7555 := hashGood_of_range _ _ (by decide +kernel)
  have h051 : HashGood 7555 7623 := hashGood_of_range _ _ (by decide +kernel)
  have h052 : HashGood 7623 7682 := hashGood_of_range _ _ (by decide +kernel)
  have h053 : HashGood 7682 7761 := hashGood_of_range _ _ (by decide +kernel)
  have h054 : HashGood 7761 7855 := hashGood_of_range _ _ (by decide +kernel)
  have h055 : HashGood 7855 7899 := hashGood_of_range _ _ (by decide +kernel)
  have h056 : HashGood 7899 7946 := hashGood_of_range _ _ (by decide +kernel)
  have h057 : HashGood 7946 7992 := hashGood_of_range _ _ (by decide +kernel)
  have h058 : HashGood 7992 8080 := hashGood_of_range _ _ (by decide +kernel)
  have h059 : HashGood 8080 8114 := hashGood_of_range _ _ (by decide +kernel)
  have h060 : HashGood 8114 8175 := hashGood_of_range _ _ (by decide +kernel)
  have h061 : HashGood 8175 8366 := hashGood_of_range _ _ (by decide +kernel)
  have h062 : HashGood 8366 8445 := hashGood_of_range _ _ (by decide +kernel)
  have h063 : HashGood 8445 8462 := hashGood_of_range _ _ (by decide +kernel)
  have h064 : HashGood 8462 8494 := hashGood_of_range _ _ (by decide +kernel)
  have h065 : HashGood 8494 8515 := hashGood_of_range _ _ (by decide +kernel)
  have h066 : HashGood 8515 8534 := hashGood_of_range _ _ (by decide +kernel)
  have h067 : HashGood 8534 8559 := hashGood_of_range _ _ (by decide +kernel)
  have h068 : HashGood 8559 8582 := hashGood_of_range _ _ (by decide +kernel)
  have h069 : HashGood 8582 8595 := hashGood_of_range _ _ (by decide +kernel)
  have h070 : HashGood 8595 8614 := hashGood_of_range _ _ (by decide +kernel)
  have h071 : HashGood 8614 8622 := hashGood_of_range _ _ (by decide +kernel)
  have h072 : HashGood 8622 8848 := hashGood_of_range _ _ (by decide +kernel)
  have h073 : HashGood 8848 9088 := hashGood_of_range _ _ (by decide +kernel)
  have h074 : HashGood 9088 9148 := hashGood_of_range _ _ (by decide +kernel)
  have h075 : HashGood 9148 9233 := hashGood_of_range _ _ (by decide +kernel)
  have h076 : HashGood 9233 9282 := hashGood_of_range _ _ (by decide +kernel)
  have h077 : HashGood 9282 9297 := hashGood_of_range _ _ (by decide +kernel)
  have h078 : HashGood 9297 9342 := hashGood_of_range _ _ (by decide +kernel)
  exact (hashGood_join (hashGood_join (hashGood_join (hashGood_join (hashGood_join (hashGood_join h045 h046) (hashGood_join h047 h048)) (hashGood_join (hashGood_join h049 h050) (hashGood_join h051 h052))) (hashGood_join (hashGood_join (hashGood_join h053 h054) (hashGood_join h055 h056)) (hashGood_join (hashGood_join h057 h058) (hashGood_join h059 h060)))) (hashGood_join (hashGood_join (hashGood_join (hashGood_join h061 h062) (hashGood_join h063 h064)) (hashGood_join (hashGood_join h065 h066) (hashGood_join h067 h068))) (hashGood_join (hashGood_join (hashGood_join h069 h070) (hashGood_join h071 h072)) (hashGood_join (hashGood_join h073 h074) (hashGood_join h075 h076))))) (hashGood_join h077 h078))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem graphSection2 : HashGood 9342 9604 := by
  have h079 : HashGood 9342 9381 := hashGood_of_range _ _ (by decide +kernel)
  have h080 : HashGood 9381 9406 := hashGood_of_range _ _ (by decide +kernel)
  have h081 : HashGood 9406 9417 := hashGood_of_range _ _ (by decide +kernel)
  have h082 : HashGood 9417 9429 := hashGood_of_range _ _ (by decide +kernel)
  have h083 : HashGood 9429 9443 := hashGood_of_range _ _ (by decide +kernel)
  have h084 : HashGood 9443 9451 := hashGood_of_range _ _ (by decide +kernel)
  have h085 : HashGood 9451 9457 := hashGood_of_range _ _ (by decide +kernel)
  have h086 : HashGood 9457 9466 := hashGood_of_range _ _ (by decide +kernel)
  have h087 : HashGood 9466 9470 := hashGood_of_range _ _ (by decide +kernel)
  have h088 : HashGood 9470 9503 := hashGood_of_range _ _ (by decide +kernel)
  have h089 : HashGood 9503 9523 := hashGood_of_range _ _ (by decide +kernel)
  have h090 : HashGood 9523 9541 := hashGood_of_range _ _ (by decide +kernel)
  have h091 : HashGood 9541 9552 := hashGood_of_range _ _ (by decide +kernel)
  have h092 : HashGood 9552 9556 := hashGood_of_range _ _ (by decide +kernel)
  have h093 : HashGood 9556 9567 := hashGood_of_range _ _ (by decide +kernel)
  have h094 : HashGood 9567 9573 := hashGood_of_range _ _ (by decide +kernel)
  have h095 : HashGood 9573 9577 := hashGood_of_range _ _ (by decide +kernel)
  have h096 : HashGood 9577 9583 := hashGood_of_range _ _ (by decide +kernel)
  have h097 : HashGood 9583 9588 := hashGood_of_range _ _ (by decide +kernel)
  have h098 : HashGood 9588 9591 := hashGood_of_range _ _ (by decide +kernel)
  have h099 : HashGood 9591 9593 := hashGood_of_range _ _ (by decide +kernel)
  have h100 : HashGood 9593 9596 := hashGood_of_range _ _ (by decide +kernel)
  have h101 : HashGood 9596 9598 := hashGood_of_range _ _ (by decide +kernel)
  have h102 : HashGood 9598 9600 := hashGood_of_range _ _ (by decide +kernel)
  have h103 : HashGood 9600 9601 := hashGood_of_range _ _ (by decide +kernel)
  have h104 : HashGood 9601 9602 := hashGood_of_range _ _ (by decide +kernel)
  have h105 : HashGood 9602 9603 := hashGood_of_range _ _ (by decide +kernel)
  have h106 : HashGood 9603 9604 := hashGood_of_range _ _ (by decide +kernel)
  exact (hashGood_join (hashGood_join (hashGood_join (hashGood_join (hashGood_join h079 h080) (hashGood_join h081 h082)) (hashGood_join (hashGood_join h083 h084) (hashGood_join h085 h086))) (hashGood_join (hashGood_join (hashGood_join h087 h088) (hashGood_join h089 h090)) (hashGood_join (hashGood_join h091 h092) (hashGood_join h093 h094)))) (hashGood_join (hashGood_join (hashGood_join (hashGood_join h095 h096) (hashGood_join h097 h098)) (hashGood_join (hashGood_join h099 h100) (hashGood_join h101 h102))) (hashGood_join (hashGood_join h103 h104) (hashGood_join h105 h106))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hashGoodAll : HashGood 0 9604 := (hashGood_join (hashGood_join graphSection0 graphSection1) graphSection2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hashAllChecks : ∀ index<graph.size,
 hashCheck hist graph bounds active A146126Sym.fusedOrient index=true := by
 intro index hi
 rw [← quickCheck_eq]
 exact hashGoodAll index (Nat.zero_le _) hi

def hashAnswers : List ℤ := [2829619,4281852,6235203,8794216,12073419,16197324]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hashRootCode : scalarCode 9603=10077695 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hashRootValues : (List.range 6).all (fun j => nValue 9603 j == hashAnswers.getD j 0)=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hash_six_values
 (actual : ℕ → ℕ → ℤ)
 (hinv : ∀ q o j, j<6 → actual (A146126Sym.fusedOrient q o) j=actual q j)
 (base : ∀ j<6, actual 0 j=1)
 (recurrence : ∀ q pivot, pivot<9 → 0<digit q pivot → ∀ j<6,
  (digit q pivot : ℤ)*actual q j=semanticRHS hist q pivot (fun r => actual r j) j) :
 ∀ j<6, actual 10077695 j=hashAnswers.getD j 0 := by
 intro j hj
 have hs := hash_sound hist graph bounds active A146126Sym.fusedOrient hashAllChecks
  concrete_bounds_ok concrete_active_ok actual hinv base recurrence 9603 (by decide) j hj
 change actual (scalarCode 9603) j=nValue 9603 j at hs
 rw [hashRootCode] at hs
 have hv := List.all_eq_true.mp hashRootValues j (List.mem_range.mpr hj)
 exact hs.trans (by simpa using hv)
end ClusterNumeric

namespace A146126Hist
open A146126Shapes A146126Cert
def stable (n h : ℕ) (r t : ℤ) : Prop :=
  r=t ∨ (2≤r ∧ r+h+2<n) ∧ (2≤t ∧ t+h+2<n)
theorem stable_refl (n h : ℕ) (r : ℤ) : stable n h r r := Or.inl rfl

private def squeeze (n h r : ℕ) : Option ℤ :=
  if n ≤ r+h then none else if 2 ≤ r ∧ r+h+2<n then some 2 else some r

private theorem literal_axis {n h} (hn : 13 ≤ n) (hn' : n ≤ 18) (hh : h ≤ 6) :
    (List.range n).filterMap (squeeze n h) =
    (axisClasses n h).flatMap (fun rm => List.replicate rm.2 rm.1) := by
  interval_cases n <;> interval_cases h <;> decide +kernel

private theorem sum_flats {α} (l : List α) (f : α → List ℤ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons,ih]

private theorem lift_sum {α β : Type*} (f : β → ℤ) (g : α → Option β) (xs : List α) :
    (xs.map (fun a => (g a).elim 0 f)).sum = ((xs.filterMap g).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : g x <;> simp [h,ih]

private theorem class_sum (f : ℤ → ℤ) (xs : List (ℤ × ℕ)) :
    ((xs.flatMap (fun rm => List.replicate rm.2 rm.1)).map f).sum =
    (xs.map (fun rm => (rm.2 : ℤ)*f rm.1)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih,nsmul_eq_mul]

theorem axis_sum (n h : ℕ) (hn : 13 ≤ n) (hn' : n ≤ 18) (hh : h ≤ 6) (f : ℤ → ℤ)
    (invalid : ∀ r : ℕ, r < n → n ≤ r+h → f r=0)
    (inv : ∀ r t, stable n h r t → f r = f t) :
    ((List.range n).map (fun (r : ℕ) => f (r : ℤ))).sum =
      ((axisClasses n h).map (fun rm => (rm.2 : ℤ)*f rm.1)).sum := by
  rw [←class_sum,←literal_axis hn hn' hh,←lift_sum]
  congr 1
  apply List.map_congr_left
  intro r hr
  have hrn := List.mem_range.mp hr
  unfold squeeze
  split
  · exact invalid _ hrn (by assumption)
  · split
    · apply inv
      right; omega
    · rfl

theorem origin_sum (n : ℕ) (s : Shape) (hn : 13 ≤ n) (hn' : n ≤ 18)
    (h1 : extent s Prod.fst ≤ 6) (h2 : extent s Prod.snd ≤ 6) (f : P → ℤ)
    (invalid : ∀ (r c : ℕ), r<n → c<n →
      (n ≤ r+extent s Prod.fst ∨ n ≤ c+extent s Prod.snd) → f (r,c) = 0)
    (inv : ∀ (v w : P), stable n (extent s Prod.fst) v.1 w.1 →
      stable n (extent s Prod.snd) v.2 w.2 → f v=f w) :
    ((origins n).map f).sum =
    ((originClasses n s).map fun vm => (vm.2:ℤ)*f vm.1).sum := by
  let H := extent s Prod.fst
  let K := extent s Prod.snd
  have row (r : ℤ) (hr : ∃ z : ℕ, z<n ∧ r = z) :
      ((List.range n).map fun (c : ℕ) => f (r,(c : ℤ))).sum =
      ((axisClasses n K).map fun cm => (cm.2:ℤ)*f (r,cm.1)).sum := by
    apply axis_sum n K hn hn' h2 (fun c : ℤ => f (r,c))
    · obtain ⟨z,hz,rfl⟩ := hr
      exact fun c hc hk => invalid _ _ hz hc (Or.inr hk)
    · exact fun a b h => inv _ _ (stable_refl ..) h
  let g (r : ℤ) := ((List.range n).map fun (c : ℕ) => f (r,(c : ℤ))).sum
  have outer := axis_sum n H hn hn' h1 g (by
    intro r hr hh
    change (List.map _ _).sum = 0
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
    exact invalid _ _ hr (List.mem_range.mp hc) (.inl hh)) (by
    intro r u h
    apply congrArg List.sum
    exact List.map_congr_left fun c _ => inv _ _ h (stable_refl ..))
  calc
    _ = ((List.range n).map fun (r : ℕ) => g (r : ℤ)).sum := by
      simp [origins,g,List.map_flatMap,sum_flats,Function.comp_def]
    _ = _ := outer
    _ = _ := by
      simp only [originClasses,List.map_flatMap,sum_flats,List.map_map,Function.comp_def]
      apply congrArg List.sum
      apply List.map_congr_left; intro rm hm
      have hr : ∃ z : ℕ, z<n ∧ rm.1 = z := by
        obtain ⟨v,m⟩ := rm
        simp only [axisClasses,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
        rcases hm with h|h|h|h|h
        · exact ⟨0,by omega,h.1⟩
        · exact ⟨1,by omega,h.1⟩
        · exact ⟨2,by omega,h.1⟩
        · exact ⟨n-H-2,by omega,h.1⟩
        · exact ⟨n-H-1,by omega,h.1⟩
      rw [show g rm.1 = _ from row rm.1 hr]
      simp [Int.natCast_mul,mul_assoc,List.sum_map_mul_left,K]
end A146126Hist

namespace A146126Shapes
private def lexlt (p q : P) := p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2
private instance : Std.Irrefl lexlt where irrefl _ := by simp [lexlt]
private instance (x y : P) : Decidable (lexlt x y) := inferInstanceAs (Decidable (_ ∨ _))
private instance : Std.Antisymm lexlt where
  antisymm x y h g := by
    apply Prod.ext <;> simp only [lexlt] at h g <;> omega

def entryOK (s : Shape) : Prop :=
  s.Nodup ∧ s.Pairwise lexlt ∧
  (∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) ∧
  (∃ p ∈ s, p.1 = 0) ∧ (∃ p ∈ s, p.2 = 0)
instance (s : Shape) : Decidable (entryOK s) := by unfold entryOK; infer_instance

set_option maxRecDepth 100000 in
private theorem entryCert : catalogue.all (fun s => decide (entryOK s)) = true := by decide +kernel
theorem entry_ok {s} (hs : s ∈ catalogue) : entryOK s :=
  of_decide_eq_true (List.all_eq_true.mp entryCert s hs)
theorem entry_nodup {s} (hs : s ∈ catalogue) : s.Nodup := (entry_ok hs).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem catalogue_nodup : catalogue.Nodup := by decide +kernel

theorem mem_layout {s : Shape} {x v : P} : x ∈ layout s v ↔ ∃ a ∈ s, a + v = x := by
  simp only [layout,shift,List.mem_toFinset,List.mem_map]

theorem catalogue_layout_inj {s t v w} (hs : s ∈ catalogue) (ht : t ∈ catalogue)
    (h : layout s v = layout t w) : s=t ∧ v=w := by
  have d (s t : Shape) (v w : P) (hs : entryOK s) (ht : entryOK t)
      (h : layout s v = layout t w) : w.1 ≤ v.1 ∧ w.2 ≤ v.2 := by
    obtain ⟨a,ha,ea⟩ := hs.2.2.2.1
    obtain ⟨b,hb,eb⟩ := hs.2.2.2.2
    have lay (p : P) (hp : p ∈ s) : ∃ y ∈ t, y+w=p+v := by
      apply mem_layout.mp; rw [←h]; exact mem_layout.mpr ⟨p,hp,rfl⟩
    obtain ⟨a',ha',da⟩ := lay a ha
    obtain ⟨b',hb',db⟩ := lay b hb
    have ax := (ht.2.2.1 _ ha').1
    have by' := (ht.2.2.1 _ hb').2
    have ex := congrArg Prod.fst da
    have ey := congrArg Prod.snd db
    change a'.1+w.1=a.1+v.1 at ex
    change b'.2+w.2=b.2+v.2 at ey
    omega
  have l := d _ _ _ _ (entry_ok hs) (entry_ok ht) h
  have r := d _ _ _ _ (entry_ok ht) (entry_ok hs) h.symm
  obtain rfl : v=w := Prod.ext (by omega) (by omega)
  refine ⟨List.Pairwise.eq_of_mem_iff (entry_ok hs).2.1 (entry_ok ht).2.1 ?_,rfl⟩
  intro p
  have m := Finset.ext_iff.mp h (p+v)
  simpa [mem_layout] using m

theorem fits_of_rep {n s v} {F : Board n} (h : layout s v = F.image xy) :
    fits n (shift s v) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have hm : x ∈ layout s v := List.mem_toFinset.mpr hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (h ▸ hm)
  exact inside_xy p

theorem origin_of_rep {n s v} {F : Board n} (hs : s ∈ catalogue) (h : layout s v = F.image xy) :
    ∃ i : ℕ, i < n ∧ ∃ j : ℕ, j < n ∧ v = ((i:ℤ),(j:ℤ)) := by
  have one (x : P) (hx : x ∈ s) : ∃ p ∈ F, xy p = x+v := by
    apply Finset.mem_image.mp
    rw [←h]; exact mem_layout.mpr ⟨x,hx,rfl⟩
  obtain ⟨a,ha,ea⟩ := (entry_ok hs).2.2.2.1
  obtain ⟨b,hb,eb⟩ := (entry_ok hs).2.2.2.2
  obtain ⟨p,_,ep⟩ := one a ha
  obtain ⟨q,_,eq⟩ := one b hb
  have er := congrArg Prod.fst ep
  have ec := congrArg Prod.snd eq
  change (p.1.val:ℤ)=a.1+v.1 at er
  change (q.2.val:ℤ)=b.2+v.2 at ec
  exact ⟨p.1.val,p.1.isLt,q.2.val,q.2.isLt,Prod.ext (by simpa [ea] using er.symm) (by simpa [eb] using ec.symm)⟩
end A146126Shapes

namespace A146126Hist
open A146126Shapes A146126Cert

def bounded (h k : ℕ) (s : Shape) : Prop :=
  ∀ p ∈ s, 0 ≤ p.1 ∧ p.1 ≤ h ∧ 0 ≤ p.2 ∧ p.2 ≤ k

def stable2 (n h k : ℕ) (v w : P) : Prop :=
  stable n h v.1 w.1 ∧ stable n k v.2 w.2

theorem shift_mem_iff (s : Shape) (p v : P) : p+v ∈ shift s v ↔ p ∈ s := by
  simp [shift]

theorem contains_shift (s : Shape) (p v : P) :
    (shift s v).contains (p+v) = s.contains p := by
  apply Bool.eq_iff_iff.mpr; simp [shift_mem_iff]

theorem clean_shift (s : Shape) (v : P) : clean (shift s v) = clean s := by
  apply Bool.eq_iff_iff.mpr
  simp [clean,shift,adjacent]

theorem conf_shift (s t : Shape) (v : P) : confB (shift s v) (shift t v) = confB s t := by
  simp only [confB,shift,List.any_map,Function.comp_def]
  apply congrArg (fun f : P → Bool => s.any f)
  funext x
  apply congrArg (fun f : P → Bool => t.any f)
  funext y
  apply Bool.eq_iff_iff.mpr
  constructor <;> intro h <;> apply decide_eq_true <;>
    simpa [near] using (of_decide_eq_true h)


private theorem all_mem_congr {α} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun hh x hx => h x hx ▸ hh x hx,fun hh x hx => (h x hx).symm ▸ hh x hx⟩

private theorem any_mem_congr {α} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.any f = l.any g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor <;> rintro ⟨x,hx,hv⟩ <;> exact ⟨x,hx,by simpa [h x hx] using hv⟩
private theorem cover_inside {n h k : ℕ} {v w p : P} (hs : stable2 n h k v w)
    (hp : -2≤p.1 ∧ p.1≤(h:ℤ)+2 ∧ -2≤p.2 ∧ p.2≤(k:ℤ)+2) :
    inside n (p+v) = inside n (p+w) := by
  simp only [inside,Prod.fst_add,Prod.snd_add,decide_eq_decide]
  rcases hs with ⟨(er|⟨hr,hr'⟩),(ec|⟨hc,hc'⟩)⟩ <;> omega

theorem fits_stable {n h k s v w} (hs : stable2 n h k v w) (hb : bounded h k s) :
    fits n (shift s v) = fits n (shift s w) := by
  simp only [fits,shift,List.all_map,Function.comp_def]
  apply all_mem_congr; intro p hp
  exact cover_inside hs (by have := hb p hp; omega)

private theorem cover_window {n h k : ℕ} {v w p : P} (hs : stable2 n h k v w)
    (hp : 0≤p.1 ∧ p.1≤h ∧ 0≤p.2 ∧ p.2≤k) (j : Fin 3 × Fin 3) :
    ((j.1.val:ℤ) ≤ (p+v).1 ∧ (p+v).1 < ((j.1.val+(n-2):ℕ):ℤ) ∧
     (j.2.val:ℤ) ≤ (p+v).2 ∧ (p+v).2 < ((j.2.val+(n-2):ℕ):ℤ)) ↔
    ((j.1.val:ℤ) ≤ (p+w).1 ∧ (p+w).1 < ((j.1.val+(n-2):ℕ):ℤ) ∧
     (j.2.val:ℤ) ≤ (p+w).2 ∧ (p+w).2 < ((j.2.val+(n-2):ℕ):ℤ)) := by
  have hu := j.1.isLt
  have hv := j.2.isLt
  simp only [Prod.fst_add,Prod.snd_add]
  rcases hs with ⟨(er|⟨hr,hr'⟩),(ec|⟨hc,hc'⟩)⟩ <;> omega

theorem wt_stable {n h k s v w} (hs : stable2 n h k v w) (hb : bounded h k s)
    (j : Fin 3 × Fin 3) : wt n (shift s v) j = wt n (shift s w) j := by
  simp only [wt,shift,List.filter_map,List.length_map,Function.comp_def]
  apply congrArg List.length
  apply List.filter_congr
  intro p hp
  exact decide_eq_decide.mpr (cover_window hs (hb p hp) j)

private theorem watch_shift (s : Shape) (v : P) : watch (shift s v) = shift (watch s) v := by
  simp only [watch,shift,List.map_append,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  congr 1
  apply congrArg (fun f => s.flatMap f)
  funext p; apply List.map_congr_left; intro d _; abel

private theorem von_bounds {d : P} (hd : d ∈ von) :
    -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 := by
  simp only [von,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide

private theorem watch_bounds {h k s x} (hb : bounded h k s) (hx : x ∈ watch s) :
    -1 ≤ x.1 ∧ x.1 ≤ (h:ℤ)+1 ∧ -1 ≤ x.2 ∧ x.2 ≤ (k:ℤ)+1 := by
  rcases List.mem_append.mp hx with h|h
  · have := hb x h; omega
  · obtain ⟨p,hp,y⟩ := List.mem_flatMap.mp h
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp y
    have hp' := hb p hp
    have hd' := von_bounds hd
    simp only [Prod.fst_add,Prod.snd_add]; omega

private theorem all_shift (f : P → Bool) (s : Shape) (v : P) :
    (shift s v).all f = s.all (fun x => f (x+v)) := by
  simp only [shift,List.all_map,Function.comp_def]

theorem good_stable {n h k s v w} (hs : stable2 n h k v w) (hb : bounded h k s) :
    goodB n (shift s v) = goodB n (shift s w) := by
  simp only [goodB,watch_shift,all_shift]
  apply all_mem_congr
  intro x hx
  have hx' := watch_bounds hb hx
  have hi := cover_inside hs (p:=x) (by omega)
  rw [hi]
  apply congrArg (fun b => !inside n (x+w) || b)
  apply any_mem_congr; intro d hd
  have hd' := von_bounds hd
  have hi' := cover_inside hs (p:=x+d) (by simp only [Prod.fst_add,Prod.snd_add]; omega)
  rw [show x+v+d=x+d+v by abel,show x+w+d=x+d+w by abel,hi']
  simp only [contains_shift]

private theorem weak_forward (s : Shape) (v : P) (hc : weakConn s = true) :
    weakConn (shift s v) = true := by
  simp only [weakConn,decide_eq_true_eq,Finset.mem_powerset] at hc ⊢
  have he : (shift s v).toFinset = s.toFinset.image (·+v) := by
    ext p
    simp only [shift,List.mem_toFinset,List.mem_map,Finset.mem_image]
  rw [he]
  refine ⟨hc.1.image _,?_⟩
  intro d hsub hd hclosed
  let D := d.image (·-v)
  have sub : D ⊆ s.toFinset := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (hsub hx)
    simpa using hy
  have hinv : ∀ z, z ∈ D ↔ z+v ∈ d := by
    intro z; simp only [D, Finset.mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩; simpa using hx
    · intro h; exact ⟨z+v,h,by abel⟩
  have e := hc.2 D sub (hd.image _) (by
    intro x hx y hy hnear
    apply (hinv y).mpr
    exact hclosed _ ((hinv x).mp hx) _ (Finset.mem_image_of_mem _ hy) (by simpa [near] using hnear))
  rw [←e]
  ext p
  simp only [Finset.mem_image]
  constructor
  · intro h
    exact ⟨p-v,(hinv _).mpr (by simpa using h),by abel⟩
  · rintro ⟨p,hp,rfl⟩; exact (hinv p).mp hp

theorem weak_shift (s : Shape) (v : P) : weakConn (shift s v) = weakConn s := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    simpa [shift,List.map_map,Function.comp_def] using weak_forward _ (-v) h
  · exact weak_forward _ _
theorem atomB_stable {n h k s v w} (hs : stable2 n h k v w) (hb : bounded h k s) :
    atomB n (shift s v) = atomB n (shift s w) := by
  unfold atomB
  rw [clean_shift,clean_shift,weak_shift,weak_shift,fits_stable hs hb,good_stable hs hb]
  simp only [shift,List.length_map]


def shapeBox (s : Shape) : Prop :=
  let H := extent s Prod.fst
  let K := extent s Prod.snd
  H ≤ 6 ∧ K ≤ 6 ∧ bounded H K s ∧
  (∃ p ∈ s, p.1 = (H:ℤ)) ∧ (∃ p ∈ s, p.2 = (K:ℤ))
instance (s : Shape) : Decidable (shapeBox s) := by unfold shapeBox bounded; infer_instance

set_option maxRecDepth 100000 in
private theorem shapeBox_cert : catalogue.all (fun s => decide (shapeBox s)) = true := by decide +kernel

theorem catalogue_box {s} (hs : s ∈ catalogue) : shapeBox s :=
  of_decide_eq_true (List.all_eq_true.mp shapeBox_cert s hs)

theorem catalogue_bounds {s} (hs : s ∈ catalogue) :
    bounded (extent s Prod.fst) (extent s Prod.snd) s := (catalogue_box hs).2.2.1

theorem catalogue_extent_le {s} (hs : s ∈ catalogue) :
    extent s Prod.fst ≤ 6 ∧ extent s Prod.snd ≤ 6 :=
  ⟨(catalogue_box hs).1,(catalogue_box hs).2.1⟩

theorem bad_point {n s r c} (hs : s ∈ catalogue)
    (hi : n ≤ r+extent s Prod.fst ∨ n ≤ c+extent s Prod.snd) :
    ∃ p ∈ s, inside n (p+((r:ℤ),(c:ℤ))) = false := by
  rcases hi with hr|hc
  · obtain ⟨p,hp,he⟩ := (catalogue_box hs).2.2.2.1
    exact ⟨p,hp,by simp [inside,he]; omega⟩
  · obtain ⟨p,hp,he⟩ := (catalogue_box hs).2.2.2.2
    exact ⟨p,hp,by simp [inside,he]; omega⟩

theorem fits_false_of {n s v p} (hp : p ∈ s) (hi : inside n (p+v) = false) :
    fits n (shift s v) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hx : p+v ∈ shift s v := (shift_mem_iff ..).mpr hp
  have e := List.all_eq_true.mp h _ hx
  rw [hi] at e; contradiction

theorem invalid_fits {n s r c} (hs : s ∈ catalogue)
    (hi : n ≤ r+extent s Prod.fst ∨ n ≤ c+extent s Prod.snd) :
    fits n (shift s ((r:ℤ),(c:ℤ))) = false := by
  obtain ⟨p,hp,he⟩ := bad_point hs hi
  exact fits_false_of hp he

theorem invalid_pair_fits {n s r c} {ab : Shape × Shape} (hs : s ∈ catalogue)
    (hab : ab ∈ decorations s) (hi : n ≤ r+extent s Prod.fst ∨ n ≤ c+extent s Prod.snd) :
    fits n (shift ab.1 ((r:ℤ),(c:ℤ))) = false ∨ fits n (shift ab.2 ((r:ℤ),(c:ℤ))) = false := by
  obtain ⟨p,hp,he⟩ := bad_point hs hi
  rcases ((mem_decorations ..).mp hab).2.2.2 p hp with ha|hb
  · exact Or.inl (fits_false_of ha he)
  · exact Or.inr (fits_false_of hb he)
end A146126Hist

namespace A146126Hist
open A146126Shapes A146126Cert SignedHistogram

def singleContribution (n : ℕ) (i : Fin 9) (f : ℕ → ℤ) (s : Shape) (v : P) : ℤ :=
  let a := shift s v
  if atomB n a then (singleEvent n a).2 i * f (singleEvent n a).1 else 0

def pairContribution (n : ℕ) (i : Fin 9) (f : ℕ → ℤ) (ab : Shape × Shape) (v : P) : ℤ :=
  let a := shift ab.1 v
  let b := shift ab.2 v
  if atomB n a && atomB n b && confB a b then
    (pairEvent n (a,b)).2 i * f (pairEvent n (a,b)).1 else 0

theorem profile_stable {n h k s v w} (hs : stable2 n h k v w) (hb : bounded h k s) :
    profile n (shift s v) = profile n (shift s w) := by
  funext i
  exact wt_stable hs hb (coord i)

theorem singleContribution_stable {n h k s v w} (hs : stable2 n h k v w)
    (hb : bounded h k s) (i : Fin 9) (f : ℕ → ℤ) :
    singleContribution n i f s v = singleContribution n i f s w := by
  unfold singleContribution singleEvent
  dsimp only
  rw [atomB_stable hs hb, profile_stable hs hb]

theorem pairContribution_stable {n h k ab v w} (hs : stable2 n h k v w)
    (ha : bounded h k ab.1) (hb : bounded h k ab.2) (i : Fin 9) (f : ℕ → ℤ) :
    pairContribution n i f ab v = pairContribution n i f ab w := by
  unfold pairContribution pairEvent
  dsimp only
  rw [atomB_stable hs ha, atomB_stable hs hb, conf_shift, conf_shift,
    profile_stable hs ha, profile_stable hs hb]

theorem single_origin_sum (n : ℕ) (s : Shape) (hn : 13 ≤ n) (hn' : n ≤ 18)
    (hh : extent s Prod.fst ≤ 6) (hk : extent s Prod.snd ≤ 6)
    (hb : bounded (extent s Prod.fst) (extent s Prod.snd) s)
    (invalid : ∀ r c : ℕ, r<n → c<n →
      (n ≤ r+extent s Prod.fst ∨ n ≤ c+extent s Prod.snd) →
        fits n (shift s (r,c)) = false) (i : Fin 9) (f : ℕ → ℤ) :
    ((origins n).map (singleContribution n i f s)).sum =
      ((originClasses n s).map fun vm =>
        (vm.2 : ℤ) * singleContribution n i f s vm.1).sum := by
  apply origin_sum n s hn hn' hh hk
  · intro r c hr hc he
    simp [singleContribution, atomB, invalid r c hr hc he]
  · intro v w hv hw
    exact singleContribution_stable ⟨hv,hw⟩ hb i f

theorem pair_origin_sum (n : ℕ) (s : Shape) (ab : Shape × Shape)
    (hn : 13 ≤ n) (hn' : n ≤ 18)
    (hh : extent s Prod.fst ≤ 6) (hk : extent s Prod.snd ≤ 6)
    (ha : bounded (extent s Prod.fst) (extent s Prod.snd) ab.1)
    (hb : bounded (extent s Prod.fst) (extent s Prod.snd) ab.2)
    (invalid : ∀ r c : ℕ, r<n → c<n →
      (n ≤ r+extent s Prod.fst ∨ n ≤ c+extent s Prod.snd) →
        fits n (shift ab.1 (r,c)) = false ∨ fits n (shift ab.2 (r,c)) = false)
    (i : Fin 9) (f : ℕ → ℤ) :
    ((origins n).map (pairContribution n i f ab)).sum =
      ((originClasses n s).map fun vm =>
        (vm.2 : ℤ) * pairContribution n i f ab vm.1).sum := by
  apply origin_sum n s hn hn' hh hk
  · intro r c hr hc he
    rcases invalid r c hr hc he with hbad | hbad <;>
      simp [pairContribution, atomB, hbad]
  · intro v w hv hw
    exact pairContribution_stable ⟨hv,hw⟩ ha hb i f

theorem pairContribution_unclean {n : ℕ} {ab : Shape × Shape}
    (hc : (clean ab.1 && clean ab.2) = false) (i : Fin 9) (f : ℕ → ℤ) (v : P) :
    pairContribution n i f ab v = 0 := by
  unfold pairContribution atomB
  dsimp only
  rw [clean_shift, clean_shift]
  cases ha : clean ab.1 <;> cases hb : clean ab.2 <;> simp_all

theorem sum_filter_zero {α : Type*} (xs : List α) (p : α → Bool) (g : α → ℤ)
    (hz : ∀ a ∈ xs, p a = false → g a = 0) :
    (xs.map g).sum = ((xs.filter p).map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ih' := ih (fun b hb => hz b (by simp [hb]))
    cases ha : p a
    · simp [List.filter_cons, ha, hz a (by simp) ha, ih']
    · simp [List.filter_cons, ha, ih']

theorem pair_decorations_filter (n : ℕ) (s : Shape) (i : Fin 9) (f : ℕ → ℤ) :
    ((decorations s).map fun ab => ((origins n).map (pairContribution n i f ab)).sum).sum =
      (((decorations s).filter fun ab => clean ab.1 && clean ab.2).map
        fun ab => ((origins n).map (pairContribution n i f ab)).sum).sum := by
  apply sum_filter_zero
  intro ab hab hc
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  exact pairContribution_unclean hc i f v

theorem eval_map_filterMap {α β ι : Type*} (xs : List α) (ok : α → Bool)
    (out : α → β) (event : β → Event ι) (i : ι) (f : ℕ → ℤ) :
    eval ((xs.filterMap fun x => if ok x then some (out x) else none).map event) i f =
      (xs.map fun x => if ok x then (event (out x)).2 i * f (event (out x)).1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : ok x <;> simp [List.filterMap_cons, hx, eval_cons, ih]

theorem eval_singleEvents (C : List Shape) (n : ℕ) (i : Fin 9) (f : ℕ → ℤ) :
    eval ((singleEvents C n (atomB n)).map (singleEvent n)) i f =
      (C.map fun s => ((origins n).map (singleContribution n i f s)).sum).sum := by
  simp only [singleEvents, List.map_flatMap, eval_flatMap]
  simp_rw [eval_map_filterMap]
  rfl

theorem eval_pairEvents (C : List Shape) (n : ℕ) (i : Fin 9) (f : ℕ → ℤ) :
    eval ((pairEvents C n (atomB n) confB).map (pairEvent n)) i f =
      (C.map fun s => ((decorations s).map fun ab =>
        ((origins n).map (pairContribution n i f ab)).sum).sum).sum := by
  simp only [pairEvents, List.map_flatMap, eval_flatMap]
  simp_rw [eval_map_filterMap]
  rfl

theorem eval_scale (m : ℕ) (e : Event (Fin 9)) (i : Fin 9) (f : ℕ → ℤ) :
    (scale m e).2 i * f (scale m e).1 = (m : ℤ) * (e.2 i * f e.1) := by
  unfold scale
  ring

theorem eval_factoredSingles (C : List Shape) (n : ℕ) (i : Fin 9) (f : ℕ → ℤ) :
    eval (factoredSingles C n) i f =
      (C.map fun s => ((originClasses n s).map fun vm =>
        (vm.2 : ℤ) * singleContribution n i f s vm.1).sum).sum := by
  simp only [factoredSingles, eval_flatMap]
  simp_rw [eval_filterMap, eval_scale]
  congr 1
  apply List.map_congr_left
  intro s hs
  congr 1
  apply List.map_congr_left
  intro vm hvm
  unfold singleContribution
  split <;> simp_all

theorem eval_factoredPairs (C : List Shape) (n : ℕ) (i : Fin 9) (f : ℕ → ℤ) :
    eval (factoredPairs C n) i f =
      (C.map fun s => (((decorations s).filter fun ab => clean ab.1 && clean ab.2).map
        fun ab => ((originClasses n s).map fun vm =>
          (vm.2 : ℤ) * pairContribution n i f ab vm.1).sum).sum).sum := by
  simp only [factoredPairs, eval_flatMap]
  simp_rw [eval_filterMap, eval_scale]
  congr 1
  apply List.map_congr_left
  intro s hs
  congr 1
  apply List.map_congr_left
  intro ab hab
  congr 1
  apply List.map_congr_left
  intro vm hvm
  unfold pairContribution
  split <;> simp_all

/-- The generic origin-class sum identities suffice for the whole histogram;
all sorting, signed combination, and zero cancellation have already been proved. -/
theorem eval_raw_eq_factored (C : List Shape) (n : ℕ) (i : Fin 9) (f : ℕ → ℤ)
    (single_origin : ∀ s ∈ C,
      ((origins n).map (singleContribution n i f s)).sum =
        ((originClasses n s).map fun vm =>
          (vm.2 : ℤ) * singleContribution n i f s vm.1).sum)
    (pair_origin : ∀ s ∈ C,
      ((decorations s).map fun ab => ((origins n).map (pairContribution n i f ab)).sum).sum =
        (((decorations s).filter fun ab => clean ab.1 && clean ab.2).map fun ab =>
          ((originClasses n s).map fun vm =>
            (vm.2 : ℤ) * pairContribution n i f ab vm.1).sum).sum) :
    eval (rawEvents C n) i f = eval (factoredHistogram C n) i f := by
  rw [factoredHistogram, eval_normalize]
  rw [rawEvents, factoredRaw, eval_append, eval_append,
    eval_singleEvents, eval_pairEvents, eval_factoredSingles, eval_factoredPairs]
  congr 1
  · apply congrArg List.sum
    exact List.map_congr_left single_origin
  · apply congrArg List.sum
    exact List.map_congr_left pair_origin

/-- The complete, unconditional compression bridge for the six target widths. -/
theorem catalogue_raw_eq_factored (n : ℕ) (hn : 13 ≤ n) (hn' : n ≤ 18)
    (i : Fin 9) (f : ℕ → ℤ) :
    eval (rawEvents catalogue n) i f = eval (factoredHistogram catalogue n) i f := by
  apply eval_raw_eq_factored
  · intro s hs
    exact single_origin_sum n s hn hn' (catalogue_extent_le hs).1
      (catalogue_extent_le hs).2 (catalogue_bounds hs)
      (fun r c _ _ hi => invalid_fits hs hi) i f
  · intro s hs
    rw [pair_decorations_filter]
    apply congrArg List.sum
    apply List.map_congr_left
    intro ab hab
    have hd := (List.mem_filter.mp hab).1
    have hd' := (mem_decorations s ab).mp hd
    have ha : bounded (extent s Prod.fst) (extent s Prod.snd) ab.1 := by
      intro p hp
      exact catalogue_bounds hs p (hd'.1.subset hp)
    have hb : bounded (extent s Prod.fst) (extent s Prod.snd) ab.2 := by
      intro p hp
      exact catalogue_bounds hs p (hd'.2.1.subset hp)
    exact pair_origin_sum n s ab hn hn' (catalogue_extent_le hs).1
      (catalogue_extent_le hs).2 ha hb
      (fun r c _ _ hi => invalid_pair_fits hs hd hi) i f

theorem catalogue_raw_eq_histogram {n : ℕ} (hn : 13 ≤ n) (hn' : n ≤ 18)
    {hist : List (Event (Fin 9))} (certificate : factoredHistogram catalogue n = hist)
    (i : Fin 9) (f : ℕ → ℤ) : eval (rawEvents catalogue n) i f = eval hist i f := by
  rw [←certificate]
  exact catalogue_raw_eq_factored n hn hn' i f

end A146126Hist

namespace A146126Cert
noncomputable section
open A146126Shapes A146126Hist

theorem shift_nodup {s : Shape} (hd : s.Nodup) (v : P) : (shift s v).Nodup :=
  hd.map (fun _ _ h => add_right_cancel h)

theorem board_of_rep {n : ℕ} {s : Shape} {v : P} {F : Board n}
    (h : layout s v = F.image xy) : board n (shift s v) = F := by
  apply Finset.image_injective xy_inj
  rw [board_image (fits_of_rep h)]
  exact h

theorem atomB_fits {n : ℕ} {s : Shape} (h : atomB n s = true) : fits n s = true := by
  simp only [atomB,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1.2

theorem atomB_sound {n : ℕ} (hn : 2 ≤ n) {s : Shape}
    (hd : s.Nodup) (h : atomB n s = true) : AtomOK (board n s) := by
  have hf := atomB_fits h
  apply (atomOK_iff hn s hf hd).mpr
  simp only [atomB,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.2,h.1.1.2,h.2⟩

theorem atomB_complete {n : ℕ} (hn : 2 ≤ n) {s : Shape}
    (hf : fits n s = true) (hd : s.Nodup) (h : AtomOK (board n s)) : atomB n s = true := by
  have hparts := (atomOK_iff hn s hf hd).mp h
  have hrep : Represents s (board n s) := by
    refine ⟨0,?_⟩
    simpa [layout,shift] using (board_image hf).symm
  have hclean := clean_of_good hrep h.2.2
  simp only [atomB,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨hclean,hf⟩,hparts.2.1⟩,hparts.1⟩,hparts.2.2⟩

theorem mem_origins {n i j : ℕ} (hi : i < n) (hj : j < n) :
    ((i : ℤ),(j : ℤ)) ∈ origins n := by
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,
    List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩

theorem single_sound {n : ℕ} (hn : 2 ≤ n) {s : Shape}
    (hs : s ∈ singleEvents catalogue n (atomB n)) : AtomOK (board n s) := by
  obtain ⟨t,ht,v,hv,hB,rfl⟩ := (mem_singleEvents ..).mp hs
  exact atomB_sound hn (shift_nodup (entry_nodup ht) v) hB

theorem single_board_inj {n : ℕ} {s t : Shape}
    (hs : s ∈ singleEvents catalogue n (atomB n))
    (ht : t ∈ singleEvents catalogue n (atomB n))
    (heq : board n s = board n t) : s = t := by
  obtain ⟨a,ha,v,hv,hA,rfl⟩ := (mem_singleEvents ..).mp hs
  obtain ⟨b,hb,w,hw,hB,rfl⟩ := (mem_singleEvents ..).mp ht
  have hi := congrArg (Finset.image xy) heq
  rw [board_image (atomB_fits hA),board_image (atomB_fits hB)] at hi
  have hcanon := catalogue_layout_inj ha hb hi
  rcases hcanon with ⟨rfl,rfl⟩
  rfl

theorem single_complete {n : ℕ} (hn : 2 ≤ n)
    (hcover : ∀ s ∈ templates, s ∈ catalogue) (a : Atom n) :
    ∃ s ∈ singleEvents catalogue n (atomB n), board n s = a.val := by
  obtain ⟨s,hs,v,hrep⟩ := atom_represents a
  have hsC := hcover s hs
  obtain ⟨i,hi,j,hj,hv⟩ := origin_of_rep hsC hrep
  have hV : v ∈ origins n := by rw [hv]; exact mem_origins hi hj
  have hf := fits_of_rep hrep
  have hboard := board_of_rep hrep
  have hB : atomB n (shift s v) = true :=
    atomB_complete hn hf (shift_nodup (entry_nodup hsC) v) (hboard.symm ▸ a.property)
  exact ⟨shift s v,(mem_singleEvents ..).mpr ⟨s,hsC,v,hV,hB,rfl⟩,hboard⟩

theorem single_sum {n : ℕ} (hn : 2 ≤ n)
    (hcover : ∀ s ∈ templates, s ∈ catalogue)
    {M : Type*} [AddCommMonoid M] (f : Board n → M) :
    (∑ a : Atom n, f a.val) =
      ((singleEvents catalogue n (atomB n)).map fun s => f (board n s)).sum := by
  apply atom_sum_list
  · exact singleEvents_nodup catalogue n (atomB n) catalogue_nodup
      (fun s hs t ht v w h => catalogue_layout_inj hs ht h)
  · exact fun s hs => single_sound hn hs
  · exact fun s hs t ht h => single_board_inj hs ht h
  · exact single_complete hn hcover

theorem pair_sound {n : ℕ} (hn : 2 ≤ n) {ab : Shape × Shape}
    (hab : ab ∈ pairEvents catalogue n (atomB n) confB) :
    AtomOK (board n ab.1) ∧ AtomOK (board n ab.2) ∧
      conflict (board n ab.1) (board n ab.2) ∧
      (board n ab.1).card+(board n ab.2).card ≤ 5 := by
  obtain ⟨s,hs,d,hd,v,hv,hB,rfl⟩ := (mem_pairEvents ..).mp hab
  have hparts : atomB n (shift d.1 v) = true ∧ atomB n (shift d.2 v) = true ∧
      confB (shift d.1 v) (shift d.2 v) = true := by
    simpa only [Bool.and_eq_true,and_assoc] using hB
  have hD := (mem_decorations s d).mp hd
  have hda := shift_nodup ((entry_nodup hs).sublist hD.1) v
  have hdb := shift_nodup ((entry_nodup hs).sublist hD.2.1) v
  have hfa := atomB_fits hparts.1
  have hfb := atomB_fits hparts.2.1
  refine ⟨atomB_sound hn hda hparts.1,atomB_sound hn hdb hparts.2.1,
    (conflict_iff _ _ hfa hfb).mpr hparts.2.2,?_⟩
  rw [card_board hfa hda,card_board hfb hdb]
  simpa [shift] using hD.2.2.1

theorem pair_board_inj {n : ℕ} {ab cd : Shape × Shape}
    (hab : ab ∈ pairEvents catalogue n (atomB n) confB)
    (hcd : cd ∈ pairEvents catalogue n (atomB n) confB)
    (heq : (board n ab.1,board n ab.2) = (board n cd.1,board n cd.2)) : ab = cd := by
  obtain ⟨s,hs,d,hd,v,hv,hD,rfl⟩ := (mem_pairEvents ..).mp hab
  obtain ⟨t,ht,e,he,w,hw,hE,rfl⟩ := (mem_pairEvents ..).mp hcd
  have dparts : atomB n (shift d.1 v) = true ∧ atomB n (shift d.2 v) = true ∧
      confB (shift d.1 v) (shift d.2 v) = true := by
    simpa only [Bool.and_eq_true,and_assoc] using hD
  have eparts : atomB n (shift e.1 w) = true ∧ atomB n (shift e.2 w) = true ∧
      confB (shift e.1 w) (shift e.2 w) = true := by
    simpa only [Bool.and_eq_true,and_assoc] using hE
  have ha := congrArg (fun z : Board n × Board n => z.1.image xy) heq
  have hb := congrArg (fun z : Board n × Board n => z.2.image xy) heq
  rw [board_image (atomB_fits dparts.1),board_image (atomB_fits eparts.1)] at ha
  rw [board_image (atomB_fits dparts.2.1),board_image (atomB_fits eparts.2.1)] at hb
  change layout d.1 v = layout e.1 w at ha
  change layout d.2 v = layout e.2 w at hb
  have hcanon : layout s v = layout t w := by
    rw [layout_decoration hd,layout_decoration he,ha,hb]
  obtain ⟨rfl,rfl⟩ := catalogue_layout_inj hs ht hcanon
  have hdM := (mem_decorations s d).mp hd
  have heM := (mem_decorations s e).mp he
  have hda := layout_sublist_inj (entry_nodup hs) hdM.1 heM.1 v ha
  have hdb := layout_sublist_inj (entry_nodup hs) hdM.2.1 heM.2.1 v hb
  exact Prod.ext (congrArg (fun x => shift x v) hda) (congrArg (fun x => shift x v) hdb)

theorem pair_complete {n : ℕ} (hn : 2 ≤ n)
    (hcover : ∀ s ∈ templates, s ∈ catalogue) (ab : PairAtom n) :
    ∃ d ∈ pairEvents catalogue n (atomB n) confB,
      (board n d.1,board n d.2) = (ab.val.1.val,ab.val.2.val) := by
  obtain ⟨s,hs,v,hrep⟩ := pair_union_represents ab
  have hsC := hcover s hs
  obtain ⟨i,hi,j,hj,hv⟩ := origin_of_rep hsC hrep
  have hV : v ∈ origins n := by rw [hv]; exact mem_origins hi hj
  let a := restrictShape s v ab.val.1.val
  let b := restrictShape s v ab.val.2.val
  have ha : layout a v = ab.val.1.val.image xy :=
    layout_restrictShape hrep Finset.subset_union_left
  have hb : layout b v = ab.val.2.val.image xy :=
    layout_restrictShape hrep Finset.subset_union_right
  have hda := (entry_nodup hsC).sublist (restrictShape_sublist s v ab.val.1.val)
  have hdb := (entry_nodup hsC).sublist (restrictShape_sublist s v ab.val.2.val)
  have hfa := fits_of_rep ha
  have hfb := fits_of_rep hb
  have hea := board_of_rep ha
  have heb := board_of_rep hb
  have hA : atomB n (shift a v) = true :=
    atomB_complete hn hfa (shift_nodup hda v) (hea.symm ▸ ab.val.1.property)
  have hB : atomB n (shift b v) = true :=
    atomB_complete hn hfb (shift_nodup hdb v) (heb.symm ▸ ab.val.2.property)
  have hconf : confB (shift a v) (shift b v) = true := by
    apply (conflict_iff _ _ hfa hfb).mp
    rw [hea,heb]
    exact ab.property.1
  have hdec : (a,b) ∈ decorations s :=
    pair_restrict_mem_decorations hrep (entry_nodup hsC) ab.property.2
  refine ⟨(shift a v,shift b v),(mem_pairEvents ..).mpr
    ⟨s,hsC,(a,b),hdec,v,hV,by simp [hA,hB,hconf],rfl⟩,?_⟩
  exact Prod.ext hea heb

theorem pair_sum {n : ℕ} (hn : 2 ≤ n)
    (hcover : ∀ s ∈ templates, s ∈ catalogue)
    {M : Type*} [AddCommMonoid M] (f : Board n × Board n → M) :
    (∑ ab : PairAtom n, f (ab.val.1.val,ab.val.2.val)) =
      ((pairEvents catalogue n (atomB n) confB).map
        fun ab => f (board n ab.1,board n ab.2)).sum := by
  apply pair_sum_list
  · exact pairEvents_nodup catalogue n (atomB n) confB catalogue_nodup
      (fun s hs => entry_nodup hs)
      (fun s hs t ht v w h => catalogue_layout_inj hs ht h)
  · exact fun ab hab => pair_sound hn hab
  · exact fun ab hab cd hcd h => pair_board_inj hab hcd h
  · exact pair_complete hn hcover

end
end A146126Cert

namespace A146126Cert
noncomputable section
open WeightedIndependent A146126Shapes A146126Hist

theorem conflict_card_of_le {n : ℕ} (hn : 13 ≤ n)
    {q : (Fin 3 × Fin 3) → ℕ} (hq : q ≤ target) (a b : Atom n)
    (hconf : atomConflict a b) (hle : ∀ j, atomWeight a j + atomWeight b j ≤ q j) :
    a.val.card+b.val.card ≤ 5 := by
  by_contra h
  apply pair_conflict_not_small hn a.property b.property hconf (by omega)
  intro j
  exact (hle j).trans (hq j)

abbrev EligiblePair {n : ℕ} (q : (Fin 3 × Fin 3) → ℕ) :=
  (a : Eligible (@atomWeight n) q) × BadAtom atomWeight atomConflict q a.val

abbrev SmallEligiblePair {n : ℕ} (q : (Fin 3 × Fin 3) → ℕ) :=
  {ab : PairAtom n // ∀ j, atomWeight ab.val.1 j + atomWeight ab.val.2 j ≤ q j}

def eligiblePairEquiv {n : ℕ} (hn : 13 ≤ n)
    {q : (Fin 3 × Fin 3) → ℕ} (hq : q ≤ target) :
    EligiblePair (n := n) q ≃ SmallEligiblePair (n := n) q where
  toFun p := ⟨⟨(p.1.val,p.2.val),p.2.property.1,
    conflict_card_of_le hn hq p.1.val p.2.val p.2.property.1 p.2.property.2⟩,
      p.2.property.2⟩
  invFun p := ⟨⟨p.val.val.1,by
      intro j
      have := p.property j
      omega⟩,⟨p.val.val.2,p.val.property.1,p.property⟩⟩
  left_inv p := by cases p; rfl
  right_inv p := by rfl

theorem sum_subtype_ite {α M : Type*} [Fintype α] [AddCommMonoid M]
    (P : α → Prop) [DecidablePred P] (f : α → M) :
    (∑ x : {x // P x}, f x.val) = ∑ x, if P x then f x else 0 := by
  classical
  calc
    (∑ x : {x // P x}, f x.val) = ∑ x ∈ Finset.univ.filter P, f x :=
      (Finset.sum_subtype _ (by simp) f).symm
    _ = ∑ x, if P x then f x else 0 := Finset.sum_filter _ _

theorem recurrence_full {n : ℕ} (hn : 13 ≤ n)
    {q : (Fin 3 × Fin 3) → ℕ} (hq : q ≤ target) (i : Fin 3 × Fin 3) :
    (q i : ℤ) * (A (@atomWeight n) atomConflict q : ℤ) =
      (∑ a : Atom n, if (∀ j, atomWeight a j ≤ q j) then
        (atomWeight a i : ℤ) * (A (@atomWeight n) atomConflict (q-atomWeight a) : ℤ) else 0) +
      ∑ ab : PairAtom n, if (∀ j, atomWeight ab.val.1 j + atomWeight ab.val.2 j ≤ q j) then
        -(atomWeight ab.val.1 i : ℤ) *
          (A (@atomWeight n) atomConflict (q-atomWeight ab.val.1-atomWeight ab.val.2) : ℤ) else 0 := by
  have hrefl : Reflexive (@atomConflict n) := by
    intro a
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < a.val.card by have := atom_card_two a.property; omega)
    exact ⟨p,hp,p,hp,Or.inl rfl⟩
  have hrec := recurrence_int (@atomWeight n) atomConflict atomConflict_symm hrefl
    (atomTripleFree hn) hq i
  refine hrec.trans (congrArg₂ (· + ·) ?_ ?_)
  · exact sum_subtype_ite (fun a : Atom n => ∀ j, atomWeight a j ≤ q j)
      (fun a => (atomWeight a i : ℤ) * (A (@atomWeight n) atomConflict (q-atomWeight a) : ℤ))
  let f : PairAtom n → ℤ := fun ab => -(atomWeight ab.val.1 i : ℤ) *
    (A (@atomWeight n) atomConflict (q-atomWeight ab.val.1-atomWeight ab.val.2) : ℤ)
  calc
    (∑ a : Eligible (@atomWeight n) q, ∑ b : BadAtom atomWeight atomConflict q a.val,
      -(atomWeight a.val i : ℤ) * (A (@atomWeight n) atomConflict (q-atomWeight a.val-atomWeight b.val) : ℤ)) =
        ∑ p : EligiblePair (n := n) q, f ((eligiblePairEquiv hn hq) p).val := by
      exact (Fintype.sum_sigma (fun p : EligiblePair (n:=n) q => f ((eligiblePairEquiv hn hq) p).val)).symm
    _ = ∑ p : SmallEligiblePair (n := n) q, f p.val :=
      Equiv.sum_comp (eligiblePairEquiv hn hq) (fun p => f p.val)
    _ = ∑ p : PairAtom n, if (∀ j, atomWeight p.val.1 j+atomWeight p.val.2 j ≤ q j)
        then f p else 0 := sum_subtype_ite _ f

end
end A146126Cert

namespace A146126Cert
noncomputable section
open A146126Shapes A146126Hist WeightedIndependent

def index (j : Fin 3 × Fin 3) : Fin 9 := ⟨3*j.1.val+j.2.val,by
  have := j.1.isLt
  have := j.2.isLt
  omega⟩

theorem coord_index (j : Fin 3 × Fin 3) : coord (index j) = j := by
  apply Prod.ext <;> apply Fin.ext
  · simp only [coord,index]
    have := j.2.isLt
    omega
  · simp only [coord,index]
    have := j.2.isLt
    omega

theorem weight_le_card {n : ℕ} (s : Board n) (j : Fin 3 × Fin 3) :
    weight s j ≤ s.card := Finset.card_le_card Finset.inter_subset_left

def singleTerm {n : ℕ} (q : (Fin 3 × Fin 3) → ℕ) (i : Fin 9) (s : Board n) : ℤ :=
  if (∀ j, weight s j ≤ q j) then (weight s (coord i) : ℤ) *
    (A (@atomWeight n) atomConflict (q-weight s) : ℤ) else 0

def pairTerm {n : ℕ} (q : (Fin 3 × Fin 3) → ℕ) (i : Fin 9) (ab : Board n × Board n) : ℤ :=
  if (∀ j, weight ab.1 j + weight ab.2 j ≤ q j) then -(weight ab.1 (coord i) : ℤ) *
    (A (@atomWeight n) atomConflict (q-weight ab.1-weight ab.2) : ℤ) else 0

def KernelSpec {n : ℕ} (q : (Fin 3 × Fin 3) → ℕ) (kernel : ℕ → ℤ) : Prop :=
  ∀ p : Fin 9 → ℕ, (∀ i, p i ≤ 5) → kernel (code p) =
    if (∀ j, p (index j) ≤ q j) then
      (A (@atomWeight n) atomConflict (q-(fun j => p (index j))) : ℤ) else 0

theorem single_event_semantics {n : ℕ} (hn : 2 ≤ n)
    {q : (Fin 3 × Fin 3) → ℕ} {kernel : ℕ → ℤ} (hk : KernelSpec (n := n) q kernel)
    (i : Fin 9) {s : Shape} (hs : s ∈ singleEvents catalogue n (atomB n)) :
    (singleEvent n s).2 i * kernel (singleEvent n s).1 = singleTerm q i (board n s) := by
  obtain ⟨t,ht,v,hv,hB,rfl⟩ := (mem_singleEvents ..).mp hs
  have hd := shift_nodup (entry_nodup ht) v
  have hf := atomB_fits hB
  have hA := atomB_sound hn hd hB
  have hprof (j : Fin 3 × Fin 3) : profile n (shift t v) (index j) = weight (board n (shift t v)) j := by
    rw [profile,←weight_eq _ hf hd,coord_index]
  have hsmall : ∀ j, profile n (shift t v) j ≤ 5 := by
    intro j
    rw [profile,←weight_eq _ hf hd]
    exact (weight_le_card _ _).trans hA.2.1
  have hker := hk (profile n (shift t v)) hsmall
  simp_rw [hprof] at hker
  simp only [singleEvent,singleTerm]
  rw [hker,profile,←weight_eq _ hf hd]
  split_ifs <;> simp_all

theorem pair_event_semantics {n : ℕ} (hn : 2 ≤ n)
    {q : (Fin 3 × Fin 3) → ℕ} {kernel : ℕ → ℤ} (hk : KernelSpec (n := n) q kernel)
    (i : Fin 9) {ab : Shape × Shape}
    (hab : ab ∈ pairEvents catalogue n (atomB n) confB) :
    (pairEvent n ab).2 i * kernel (pairEvent n ab).1 =
      pairTerm q i (board n ab.1,board n ab.2) := by
  have hsound := pair_sound hn hab
  obtain ⟨s,hs,d,hd,v,hv,hB,rfl⟩ := (mem_pairEvents ..).mp hab
  have hbparts : atomB n (shift d.1 v) = true ∧ atomB n (shift d.2 v) = true ∧
      confB (shift d.1 v) (shift d.2 v) = true := by
    simpa only [Bool.and_eq_true,and_assoc] using hB
  have hdparts := (mem_decorations s d).mp hd
  have hda := shift_nodup ((entry_nodup hs).sublist hdparts.1) v
  have hdb := shift_nodup ((entry_nodup hs).sublist hdparts.2.1) v
  have hfa := atomB_fits hbparts.1
  have hfb := atomB_fits hbparts.2.1
  let p := fun j => profile n (shift d.1 v) j + profile n (shift d.2 v) j
  have hsmall : ∀ j, p j ≤ 5 := by
    intro j
    dsimp [p,profile]
    rw [←weight_eq _ hfa hda,←weight_eq _ hfb hdb]
    have ha := weight_le_card (board n (shift d.1 v)) (coord j)
    have hb := weight_le_card (board n (shift d.2 v)) (coord j)
    have hcard : (board n (shift d.1 v)).card + (board n (shift d.2 v)).card ≤ 5 := hsound.2.2.2
    omega
  have heq : (fun j => p (index j)) =
      fun j => weight (board n (shift d.1 v)) j + weight (board n (shift d.2 v)) j := by
    funext j
    dsimp [p,profile]
    rw [←weight_eq _ hfa hda,←weight_eq _ hfb hdb,coord_index]
  have hker := hk p hsmall
  have hprof (j : Fin 3 × Fin 3) := congrFun heq j
  simp_rw [hprof] at hker
  have hsub : (q-(fun j => weight (board n (shift d.1 v)) j +
      weight (board n (shift d.2 v)) j)) =
      q-weight (board n (shift d.1 v))-weight (board n (shift d.2 v)) := by
    funext j
    simp only [Pi.sub_apply]
    omega
  rw [hsub] at hker
  simp only [pairEvent,pairTerm]
  change -(profile n (shift d.1 v) i : ℤ) * kernel (code p) = _
  rw [hker,profile,←weight_eq _ hfa hda]
  split_ifs <;> simp_all

theorem recurrence_raw {n : ℕ} (hn : 13 ≤ n)
    (hcover : ∀ s ∈ templates, s ∈ catalogue)
    {q : (Fin 3 × Fin 3) → ℕ} (hq : q ≤ target)
    {kernel : ℕ → ℤ} (hk : KernelSpec (n := n) q kernel) (i : Fin 9) :
    (q (coord i) : ℤ) * (A (@atomWeight n) atomConflict q : ℤ) =
      SignedHistogram.eval (rawEvents catalogue n) i kernel := by
  have hs : SignedHistogram.eval ((singleEvents catalogue n (atomB n)).map (singleEvent n)) i kernel =
      ∑ a : Atom n, singleTerm q i a.val := by
    rw [single_sum (by omega : 2 ≤ n) hcover]
    unfold SignedHistogram.eval
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro s hs
    exact single_event_semantics (by omega) hk i hs
  have hp : SignedHistogram.eval ((pairEvents catalogue n (atomB n) confB).map (pairEvent n)) i kernel =
      ∑ ab : PairAtom n, pairTerm q i (ab.val.1.val,ab.val.2.val) := by
    rw [pair_sum (by omega : 2 ≤ n) hcover]
    unfold SignedHistogram.eval
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro ab hab
    exact pair_event_semantics (by omega) hk i hab
  rw [rawEvents,SignedHistogram.eval_append,hs,hp]
  exact recurrence_full hn hq (coord i)

end
end A146126Cert

namespace A146126Shapes
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def candidateSites (s : Shape) (last : Bool) : List P :=
  if last then s.flatMap (fun p => von.map (p - ·)) else neighbours s
def fastPass (s : Shape) (t : Array Nat) (last : Bool) : Bool :=
  (candidateSites s last).all fun q =>
    s.contains q || (last && !(clean (q::s))) || listed t (norm (q::s))
private theorem normClean (s : Shape) : clean (norm s) = clean s := by
  rw [←A146126Hist.clean_shift s (-lower s)]
  apply Bool.eq_iff_iff.mpr
  simp only [norm,clean,List.all_eq_true,List.any_eq_true,List.mem_insertionSort]
theorem fastPass_mem {L t : Array Nat} {b : Bool} {s z : Shape}
    (hc : (items L).all (fun s => fastPass s t b) = true) (hs : s ∈ items L)
    (hz : z ∈ grow s) (hgood : b = false ∨ clean z = true) : z ∈ items t := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
  obtain ⟨hN,hfresh⟩ := List.mem_filter.mp hq
  have hF : s.contains q = false := by simpa using hfresh
  have qsite : q ∈ candidateSites s b := by
    cases b with
    | false => exact hN
    | true =>
      have h := hgood.resolve_left (by decide)
      rw [normClean] at h
      obtain ⟨x,hx,hadj⟩ := List.any_eq_true.mp ((List.all_eq_true.mp h) q List.mem_cons_self)
      have hd : x-q ∈ von := by simpa [adjacent] using hadj
      have hx' : x ∈ s := (List.mem_cons.mp hx).resolve_left (by
        rintro rfl
        exact (by decide : (0 : P) ∉ von) (by simpa only [sub_self] using hd))
      exact List.mem_flatMap.mpr ⟨x,hx',List.mem_map.mpr ⟨x-q,hd,by abel⟩⟩
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hc _ hs) q qsite
  rw [hF] at hh
  apply listed_mem
  rcases hgood with e|e
  · simpa [hF,e] using hh
  · rw [normClean] at e
    simpa [hF,e] using hh

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part1_0 : Array Nat := #[
  1
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part1_0 : (items part1_0).all (fun s => fastPass s tab2 false) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked1 : (items tab1).all (fun s => fastPass s tab2 false) = true := by
  have eq : items tab1 = items part1_0 := by rfl
  rw [eq]; exact check_part1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part2_0 : Array Nat := #[
  258,259,273,274,289,529
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part2_0 : (items part2_0).all (fun s => fastPass s tab3 false) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked2 : (items tab2).all (fun s => fastPass s tab3 false) = true := by
  have eq : items tab2 = items part2_0 := by rfl
  rw [eq]; exact check_part2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part3_0 : Array Nat := #[
  66051,66052,66065,66066,66067,66081,66082,66308,66309,66321,66322,66323
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part3_0 : (items part3_0).all (fun s => fastPass s tab4 false) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part3_1 : Array Nat := #[
  66324,66337,66339,69906,69907,69921,69922,69937,70163,70164,70177,70178
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part3_1 : (items part3_1).all (fun s => fastPass s tab4 false) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part3_2 : Array Nat := #[
  70179,70194,74018,74019,74033,74034,74049,131857,132113,135442,135443,135457
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part3_2 : (items part3_2).all (fun s => fastPass s tab4 false) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part3_3 : Array Nat := #[
  135458,135473,135713,139554,139825,200978,200979,201249,205091,266515
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part3_3 : (items part3_3).all (fun s => fastPass s tab4 false) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked3 : (items tab3).all (fun s => fastPass s tab4 false) = true := by
  have eq : items tab3 = items part3_0 ++ items part3_1 ++ items part3_2 ++ items part3_3 := by rfl
  rw [eq]
  simp only [List.all_append,check_part3_0,check_part3_1,check_part3_2,check_part3_3, Bool.and_self]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_0 : Array Nat := #[
  16909060,16909061,16909073,16909074,16909075,16909076,16909089,16909090,16909091,16909317,16909318,16909329
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_0 : (items part4_0).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_1 : Array Nat := #[
  16909330,16909331,16909332,16909333,16909345,16909346,16909348,16912658,16912659,16912673,16912674,16912689
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_1 : (items part4_1).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_2 : Array Nat := #[
  16912915,16912916,16912929,16912930,16912931,16912946,16913172,16913173,16913185,16913186,16913187,16913188
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_2 : (items part4_2).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_3 : Array Nat := #[
  16913203,16916770,16916771,16916785,16916786,16916801,16917027,16917028,16917041,16917042,16917043,16917058
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_3 : (items part4_3).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_4 : Array Nat := #[
  16974853,16974854,16974865,16974866,16974867,16974868,16974869,16974881,16974883,16974884,16975110,16975111
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_4 : (items part4_4).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_5 : Array Nat := #[
  16975121,16975122,16975123,16975124,16975125,16975126,16975137,16975139,16975141,16978194,16978195,16978196
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_5 : (items part4_5).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_6 : Array Nat := #[
  16978209,16978210,16978211,16978225,16978451,16978452,16978465,16978466,16978467,16978482,16978708,16978709
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_6 : (items part4_6).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_7 : Array Nat := #[
  16978721,16978722,16978723,16978724,16978739,16978965,16978966,16978977,16978979,16978980,16978981,16978996
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_7 : (items part4_7).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_8 : Array Nat := #[
  16982306,16982307,16982321,16982322,16982337,16982563,16982820,16982821,16982834,16982835,16982836,16982851
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_8 : (items part4_8).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_9 : Array Nat := #[
  17043731,17043987,17043988,17109524,17895955,17895956,17895969,17895970,17895971,17895985,17895986,17896212
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_9 : (items part4_9).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_10 : Array Nat := #[
  17896213,17896225,17896226,17896227,17896228,17896241,17896243,17899810,17899811,17899825,17899826,17899841
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_10 : (items part4_10).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_11 : Array Nat := #[
  17900067,17900068,17900081,17900082,17900083,17900098,17903922,17903923,17903937,17903938,17903953,17961748
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_11 : (items part4_11).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_12 : Array Nat := #[
  17961749,17961761,17961762,17961763,17961764,17961778,17961779,17962005,17962006,17962017,17962018,17962019
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_12 : (items part4_12).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_13 : Array Nat := #[
  17962020,17962021,17962034,17962036,17965346,17965347,17965361,17965362,17965377,17965603,17965604,17965617
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_13 : (items part4_13).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_14 : Array Nat := #[
  17965618,17965619,17965634,17965860,17965861,17965874,17965875,17965876,17965891,17969458,17969715,17969716
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_14 : (items part4_14).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_15 : Array Nat := #[
  17969729,17969730,17969731,17969746,18030882,18030883,18096419,18948643,18948644,18948657,18948658,18948659
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_15 : (items part4_15).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_16 : Array Nat := #[
  18948673,18948674,18948900,18948901,18948913,18948914,18948915,18948916,18948929,18948931,18952498,18952499
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_16 : (items part4_16).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_17 : Array Nat := #[
  18952513,18952514,18952529,18952755,18952756,18952769,18952770,18952771,18952786,18956610,18956611,18956625
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_17 : (items part4_17).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_18 : Array Nat := #[
  18956626,18956641,33752081,33752337,33755410,33755411,33755412,33755425,33755426,33755427,33755441,33755681
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_18 : (items part4_18).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_19 : Array Nat := #[
  33759522,33759523,33759793,33817873,33818129,33820946,33820947,33820948,33820949,33820961,33820962,33820964
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_19 : (items part4_19).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_20 : Array Nat := #[
  33820977,33821217,33825058,33825329,34673171,34673172,34673185,34673186,34673187,34673201,34673202,34673428
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_20 : (items part4_20).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_21 : Array Nat := #[
  34673429,34673441,34673442,34673443,34673444,34673457,34673459,34677026,34677027,34677041,34677042,34677057
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_21 : (items part4_21).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_22 : Array Nat := #[
  34677283,34677284,34677297,34677298,34677299,34677314,34681138,34681139,34681153,34681154,34681169,34738977
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_22 : (items part4_22).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_23 : Array Nat := #[
  34739233,34742562,34742563,34742577,34742578,34742593,34742833,34746674,34746945,34808098,34808099,34808369
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_23 : (items part4_23).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_24 : Array Nat := #[
  34812211,35725859,35725860,35725873,35725874,35725875,35725889,35725890,35791665,35791921,35795250,35795251
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_24 : (items part4_24).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_25 : Array Nat := #[
  35795265,35795266,35795281,35795521,35799362,35799633,50598162,50598163,50598433,50602275,50663698,50663699
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_25 : (items part4_25).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_26 : Array Nat := #[
  50663969,50667811,51450387,51450388,51450401,51450402,51450403,51450417,51450418,51450644,51450645,51450657
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_26 : (items part4_26).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_27 : Array Nat := #[
  51450658,51450659,51450660,51450673,51450675,51454243,51454499,51516193,51516449,51519778,51519779,51519793
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_27 : (items part4_27).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_28 : Array Nat := #[
  51519794,51519809,51520049,51523890,51524161,51585314,51585315,51585585,51589427,51650851,52503075,52503332
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_28 : (items part4_28).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_29 : Array Nat := #[
  52503333,52503345,52503346,52503347,52503348,52503361,52503363,52568881,52638002,52638003,52638273,52642115
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_29 : (items part4_29).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_30 : Array Nat := #[
  67440915,67506451,68227603,68227604,68227860,68227861,68227873,68227874,68227875,68227876,68227889,68227891
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_30 : (items part4_30).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_31 : Array Nat := #[
  68231716,68293409,68293665,68362530,68362531,68362801,68366643,68428067,69280292,69280548,69346353,69480755
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_31 : (items part4_31).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def part4_32 : Array Nat := #[
  85004820,85005076,85005077,85070881,85205283,86057765,101782293
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def check_part4_32 : (items part4_32).all (fun s => fastPass s tab5 true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked4 : (items tab4).all (fun s => fastPass s tab5 true) = true := by
  have eq : items tab4 = items part4_0 ++ items part4_1 ++ items part4_2 ++ items part4_3 ++ items part4_4 ++ items part4_5 ++ items part4_6 ++ items part4_7 ++ items part4_8 ++ items part4_9 ++ items part4_10 ++ items part4_11 ++ items part4_12 ++ items part4_13 ++ items part4_14 ++ items part4_15 ++ items part4_16 ++ items part4_17 ++ items part4_18 ++ items part4_19 ++ items part4_20 ++ items part4_21 ++ items part4_22 ++ items part4_23 ++ items part4_24 ++ items part4_25 ++ items part4_26 ++ items part4_27 ++ items part4_28 ++ items part4_29 ++ items part4_30 ++ items part4_31 ++ items part4_32 := by rfl
  rw [eq]
  simp only [List.all_append,check_part4_0,check_part4_1,check_part4_2,check_part4_3,check_part4_4,check_part4_5,check_part4_6,check_part4_7,check_part4_8,check_part4_9,check_part4_10,check_part4_11,check_part4_12,check_part4_13,check_part4_14,check_part4_15,check_part4_16,check_part4_17,check_part4_18,check_part4_19,check_part4_20,check_part4_21,check_part4_22,check_part4_23,check_part4_24,check_part4_25,check_part4_26,check_part4_27,check_part4_28,check_part4_29,check_part4_30,check_part4_31,check_part4_32, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverStep {k : Nat} (t u : Array Nat)
    (hc : (items t).all (fun s => fastPass s u false) = true)
    (hp : ∀ s ∈ layer (k+1), s ∈ items t) :
    ∀ z ∈ layer (k+2), z ∈ items u := by
  intro z hz
  obtain ⟨s,hs,hz⟩ := List.mem_flatMap.mp ((mem_compact ..).mp hz)
  exact fastPass_mem hc (hp _ hs) hz (Or.inl rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem template_in_catalogue {s : Shape} (hs : s ∈ templates) : s ∈ catalogue := by
  have h1 : ∀ s ∈ layer 1, s ∈ items tab1 := by
    intro z hz; have e : z=[(0,0)] := by simpa [layer] using hz
    subst z; decide
  have h2 := coverStep (k:=0) tab1 tab2 checked1 h1
  have h3 := coverStep (k:=1) tab2 tab3 checked2 h2
  have h4 := coverStep (k:=2) tab3 tab4 checked3 h3
  obtain ⟨k,hk,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨hs,hclean⟩ := List.mem_filter.mp hs
  simp only [List.mem_range] at hk
  interval_cases k
  · simp [layer] at hs
  · have hz := h1 _ hs
    have cert : (items tab1).all (fun z => !clean z || listed tabAll z) = true := by decide +kernel
    exact listed_mem (by simpa [hclean] using List.all_eq_true.mp cert s hz)
  · have hz := h2 _ hs
    have cert : (items tab2).all (fun z => !clean z || listed tabAll z) = true := by decide +kernel
    exact listed_mem (by simpa [hclean] using List.all_eq_true.mp cert s hz)
  · have hz := h3 _ hs
    have cert : (items tab3).all (fun z => !clean z || listed tabAll z) = true := by decide +kernel
    exact listed_mem (by simpa [hclean] using List.all_eq_true.mp cert s hz)
  · have hz := h4 _ hs
    have cert : (items tab4).all (fun z => !clean z || listed tabAll z) = true := by decide +kernel
    exact listed_mem (by simpa [hclean] using List.all_eq_true.mp cert s hz)
  · obtain ⟨p,hp,hs⟩ := List.mem_flatMap.mp ((mem_compact ..).mp hs)
    have hz := fastPass_mem checked4 (h4 _ hp) hs (Or.inr hclean)
    have cert : (items tab5).all (fun z => !clean z || listed tabAll z) = true := by decide +kernel
    exact listed_mem (by simpa [hclean] using List.all_eq_true.mp cert s hz)
end A146126Shapes

namespace A146126Hist
open A146126Shapes A146126Cert SignedHistogram

def staticB (s : Shape) : Bool := clean s && decide (s.length ≤ 5) && weakConn s
def dynamicB (n : ℕ) (s : Shape) (v : P) : Bool :=
  fits n (shift s v) && goodB n (shift s v)
def staticPair (ab : Shape × Shape) : Bool := staticB ab.1 && staticB ab.2 && confB ab.1 ab.2
def dynamicPair (n : ℕ) (ab : Shape × Shape) (v : P) : Bool :=
  dynamicB n ab.1 v && dynamicB n ab.2 v

theorem atomB_shift (n : ℕ) (s : Shape) (v : P) :
    atomB n (shift s v) = (staticB s && dynamicB n s v) := by
  unfold atomB staticB dynamicB
  rw [clean_shift, weak_shift]
  apply Bool.eq_iff_iff.mpr
  simp only [shift, List.length_map, Bool.and_eq_true]
  tauto

theorem pairGuard_shift (n : ℕ) (ab : Shape × Shape) (v : P) :
    (atomB n (shift ab.1 v) && atomB n (shift ab.2 v) &&
      confB (shift ab.1 v) (shift ab.2 v)) = (staticPair ab && dynamicPair n ab v) := by
  rw [atomB_shift, atomB_shift, conf_shift]
  apply Bool.eq_iff_iff.mpr
  simp only [staticPair, dynamicPair, Bool.and_eq_true]
  tauto

theorem filterMap_static_gate {α β : Type*} (xs : List α) (b : Bool)
    (p : α → Bool) (out : α → β) :
    (if b then xs.filterMap (fun x => if p x then some (out x) else none) else []) =
      xs.filterMap (fun x => if b && p x then some (out x) else none) := by
  cases b
  · induction xs with
    | nil => rfl
    | cons x xs ih => simpa using ih
  · rfl

def fastFactoredSingles (C : List Shape) (n : ℕ) : List (Event (Fin 9)) :=
  C.flatMap fun s => if staticB s then
    (originClasses n s).filterMap fun vm =>
      if dynamicB n s vm.1 then some (scale vm.2 (singleEvent n (shift s vm.1))) else none
    else []

def fastFactoredPairs (C : List Shape) (n : ℕ) : List (Event (Fin 9)) :=
  C.flatMap fun s => ((decorations s).filter fun ab => clean ab.1 && clean ab.2).flatMap fun ab =>
    if staticPair ab then (originClasses n s).filterMap fun vm =>
      if dynamicPair n ab vm.1 then
        some (scale vm.2 (pairEvent n (shift ab.1 vm.1,shift ab.2 vm.1))) else none
    else []

theorem fastFactoredSingles_eq (C : List Shape) (n : ℕ) :
    fastFactoredSingles C n = factoredSingles C n := by
  unfold fastFactoredSingles factoredSingles
  apply congrArg (fun g : Shape → List (Event (Fin 9)) => C.flatMap g)
  funext s
  rw [filterMap_static_gate]
  have hh : (fun vm : P × ℕ =>
      if staticB s && dynamicB n s vm.1 then
        some (scale vm.2 (singleEvent n (shift s vm.1))) else none) =
      (fun vm : P × ℕ =>
        if atomB n (shift s vm.1) then
          some (scale vm.2 (singleEvent n (shift s vm.1))) else none) := by
    funext vm
    rw [atomB_shift]
  rw [hh]

theorem fastFactoredPairs_eq (C : List Shape) (n : ℕ) :
    fastFactoredPairs C n = factoredPairs C n := by
  unfold fastFactoredPairs factoredPairs
  apply congrArg (fun g : Shape → List (Event (Fin 9)) => C.flatMap g)
  funext s
  apply congrArg (fun g : (Shape × Shape) → List (Event (Fin 9)) =>
    ((decorations s).filter fun ab => clean ab.1 && clean ab.2).flatMap g)
  funext ab
  rw [filterMap_static_gate]
  have hh : (fun vm : P × ℕ =>
      if staticPair ab && dynamicPair n ab vm.1 then
        some (scale vm.2 (pairEvent n (shift ab.1 vm.1,shift ab.2 vm.1))) else none) =
      (fun vm : P × ℕ =>
        if atomB n (shift ab.1 vm.1) && atomB n (shift ab.2 vm.1) &&
            confB (shift ab.1 vm.1) (shift ab.2 vm.1) then
          some (scale vm.2 (pairEvent n (shift ab.1 vm.1,shift ab.2 vm.1))) else none) := by
    funext vm
    rw [pairGuard_shift]
  rw [hh]

def fastFactoredHistogram (C : List Shape) (n : ℕ) : List (Event (Fin 9)) :=
  normalize (fastFactoredSingles C n ++ fastFactoredPairs C n)

theorem fastFactoredHistogram_eq (C : List Shape) (n : ℕ) :
    fastFactoredHistogram C n = factoredHistogram C n := by
  rw [fastFactoredHistogram, factoredHistogram, factoredRaw,
    fastFactoredSingles_eq, fastFactoredPairs_eq]

end A146126Hist

namespace A146126Hist
def targetHist (j : ℕ) : List (SignedHistogram.Event (Fin 9)) :=
  (List.range ClusterNumeric.hist.size).map fun h =>
    ((ClusterNumeric.hist.get h).key, fun i : Fin 9 =>
      (ClusterNumeric.hist.get h).coeff j i.val)
end A146126Hist

namespace A146126Fast
open A146126Shapes A146126Cert A146126Hist

def axisCoord (n h t : ℕ) : ℤ :=
  match t with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => (n-h-2 : ℕ)
  | _ => (n-h-1 : ℕ)

def origin (n h k r c : ℕ) : P := (axisCoord n h r,axisCoord n k c)

theorem axis_inside {n h t : ℕ} (hn : 13 ≤ n) (hh : h ≤ 6) (ht : t < 5)
    {p : ℤ} (hp : -2 ≤ p ∧ p ≤ (h:ℤ)+2) :
    (0 ≤ p+axisCoord n h t ∧ p+axisCoord n h t < n) ↔
    (0 ≤ p+axisCoord 13 h t ∧ p+axisCoord 13 h t < 13) := by
  interval_cases t <;> simp only [axisCoord] <;> omega

theorem inside_origin {n h k r c : ℕ} (hn : 13 ≤ n) (hh : h ≤ 6) (hk : k ≤ 6)
    (hr : r < 5) (hc : c < 5) {p : P}
    (hp : -2 ≤ p.1 ∧ p.1 ≤ (h:ℤ)+2 ∧ -2 ≤ p.2 ∧ p.2 ≤ (k:ℤ)+2) :
    inside n (p+origin n h k r c) = inside 13 (p+origin 13 h k r c) := by
  apply decide_eq_decide.mpr
  have a := axis_inside hn hh hr (p:=p.1) ⟨hp.1,hp.2.1⟩
  have b := axis_inside hn hk hc (p:=p.2) ⟨hp.2.2.1,hp.2.2.2⟩
  change (0 ≤ p.1+axisCoord n h r ∧ p.1+axisCoord n h r < n ∧
    0 ≤ p.2+axisCoord n k c ∧ p.2+axisCoord n k c < n) ↔ _
  change _ ↔ (0 ≤ p.1+axisCoord 13 h r ∧ p.1+axisCoord 13 h r < 13 ∧
    0 ≤ p.2+axisCoord 13 k c ∧ p.2+axisCoord 13 k c < 13)
  tauto

theorem axis_window {n h t j : ℕ} (hn : 13 ≤ n) (hh : h ≤ 6) (ht : t < 5)
    (hj : j < 3) {p : ℤ} (hp : 0 ≤ p ∧ p ≤ h) :
    ((j:ℤ) ≤ p+axisCoord n h t ∧ p+axisCoord n h t < ((j+(n-2):ℕ):ℤ)) ↔
    ((j:ℤ) ≤ p+axisCoord 13 h t ∧ p+axisCoord 13 h t < ((j+11:ℕ):ℤ)) := by
  interval_cases t <;> simp only [axisCoord] <;> omega

theorem fits_origin {n h k r c : ℕ} {s : Shape} (hn : 13 ≤ n) (hh : h ≤ 6) (hk : k ≤ 6)
    (hr : r < 5) (hc : c < 5) (hb : bounded h k s) :
    fits n (shift s (origin n h k r c)) = fits 13 (shift s (origin 13 h k r c)) := by
  simp only [fits,shift,List.all_map,Function.comp_def]
  apply all_mem_congr
  intro p hp
  exact inside_origin hn hh hk hr hc (by have := hb p hp; omega)

theorem wt_origin {n h k r c : ℕ} {s : Shape} (hn : 13 ≤ n) (hh : h ≤ 6) (hk : k ≤ 6)
    (hr : r < 5) (hc : c < 5) (hb : bounded h k s) (j : Fin 3 × Fin 3) :
    wt n (shift s (origin n h k r c)) j = wt 13 (shift s (origin 13 h k r c)) j := by
  simp only [wt,shift,List.filter_map,List.length_map,Function.comp_def]
  apply congrArg List.length
  apply List.filter_congr
  intro p hp
  apply decide_eq_decide.mpr
  have a := axis_window hn hh hr j.1.isLt (p:=p.1) ⟨(hb p hp).1,(hb p hp).2.1⟩
  have b := axis_window hn hk hc j.2.isLt (p:=p.2) ⟨(hb p hp).2.2.1,(hb p hp).2.2.2⟩
  change ((j.1.val:ℤ) ≤ p.1+axisCoord n h r ∧ _ ∧ (j.2.val:ℤ) ≤ p.2+axisCoord n k c ∧ _) ↔ _
  change _ ↔ ((j.1.val:ℤ) ≤ p.1+axisCoord 13 h r ∧ _ ∧ (j.2.val:ℤ) ≤ p.2+axisCoord 13 k c ∧ _)
  tauto

theorem good_origin {n h k r c : ℕ} {s : Shape} (hn : 13 ≤ n) (hh : h ≤ 6) (hk : k ≤ 6)
    (hr : r < 5) (hc : c < 5) (hb : bounded h k s) :
    goodB n (shift s (origin n h k r c)) = goodB 13 (shift s (origin 13 h k r c)) := by
  simp only [goodB,watch_shift,all_shift]
  apply all_mem_congr
  intro x hx
  have hx' := watch_bounds hb hx
  have hi := inside_origin hn hh hk hr hc (p:=x) (by omega)
  rw [hi]
  apply congrArg (fun b => !inside 13 (x+origin 13 h k r c) || b)
  apply any_mem_congr
  intro d hd
  have hd' := von_bounds hd
  have hi' := inside_origin hn hh hk hr hc (p:=x+d) (by simp only [Prod.fst_add,Prod.snd_add]; omega)
  rw [show x+origin n h k r c+d=x+d+origin n h k r c by abel,
    show x+origin 13 h k r c+d=x+d+origin 13 h k r c by abel,hi']
  simp only [contains_shift]

end A146126Fast

namespace A146126Fast
open A146126Shapes A146126Cert A146126Hist

theorem atom_origin {n h k r c : ℕ} {s : Shape} (hn : 13 ≤ n) (hh : h ≤ 6) (hk : k ≤ 6)
    (hr : r < 5) (hc : c < 5) (hb : bounded h k s) :
    atomB n (shift s (origin n h k r c)) = atomB 13 (shift s (origin 13 h k r c)) := by
  unfold atomB
  rw [clean_shift,clean_shift,weak_shift,weak_shift,
    fits_origin hn hh hk hr hc hb,good_origin hn hh hk hr hc hb]
  simp only [shift,List.length_map]

theorem profile_origin {n h k r c : ℕ} {s : Shape} (hn : 13 ≤ n) (hh : h ≤ 6) (hk : k ≤ 6)
    (hr : r < 5) (hc : c < 5) (hb : bounded h k s) :
    profile n (shift s (origin n h k r c)) = profile 13 (shift s (origin 13 h k r c)) := by
  funext i
  exact wt_origin hn hh hk hr hc hb (coord i)

def localGood (n : ℕ) (s : Shape) (v : P) : Bool :=
  (watch s).all fun x => !inside n (x+v) ||
    von.any fun d => inside n (x+d+v) && (s.contains (x+d) == s.contains x)

theorem localGood_eq (n : ℕ) (s : Shape) (v : P) :
    localGood n s v = goodB n (shift s v) := by
  simp only [localGood,goodB,watch_shift,all_shift]
  apply all_mem_congr
  intro x _
  apply congrArg (fun b => !inside n (x+v) || b)
  apply any_mem_congr
  intro d _
  rw [show x+v+d=x+d+v by abel]
  simp only [contains_shift]

def localWt (n : ℕ) (s : Shape) (v : P) (j : Fin 3 × Fin 3) : ℕ :=
  (s.filter fun p => decide ((j.1.val:ℤ) ≤ p.1+v.1 ∧
    p.1+v.1 < ((j.1.val+(n-2):ℕ):ℤ) ∧ (j.2.val:ℤ) ≤ p.2+v.2 ∧
    p.2+v.2 < ((j.2.val+(n-2):ℕ):ℤ))).length

theorem localWt_eq (n : ℕ) (s : Shape) (v : P) (j : Fin 3 × Fin 3) :
    localWt n s v j = wt n (shift s v) j := by
  simp [localWt,wt,shift,List.filter_map,Function.comp_def]

end A146126Fast

namespace A146126Fast
open A146126Shapes A146126Cert A146126Hist SignedHistogram

def tags : List (ℕ × ℕ) := [0,1,2,3,4].flatMap fun r => [0,1,2,3,4].map fun c => (r,c)
def axisMult (n h t : ℕ) : ℕ := if t=2 then n-h-4 else 1

def weight (n h k r c : ℕ) : ℕ := axisMult n h r * axisMult n k c

theorem tags_bound {t : ℕ × ℕ} (ht : t ∈ tags) : t.1 < 5 ∧ t.2 < 5 := by
  simp only [tags,List.mem_flatMap,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at ht
  obtain ⟨r,hr,c,hc,rfl⟩ := ht
  rcases hr with rfl|rfl|rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide

theorem originClasses_tags (n : ℕ) (s : Shape) :
    originClasses n s = tags.map (fun t => (origin n (extent s Prod.fst) (extent s Prod.snd) t.1 t.2,
      weight n (extent s Prod.fst) (extent s Prod.snd) t.1 t.2)) := by
  simp [originClasses,axisClasses,tags,origin,axisCoord,weight,axisMult]

def polyWeight (h k r c : ℕ) (a : Fin 3) : ℤ :=
  let u : ℤ := axisMult 13 h r
  let v : ℤ := axisMult 13 k c
  let du : ℤ := if r=2 then 1 else 0
  let dv : ℤ := if c=2 then 1 else 0
  if a.val=0 then u*v else if a.val=1 then du*v+u*dv else du*dv

def polyScale (h k r c : ℕ) (e : Event (Fin 9)) : Event (Fin 3 × Fin 9) :=
  (e.1,fun i => polyWeight h k r c i.1 * e.2 i.2)

def evalPoly (x : ℤ) (e : Event (Fin 3 × Fin 9)) : Event (Fin 9) :=
  (e.1,fun i => e.2 (0,i)+x*e.2 (1,i)+x*x*e.2 (2,i))

theorem axisMult_linear {n h t : ℕ} (hn : 13 ≤ n) (hh : h ≤ 6) :
    (axisMult n h t : ℤ) = (axisMult 13 h t : ℤ) + ((n:ℤ)-13)*(if t=2 then 1 else 0) := by
  unfold axisMult
  split_ifs <;> omega

theorem polyWeight_eval {n h k r c : ℕ} (hn : 13 ≤ n) (hh : h ≤ 6) (hk : k ≤ 6) :
    polyWeight h k r c 0 + ((n:ℤ)-13)*polyWeight h k r c 1 +
      ((n:ℤ)-13)*((n:ℤ)-13)*polyWeight h k r c 2 = (weight n h k r c : ℤ) := by
  simp only [weight,Nat.cast_mul,axisMult_linear hn hh,axisMult_linear hn hk]
  by_cases hr : r=2 <;> by_cases hc : c=2 <;> simp [polyWeight,hr,hc] <;> ring

theorem polyScale_eval {n h k r c : ℕ} (hn : 13 ≤ n) (hh : h ≤ 6) (hk : k ≤ 6)
    (e : Event (Fin 9)) :
    evalPoly ((n:ℤ)-13) (polyScale h k r c e) = scale (weight n h k r c) e := by
  unfold evalPoly polyScale scale
  congr 1
  funext i
  change polyWeight h k r c 0*e.2 i + ((n:ℤ)-13)*(polyWeight h k r c 1*e.2 i) +
    ((n:ℤ)-13)*((n:ℤ)-13)*(polyWeight h k r c 2*e.2 i) = _
  calc
    _ = (polyWeight h k r c 0 + ((n:ℤ)-13)*polyWeight h k r c 1 +
      ((n:ℤ)-13)*((n:ℤ)-13)*polyWeight h k r c 2)*e.2 i := by ring
    _ = _ := by rw [polyWeight_eval hn hh hk]

def polySingles (C : List Shape) : List (Event (Fin 3 × Fin 9)) :=
  C.flatMap fun s =>
    let h := extent s Prod.fst
    let k := extent s Prod.snd
    if staticB s then tags.filterMap fun t =>
      let v := origin 13 h k t.1 t.2
      if dynamicB 13 s v then some (polyScale h k t.1 t.2 (singleEvent 13 (shift s v))) else none
    else []

def polyPairs (C : List Shape) : List (Event (Fin 3 × Fin 9)) :=
  C.flatMap fun s =>
    let h := extent s Prod.fst
    let k := extent s Prod.snd
    ((decorations s).filter fun ab => clean ab.1 && clean ab.2).flatMap fun ab =>
      if staticPair ab then tags.filterMap fun t =>
        let v := origin 13 h k t.1 t.2
        if dynamicPair 13 ab v then
          some (polyScale h k t.1 t.2 (pairEvent 13 (shift ab.1 v,shift ab.2 v))) else none
      else []

def polyRaw (C : List Shape) := polySingles C ++ polyPairs C

theorem eval_map_poly (x : ℤ) (es : List (Event (Fin 3 × Fin 9))) (i : Fin 9) (f : ℕ → ℤ) :
    eval (es.map (evalPoly x)) i f =
      eval es (0,i) f+x*eval es (1,i) f+x*x*eval es (2,i) f := by
  induction es with
  | nil => simp [eval]
  | cons e es ih => simp only [List.map_cons,eval_cons,evalPoly] at *; rw [ih]; ring

theorem eval_poly_normalize (x : ℤ) (es : List (Event (Fin 3 × Fin 9))) (i : Fin 9) (f : ℕ → ℤ) :
    eval ((normalize es).map (evalPoly x)) i f = eval (es.map (evalPoly x)) i f := by
  simp only [eval_map_poly,eval_normalize]

theorem dynamicB_origin {n h k r c : ℕ} {s : Shape} (hn : 13 ≤ n) (hh : h ≤ 6) (hk : k ≤ 6)
    (hr : r < 5) (hc : c < 5) (hb : bounded h k s) :
    dynamicB n s (origin n h k r c) = dynamicB 13 s (origin 13 h k r c) := by
  unfold dynamicB
  rw [fits_origin hn hh hk hr hc hb,good_origin hn hh hk hr hc hb]

theorem singleEvent_origin {n h k r c : ℕ} {s : Shape} (hn : 13 ≤ n) (hh : h ≤ 6) (hk : k ≤ 6)
    (hr : r < 5) (hc : c < 5) (hb : bounded h k s) :
    singleEvent n (shift s (origin n h k r c)) = singleEvent 13 (shift s (origin 13 h k r c)) := by
  unfold singleEvent
  rw [profile_origin hn hh hk hr hc hb]

private theorem filterMap_congr_mem {α β : Type*} (xs : List α) (f g : α → Option β)
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.filterMap_cons,hx,ht]

theorem polySingles_eq (n : ℕ) (hn : 13 ≤ n) :
    (polySingles catalogue).map (evalPoly ((n:ℤ)-13)) = fastFactoredSingles catalogue n := by
  unfold polySingles fastFactoredSingles
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro s hs
  dsimp only
  obtain ⟨hh,hk⟩ := catalogue_extent_le hs
  have hb := catalogue_bounds hs
  by_cases hst : staticB s = true
  · simp only [hst,if_true,List.map_filterMap,originClasses_tags,List.filterMap_map]
    apply filterMap_congr_mem
    intro t ht
    obtain ⟨hr,hc⟩ := tags_bound ht
    have hd := dynamicB_origin hn hh hk hr hc hb
    have he := singleEvent_origin hn hh hk hr hc hb
    simp only [Function.comp_apply]
    rw [hd,he]
    cases hz : dynamicB 13 s (origin 13 (extent s Prod.fst) (extent s Prod.snd) t.1 t.2) <;>
      simp [hz,polyScale_eval hn hh hk]
  · simp [hst]

theorem dynamicPair_origin {n h k r c : ℕ} {ab : Shape × Shape}
    (hn : 13 ≤ n) (hh : h ≤ 6) (hk : k ≤ 6) (hr : r < 5) (hc : c < 5)
    (ha : bounded h k ab.1) (hb : bounded h k ab.2) :
    dynamicPair n ab (origin n h k r c) = dynamicPair 13 ab (origin 13 h k r c) := by
  unfold dynamicPair
  rw [dynamicB_origin hn hh hk hr hc ha,dynamicB_origin hn hh hk hr hc hb]

theorem pairEvent_origin {n h k r c : ℕ} {ab : Shape × Shape}
    (hn : 13 ≤ n) (hh : h ≤ 6) (hk : k ≤ 6) (hr : r < 5) (hc : c < 5)
    (ha : bounded h k ab.1) (hb : bounded h k ab.2) :
    pairEvent n (shift ab.1 (origin n h k r c),shift ab.2 (origin n h k r c)) =
    pairEvent 13 (shift ab.1 (origin 13 h k r c),shift ab.2 (origin 13 h k r c)) := by
  unfold pairEvent
  dsimp only
  rw [profile_origin hn hh hk hr hc ha,profile_origin hn hh hk hr hc hb]

theorem polyPairs_eq (n : ℕ) (hn : 13 ≤ n) :
    (polyPairs catalogue).map (evalPoly ((n:ℤ)-13)) = fastFactoredPairs catalogue n := by
  unfold polyPairs fastFactoredPairs
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro s hs
  dsimp only
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro ab hab
  obtain ⟨hh,hk⟩ := catalogue_extent_le hs
  have hdec := (mem_decorations s ab).mp (List.mem_filter.mp hab).1
  have ha : bounded (extent s Prod.fst) (extent s Prod.snd) ab.1 := by
    intro p hp
    exact catalogue_bounds hs p (hdec.1.subset hp)
  have hb : bounded (extent s Prod.fst) (extent s Prod.snd) ab.2 := by
    intro p hp
    exact catalogue_bounds hs p (hdec.2.1.subset hp)
  by_cases hst : staticPair ab = true
  · simp only [hst,if_true,List.map_filterMap,originClasses_tags,List.filterMap_map]
    apply filterMap_congr_mem
    intro t ht
    obtain ⟨hr,hc⟩ := tags_bound ht
    have hd := dynamicPair_origin hn hh hk hr hc ha hb
    have he := pairEvent_origin hn hh hk hr hc ha hb
    simp only [Function.comp_apply]
    rw [hd,he]
    cases hz : dynamicPair 13 ab (origin 13 (extent s Prod.fst) (extent s Prod.snd) t.1 t.2) <;>
      simp [hz,polyScale_eval hn hh hk]
  · simp [hst]

theorem polyRaw_eq (n : ℕ) (hn : 13 ≤ n) :
    (polyRaw catalogue).map (evalPoly ((n:ℤ)-13)) =
      fastFactoredSingles catalogue n ++ fastFactoredPairs catalogue n := by
  rw [polyRaw,List.map_append,polySingles_eq n hn,polyPairs_eq n hn]

theorem eval_polyRaw_eq (n : ℕ) (hn : 13 ≤ n) (i : Fin 9) (f : ℕ → ℤ) :
    eval ((normalize (polyRaw catalogue)).map (evalPoly ((n:ℤ)-13))) i f =
      eval (factoredHistogram catalogue n) i f := by
  rw [eval_poly_normalize,polyRaw_eq n hn,←eval_normalize]
  rw [←fastFactoredHistogram,fastFactoredHistogram_eq]

end A146126Fast

namespace A146126Fast
open A146126Shapes A146126Cert A146126Hist SignedHistogram

def targetPolyCoeff (row : ℕ) (i : Fin 3 × Fin 9) : ℤ :=
  let e := ClusterNumeric.hist.get row
  let v0 := e.coeff 0 i.2.val
  let v1 := e.coeff 1 i.2.val
  let v2 := e.coeff 2 i.2.val
  let quadratic := (v2-2*v1+v0)/2
  if i.1.val=0 then v0 else if i.1.val=1 then v1-v0-quadratic else quadratic

def polyTarget : List (Event (Fin 3 × Fin 9)) :=
  (List.range ClusterNumeric.hist.size).map fun row =>
    ((ClusterNumeric.hist.get row).key,targetPolyCoeff row)

def columnValue (c j : ℕ) : ℤ :=
  (((ClusterNumeric.coeffColumn c >>> (18*j)) &&& 262143 : ℕ) : ℤ)-131072

def columnPoly (c : ℕ) (x : ℤ) : ℤ :=
  let v0 := columnValue c 0
  let v1 := columnValue c 1
  let v2 := columnValue c 2
  let q := (v2-2*v1+v0)/2
  v0+x*(v1-v0-q)+x*x*q

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem column_check :
    (List.range 128).all (fun c => (List.range 6).all fun j => decide (columnPoly c j = columnValue c j)) = true := by
  decide +kernel

theorem column_poly (c : ℕ) (hc : c < 128) (j : ℕ) (hj : j < 6) :
    columnPoly c j = columnValue c j := by
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp column_check c (List.mem_range.mpr hc)) j (List.mem_range.mpr hj))

theorem poly_target_values (j : ℕ) (hj : j < 6) :
    polyTarget.map (evalPoly j) = targetHist j := by
  simp only [polyTarget,List.map_map,targetHist]
  apply List.map_congr_left
  intro row _
  apply Prod.ext
  · rfl
  · funext i
    let c := ((ClusterNumeric.histWord row >>> (24+7*i.val)) &&& 127)
    have hc : c < 128 := by
      have h := Nat.and_le_right (n:=ClusterNumeric.histWord row >>> (24+7*i.val)) (m:=127)
      omega
    exact column_poly c hc j hj

theorem histogram_eval_from_poly
    (certificate : normalize (polyRaw catalogue) = polyTarget)
    (j : ℕ) (hj : j < 6) (i : Fin 9) (f : ℕ → ℤ) :
    eval (factoredHistogram catalogue (13+j)) i f = eval (targetHist j) i f := by
  have h := eval_polyRaw_eq (13+j) (by omega) i f
  rw [certificate] at h
  have hx : (((13+j:ℕ):ℤ)-13) = (j:ℤ) := by omega
  rw [hx,poly_target_values j hj] at h
  exact h.symm

end A146126Fast

namespace A146126Fast
open A146126Shapes A146126Cert A146126Hist SignedHistogram

def polyStage (C : List Shape) : List (Event (Fin 3 × Fin 9)) :=
  normalize (C.flatMap fun s => normalize (polyRaw [s]))

theorem eval_polyRaw_local (C : List Shape) (i : Fin 3 × Fin 9) (f : ℕ → ℤ) :
    eval (C.flatMap fun s => polyRaw [s]) i f = eval (polyRaw C) i f := by
  simp only [eval_flatMap,polyRaw,eval_append,polySingles,polyPairs]
  simp only [List.sum_map_add,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

theorem eval_polyStage (C : List Shape) (i : Fin 3 × Fin 9) (f : ℕ → ℤ) :
    eval (polyStage C) i f = eval (polyRaw C) i f := by
  rw [polyStage,eval_normalize,eval_flatMap]
  simp only [eval_normalize]
  rw [←eval_flatMap]
  exact eval_polyRaw_local C i f

theorem eval_polyStage_eq (n : ℕ) (hn : 13 ≤ n) (i : Fin 9) (f : ℕ → ℤ) :
    eval ((polyStage catalogue).map (evalPoly ((n:ℤ)-13))) i f =
      eval (factoredHistogram catalogue n) i f := by
  rw [eval_map_poly]
  simp only [eval_polyStage]
  rw [←eval_map_poly,polyRaw_eq n hn,←eval_normalize]
  rw [←fastFactoredHistogram,fastFactoredHistogram_eq]

end A146126Fast
namespace A146126Fast
open A146126Shapes A146126Cert A146126Hist

def rowCode13 (x : ℤ) : ℕ :=
  if x<0 ∨ 12<x then 0 else if x=0 then 1 else if x=1 then 217 else if x<11 then 46873 else if x=11 then 46872 else 46656

def colCode13 (x : ℤ) : ℕ :=
  if x<0 ∨ 12<x then 0 else if x=0 then 1 else if x=1 then 7 else if x<11 then 43 else if x=11 then 42 else 36

def pointCode13 (p : P) : ℕ := rowCode13 p.1 * colCode13 p.2

def fastCode13 (s : Shape) (v : P) : ℕ := (s.map fun p => pointCode13 (p+v)).sum

def bitIndex (p : P) : ℕ := 16*(p.1.toNat+1)+p.2.toNat+1

def bits (s : Shape) (v : P) : ℕ := s.foldl (fun m p => m ||| (1 <<< bitIndex (p+v))) 0

-- Thirteen board rows, with zero margins in the sixteen-bit stride.
def boardBits13 : ℕ := 0x3ffe3ffe3ffe3ffe3ffe3ffe3ffe3ffe3ffe3ffe3ffe3ffe3ffe0000

def neighborBits (m : ℕ) : ℕ := (m <<< 1) ||| (m >>> 1) ||| (m <<< 16) ||| (m >>> 16)

def fastGood13 (s : Shape) (v : P) : Bool :=
  let b := bits s v
  let z := boardBits13 ^^^ b
  b &&& neighborBits b == b && z &&& neighborBits z == z

def fastDynamic13 (s : Shape) (v : P) : Bool :=
  s.all (fun p => inside 13 (p+v)) && fastGood13 s v

end A146126Fast

namespace A146126Fast
open A146126Shapes A146126Cert A146126Hist

private theorem singleton_table : ∀ p : Fin 13 × Fin 13,
    pointCode13 (xy p) = code (profile 13 [xy p]) := by decide +kernel

theorem pointCode13_eq {p : P} (hp : inside 13 p = true) :
    pointCode13 p = code (profile 13 [p]) := by
  obtain ⟨q,rfl⟩ := inside_iff.mp hp
  exact singleton_table q

theorem profile_cons (p : P) (s : Shape) :
    profile 13 (p::s) = fun i => profile 13 [p] i + profile 13 s i := by
  funext i
  simp only [profile,wt,List.filter_cons,List.filter_nil,List.length_nil]
  split_ifs <;> simp [Nat.add_comm]

theorem shapeCode13_eq {s : Shape} (hf : fits 13 s = true) :
    (s.map pointCode13).sum = code (profile 13 s) := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    have hps : inside 13 p = true ∧ fits 13 s = true := by
      simpa only [fits,List.all_cons,Bool.and_eq_true] using hf
    obtain ⟨hp,hs⟩ := hps
    simp only [List.map_cons,List.sum_cons]
    rw [profile_cons,code_add,←pointCode13_eq hp,←ih hs]

theorem fastCode13_eq {s : Shape} {v : P} (hf : fits 13 (shift s v) = true) :
    fastCode13 s v = code (profile 13 (shift s v)) := by
  simpa only [shift,List.map_map,Function.comp_def,fastCode13] using shapeCode13_eq hf

theorem profile_le_length (s : Shape) (i : Fin 9) : profile 13 s i ≤ s.length := by
  exact List.length_filter_le ..

theorem fastCode13_digit {s : Shape} {v : P} (hf : fits 13 (shift s v) = true)
    (hs : s.length ≤ 5) (i : Fin 9) :
    ClusterNumeric.digit (fastCode13 s v) i.val = profile 13 (shift s v) i := by
  rw [fastCode13_eq hf]
  exact code_digit _ (fun k => le_trans (profile_le_length _ k) (by simpa [shift] using hs)) i

end A146126Fast

namespace A146126Fast
open A146126Shapes A146126Cert A146126Hist

private theorem fold_bits (s : Shape) (v : P) (m i : ℕ) :
    (s.foldl (fun m p => m ||| (1 <<< bitIndex (p+v))) m).testBit i =
      (m.testBit i || s.any (fun p => decide (bitIndex (p+v) = i))) := by
  induction s generalizing m with
  | nil => simp
  | cons p s ih =>
    simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
    congr 2
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow]

theorem bits_spec (s : Shape) (v : P) (i : ℕ) :
    (bits s v).testBit i = true ↔ ∃ p ∈ s, bitIndex (p+v) = i := by
  rw [bits,fold_bits]
  simp

def pindex (p : Fin 13 × Fin 13) : ℕ := 16*(p.1.val+1)+p.2.val+1

private theorem pindex_xy (p : Fin 13 × Fin 13) : bitIndex (xy p) = pindex p := by
  simp [bitIndex,pindex,xy]

theorem pindex_inj : Function.Injective pindex := by
  rintro ⟨r,c⟩ ⟨r',c'⟩ he
  have := r.isLt; have := c.isLt; have := r'.isLt; have := c'.isLt
  simp only [pindex] at he
  have hr : r=r' := Fin.ext (by omega)
  have hc : c=c' := Fin.ext (by omega)
  exact Prod.ext hr hc

private theorem pindex_bound (p : Fin 13 × Fin 13) : pindex p < 224 := by
  have := p.1.isLt; have := p.2.isLt
  simp only [pindex]; omega

private theorem boardbits_small : boardBits13 < 2^224 := by decide +kernel

private theorem boardbits_table : ∀ i : Fin 224,
    boardBits13.testBit i.val = decide
      (1 ≤ i.val/16 ∧ i.val/16 ≤ 13 ∧ 1 ≤ i.val%16 ∧ i.val%16 ≤ 13) := by decide +kernel

private theorem boardbits_test (i : ℕ) :
    boardBits13.testBit i = decide (1 ≤ i/16 ∧ i/16 ≤ 13 ∧ 1 ≤ i%16 ∧ i%16 ≤ 13) := by
  by_cases hi : i < 224
  · exact boardbits_table ⟨i,hi⟩
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le boardbits_small (Nat.pow_le_pow_right (by decide) (by omega)))]
    symm
    apply decide_eq_false
    omega

private theorem boardbits_spec (i : ℕ) :
    boardBits13.testBit i = true ↔ ∃ p : Fin 13 × Fin 13, pindex p = i := by
  rw [boardbits_test,decide_eq_true_eq]
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    refine ⟨(⟨i/16-1,by omega⟩,⟨i%16-1,by omega⟩),?_⟩
    simp only [pindex]
    omega
  · rintro ⟨p,rfl⟩
    have := p.1.isLt; have := p.2.isLt
    simp only [pindex]
    omega

private theorem adjacent_index (p q : Fin 13 × Fin 13) :
    (pindex p = pindex q+1 ∨ pindex q = pindex p+1 ∨
      pindex p = pindex q+16 ∨ pindex q = pindex p+16) ↔ OMA.S_oeis_a146126.Adj p q := by
  have := p.1.isLt; have := p.2.isLt; have := q.1.isLt; have := q.2.isLt
  simp only [pindex,OMA.S_oeis_a146126.Adj,Fin.ext_iff]
  omega

private theorem neighbor_test (m i : ℕ) :
    (neighborBits m).testBit i = true ↔
      ∃ j, m.testBit j = true ∧ (i=j+1 ∨ j=i+1 ∨ i=j+16 ∨ j=i+16) := by
  simp only [neighborBits,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨i-1,h.2,Or.inl (by omega)⟩
    · exact ⟨1+i,h,Or.inr (Or.inl (by omega))⟩
    · exact ⟨i-16,h.2,Or.inr (Or.inr (Or.inl (by omega)))⟩
    · exact ⟨16+i,h,Or.inr (Or.inr (Or.inr (by omega)))⟩
  · rintro ⟨j,hj,he|he|he|he⟩
    · left; left; left; exact ⟨by omega,by simpa only [show i-1=j by omega] using hj⟩
    · left; left; right; simpa only [show 1+i=j by omega] using hj
    · left; right; exact ⟨by omega,by simpa only [show i-16=j by omega] using hj⟩
    · right; simpa only [show 16+i=j by omega] using hj

def Represents (m : ℕ) (P : (Fin 13 × Fin 13) → Prop) : Prop :=
  ∀ i, m.testBit i = true ↔ ∃ p, P p ∧ pindex p = i

private theorem represents_point {m : ℕ} {P : (Fin 13 × Fin 13) → Prop}
    (hm : Represents m P) (p : Fin 13 × Fin 13) : m.testBit (pindex p) = true ↔ P p := by
  rw [hm]
  constructor
  · rintro ⟨q,hq,he⟩
    exact pindex_inj he ▸ hq
  · exact fun hp => ⟨p,hp,rfl⟩

private theorem represents_neighbor {m : ℕ} {P : (Fin 13 × Fin 13) → Prop}
    (hm : Represents m P) (p : Fin 13 × Fin 13) :
    (neighborBits m).testBit (pindex p) = true ↔
      ∃ q, OMA.S_oeis_a146126.Adj p q ∧ P q := by
  rw [neighbor_test]
  constructor
  · rintro ⟨j,hj,ha⟩
    obtain ⟨q,hq,rfl⟩ := (hm j).mp hj
    exact ⟨q,(adjacent_index p q).mp ha,hq⟩
  · rintro ⟨q,ha,hq⟩
    exact ⟨pindex q,(represents_point hm q).mpr hq,(adjacent_index p q).mpr ha⟩

private theorem land_subset (a b : ℕ) :
    a &&& b = a ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  constructor
  · intro he i hi
    have hx := congrArg (fun m : ℕ => m.testBit i) he
    simpa [Nat.testBit_land,hi] using hx
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_land]
    cases ha : a.testBit i
    · rfl
    · simp [h i ha]

private theorem represents_good {m : ℕ} {P : (Fin 13 × Fin 13) → Prop}
    (hm : Represents m P) :
    m &&& neighborBits m = m ↔ ∀ p, P p → ∃ q, OMA.S_oeis_a146126.Adj p q ∧ P q := by
  rw [land_subset]
  constructor
  · intro h p hp
    exact (represents_neighbor hm p).mp (h (pindex p) ((represents_point hm p).mpr hp))
  · intro h i hi
    obtain ⟨p,hp,rfl⟩ := (hm i).mp hi
    exact (represents_neighbor hm p).mpr (h p hp)

private theorem represents_bits {s : Shape} {v : P} (hf : fits 13 (shift s v) = true) :
    Represents (bits s v) (fun p => xy p ∈ shift s v) := by
  intro i
  rw [bits_spec]
  constructor
  · rintro ⟨p,hp,he⟩
    have hmem : p+v ∈ shift s v := List.mem_map.mpr ⟨p,hp,rfl⟩
    have hin := List.all_eq_true.mp hf (p+v) hmem
    obtain ⟨q,hq⟩ := inside_iff.mp hin
    refine ⟨q,by simpa only [hq] using hmem,?_⟩
    rw [←pindex_xy,hq]; exact he
  · rintro ⟨q,hq,he⟩
    obtain ⟨p,hp,hpq⟩ := List.mem_map.mp hq
    refine ⟨p,hp,?_⟩
    rw [hpq,pindex_xy,he]

private theorem represents_xor {m : ℕ} {P : (Fin 13 × Fin 13) → Prop}
    (hm : Represents m P) : Represents (boardBits13 ^^^ m) (fun p => ¬P p) := by
  intro i
  by_cases hf : boardBits13.testBit i = true
  · obtain ⟨p,rfl⟩ := (boardbits_spec i).mp hf
    have hboard : boardBits13.testBit (pindex p) = true := (boardbits_spec _).mpr ⟨p,rfl⟩
    rw [Nat.testBit_xor,hboard]
    have hright : (∃ q, ¬P q ∧ pindex q = pindex p) ↔ ¬P p := by
      constructor
      · rintro ⟨q,hq,he⟩; exact pindex_inj he ▸ hq
      · exact fun hp => ⟨p,hp,rfl⟩
    rw [hright]
    have hh := represents_point hm p
    cases hb : m.testBit (pindex p) <;> simp_all
  · have hfull : boardBits13.testBit i = false := Bool.eq_false_iff.mpr hf
    have hnone : ¬∃ p : Fin 13 × Fin 13, pindex p = i := by
      exact fun h => hf ((boardbits_spec i).mpr h)
    have hbit : m.testBit i = false := by
      apply Bool.eq_false_iff.mpr
      intro hi
      obtain ⟨p,hp,he⟩ := (hm i).mp hi
      exact hnone ⟨p,he⟩
    simp only [Nat.testBit_xor,hfull,hbit,Bool.false_xor]
    constructor
    · intro h; cases h
    · rintro ⟨p,hp,he⟩; exact False.elim (hnone ⟨p,he⟩)

open private SquareWindows.goodNeighbours from OMAReductions.R_oeis_a146126_R1

theorem fastGood13_eq {s : Shape} {v : P} (hf : fits 13 (shift s v) = true) :
    fastGood13 s v = goodB 13 (shift s v) := by
  have hb := represents_bits hf
  have hz := represents_xor hb
  apply Bool.eq_iff_iff.mpr
  simp only [fastGood13,Bool.and_eq_true,beq_iff_eq]
  rw [represents_good hb,represents_good hz,←good_iff (by decide : 2 ≤ 13)]
  change ((∀ p, xy p ∈ shift s v → ∃ q, OMA.S_oeis_a146126.Adj p q ∧ xy q ∈ shift s v) ∧
    (∀ p, xy p ∉ shift s v → ∃ q, OMA.S_oeis_a146126.Adj p q ∧ xy q ∉ shift s v)) ↔
    ∀ p, ∃ q, OMA.S_oeis_a146126.Adj p q ∧ (q ∈ board 13 (shift s v) ↔ p ∈ board 13 (shift s v))
  simp only [mem_board]
  constructor
  · rintro ⟨h1,h0⟩ p
    by_cases hp : xy p ∈ shift s v
    · obtain ⟨q,ha,hq⟩ := h1 p hp
      exact ⟨q,ha,iff_of_true hq hp⟩
    · obtain ⟨q,ha,hq⟩ := h0 p hp
      exact ⟨q,ha,iff_of_false hq hp⟩
  · intro h
    constructor
    · intro p hp
      obtain ⟨q,ha,hq⟩ := h p
      exact ⟨q,ha,hq.mpr hp⟩
    · intro p hp
      obtain ⟨q,ha,hq⟩ := h p
      exact ⟨q,ha,mt hq.mp hp⟩

theorem fastDynamic13_eq (s : Shape) (v : P) : fastDynamic13 s v = dynamicB 13 s v := by
  unfold fastDynamic13 dynamicB
  have hfit : s.all (fun p => inside 13 (p+v)) = fits 13 (shift s v) := by
    simp only [fits,shift,List.all_map,Function.comp_def]
  rw [hfit]
  by_cases hf : fits 13 (shift s v) = true
  · rw [fastGood13_eq hf]
  · simp [Bool.eq_false_iff.mpr hf]

end A146126Fast
namespace A146126Fast
open A146126Shapes A146126Cert A146126Hist SignedHistogram

def fastSingle13 (s : Shape) (v : P) : Event (Fin 9) :=
  let key := fastCode13 s v
  (key,fun i => (ClusterNumeric.digit key i.val : ℤ))

def fastPair13 (ab : Shape × Shape) (v : P) : Event (Fin 9) :=
  let a := fastCode13 ab.1 v
  let b := fastCode13 ab.2 v
  (a+b,fun i => -(ClusterNumeric.digit a i.val : ℤ))

theorem fastSingle13_eq {s : Shape} {v : P}
    (hf : fits 13 (shift s v) = true) (hs : s.length ≤ 5) :
    fastSingle13 s v = singleEvent 13 (shift s v) := by
  apply Prod.ext
  · exact fastCode13_eq hf
  · funext i
    exact congrArg (fun n : ℕ => (n : ℤ)) (fastCode13_digit hf hs i)

theorem fastPair13_eq {ab : Shape × Shape} {v : P}
    (ha : fits 13 (shift ab.1 v) = true) (hb : fits 13 (shift ab.2 v) = true)
    (hla : ab.1.length ≤ 5) (hlb : ab.2.length ≤ 5) :
    fastPair13 ab v = pairEvent 13 (shift ab.1 v,shift ab.2 v) := by
  apply Prod.ext
  · change fastCode13 ab.1 v+fastCode13 ab.2 v = _
    rw [fastCode13_eq ha,fastCode13_eq hb,←code_add]
    rfl
  · funext i
    change -(ClusterNumeric.digit (fastCode13 ab.1 v) i.val : ℤ) = _
    rw [fastCode13_digit ha hla]
    rfl

theorem fits_class {h k r c : ℕ} {s : Shape} (hh : h ≤ 6) (hk : k ≤ 6)
    (hr : r < 5) (hc : c < 5) (hb : bounded h k s) :
    fits 13 (shift s (origin 13 h k r c)) = true := by
  simp only [fits,shift,List.all_map,Function.comp_def,List.all_eq_true]
  intro p hp
  have hb' := hb p hp
  unfold inside origin
  apply decide_eq_true
  interval_cases r <;> interval_cases c <;> simp only [axisCoord,Prod.fst_add,Prod.snd_add] <;> omega

def fastPolySingles (C : List Shape) : List (Event (Fin 3 × Fin 9)) :=
  C.flatMap fun s =>
    let h := extent s Prod.fst
    let k := extent s Prod.snd
    if staticB s then tags.filterMap fun t =>
      let v := origin 13 h k t.1 t.2
      if fastDynamic13 s v then some (polyScale h k t.1 t.2 (fastSingle13 s v)) else none
    else []

def fastPolyPairs (C : List Shape) : List (Event (Fin 3 × Fin 9)) :=
  C.flatMap fun s =>
    let h := extent s Prod.fst
    let k := extent s Prod.snd
    ((decorations s).filter fun ab => clean ab.1 && clean ab.2).flatMap fun ab =>
      if staticPair ab then tags.filterMap fun t =>
        let v := origin 13 h k t.1 t.2
        if fastDynamic13 ab.1 v && fastDynamic13 ab.2 v then
          some (polyScale h k t.1 t.2 (fastPair13 ab v)) else none
      else []

def fastPolyRaw (C : List Shape) := fastPolySingles C ++ fastPolyPairs C

def fastPolyStage (C : List Shape) := normalize (C.flatMap fun s => normalize (fastPolyRaw [s]))

private theorem staticB_length {s : Shape} (hs : staticB s = true) : s.length ≤ 5 := by
  simp only [staticB,Bool.and_eq_true,decide_eq_true_eq] at hs
  exact hs.1.2

private theorem filterMap_on {α β : Type*} (xs : List α) (f g : α → Option β)
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.filterMap_cons,hx,ht]

theorem fastPolySingles_eq (C : List Shape) (hC : ∀ s ∈ C, shapeBox s) :
    fastPolySingles C = polySingles C := by
  unfold fastPolySingles polySingles
  apply List.flatMap_congr
  intro s hs
  have hbox := hC s hs
  dsimp only
  by_cases hst : staticB s = true
  · simp only [hst,if_true]
    apply filterMap_on
    intro t ht
    obtain ⟨hr,hc⟩ := tags_bound ht
    rw [fastDynamic13_eq]
    rw [fastSingle13_eq (fits_class hbox.1 hbox.2.1 hr hc hbox.2.2.1) (staticB_length hst)]
  · simp [hst]

theorem fastPolyPairs_eq (C : List Shape) (hC : ∀ s ∈ C, shapeBox s) :
    fastPolyPairs C = polyPairs C := by
  unfold fastPolyPairs polyPairs
  apply List.flatMap_congr
  intro s hs
  have hbox := hC s hs
  dsimp only
  apply List.flatMap_congr
  intro ab hab
  by_cases hst : staticPair ab = true
  · simp only [hst,if_true]
    apply filterMap_on
    intro t ht
    obtain ⟨hr,hc⟩ := tags_bound ht
    have hdec := (mem_decorations s ab).mp (List.mem_filter.mp hab).1
    have ha : bounded (extent s Prod.fst) (extent s Prod.snd) ab.1 := by
      intro p hp
      exact hbox.2.2.1 p (hdec.1.subset hp)
    have hb : bounded (extent s Prod.fst) (extent s Prod.snd) ab.2 := by
      intro p hp
      exact hbox.2.2.1 p (hdec.2.1.subset hp)
    have hst' := hst
    simp only [staticPair,Bool.and_eq_true] at hst'
    rw [fastDynamic13_eq,fastDynamic13_eq]
    rw [fastPair13_eq (fits_class hbox.1 hbox.2.1 hr hc ha)
      (fits_class hbox.1 hbox.2.1 hr hc hb) (staticB_length hst'.1.1) (staticB_length hst'.1.2)]
    rfl
  · simp [hst]

theorem fastPolyRaw_eq (C : List Shape) (hC : ∀ s ∈ C, shapeBox s) :
    fastPolyRaw C = polyRaw C := by
  rw [fastPolyRaw,polyRaw,fastPolySingles_eq C hC,fastPolyPairs_eq C hC]

theorem fastPolyStage_eq : fastPolyStage catalogue = polyStage catalogue := by
  unfold fastPolyStage polyStage
  apply congrArg (fun es : List (Event (Fin 3 × Fin 9)) => normalize es)
  apply List.flatMap_congr
  intro s hs
  have he := fastPolyRaw_eq [s] (fun t ht => by
    have ht' := List.mem_singleton.mp ht
    subst t
    exact catalogue_box hs)
  rw [he]

end A146126Fast

namespace A146126Fast
open A146126Shapes A146126Cert A146126Hist SignedHistogram
/-- Each local entry stores a base-six profile and an index into the table of three polynomial coefficients. -/
def summaryWord (i : ℕ) : ℕ :=
  let packed : ℕ := (if i < 1344 then (if i < 672 then (if i < 320 then (if i < 160 then (if i < 64 then (if i < 32 then 0x88df2679f37c9507cde1e02223c2e27c8f0ac1f239880642dc641e0b7180782d9002205b8c87c16e301f05b20068024731e00901a780210f1e0054c484012399f00480d7c010879f002a6278003641f0006c8680002b1e0000aa78000271e00006484000159f0000557c000139f00003278000041f000008 else 0x8405b8c9f016e317c05b561f00b7f2640124f1e0047887800f542200249e7c008f11f001ea878002fb1f0005f6780006d1f0000da31ec1331a7b042069e9cc01979969a79e657c1e79068065be4cf1e6f92a079bc3c0194785c4791e1581e4731009cf6099a13d821084f4e60223ccb4d7cf32be1f3c8340) else (if i < 96 then 0x79e0a051e77e0e0699bf841e66fdc8799b030193dcb4c9cf6099a23d823b88f57721e3c5b6884f050d1f3c140a7cefc1c1e33bc1084cdfc21f337ee47ccd818221ee5a67c78b6d1f19de0868501af1e1406ae784feb41e0a0f3c84280d79f0a03577c27f5a1f05079e680b7191e02dc62780b6ac1e016fe4 else (if i < 128 then 0x7401cd220006d597c01b201f00669174015675f004ed57400c80dd00312a7c00aced20000d774000359d0000d574000339d0000c7740002cd60000ac740002add0000a37400023dd00008880000205f0000807c0001e5d0000657c000175d00003b740000e9f00003331ec133197b047665eaee41a782868 else 0x816f590225b8c807d6e3001f5b2000895a2b45f568a587d5891014483cdd7520f1e1d47e740890a1055f4283b87d08d50142a32c374a8ca21d2a00c050a5eea9d297b7074a52a0222479fb7c91e721f244ec04802d8fdd00b5667402d235d00ae9e7402a2bdd0097bb58024731d0090f3740228add007937))) else (if i < 224 then (if i < 192 then 0x52643b99d990e107661660149857cd76615be1d97a340524d5879d935550764a9e0148e546f76394ea1d8dabc0520019edd8005c875fdbb0077b04cc59ec108167a730051e936cdd7a4d0875e6f30147494eb75d25121d740ac051991bddd66466875973701461454875851301d60d20095710e6605c4318 else 0x7c19bf81f066f00741559cdd0532007c14b045d0175d3740312a5d00beba7c02f785500496774012599d0047ac5400947dd00251d540093d1d0024f384009325f0024c8740090d9d0024127c008fa1d000c177400194dd0006287c001885d0001bb740003a5d0000e27c000384399c5ff4a6714a12990fc0) else (if i < 256 then 0x54f7befdd3deee674f1e7b1532c7ef74cb1f85d32bbd854b71901d2dc63974b70062128c4917ca31229f28be70547d4bfdd1f514d547cba31d1f2db3847c2865f1f0940747a3959d1e6fd27c7930e150c28a97430a2a1d0c27c07428cebd507de13741f7845d07dc58541c9be9d0726f9741c98621066fe1 else (if i < 288 then 0x566683815997c9856643b99d990e907663160159857cd76615e89d9832b056479fb1d91e79856367559d8d9d2c19ec133157b04a155eb7f6157a4db375e93621d7a28c055cf7749d73dda875cee70265c439985710dba15c1ed0856e3201f5b8c557d6d9ee2155d3b87d574e3954c877375321db1d4c8120 else 0x543ef099d0fbc1f743ed8a210aba777c2ae9c1d0a101574143cfdd050e667c1421dd50049677401250dd0047b37400f5e9500251f540093d1d0024d77400934210024c97c009295d00244474009065f0023ef74007c81d001ef67c007b49d000bed740017fdd0005fe7c0017dc299c5ff56671751599c5a9)))) else (if i < 480 then (if i < 384 then (if i < 352 then 0x99710e6615c436e85707b4215ad5677d6b54f5f5ab17885462489f5188fe7d45a94214284157d0a0fa9f425f7054f7befdd3dd13b74f1ff6dd33dfaa547d4bfd51f2e8c747c57ddd1f1008847c2865f1eeb95747a68d1d1e75c17c79489dd1a43c074688099f1a01a25452f755d14bdc75441ccfdd107338 else 0x566683815997c98565e82d1d97a08a765df1c1596e99b765ba51dd96a1e856254b01d89529c7624ce81585082a76141f89d84cab0560019edd80062575fef4e067b04cc55ec128557adfd855e37e05d78df5775e2eda156b48a675ad2209d6b29b055991bddd6646cc75988881561454875851475d612078) else (if i < 416 then 0x541f784dd07de0a741f59c150726fa741c9bc5d071f587419c64dd0670ba8419bf85f066fd97c19a461f05b9a1540247ddd0090455401b6bd5006d847401b359d006cab74019789d0054cb84012445f0048387400c17dd0030587c00a9a5d000d9174001e8dd0007a27c001b24299c5ff56671751599c5a9 else (if i < 448 then 0x756ec3ce15b8c807d6e30adf5b444875586bb1d55f75285574ee1f55d36a7d5645c154c877375321c3dd4c32a8751e2ece13da6d97cf3bf01f37ed3854cb1fbdd32c7b674ca5e4152dc64074b7181dd2d95e874a341bdd28ca8084a31245f28c45f7ca268a1f23c8d15430a2a5d0c289974306c61d0b7269 else 0x56656141599340856643b99d990e667662884159857cd76615c8dd97c78856479fb1d91e7747646078158d9d56763672e9d8d18f055eca4fc67b04cc55ec112d57a974855e936cdd7a4d3375e78421d79bb0d55cf7749d73dd5a75cddfc1d6fb6d6557231fd55c680c99710e6615c4343856fea21d5bd566))) else (if i < 576 then (if i < 512 then 0x743c43add0f0afc803c1435f0f05067c3bfc5dd0a0f437c282535d050d9b74143651f0507a5480e4df5d03937c740e4dedd0392a2740e4725d02dd3d580b7191d02dc63740b6e25d0226fd74089892002254b7c089529f0224717405bf95f016f0b7402e335d00b8cc7c02dfcc299c5ff566715f9599c553 else (if i < 544 then 0x81687939f5a1e247d67ea29d4d7b947535744204d3e8c7d34f9a1f4d1fe450f72dde23da6d974f16e49f3c37ce74cef0d1f339d8c507c29bd41f0a44887b9745d1e51a2747945e1f1e2dde7467f351d19fcb07c6778b1219086b74642191d19085d746409b9d18fc7f745032ad61406bc74501ad5d1400bf else 0x526716a5499a1365265f30d29632827658c961d96322e76583a51d95eafa4a02f651d80bd707602f531d809ec87602011147b293f1dec133147b04a151eb800dd784c0259e0a1a1d78283e75e011e9d671c94599bf841d66fdec759b7d1145c8c7f5171a03255c439989710dba25c1efb75699609d5a41e8)) else (if i < 608 then 0x5441ccfdd10732f744196a150fbc26743ef05dd0faf68742dddfdd0ac655742b019a10aba777c2ae9bdf0ab3a87c16fadd50091f774024111d0084605401b6bd5006d847401afedd006bd1740183a9d0060c6740153bdd004f2b74013c0210049117c0120ddf0042427c00aa35d000cbe0e6717fd499c5d4 else (if i < 640 then 0x7597c8215614548758513add60f648557231fd55c680c99710e6615c4343856fea21d5b1c9b756be40615ad5677d6b5449f5a8d30754718a9d51a7a685462489f5188d47d451b81d47aa37750b33edd42a888850a1055f4283e37d09662213da6d97cf3bb9df37e8227c8f9d55514bdd57452f719d14b110 else 0x5667154d59958505664d021597a0b4765e8029d971070565ba66dd96e91c7659f68158952c076254891d88ce60561420a9d8507b876129d01580067b76001879d7fb75055eca4fc67b04cc55ec112d57a974875e6e8d1578df8175e37c09d7873b075bec70156b48a675ad20d1d6ae7e055991bddd664693))))) else (if i < 992 then (if i < 832 then (if i < 736 then (if i < 704 then 0x726166014940d37765031a1d935dc0524d5879d935550764a9e01080067b72001721c7f6ec05187f185d61fbd8758621014483cdd7520f1e1d47e7404c02d8fdc00b5667402bdddd00ae9e70025eedd0074217401567530000d770000359d0000cf74000339c0000b374000225d0000650a6717fd599c57e else 0x75991bc1d66408055321dcdd4c876c7532048152a32c374a8cb09d2a31b05497a0b5d25e82c74979c8121f52ff707d4899d1f4c37747d2d79d0574f7741559cdd00e84374038cb5200251f70009479d00251774009459d0006777400194dd00011374000434599c5ff4e6714a13990fc042643b99c990e10) else (if i < 768 then 0x6c7d4899b1f347b807cba31f1f2db37c7c4021b1e94457c79c2adb0532d97c14b3a8f00251f6c009479b0024fb800093d1f0024f37c009341b00243d7c00904db0006297c001888499c5ff4a671751299a0e046643b99c990ebb7263a7215940d3776503431d93e820564d5879d9355f3764cc42156646f7 else (if i < 800 then 0x74009111d001f2774007c84199c5ff3e671750f99a0e03a643b99b990ebb6e63a720e929f056e4a7b6dc927ac83a0019edb8006506dff860247b04cc81ec128607adfd885e936cdf7a4d887de8a30217494eb7dd2530616145487d851475f61207838b9f565b2e7d5270b9dcc21297baa7ca5ee8cf1f52ff else 0x7660ce21597a0b4765e8229d977c70563951bdd8e544b7638d52158a09d9762826d5d89eab8460019edc80065071ff8601561fc617587f0d9d61d7905520f375d483cb2752060c121f52ff707cd1edd1f10e1747bc975d1e9b0d747a68d1d1a49af74691265200251f700093edd0024d1740092b5d002445))) else (if i < 896 then (if i < 864 then 0x7019daa5c05c57f701701a5d05bf903401b6bdc006cd57001aff1c006606740183c1c004f073401259d500493c70012235c00488c74012189d00429670010a41d00426c7000c20dc002abf7000aa6dd002a94700032fdd0007a974001b5dc0006d174001b40499c5ff4a671751299a0e056615f35d9857a3 else 0x71317361c4c56f0551e1711d478592751d6cc1c42ae7734f7befd53dcb4c70f4df35c3d36f474f44d69c382f5670e0a901d380bbc70a3bbcdc2411b7708fcccdd23ed443441ccfdc1073377041ccc1c106c6874419a00d0c28a97030a285c0c28a074308761c0c2100542dc641d0b7188742dab01c0ac13f) else (if i < 928 then 0x36367559c8d9d0872367379c8d5ac07634dd40d8952c0722549c9c89524e762440c1c88f1d019ec133157b047655eaee41579969a75e65915d794e3855be4cf1d6f92ee75bd4340d6646f771991b15c66469a719870e1c65f7f0357231fdc5bd48d716c75d1c5615d671472d00d4c877371321d05c4c873a else (if i < 960 then 0x747c29b951ee627747b9899d1e519c7478b8b1d0f2f6f7428cebd207de13701f7849d07dd39741f74e1d050dbf74141f5dd022c137405d74dd00b8d37402dfec099c5ff366716a4d99c57e3665f260d99585036615f35c98577872615d35c980f40725fabe0d97a0b4725e817dc97a035725d60a1c9734b8 else 0x7401b62dd006cd67401983560049677401250dd00488e740109cdd0030597400a9c4499c5ff46671751599a161566684d92990ee672643aedd98ea487663a875291e7ec72479f09d91c42876470ff955c8c7f75722e99d5a606c54f7befdd3deee674f1e7b1232c7ef70cb1fa1d32c1f974cb07c951f0a6f)))) else (if i < 1152 then (if i < 1056 then (if i < 1024 then 0x5a6561411990ee676643a45d990e6676631961d98a210464a7c15d929eb7764a7a35d925c687648e3e1180067b76001895d8005fa75fef4e1d7f98f0597231fdd5c6dfb756f5599d561bc558f7befdd3dd13b74f4e299d38354544b9f565d2e7d2774b9f481d2e52e874a54501d28cb59748f3e656006daf else 0x4a0019edc80065075ff8775d7fe1b2557231fdd5c6dfb7569996dd4d80aa54f7befdd3dd13b74f1ff6dd33dfaa547c29bdd1f0a4b547b989dd1ee6037479468dd1e2e337467f369d19de7a4852f755c14bdce7452df7dd14b7d8743c2f55d0a101574143655d0507ad126717fd699c5a95a6715f96997c98) else (if i < 1088 then 0x75321c3dd4c32a8751e2ecd52a32c374a8ca25d2a019874a5f20d525e82d74979fe5d25bc187494c7b520091f770024479d008b2f74022959d00734f7401532dd00312b7400b055d19de5d126717fd199c5d456668585599a1364a5ba66dc96e971765b175dd96c5ad4a1420a9c8508067613a609d84e95e else (if i < 1120 then 0x6c1f7849b07dd316c1c9f4e00726fa7c1c9be5f0726197c19c2e9b0532077c14b061b00bebb7c02f788499c5ff4a67154d299340846643b99c990e3b7261f7215940d377650324dd938208564d5879d93557b764b2f2127b293f71e9c899d75707775d2e57956646f7759919bdd65d3a875852cdd54c8773 else 0x6e63a7ccf91e7ec6e479f09c91c3da39eca4fe47b04cc85ec128617ae0036de9c89a07a4db37de93621f7a28eb6dd005b2073ddd27dcf76a215c680c7d6ec3cdf55f7523ccb1fbdb32c7e86ccb071db2dcc2f80b71901f2dc6397cb7007df28ca80387cbaddb1f2dde847c2911f1f096b7079bff0f07de13))) else (if i < 1248 then (if i < 1184 then 0x75bedb59d6b6c4059991bddd6646cc7598889dd614b3759321dcdd4c874875318b1dd478bb3447cbaddd1f100f747bc62dd1e76c57479d7b1d1a256674680731610733f7441cce1d106d41743ef3fd60c28a97430a289d0b7269742dae65d050e6774142544199c5ff3a671750e99a10b3e643b99b990ebb else (if i < 1216 then 0x74cb1ed9d329d7f74ca5e5dc2dcc2f74a32a1dd23cec7481f784dd07de0b741f7829d07d749741f59c5c0727d37419c2edd05ba7b126717fd199c5d44666842d69857cd76615e8dd9833b35a5e82d1d97a08a765df26d68d9d56763674c9d8d7e5a5a254b01d89529c7624cf2917b293f75e6ec35d7903f4 else 0x700e4df1d0392a3740e4a89c02dd3d74089895d016fe5126717fd599c5a9566715f95997cc3566561ed2990ee676643a45d990e6676631a0dd98a23b4a479fb1d91e79e76479dd1d91a57a7646082917b293f71e9c899c74016c5571a0ddd5bb11e7557ddf153dcb7774f45179d3810fc48cb1fbdd32c7bd)) else (if i < 1280 then 0x740033a5d0006fa74941ac4599c5ff42671751499a161526684d939632827258c961d960ebe76583a51380bd947202f5c1d809eec76027b2107b293f71e13009c671c945171a0ddd5a4212753574d143dcb7774f16e49d33bc344c6421adc190864746409d5d19026e705032add0f0b0374283d0d303937d else (if i < 1312 then 0x764a7ac1d929e8676495a01180067b76001925d80061e75ff6e61d7fb75075d1324165c8c7f75722e99d5b1785750b33ed63defbf74f7bb99d3d310544b9f565d2e7d5174b9f529d2e765874b9c1c1d24303b742b9365d05e9195801b6bdd006dae7401afd5d004f2b5801259dd00496674012215d002ae3 else 0x8171a031f5bb0f37d5ab9adf42a88838b9f565b2e7d1f6cb930a1b29819984a5eea9f297b777ca541a1f247fea3c0247ddb00911e70022955b0073738001b611f006cab7c013c01c0031317402e090499c5ff5a6716a5699c57e5a65f261699585046643b99d990e9076643995d98c580766284e11929f05)))))) else (if i < 2016 then (if i < 1664 then (if i < 1504 then (if i < 1408 then (if i < 1376 then 0x741542bdd05322b74030f5dd00bde8066717fcf99c5533e64d020e990ee66e6438edb987dc83a4a7c15b929e626e4852c0e80067b6e0017cdb7f93083deca4fe47b04cc81ec112e07a97486de9c89a17a4db37de934cdf79e1086dd2e21617494eb7dd251c9f742e306d85a6ee16145487d8513adf60f648 else 0x5a367559d8d9d2c7635e51168952c076254a5917b293f75e9c535d79ba3475cff159d6fb1c075bdbd5166646f775991bc1d6640ab59321dcdd4c876c7532052dd47aa3774b7aacd11f2eb7747cb775d1f2d047479bfd9d1e6ae05841ccfdd10733e7441c95d60c28a97430a2a1d0c27c7742dddfdd072ce9) else (if i < 1440 then 0x81851521f61451d7d84828e15c680c7d6be405f51a7a67d0aa220e1f2eb76c7c40ce11f0a447c7baf01b1e75eb7c794945b1a204a7c680718f14bdd56c52f739c14b7d76c3f085600fbc267c3ef07df0ac066701439b4499c5ff46671751199a10b5a615f35d9857a27660cb69697a0b4765e8225d977bc2 else (if i < 1472 then 0x7452f735d14bdc67452dbfdd14b117703f0855d0ac06d741712b4199c5ff3a671750e99a10b3e5ba66db96e9716e5b1608f85082a6e142019b84e9343e0019edb8006506dff86ace7b293f91ec133217b04a185eb800db79031b81e37e05f78df577de2ee49b6b672a81ad2299f6b48827daca751b6169bb else 0x566716a5599c57e5665f30d599587b4a5ba66dd96e946765ba471d96a13a7659f729285082a76141f71d8507b876131711d84a7644a0019edd80064976001879d7fdbc375fedded17b293f71e40c6dc6b672a7185a6ed55c6837756be4add51a7ca750aa2cd53dcb7774f44aadd3806ca74902fcd214bdd5))) else (if i < 1568 then (if i < 1536 then 0x563951bdd8e53cc7637288158a09d9762824f1d8984a0460019edc8005f371fe4c2127b293f75e9c535d79ba3475d2cdbdd7068d95587f185d61fc037586b221c6169bb5520f375d483ca375202e21d435fa174a6807520091f774024475d0090447402293dd0085397001cdcdd004fd97400c554499c5ff else 0x52643b99d990e10766166014940d37765031a1d935dc0520019edd8005c875fdbb01461fc617587ef61d6188406002d8fdd00b5667402bdddd0097bb7401d08580000d774000359d0000cf740002cdd00008975c00890499c5ff4a67154d299340856615f35d985722765f1ac1597a0b4765e8029d971070) else (if i < 1600 then 0x740093edd0024d174009115d001f282a6717fd799c5d45e6683815990ee676643aedd98e9c8565034ddd940d0c764fa08156646f775991bc1d664080550fc91dd43f246750fc44171f52ff747d4899d1f4c377415d3ddd0106c75c00947dd00251e7400945dd000677740004dcb99c5ff626714a18990fc0 else (if i < 1632 then 0x70f4c77912a32c370a8caedc2a2bc8709046ddc05e4034801259dc00496670012219c002abf70001beca99c5ff5e671751799a0e056615f35d9857a37660ce2158f0b88763c2d91d8eec60560019edd80065075ff8601561fc617587f0d9d61d7905c7d4bfdd1f347b747c4385d1e9b0d74692a21700251f else 0x763c2ce5c8ec81855991bddd6646c5719870e1543f247750fc86dc43ccc858f7befdd3d37cd74e39d21d2411b7747e8e1d600496774012235d0043707400aafdd00257f126717fd299c5a94a65f2611990ee672643a41c98c580464d5879c9355c9724c366116646f771991b15c661c3848f7befdc3deee6)))) else (if i < 1824 then (if i < 1728 then (if i < 1696 then 0x266717fd699c5d45a6685856990ee676643aedd98ea485a5034ddd940d0c764fa26564c877375321db1d4c817d58f7befdd3deee674f7a3dd625e82d7497a0b1d25e753587b989dd1ee626747b987dd0a523374141fedd01996d7402e094899c5ff5a6716a52997c9856615f35d98577872603d0158f0b88 else 0x74f4e299d38361e5c01259dd00494374012465d00488e74010a78499c5ff4a6716a52997c9846615f35c98577872603d0118e546f72395085c8e11d8460019edc80062571fef4e11483cdd7120f2adc48124848f7befdc3dd13b70f4df35c38302f708fb87520049677001250dc00488d70010a5dc002a95) else (if i < 1760 then 0x75ff8775661fc617587f0d9d61d7c358f7befdd3dd13b74f6b685d3c80b474cf966561ee627747b980dd1ee5d97478b8d1d19de812a6717fd799c5a95e65f2615990ee676643a45d98c658564d5879d9355d0764c4e01580067b76001895d7fbd385587f185d61fc0b7586cd2173defbf74f744edd3dada1 else (if i < 1792 then 0x71991a69c65f7f0497231fdc5bd566715b4b79c42ae7744a8cb0dc2a329070a81e01c2480c34801b6bdc006cd670019b99c004f077000ad0d70049677401250dd00491974012235d00429874677a20999c5ff5a671751699a1615a5e82d1d97a08a765df3c168a09d9762826d5d89eb315a0019edd800650 else 0x4a615f35c9857a27260cc1528d9d56723674b1c8d796e457231fdc5bd48d7158575924c877371321db1c4c815270a3bbcd11f0a6f707c2655c1e4c864830a2a5c0c28a870309f21c0676a97014b10dc00bde9126717fd299c57e4a6561411990ee672643999c98a210464d5879c9355a5724bbce116646f7))) else (if i < 1920 then (if i < 1856 then 0x76628841d93a6507597dfc1d43a880126717fd199c5d4466684d9297a0b4725e8229c977cc54a254b01c89529c7224cfb926646f771991b31c662252457231fdc5b1d7471472d01c42ae77447c29bdc1eebc7707949f1c1a01f04841ccfdc1073387041b521c0ac13f701421fc499c5ff46671751199a136 else (if i < 1888 then 0x5c1f784dd07de12741f74e5d022c137405bc4c899c5ff566716a55997cee5a615f35d98577876603e5528d9d5672367421c8d5b0e557231fdd5bd48d7158575964c877375321d05d4c5d0a54f69cbdd3cf01570dfb619d28eef3748f240d60c28a97430a285d0c21e07419daa5d05b9a974680b417995850 else 0x750a2b757006daf7401b62dd006cd674019b9dd004edd5e254b01d89529c7624d061d51cb4074ce8bc1d2a08602a6717fd599c5d4566685857990ee676643aedd98ea485e479fb1d91e7c2764710a155c8c7f75722e99d5a606c54f69cbdd3da72e74f0e071732c7ef74cb1fa1d32c1f9743cbdbdd0a097f)) else (if i < 1952 then 0x7571b7edd5b1e4d754744bd6483cdd7520f2c9d481838750a2b7561f0a6f747c292dd1eeb9d747949f5c1a01f774793234a99c5ff5e6715f9799585056643b99d990e66766288415940d37765032f9d93a650560019edd8005fa75fe63c175c8c7f7571b7edd5bd566755b4edd5483cdd7520f201d47ee00 else (if i < 1984 then 0x5a254b01d895272762441f966646f775991b15d661c6a557231fdd5b1d7475472d01d42ae7754f69cbdd3cef3c74dfa1c1d23e7874841ccfdc1073377041b1c1c0ac13f7016fafc999c5ff5a671751699a1365a615f35d9857a37660cf7968e546f7639512dd8e359d5a0019edd80065075ff86c965c8c7f else 0x76643a45d98c6ae5a4a7c15d929eb7764972f5680067b76001895d7fbd6a597231fdd5c6dfb756f5599d561bc558f69cbdd3da70b74f3c059d37ed8d58b9f565d2e7d2774b94bc1d28cb59748f236570c28a97430a2a1d0c27cf7419daa5d017429226717fd599c5a95665f3b9697a0b4765e817dd97587d))))) else (if i < 2336 then (if i < 2176 then (if i < 2080 then (if i < 2048 then 0x74001c7dd339de174dfa1dca99c5ff56671751599a1615e5ba66dd96e971765b175d785082a76142019d84e9825e0019edd80065075ff877555c8c7f7571b7edd5a665b753602a953da72f74f69c2dd3c382374ce7769714bdd57452f739d14b7df743c2f55d0a0955266717fd699c5a95a65f3b96990ee6 else 0x74022cbdd00734f74013ebc899c5ff5a6715f9699585056615f35d98574d765fabe158f0b88763c2c3dd8ea4a855991bddd66469a7597dfc165c8c7f756f5235d56cdc8550fc91dd43f214750f1b81d42ae7774927d1d2006daf7001b355c0066e070013c1dc002b675c01259dd0049667401257dd002abf) else (if i < 2112 then 0x590fc91dd43f21c750f3685d433c07587cbaddd1f100f747bb1bdd1e76c574689901d2a2ca12a6717fd799c5535e64d0215990ee6766438edd987dc8565034ddd940c93764e082177b293f75e9c899d75707755991bddd66466f75974ea1d614b37550fc91dd43f1e9750e8a61d433c075c0247ddd00911e else (if i < 2144 then 0x45eca4fdc79bb0d71bedb5924c877371321d05c4c5cdf711e2ecd13dcb7770f44e15c380be6708fb52d20c28a97030a285c0c21d9702dc9a5c05bf91266717fd699c5d45a66842d69857cd76615e8dd9833b35a3c2e21d8f0b64763bb22d67b293f75e6ec35d706ec859991bddd6646cc7598889dd614b37 else 0x5a65f30d6990ee676643a45d98c6835a4d5879d9355d0764c4ead67b293f75e9c899d74b95e59991bddd6646a17597f77dd614b3758f72dddd3daccf74f45179d3811d658a8cb0dd2a329170a82165d297c83748f26ac499c5ff466716a51997cc34a615f35c98577872603dad28d9d5672367421c8d5aea))) else (if i < 2240 then (if i < 2208 then 0x74979fe9d25bcf17494c7b5d247ad5750f1ee4a99c5ff56671751599a1615e5e82d1d97a08a765df3c178952c076254a71d89341855eca4fdd7903f475adb10176646f775991b31d66225975852cdd53dcb7774f6b33dd3c5c6c74cf0541710733f7441cce1d106d49743ef3fdd0a0a27266717fd699c5a9 else 0x7546b39974c877375321d21d4c62ce751e2ecdd428a0b5c30a2a5d0c28a274308ac9d0b7269742aed44999c5ff5a6715f9699587b5a643b99d990e66766288ed6940d37765032f9d93a67b59eca4fdd7a722675d5c1dd65c6837756ec479d56af6f59321dcdd4c87167530e25dd478bb3750a282d625e82d) else (if i < 2272 then 0x76479e79d91a5a455eca4fdd7a722675d005b155c6837756ec479d55f77c5ccb1fbdd32c7bd74ca7619d2dcc2f74a32a1d707de13741f782dd07d74a741c9f4dd0670bb2a6717fd599c5d4566684d979857cd76615e8dd9833de5e367559d8d9d327635fa1157b293f75e6ec35d6fb6d65571a0ddd5afa05 else (if i < 2304 then 0x2e6717fd499c5d45266858589632827658c961d960ebe6202f651d80bd7076027bb147b293f75e13009d671c945171a0ddd5a4212753574d1819086b74642191d190275745032add0f0b03600e4df5d03937c740e4a8dd02dd3d74089894a99c5ff566716a55997cee5e643b99d990e9176631ab9791e7ec else 0x2a6717fd799c5a95e65f2615990ee676643a41d98c580565034ddd940ce1764f0f61580067b76001925d7fdb985520f375d483cd57520d6e173defbf74f7bb99d3de8f77490c0edd06079d5c01259dd0049667401257dd002ae374001c9570c28a97430a285d0c21da742dc9a5d0abb51750e8dc5d25bdca)))) else (if i < 2496 then (if i < 2400 then (if i < 2368 then 0x587c29bdd1f0a6e747c2639d069a437414b19dc00be13126717fd299c57e4a65614119857cd72615d35c97eaf8463951bdc8e53f67237b641180067b72001879c7fb750497231fdc5bd48d715b33bd1483cdd7120f2a9c481170710b33edc24a45d4801b6bdc006cd570019b7dc004f2b7000adb5d00b84f else 0x58f69cbdd3da72e74f3bcd562e7d5974b9f545d2e768a748f9eadd0ae4d97416fba5d016f3d7416e74dd00dc97741422a4999c5ff5a671751699a1365a643b99d990ebb7663a875693561e764d57cdd93315659991bddd6646f07599035965c8c7f75722e99d5bce9e58a8cb0dd2a32c274a8c789d290d77) else (if i < 2432 then 0x7e4a7b6e080067b7e001941f7fe1ab81eca4fdf7a72267dd2e215f6169bb80b9f565f2e7d527ca6066601f2eb77c7cb779f1f10337403896dd8e0c3e266717fd699c5a95a65f3b96990ee676643a41d98c5d55a4a7c15d929eb076495b39680067b76001925d7fdbee597231fdd5c8ba6756c5e15d42ccfb else (if i < 2464 then 0x466716a51997cc34a5e82d1c97a05f725d614928952c0722549c9c89105445eca4fdc79ba3471bec70126646f771991b15c661c63711ea8dd13dcb7770f44e11c380be0708fb5bd210733f7041ccddc106c6f702dddfdc05bf97746898fe399c5ff82671752099a10b82643b99f990ebb7e63a7ce0929f05 else 0x7441ccf9d10725e742dddfdd0675d776495aa9d2e52ef2a6717fd599c5d45666858579857cd76615e89d98332f5e367559d8d9d2c7635e64957b293f75e9c535d73fc565d321dcdd4c876c753205f553dcb7774f72a75d3c567674b7aacd70c28a97430a2a1d0c27cf7428b7add072ce97405d404499c5ff))) else (if i < 2592 then (if i < 2528 then 0x750aa2cd714bdd57452f735d14b706743f0855d0ac06d5e254b01d895272762441e1d6fb1c07557c980a99c5ff56671751599a1365e5e82d1d97a089765defb178952c076254a59d892ed855eca4fdd79ba3475bec70176646f775991bc1d6640d65571a0ddd5bb0447557c981d47aa3774a3a4bd710733f else (if i < 2560 then 0x5587f185d61fc2e7587434175c8c7f75722e99d5bce9e750b33edd24c2e15c01b6bdd006dae7401b339d004f2b7400ae44a99c5ff566716a55997cee5e5ba66dd96e946765a8591785082a76141f71d84c5e85e0019edd80064975ff6fb957b293f75e40c6dd6b672a7585a6ed55c6837756be4add51a7ca else 0x75e9c535d756a8859991bddd6646f0759902add47aa37590fc91dd43f246750fc4edd255587587cbaddd1f2ddd747c9fa1d0550af740389fd7995850765fabe1d8ea3d075fedd41d61d0d02a6717fd799c57e5e6561415990ee676643995d98a138564d5879d93559e764ba541580067b76001879d7fb750)) else (if i < 2624 then 0x76603a4968e546f76395069c8e0c145a0019edd80064975ff6f0d67b293f75e9c535d74b36f7585a6ed6483cdd7520f355d4835e358f72dddd3dca9d74f4363dd29a01d74902fcdd05e355763b0cb1d8e305c266717fd699c5d45a66842d69857cd76615e89d9832da5a3c2e21d8f0b5d763b9a7167b293f else (if i < 2656 then 0x74013f65d89c1a8266717fd699c57e5a6561ed697a0b4765e80d1d97340a5a282765d8a096076268c91680067b76001879d7fb77b59eca4fdd79ba3475c1a365661fc617587f0b9d61d0fb7585a6ed65c6837756ec111d56a979750d7e85d42a8b374927a64999c5ff5a6716a56997cc35a615f35d985777 else 0x1d8e9ee42a6717fd799c5535e64d02159857cd76615c89d97c6b0563c2e21d8f0ae4763a0181580067b760017cdd7f93085deca4fdd7a714d75d5aa21561fc617587f00dd61ac887585a6edd435fa15c0247ddd00911d74022ca1d007373)))))))
  (packed >>> (30*(i%32))) &&& 1073741823

def summaryHeader (i : ℕ) : ℕ :=
  let packed : ℕ := (if i < 128 then (if i < 64 then (if i < 32 then 0x50964012c802592d485608aaa10b402168042d0085a010b402168042d02858010b142022d3d75075fa8d1401a2803455063ac0bb54162a32a2c04857c78f00c1e0123c01877c191901932000 else 0x32d7201ae4cb501968732cdc65954032a8065532c78018f0031e1962332c14018280b048060950bc20178402f0805e150b72c16256aae3052c00a58054ad6a7f004fe009fc013f80a7ea34da) else (if i < 96 then 0x2f2665de803bd0077a0aeea05dd0cbad9974202e8215cf0cb919970a32de201bc40378856ec00dd801bb00376006ec00dd801bb00376006ec00dd801bb00376006ec00dd805bac0375996d2 else 0x100815ffc03ff807ff00ffe01ffc03ff807ff00ffe01ffc03ff807ff00ffe01ffc0bff007fe02ffa01ff403fe807fd00ffa01ff403fe807fd00ffa65f90cbe5857c632f5a01eb403d699794)) else (if i < 192 then (if i < 160 then 0x1138022700c4d8089b011360226c044d8089b011360226c044d8089b011360226ccc4119869010d2661400428008503306e060d8041b1981d0103a02074040e8081d0103a66010040200804 else 0x332ae065580caa81954032a6664e8cc9080921032406641c0483809070120e0241c0483809070120e164080481009020320202404048080901032006639ccc67008ce0119c662d4045a9989c) else (if i < 224 then 0xb3aa02754ccde009bc01378026f00cdd809bb01376026ec04dd809bb01376026ec0cdd199a1333100262004c4019872b2e4065c404b880971012e2025c404b880971012e2065c004b800970 else (if i < 256 then 0x14bc02978cd2280a450148a02914cd1600a2c01458068ac051580a2b0345466844050880a110142202844050880a110142216830ccf9809f3013e6027cc04f9809f3013e6027cccced009da else 0x53c80a79014f2069e0053c00a78014f0029e0053c00a78014f06697c052f80a5f014be06978052f00a5e))))
  (packed >>> (19*(i%32))) &&& 524287

def summaryScalar (c : ℕ) (a : Fin 3) : ℤ :=
  let packed : ℕ := 0x80282289080282088080282087e80281e87080281c86280080281280080281080080280e8008008028008007ff8008007fe8008007fc8008007fa8007ff7f88007ff7f78007fe7f68007fe7f48007fe7f28007fe7f08007fe7ee8007fc7e88007fc7e48007fc7e08007fc7dc8007fa7d68007fa7d08007f87c07ff7ef7b87fe7e47a67fe7e47a07fe7e479e7fe7e27907fe7e07827fe7e07807fc7c47287fc7c47207fc7c07047fc7c07007fa7a66b07f0700400
  (((packed >>> (12*(3*c+a.val))) &&& 4095 : ℕ) : ℤ)-2048

def localSummary (parent : ℕ) : List (Event (Fin 3)) :=
  let hdr := summaryHeader parent
  (List.range (hdr >>> 12)).map fun j =>
    let word := summaryWord ((hdr &&& 4095)+j)
    (word &&& 16777215,summaryScalar (word >>> 24))

def expandHalf (e : Event (Fin 3)) : Event (Fin 3 × Fin 9) :=
  (e.1,fun i => e.2 i.1 * (ClusterNumeric.digit e.1 i.2.val : ℤ) / 2)

def localVectorSummary (parent : ℕ) : List (Event (Fin 3 × Fin 9)) :=
  (localSummary parent).map expandHalf

end A146126Fast

namespace A146126Fast
open A146126Shapes A146126Cert A146126Hist SignedHistogram

def scalarSingles (C : List Shape) : List (Event (Fin 3)) :=
  C.flatMap fun s =>
    let h := extent s Prod.fst
    let k := extent s Prod.snd
    if staticB s then tags.filterMap fun t =>
      let v := origin 13 h k t.1 t.2
      if fastDynamic13 s v then some
        (fastCode13 s v,fun a => 2*polyWeight h k t.1 t.2 a) else none
    else []

def scalarPairs (C : List Shape) : List (Event (Fin 3)) :=
  C.flatMap fun s =>
    let h := extent s Prod.fst
    let k := extent s Prod.snd
    ((decorations s).filter fun ab => clean ab.1 && clean ab.2).flatMap fun ab =>
      if staticPair ab then tags.filterMap fun t =>
        let v := origin 13 h k t.1 t.2
        if fastDynamic13 ab.1 v && fastDynamic13 ab.2 v then
          some (fastCode13 ab.1 v+fastCode13 ab.2 v,fun a => -polyWeight h k t.1 t.2 a)
        else none
      else []

def scalarRaw (C : List Shape) := scalarSingles C ++ scalarPairs C

end A146126Fast

namespace A146126Fast
open SignedHistogram A146126Shapes
def insertEvent {ι : Type} (e : Event ι) : List (Event ι) → List (Event ι)
  | [] => [e]
  | h :: t =>
    if e.1 < h.1 then e :: h :: t
    else if e.1 = h.1 then (h.1, fun i => e.2 i + h.2 i) :: t
    else h :: insertEvent e t
def sortLocal {ι : Type} [Fintype ι] (xs : List (Event ι)) :=
  prune (xs.foldr insertEvent [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem eval_insert {ι : Type} (e : Event ι) (xs : List (Event ι)) (i : ι) (f : ℕ → ℤ) :
    eval (insertEvent e xs) i f = e.2 i * f e.1 + eval xs i f := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    by_cases ha : e.1 < h.1
    · simp [insertEvent,ha]
    · by_cases hb : e.1 = h.1
      · simp [insertEvent,hb,add_mul] <;> ring
      · simp only [insertEvent,if_neg ha,if_neg hb,eval_cons,ih]
        ring
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eval_sortLocal {ι : Type} [Fintype ι] (xs : List (Event ι)) (i : ι) (f : ℕ → ℤ) :
    eval (sortLocal xs) i f = eval xs i f := by
  rw [sortLocal,eval_prune]
  induction xs with
  | nil => rfl
  | cons h t ih => rw [List.foldr_cons,eval_insert,ih,eval_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eval_of_sortLocal_eq {ι : Type} [Fintype ι] {xs ys : List (Event ι)}
    (h : sortLocal xs = ys) (i : ι) (f : ℕ → ℤ) : eval xs i f = eval ys i f := by
  rw [← h,eval_sortLocal]
end A146126Fast
namespace A146126Fast
open A146126Shapes SignedHistogram

def scalarCheck (i : ℕ) : Bool :=
  decide (sortLocal (scalarRaw [catalogue.getD i []]) = localSummary i)

def scalarChunk (b : ℕ) : Bool :=
  (List.range (min 8 (274-8*b))).all (fun j => scalarCheck (8*b+j))

end A146126Fast
namespace A146126Fast
open A146126Shapes A146126Cert A146126Hist

private theorem product_swap_perm {α : Type*} (xs ys : List α) :
    ((xs.product ys).map Prod.swap).Perm (ys.product xs) := by
  induction xs with
  | nil => simp [List.product]
  | cons a xs ih =>
    simp only [List.product,List.flatMap_cons,List.map_append,List.map_map,List.map_cons,Function.comp_def,Prod.swap]
    have hh := ih.append_left (ys.map (fun b => (b,a)))
    exact hh.trans (List.map_append_flatMap_perm ys (fun b => (b,a)) (fun b => xs.map (fun a => (b,a))))

theorem swap_filter_perm {α : Type*} (xs : List (α × α))
    (hx : (xs.map Prod.swap).Perm xs) (p : α × α → Bool)
    (hp : ∀ ab, p ab.swap = p ab) :
    ((xs.filter p).map Prod.swap).Perm (xs.filter p) := by
  have he : (xs.map Prod.swap).filter p = (xs.filter p).map Prod.swap := by
    rw [List.filter_map]
    simp only [Function.comp_def,hp]
  rw [←he]
  exact hx.filter p

theorem decorations_swap_perm (s : Shape) :
    ((decorations s).map Prod.swap).Perm (decorations s) := by
  rw [decorations_eq]
  apply swap_filter_perm _ (product_swap_perm _ _)
  intro ab
  apply decide_eq_decide.mpr
  change (ab.2.length+ab.1.length ≤ 5 ∧ ∀ p ∈ s, p ∈ ab.2 ∨ p ∈ ab.1) ↔ _
  constructor
  · rintro ⟨hl,hc⟩
    exact ⟨by omega,fun p hp => (hc p hp).elim Or.inr Or.inl⟩
  · rintro ⟨hl,hc⟩
    exact ⟨by omega,fun p hp => (hc p hp).elim Or.inr Or.inl⟩

theorem clean_decorations_swap_perm (s : Shape) :
    (((decorations s).filter fun ab => clean ab.1 && clean ab.2).map Prod.swap).Perm
      ((decorations s).filter fun ab => clean ab.1 && clean ab.2) := by
  apply swap_filter_perm _ (decorations_swap_perm s)
  intro ab
  exact Bool.and_comm _ _

theorem sum_swap {α : Type*} (xs : List (α × α))
    (hx : (xs.map Prod.swap).Perm xs) (f : α × α → ℤ) :
    (xs.map (fun ab => f ab.swap)).sum = (xs.map f).sum := by
  simpa only [List.map_map,Function.comp_def] using (hx.map f).sum_eq

theorem two_sum_swap {α : Type*} (xs : List (α × α))
    (hx : (xs.map Prod.swap).Perm xs) (f : α × α → ℤ) :
    2*(xs.map f).sum = (xs.map (fun ab => f ab + f ab.swap)).sum := by
  rw [List.sum_map_add,sum_swap xs hx f]
  ring

end A146126Fast

namespace A146126Fast
open A146126Shapes A146126Cert A146126Hist

theorem near_swap (x y : P) : near x y ↔ near y x := by
  have ht : offsets.all (fun d => decide (-d ∈ offsets)) = true := by decide +kernel
  have hneg (d : P) (hd : d ∈ offsets) : -d ∈ offsets :=
    of_decide_eq_true (List.all_eq_true.mp ht d hd)
  change (y-x ∈ offsets) ↔ (x-y ∈ offsets)
  constructor
  · intro h
    simpa only [neg_sub] using hneg (y-x) h
  · intro h
    simpa only [neg_sub] using hneg (x-y) h

theorem confB_swap (s t : Shape) : confB s t = confB t s := by
  apply Bool.eq_iff_iff.mpr
  simp only [confB,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨x,hx,y,hy,hh⟩
    exact ⟨y,hy,x,hx,(near_swap x y).mp hh⟩
  · rintro ⟨y,hy,x,hx,hh⟩
    exact ⟨x,hx,y,hy,(near_swap y x).mp hh⟩

theorem staticPair_swap (ab : Shape × Shape) : staticPair ab.swap = staticPair ab := by
  simp only [staticPair,Prod.fst_swap,Prod.snd_swap,confB_swap ab.2 ab.1]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true]
  tauto

theorem fastCode13_add_digit {ab : Shape × Shape} {v : P}
    (ha : fits 13 (shift ab.1 v) = true) (hb : fits 13 (shift ab.2 v) = true)
    (hlen : ab.1.length + ab.2.length ≤ 5) (i : Fin 9) :
    ClusterNumeric.digit (fastCode13 ab.1 v+fastCode13 ab.2 v) i.val =
      ClusterNumeric.digit (fastCode13 ab.1 v) i.val + ClusterNumeric.digit (fastCode13 ab.2 v) i.val := by
  have pa (k : Fin 9) : profile 13 (shift ab.1 v) k ≤ ab.1.length := by
    simpa only [shift,List.length_map] using profile_le_length (shift ab.1 v) k
  have pb (k : Fin 9) : profile 13 (shift ab.2 v) k ≤ ab.2.length := by
    simpa only [shift,List.length_map] using profile_le_length (shift ab.2 v) k
  have hla (k : Fin 9) : profile 13 (shift ab.1 v) k ≤ 5 := by have := pa k; omega
  have hlb (k : Fin 9) : profile 13 (shift ab.2 v) k ≤ 5 := by have := pb k; omega
  have hls (k : Fin 9) : profile 13 (shift ab.1 v) k + profile 13 (shift ab.2 v) k ≤ 5 := by
    have := pa k; have := pb k; omega
  rw [fastCode13_eq ha,fastCode13_eq hb,←code_add,
    code_digit _ hls i,code_digit _ hla i,code_digit _ hlb i]

end A146126Fast
namespace A146126Fast
open A146126Shapes A146126Cert A146126Hist SignedHistogram

private theorem sum_twice {α : Type*} (xs : List α) (f g : α → ℤ)
    (h : ∀ x ∈ xs, 2*f x=g x) : 2*(xs.map f).sum=(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons]
    rw [←hx,←ht]
    ring

theorem scalarSingles_sound (C : List Shape) (a : Fin 3) (i : Fin 9) (f : ℕ → ℤ) :
    2*eval (fastPolySingles C) (a,i) f =
      eval (scalarSingles C) a (fun key => (ClusterNumeric.digit key i.val : ℤ)*f key) := by
  simp only [fastPolySingles,scalarSingles,eval_flatMap]
  apply sum_twice
  intro s _
  try dsimp only
  by_cases hs : staticB s = true
  · simp only [hs,if_true,eval_filterMap]
    apply sum_twice
    intro t _
    try dsimp only
    cases hd : fastDynamic13 s (origin 13 (extent s Prod.fst) (extent s Prod.snd) t.1 t.2) <;>
      simp only [hd,Bool.false_eq_true,if_false,if_true,polyScale,fastSingle13] <;> ring
  · simp [hs]

theorem scalarPairs_sound (C : List Shape) (hC : ∀ s ∈ C, shapeBox s)
    (a : Fin 3) (i : Fin 9) (f : ℕ → ℤ) :
    2*eval (fastPolyPairs C) (a,i) f =
      eval (scalarPairs C) a (fun key => (ClusterNumeric.digit key i.val : ℤ)*f key) := by
  simp only [fastPolyPairs,scalarPairs,eval_flatMap]
  apply sum_twice
  intro s hs
  try dsimp only
  rw [two_sum_swap _ (clean_decorations_swap_perm s)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ab hab
  have hbox := hC s hs
  have hdec := (mem_decorations s ab).mp (List.mem_filter.mp hab).1
  have ha : bounded (extent s Prod.fst) (extent s Prod.snd) ab.1 := by
    intro p hp
    exact hbox.2.2.1 p (hdec.1.subset hp)
  have hb : bounded (extent s Prod.fst) (extent s Prod.snd) ab.2 := by
    intro p hp
    exact hbox.2.2.1 p (hdec.2.1.subset hp)
  try dsimp only
  rw [staticPair_swap]
  by_cases hst : staticPair ab = true
  · simp only [hst,if_true,eval_filterMap]
    rw [←List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    obtain ⟨hr,hc⟩ := tags_bound ht
    have hfitA := fits_class hbox.1 hbox.2.1 hr hc ha
    have hfitB := fits_class hbox.1 hbox.2.1 hr hc hb
    have hdigit := fastCode13_add_digit hfitA hfitB hdec.2.2.1 i
    try dsimp only
    simp only [Prod.fst_swap,Prod.snd_swap]
    simp only [Bool.and_comm (fastDynamic13 ab.2 _) (fastDynamic13 ab.1 _)]
    cases hd : (fastDynamic13 ab.1 (origin 13 (extent s Prod.fst) (extent s Prod.snd) t.1 t.2) &&
      fastDynamic13 ab.2 (origin 13 (extent s Prod.fst) (extent s Prod.snd) t.1 t.2)) <;>
      simp only [hd,Bool.false_eq_true,if_false,if_true,polyScale,fastPair13,Prod.fst_swap,Prod.snd_swap]
    · ring
    · rw [Nat.add_comm (fastCode13 ab.2 _) (fastCode13 ab.1 _),hdigit]
      push_cast
      ring
  · simp [hst]

theorem scalarRaw_sound (C : List Shape) (hC : ∀ s ∈ C, shapeBox s)
    (a : Fin 3) (i : Fin 9) (f : ℕ → ℤ) :
    2*eval (fastPolyRaw C) (a,i) f =
      eval (scalarRaw C) a (fun key => (ClusterNumeric.digit key i.val : ℤ)*f key) := by
  rw [fastPolyRaw,scalarRaw,eval_append,eval_append,mul_add,
    scalarSingles_sound,scalarPairs_sound C hC]

end A146126Fast
namespace A146126Global
def expandTwice (e : SignedHistogram.Event (Fin 3)) : SignedHistogram.Event (Fin 3 × Fin 9) :=
  (e.1, fun i => e.2 i.1 * (ClusterNumeric.digit e.1 i.2.val : ℤ))
end A146126Global

namespace A146126Global
open A146126Fast SignedHistogram
def groupSlot (i : ℕ) : ℕ := (((if i<1344 then (if i<672 then (if i<320 then (if i<160 then (if i<64 then (if i<32 then 0x2a507307260b2a407107000906f00806e00706d60a2a306c06b06a0692a2068006067005004003066065064002001000 else 0x18300a6242c82c70c92ee0c82ed0c71251241230340c60336232c62c50c50c40c303260e2a807660d2a707507460c2a6) else (if i<96 then 0xcd12b2ef0cc12a0cb03763c31e31d12912812703618600b4ff3492420ca1260353481851849077ff6554fe347346345 else (if i<128 then 0x3242f62cc1320d36262f52cb0d26252ca2c963f3232f42f31310d113063e32212e0cf0ce32112d03863d32031f12c2f0 else 0x390795e152c42e07834d1893d818842d9f39218046f107790850080066f65634c34b6a034a2433d718700c66e640627))) else (if i<224 then (if i<192 then 0x6ee6bb24618b00f6ba3da6ed6a267135335265750135118a24500e1340d403a6706b96ec6a135034f3d934e24400d133 else 0x2488056f235677a07a90b8036f06bd6a46726595033dc3551360d690a8026585020d59098016ef6bc6a33db13535403b) else (if i<256 then 0x92480735a9f507d35924d50524c77b6f380692307c3dd35818d35724b24a2a907b24942f18c010a5f5e281d9f4922504 else (if i<288 then 0x1108060f2aaa605e353081e43007f9f792580877e6f55073e035b24f1919f650677d3df52f24e19007e77c6f43de18f else 0x856102ab084a638215e8533434252193083013820532433a625e70821925e625101281f432a614315315e50815e4250)))) else (if i<480 then (if i<384 then (if i<352 then 0xa119719540d955d4560d893a70a55c4550d73b01e51e492068752b3af1e303c6132af0896122ae0880876112ad2ac086 else 0x1ef0431ee0421ed04175c3b21ec8e74db1eb1ea1e91e86883b10da9a17c64da1e704095675b1e603f03e03d6282ce2cd) else (if i<416 then 0x1395894861383b41f84051f74859537231376893b34041f60448eb4e01f58ea4df1f41f38e94de4dd1f21f18e84dc1f0 else (if i<448 then 0xa2c35e5b935d98885035c9577ad2534b29557421940160150146292d02cf0dda1255f2f855e4580dc2f793b70b4570db else 0x4b519d9a25608cf4b445d45c19c0e319b45a0e119a93c7c774370c35f9bc1998ce4b31970e00df1960de19590c50865a))) else (if i<576 then (if i<512 then 0x4e11fa0488827607e41f90470460458d275f4b94603b819f0e675e45f3b70e58d14b84b719e75d3b63b545e0e48d04b6 else (if i<544 then 0x8b68514881a03630193620184873610179585092587ae7243609da5ba9028b525613c13b25525468a3b90e79a340613a else 0x1a30ea9a57c970e5630e98b84899058537453673661a29a47c870d5620e88b77449048523653641a19bd989561259903)) else (if i<608 then 0x9db5bb58d88348b58c25c13f25b13d25a7613ba1ff7e54078ec4e21fe1fd1fc1fb9a69068b98547ca74670f56448a368 else (if i<640 then 0x499c098c8867b172756748e36d25f1419bf56688572648d14098b7b036c36b25e9be56588472548c7af98a36a36925d else 0x2049de7e85c059040b2621437e758f40a9dd5bf1425be2617e640940858e9dc5bd5bc2608ed4e320320204b20104a200))))) else (if i<992 then (if i<832 then (if i<736 then (if i<704 then 0x14683798749059214574179472848f59114440d20b20a6eb6d240c42c20904c8f04e72088ef4e62072068ee4e54e4205 else 0x1492fa0ed8384924915941482f94615690ec56879572959314740f20e3bc20d7937100eb6d340e3bb20c04d641326325) else (if i<768 then 0x41259646321014b0ef71193d4620ee32949383972a59579614a6d668d4113be68c3bd68b6d54106d420f04e642328327 else (if i<800 then 0x97483b59856c4954652fd14e0f1973464a1456b56aa1314d64332a97259783a49493f79872b7124133c021193e3bf797 else 0x36e9597b22633e14ba8697477cb1a401c01b01a67364562c32c3002d414f0f362b2ff2d30f262a2d22d164432b2fea15))) else (if i<896 then (if i<864 then 0x89f43768e2d590089e436a1689d4354fd9f8926809a456f653489c08c08b08a90d50a67465b370a2d5c136f6a598d855 else 0x43953730208f30153608e3e353508d9407487133719c11a97cc3e28d34bb1a70f60f51a60f41a58a06904382d768f2d6) else (if i<928 then 0x1ab4670f71aa94386d6f965e43c2da0929422d965d86c6f843b0919412d883665c77486b6f743a090a2e5e997553886a else (if i<960 then 0x97795c7cf53b50f3e730597630495b50e50d7ce3e63e553a30395a50c50b7cd9ba3e45399a756d8d44bc46a4691ac0f9 else 0x527757fe7e921205105004f8d77644c146d3c41af0fc76346c3c30fb8d64c04bf1ae7623c23c146b0fa8d54be4bd1ad)))) else (if i<1152 then (if i<1056 then (if i<1024 then 0x7652140550540536756be3e86a637437386e4c285698e3725c27d07491b07fd7b326401f01e01d6d74141508874e8213 else 0x67637737665f51086f4c385798f3755c3a2f7d174a1b17b495d2650220210206d84151513c50fd8884e92150569a87ea) else (if i<1088 then 0x4c421737805aa309a96d96c088987095f7ec7d37b576774b95e7667eb7d22662161b20590250580240570236bf3e96a7 else (if i<1120 then 0x6936776615124173eb3c73791530ff90f6926605113c60fe90e6916da6c16a84163ea152a319aa99088a8718585c44ea else 0x96092751326b80a7b672c6fa37aa469df5c559953c26a79977f8ba8a12691560951552680941542670939106db6c26a9))) else (if i<1248 then (if i<1184 then 0x2837c02737b026a1983f82580d67a62fa1862e83e67980c824a1762d83d67889b80b73c901823a64a475ea83c8229f9 else (if i<1216 then 0xa3391279b32e6ab9295ec7812b1097a3291179a32d6aa9285eb7802b0096a1a9c299156e26c8bb8a285949643d1b337d else 0x85b74d3813808a443f1b59ab69471456f2db1008bc49774c85a37f37e8a343e1b4a3492a91379c7826ac5ed32f2b2098)) else (if i<1280 then 0x26d7ed41821c8f14eb21b21a2192189ad8be8a585c74e7166965714994403822dd1b61029ac7156955702dc1018bd498 else (if i<1312 then 0x9b09a0997d43ec1bb74f7173848d84c59d59c31b91041031b81b779d7b777672d3832718bf9e05c626f15915826e157 else 0x72e3852769615148c09e15c727415c15b27315a2727ee4192217683c88f24ec22021f21e21d7836fb80e92b8a653da48)))))) else (if i<2016 then (if i<1664 then (if i<1504 then (if i<1408 then (if i<1376 then 0x9f7d57846fc3ed1c092c80f7507183869fa9448d98a74c653e46f1bfa499c41be10709e1061bd09d1051bc09c79e7b8 else 0x9e29c58f38da8c18a85c84ed4c759c53f47027a2251c42792241c315f10a0a122315e1092781c20a022215d1082771c1) else (if i<1440 then 0x8107f07d77b97a078676a75172f7196fd51641b3ef3ca38727b2261c59fb9629457695153c97ef7d679f78541a3eea4a else (if i<1472 then 0x2b3a65a4ba359e39785ee5c95a054388b87284082649a44159f54230827e1620a459e3071610a359d0a29fc96394692d else 0x4420a5a68a4e9ff6de6c56486165f13322b56dd647331a4d9fe6c4a675f06152b46dc646330a4ca0c9fd6c3a665ef614))) else (if i<1568 then (if i<1536 then 0x38b8748126ff38a2808284430a69c6947a1b5726302de88c73084149b1637ba99267b66238987381173d6fe38827f827 else 0x8438298137bc73270067d66463257449d44438c2e02811650a7a1c9c79486315732df88d84273149c1649937bb67c663) else (if i<1600 then 0x38e02a57538d02988f49e9e45ca5a45a32841682835a11662828f44ee22a22905d22805c22705ba1d9c899494988e875 else (if i<1632 then 0x3095450a95175440a88db4c84739ae5774721c910d1c810b1c7844a4f5f26098c285d49f1c69d69c999557628538f02b else 0x5cb5a85a728816b2875a51692868f54ef22e22d06022c05f22b05e8a982a446a69a1e876445979547a365f354630a0aa)))) else (if i<1824 then (if i<1728 then (if i<1696 then 0x54a47630d1cd1100ad47530c10f0ac4740ab8c385e8454a11caa509ca9965f457828939202e39102d39002c8904a09e5 else 0x28b1cf0af0305a947822f30e16c11139306154c28a1ce0ae02f97a8dc8aa87782b54b4c9477447a6aa37a1f9af5f5579) else (if i<1760 then 0x57a54f4f04ca4a247b44828d2321d15ab54e47a39531028c2311d016e1130b00630315aa47930f23016d11239406254d else (if i<1792 then 0x92e51828e7873f0a6c5f75506172b60b1a6ba51a38a209e69cb9b099797b8f68dd8c48ab89187885f84682c5f65cc5ac else 0x3f2a6d5f85516182b70b27f16df41d7a141c97c5ad6493333119e7964a395ce9145197d86c66ad3f116fa525cda0da00))) else (if i<1920 then (if i<1856 then 0x3132b82901710b397d7f27a26e064a5ae41e334312a3a9e89659155d051b7d96c76ae3f3170a53a0192f5cf51a28f788 else (if i<1888 then 0x2358f74f24f1234233a6ea54a3ba029e997e9669309167f37da7a37896e16c86af64b6195f95d15af55251c41f3f4335 else 0x3962949ec7f65d65b24232931747f55b14221739eb5d55d42927f44214205b01729ea5d35d22918f94f42378f84f3236)) else (if i<1952 then 0x8947bf77973557c4a539a2961778937787344a41769cd57b9d89997be3993982958927777334a31759cc7bd9d7998397 else (if i<1984 then 0x11486175339e39d1d38c54a69b171a57d75286039c39b1d2a576e45fc3386e3337a565fb6e2336a5ea555fa9d99ce99a else 0xb67a533a6b1a3d9325fe0b57a4339a2a6b0970a3c9315fd0b49b38c786275471c57f4a839f1d41158c64a79b271b57e))))) else (if i<2336 then (if i<2176 then (if i<2080 then (if i<2048 then 0x47c8de4cc4cb1d5a71a2384981668064e84864da2267f815a7084764ca2167ea2b814a0ea78a6fa3e9337a66b25ff33b else 0x3f896851f3f751e5543147db3f69679bb51d3f55538e076d4cf47e3ce1d711776c47d3cd8df4ce1164cd1d676b3cc3cb) else (if i<2112 then 0x2bb0b994b2e287a6ca666702a0444a2ba0b894a2e18796c9665701a034492b90b79809697dd5555203f931697f3157dc else (if i<2144 then 0x44e2e62be6986342e59188ad78b82e44d61b2bd6976332e49178ac78a73e82d44c61a2bca0594c87b7036cb66744b2e3 else 0x9ee5da5d92987f74254245b31789ed5d85d72978fc4f823c8fb4f723b23a8fa4f64f52392389198ae82f78c69963561c))) else (if i<2240 then (if i<2208 then 0x7c13a33a2a5960129b8956e57364a933c17b9cf5807c099b3a13a0a5860029a9ef7f95db5b542729917a7f85b4426179 else 0xa3fa0f9348173a51d8a726030baa5a9d199d8977c27386e76025824ab3a433e29c17d8967376e64aa33d17c9d058199c) else (if i<2272 then 0x71e5841198647566b46823a8a409358183a71d9a736040bb8c87a784a4ac64f33f9b471da245831187558636b36813a6 else (if i<2304 then 0xbda74a41a269b69368ca86584c8197a975771f6b56836516055854ae3a93411da11a0bc8c984b7a86504ad340a259b5 else 0x94d3cf98147f6363172e78e17de87c4d16cc3fb96a91a66852211b8af4d078d73f7043fa1dba0652183055644f61d2bf)))) else (if i<2496 then (if i<2400 then (if i<2368 then 0x4803d13182e88e287d7df6cd4d33fd96b91b66952411c8b078e7054d23fc1dca0752383155745061e2c00be76e69a3d0 else 0x91c8e38b187e8327e078f7707066ce69c66a63861f5585254d44814513fe3d23192e92c11dd11d0bf98294e76f69b637) else (if i<2432 then 0x17e11ea5b8b25dc4d5a10a0993781a7907407075263ff3aa29e1dfa7583360655945229d1de6202c20c0a0898396c94f else (if i<2464 then 0x5b65864af48265263934231a2ea17f11f9f096d8e47e17c3758a4299e87f8665dd4d623d91d6cf6b668466b5274003ab else 0x83460755a45329f1e06212c30c19b78fd8987fa7716e869d4fa4293d49d29508cb7aa7397204f94283d323ea2798484d))) else (if i<2592 then (if i<2528 then 0x8808677e27c47596d06b768566c5df5294d84023ad23f180120a5ca0a9388b381b7917085de5284d74013ac2a01e1a76 else (if i<2560 then 0x8fe8cc89984e7fb7ab77273a7216e969e65363a5b75874fb4b048342a3d534331b2eb240181121a439f199f96e91e8e5 else 0x63b6226085e05b858855b52a4fc4d94b148445442b4033d63ae34431c2ec2c42a12411e21821220c2a289d39b8985951)) else (if i<2624 then 0x98696f95293991f8ff8e68cd8b489a88186884f83581c7fc7e37c57ac79277375a73b7227096ea6d16b869f68666d654 else (if i<2656 then 0xf84661a82fc0f02fb14c58b13e58a25745b0e245919852e18e52d2472f20d02f112fa77a5da44a29a0b9f29d49b99a0 else 0x5491cc30b10e5481cb5a616a47110c5a216754127d30616054027c59b27546e1ba59a270468)))))))) >>> (12*(i%32))) &&& 4095
def groupHeader (i : ℕ) : ℕ := (((if i<672 then (if i<320 then (if i<160 then (if i<64 then (if i<32 then 0x2054040a41813030230204408080100f0101d0603408060080b810160202a04050080982011020200403c08070100d04016040280804810080200e040180802810040200604008080081000 else 0x20980412c082501049020900411c082301045020880410c08210104102080040fc081f0203c04074040e4081c010370206c040d4081a0103302064040c408180102f0205c040b408160102b) else (if i<96 then 0x20e80c1c418370106d040d6081a4083401067020cc04194103182061020c00417c082f0105d020b80416c082d01059020b00415c082b01055020a80414c082901051020a00413c08270104d else (if i<128 then 0x214204280084f8109e0213a04270084d8109a0213204260084b810960212a04250084981092021220424010470408a02112042200843810860210a042100841810820e0f60c1e0083b82075 else 0x61b80436c086d0c0ce0a1920831c2861020c00417c082f0085d820b90816a042d00859810b202162042c00857810ae0215a042b00855810aa02152042a00853810a60214a042900851810a2))) else (if i<224 then (if i<192 then 0x222c284301085021080620a044102080030fd021f8043ec087d010f9021f0043dc087b010f5021e8043cc0879010f1021e0043bc0877010ed021d8083a80874820e7021cc083900871840df else 0x229c0453408a60114b062900c51408a20214204280044fc189e07135042660c4c010970112d02258084a80894821270224c04494089201123022440448408900111f0223c08470188c82117) else (if i<256 then 0x22e0085b808b68116c042d4045a408b401167022cc0459408b201163022c40458408b00115f022bc0457408ae0115b022b40456408ac01157022ac0455408aa01153022a40454408a80114f else (if i<288 then 0x23360466808cc811980232e0465808ca81194023260464808c8811900231e0c63018c4811880430c0861008c183180042fc045f408be0117b022f4085e008bb82175022e8045cc08b901171 else 0x237c046f408de011bb02374046e408dc011b70236c046d408da011b302364046c408d8011af0435a086ac10d4811a80234e0469808d2811a4023460468808d0811a00233e0467808ce8119c)))) else (if i<480 then (if i<384 then (if i<352 then 0x23d6087a410f3821e5023c80478c08f1011e1023c00477c08ef021dc063b20c75808ea811d4023a60474808e8841cd023980472c10e4821c70238c0471408e2011c3023840470408e0011bf else 0x844214870110d01219024300485c090b01215044260484819078220d04416088240904012070240c0481411018120204400087f808fe811fc023f6047e808fc811f8023ee047d838f7831ec) else (if i<416 then 0x24c00c974112d83258024ae04958092a82253024a40894011270124d024980492c09250c23e0a472088dc21198123202462088bc09170122d02458048ac091501229024500489c091301225 else (if i<448 then 0x652a08a4c0949022900451c04a3409460128b0251404a240944032850450604a08094081280024fe289d411398426f064d8049ac093501269024d00499c093301265024c80498c093101261 else 0x258604b080960812c00257e04af8095e812bc0257604ae8095c812b80256e04ad8095a812b40256604ac80958812b00255e04ab80956812ac025560caa01952812a40454408a80094f87298))) else (if i<576 then (if i<512 then 0x45cc04b940972012e3045c208b7c096f012dd045b604b68096c812d8025ae04b58096a812d4025a604b480968812d00259e04b380966812cc0259604b280964812c80258e04b180962812c4 else (if i<544 then 0x464a04c9019908731a0662e08c541189813120262204c4011870230c046141cc0c1180822ff065f808be8097c812f8025ee04bd8097a812f4025e604bc80978812f0025de10bac1174812e8 else 0x26a404d4409a80134f0269c04d3409a60134b046920cd1811a2013430268404d0409a00133f0267c04cf4099e0133b0267404ce4099c013370266c04cd4099a01333026641ccac199401327)) else (if i<608 then 0x66f804dec09bd01379026f004ddc09bb01375066e404dc409b80236e046d808da809b481368026ce04d9821b102360026be04d7809ae8135c026b604d6809ac81358046ac04d5409aa01353 else (if i<640 then 0x275a04eb009d5813aa0275204ea011d3033a30674004e7c09cf0139d027381ce5411c9813920272204e4009c78138e0271a04e3009c58138a0271204e2009c3813860270a08e0c11c08237f else 0x27c408f8009ef813de027ba04f7009ed813da027b204f6039e8833ce0279a08f2c11e4823c70278c04f1409e2013c30278404f0409e0073b90476e08ed409da023b20276204ec009d7813ae))))) else (if i<992 then (if i<832 then (if i<736 then (if i<704 then 0x4806050080a0081400027fe04ff809fe813fc027f604fe809fc813f8027ee04fd809fa813f4027e604fc809f8813f0027de04fb809f6813ec027d604fa809f4813e8027ce04f9809f2823e3 else 0x485c090b01a14824270284c050940a1201423048420d0780a0e8141c02836090640a0c014170282c050540a0a0141302824050440a080140f0281c050340a060140b0281409020120301405) else (if i<768 then 0x29180522c0a4501489029100521c0a430348304902151f02a3b83474068e2091bc12368346a028d2051a00a3381466028ca05190722b064500489c19120521f0243c04874090e0121b06430 else (if i<800 then 0x14980092f8125e014bb02974052e40a5c024b60296a052d00a59814b202962052c00a57814ae049581529c32508249f0293c052740a4e0149b0c92a0924c0a4901491029200523c0a470148d else 0x4a0a0940c0a810150102a00053fc127e814fc049f4053e40a7c014f7029ec393a03271024e0069ba053700a6d824d9049ae053580a6a824d3029a4053440a68014cf0299c053340a66024ca))) else (if i<896 then (if i<864 then 0x2a64094c00a978252d04a56054a80a948152802a4e054980a928152402a46054880a908152002a3e054780a8e8251b02a340d45c128a8251304a22054400a878150e02a1a114240a8401507 else 0xcae2195ac1ab40256602aca0559012b10256002abe155682aaa8255306aa00d53412a58354802a8e055180aa28154402a86055080aa08353e02a7a094ec0a9d0253804a6c054d40a9a01533) else (if i<928 then 0x2bd6057a81af3815e608bc40578412ef815de14ba80d74412e7815ce04b98097280ae4825c702b8c097100ae1825c104b7e256d832d8065aa06b4e056980ad2815a42eb1a1961c32c08a577 else (if i<960 then 0x2c7a058f00b1d8263906c6c0d8cc0b190163102c60058bc1b160262a02c52058a00b13816262ec1e198242b02055ff02bfc0d7ec0afd025f802bee097d412f9825f102be0057bc12f6815ec else 0x6ce8099c80b388167002cde059b81b358266904cce0999413318366002cbe059780b2e8165c02cb6059681b2b8265506ca4059440b280164f02c9c099300b25846470ac84099000b1f8163e)))) else (if i<1152 then (if i<1056 then (if i<1024 then 0x3edac35b243361826c106d7c09af01b5c836b604d680dac41357896a60cd4019a681b4b8169602d2a05a502b478668904d0e05a180b428168402d0609a041b3f0367b02cf4059e40b3c01677 else 0x2ed205da00bb38176606ec60dd800baf8275d04eb605d68fb9d897320ce5815c9c33908271f06e380dc641b8b0271404e240dc3c13868270b04e1205c202382027020adfa09bec1b7c036f5) else (if i<1088 then 0x2f5005e9c0bd3017a502f4805e8c63cb8579204f2011e300bc58178a04f1005e1c0bc30178502f0805e0c0bc10178102f0005dfc0bbf0777706ee805dcc13b88276f04eda05db00bb58176a else (if i<1120 then 0x2fb605f680bec817d802fae05f580bea817d402fa605f480be8817d002f9e29f1413e1847bf06f7805eec0bdd017b902f7005edc0bdb017b502f6805ecc0bd9017b102f6011eb013d5017a9 else 0x3026060483c05838080500c060141401828010300005ffc0bff017fd02ff805fec33fa827f302fe405fc40bf8017ef02fdc05fb40bf6017eb02fd405fa40bf4017e702fcc1df7c13ee817dc))) else (if i<1248 then (if i<1184 then 0x50940a120541f0283c05074060e40c1c018370306c0a0d00c198183203062060c00c178182e0305a060b0141507823050420a07c140e8181c03036060680c0c818180302e060580c0a81814 else (if i<1216 then 0x311a0a22c3c4203881031000a1f8143e0287a030f2061e00c3b81876030ea061d00c3983870070da061b0143502868030ce2a1741c2d01859050ae0a154142981852050a00613c0c270284c else 0x519c0a3301465018c9031900a3180c62818c4031860e3000c5f848bb031740a2e00c5b8e8a90d1460a2841c4f0189d031380a268144c018970312c0a2500c498189203122062400c478188e)) else (if i<1280 then 0x72c87e5144c9e069360b2621a4ac149483926072460e480148f0291c072320a45c148a8291303224124381486059070520a0e4081c7f978e80d1c4163742c6c018d7071a80634c1468818d0 else (if i<1312 then 0x54ce0a994153182a61054be0a974152d82a59054ae0a954152982a510549e0a934152582a498940a7e798bce78e9c10f3740e6dc54d68a9a30f3381e65434c787988152fc125e864b707967 else 0x54ee0a9d4153982a71054de0a9b4153582a69))))))) >>> (19*(i%32))) &&& 524287
def extraKey (i : ℕ) : ℕ := ((0x7a4d337a28c079e10878df5773dda86b48826144eb61207860f6485af90155f75251a7a62dc63928ca801f2db31f10080fbc1f0ac0660726f90670ba006cab004f000024f30024d0) >>> (24*(i%32))) &&& 16777215
def scalarId (i : ℕ) : ℕ := (((if i<672 then (if i<320 then (if i<160 then (if i<64 then (if i<32 then 0x75d35769965a5d169b69b69969e75d65b75f75d69a75d6dd else 0x69a6da69a69a65a69969d75965869d75a69d75a6da69a69a) else (if i<96 then 0x69549a66175a76065961a69d69d75d69a69a69d75a6da65a else (if i<128 then 0x75a6da69969a65a69a69a65965d65565969d69d75a295699 else 0x55a7455595506617d955965a69d75d69a6da69a65a65a69d))) else (if i<224 then (if i<192 then 0x68665949e59569d65a69a69965975a65a69a6996996d9696 else 0x69a75d35769965a5ca45565a6996d969a65a69a69b699559) else (if i<256 then 0x69969a65b69a75f75d69a69a69a69a61a65969d75a69a69a else (if i<288 then 0x69a69a69a65d69a69d74d5da65969745a6da6d969969e75d else 0x65a65965a69975a69a76075d65965869869d69975d69969a)))) else (if i<480 then (if i<384 then (if i<352 then 0x69965969869a69a69955269d69a69569a66175d75d69a65a else 0x59541a6da69b65a55966175d75a65a6596da69a75f75d295) else (if i<416 then 0x69565269a69969965a79d74555955969965a69a69a65a65a else (if i<448 then 0x55969965a65a69a69745a6da6c665655969a69a65a65965a else 0x75a69a69a69a61a69965a75d69a69a69a69d74d5da65968a))) else (if i<576 then (if i<512 then 0x65a82065961a65a61a75969a69a65d75a69a69a65d69a69d else (if i<544 then 0x65a54849965a69a65964b6597a165a75d69a69975a74e65a else 0x69a65d6a075d65665965965a69a75a69a69a76075d68a55a)) else (if i<608 then 0x79d75a69d69a59a69966175d75d39969a69a69a69a65a699 else (if i<640 then 0x69a69a69865549a75a68b65969969a69a69969965a699659 else 0x6996da69a75f75d29569965969869a69a68865969969865a))))) else (if i<992 then (if i<832 then (if i<736 then (if i<704 then 0x65b69a69d7dd75a69a65965a69965a69a65d69a76075d699 else 0x6598a381f81f65665969965969a69a69d69a76075d69965a) else (if i<768 then 0x69969a69a6986554d875966275d75d75d1146541d065964c else (if i<800 then 0x1d965965a69969a69a65969a65551069b69b31969a69a69a else 0x66175d75d65a65a79d74451959969965969969a699659699))) else (if i<896 then (if i<864 then 0x75969965a79d75a65a65a75a81d75969565985d75d69569a else 0x6648a17a08617954d961d66275d75d75d69669969985d75d) else (if i<928 then 0x69955a55a65a25865a65969969969964f55975a75a0d5549 else (if i<960 then 0x69a6d955269d69a5d169b69b0d555369669969965969965a else 0x5d169b69b61965965e75d69a75a55949a69a69969655069b)))) else (if i<1152 then (if i<1056 then (if i<1024 then 0x4265049179241244f55975a75a55441a6da6d955269d69a else 0x69a69a35769965a04f55551955761965565965a599559557) else (if i<1088 then 0x69a69a69a15565565a65969a69a69969968a55a65965a61a else (if i<1120 then 0x69969a69a69969965a68665655969a69a65a65965a68e65a else 0x69829565a65969969a69a31969a69a69a69969a69a68b659))) else (if i<1248 then (if i<1184 then 0x6591d965965a69969a69a65969a64865965a69865a69a69a else (if i<1216 then 0x69929569965969869a69a68d5da65968961a65965a65a699 else 0x65965a65969a65569569968451959969965969969a699659)) else (if i<1280 then 0x3413d55546555d86595596596966556555c35554da59a65a else (if i<1312 then 0x71c71c71c71c71c71c71c71c0010c428d24720a30b18e14a else 0x71c71c71c71c))))))) >>> (6*(i%32))) &&& 63
def groupScalarValue (i : ℕ) : ℕ := (((if i<64 then (if i<32 then 0x7fd4fd9a0003fec7ec10001ff53f528000ffa1fa040007fc0fc620003fde7e1d0001fed3eea8000ff11f1e3ff87eecf6d20003fa87ab0fc999a610ee else 0x7fe900020003ff280010001ff840007ffcffba0003ffd7fd50001ffebfe780010001ff340007ff0ff120003ff67f850001ffa3fa48000ffb9fb94000) else (if i<96 then 0x8001000a00840008005003a000400080050002000400080010001fffc0008000fffa00040007ff900020003ffa80010001ffc40008000ffda0004000 else 0x1003206042fc800901120904000800d00ca0004004804100020014012))) >>> (15*(i%32))) &&& 32767
def groupScalar (g a : ℕ) : ℤ := (groupScalarValue (3*scalarId g+a) : ℤ)-16384
def subIndices (p : ℕ) : List ℕ :=
  let h := summaryHeader p
  (List.range (h >>> 12)).map fun t => (h &&& 4095)+t
def groupIndices (g : ℕ) : List ℕ :=
  let h := groupHeader g
  (List.range (h >>> 12)).map fun t => groupSlot ((h &&& 4095)+t)
def flatEntry (t : ℕ) : Event (Fin 3) :=
  let w := summaryWord t
  (w &&& 0xffffff,summaryScalar (w >>> 24))
def groupKey (g : ℕ) : ℕ :=
  if g<1296 then (ClusterNumeric.hist.get g).key else extraKey (g-1296)
def groupOut (g : ℕ) (i : Fin 3 × Fin 9) : ℤ :=
  if g<1296 then 2*targetPolyCoeff g i else 0
/-- The entries assigned to each output row must share its profile, and their coefficient sums must agree at every pivot. -/
def groupCheck (g : ℕ) : Bool :=
  ((groupIndices g).all fun t => (flatEntry t).1 == groupKey g) &&
  ((List.range 3).all fun a =>
    let s := groupScalar g a
    (((groupIndices g).map (fun t => (flatEntry t).2 (Fin.ofNat 3 a))).sum == s) &&
    ((List.range 9).all fun j => s * (ClusterNumeric.digit (groupKey g) j : ℤ) ==
      groupOut g (Fin.ofNat 3 a,Fin.ofNat 9 j)))
end A146126Global

namespace A146126Global
open A146126Fast A146126Shapes A146126Hist SignedHistogram
/-- The bit set records which local entries occur in the output groups. Coverage and length together certify a permutation. -/
def seen (xs : List ℕ) := xs.foldr (fun k s => (1 <<< k) ||| s) 0
private theorem seen_mem (xs : List ℕ) (i : ℕ) : (seen xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [seen]
  | cons x xs ih =>
    change (((1 <<< x) ||| seen xs).testBit i = true) ↔ _
    simp only [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]
    tauto

private theorem globalPerm (hl : ((List.range 1320).flatMap groupIndices).length = 2681)
    (hm : seen ((List.range 1320).flatMap groupIndices) = 2^2681-1) :
    (List.range 2681).Perm ((List.range 1320).flatMap groupIndices) := by
  apply List.Subperm.perm_of_length_le _ (by simpa [hl] using (Nat.le_refl 2681))
  apply List.subperm_of_subset List.nodup_range
  intro j hj
  apply (seen_mem _ _).mp
  rw [hm,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (List.mem_range.mp hj)

private theorem evaluate_group (g : ℕ) (hc : groupCheck g = true)
    (i : Fin 3 × Fin 9) (f : ℕ → ℤ) :
    eval ((groupIndices g).map (fun t => expandTwice (flatEntry t))) i f = groupOut g i * f (groupKey g) := by
  unfold groupCheck at hc
  simp only [Bool.and_eq_true] at hc
  rcases hc with ⟨hk,hv⟩
  have hk' (t) (ht : t ∈ groupIndices g) : (flatEntry t).1 = groupKey g :=
    eq_of_beq (List.all_eq_true.mp hk t ht)
  have ha := List.all_eq_true.mp hv i.1.val (List.mem_range.mpr i.1.isLt)
  simp only [Bool.and_eq_true] at ha
  have hs := eq_of_beq ha.1
  have hh := eq_of_beq (List.all_eq_true.mp ha.2 i.2.val (List.mem_range.mpr i.2.isLt))
  simp only [Fin.ofNat_val_eq_self,Prod.mk.eta] at hs hh
  unfold eval
  rw [List.map_map]
  change ((groupIndices g).map (fun t => (flatEntry t).2 i.1 *
    (ClusterNumeric.digit (flatEntry t).1 i.2.val : ℤ) * f (flatEntry t).1)).sum = _
  calc
    _ = ((groupIndices g).map (fun t => (flatEntry t).2 i.1 *
          (ClusterNumeric.digit (groupKey g) i.2.val : ℤ) * f (groupKey g))).sum := by
            congr 1
            apply List.map_congr_left
            intro t ht
            rw [hk' t ht]
    _ = _ := by rw [List.sum_map_mul_right,List.sum_map_mul_right,hs,hh]

private theorem parent_map (p : ℕ) :
    (localSummary p).map expandTwice = (subIndices p).map (fun t => expandTwice (flatEntry t)) := by
  simp only [localSummary,subIndices,flatEntry,List.map_map,Function.comp_def]

private theorem tail_sum (i : Fin 3 × Fin 9) (f : ℕ → ℤ) :
    ((List.range 1320).map (fun g => groupOut g i * f (groupKey g))).sum = 2*eval polyTarget i f := by
  rw [show 1320 = 1296+24 by rfl,List.range_add,List.map_append,List.sum_append]
  have hz : (((List.range 24).map (1296+·)).map (fun g => groupOut g i*f (groupKey g))).sum=0 := by
    simp [List.map_map,Function.comp_def,groupOut]
  rw [hz,add_zero]
  unfold polyTarget eval
  rw [List.map_map]
  change _ = 2 * ((List.range 1296).map (fun g => targetPolyCoeff g i * f (ClusterNumeric.hist.get g).key)).sum
  rw [←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hg
  simp only [groupOut,groupKey,if_pos (List.mem_range.mp hg),mul_assoc]

theorem global_eval
    (hsrc : (List.range 274).flatMap subIndices = List.range 2681)
    (hl : ((List.range 1320).flatMap groupIndices).length = 2681)
    (hm : seen ((List.range 1320).flatMap groupIndices) = 2^2681-1)
    (hcheck : ∀ g < 1320, groupCheck g = true)
    (i : Fin 3 × Fin 9) (f : ℕ → ℤ) :
    eval ((List.range 274).flatMap (fun p => (localSummary p).map expandTwice)) i f = 2*eval polyTarget i f := by
  let tr := fun t => expandTwice (flatEntry t)
  have es : (List.range 274).flatMap (fun p => (localSummary p).map expandTwice) =
      (List.range 2681).map tr := by
    rw [←hsrc,List.map_flatMap]
    exact List.flatMap_congr (fun p _ => parent_map p)
  rw [es,eval_perm ((globalPerm hl hm).map tr),List.map_flatMap,eval_flatMap,←tail_sum i f]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hg
  exact evaluate_group g (hcheck g (List.mem_range.mp hg)) i f

theorem raw_to_target
    (hs : ∀ i f, eval (polyRaw catalogue) i f = eval polyTarget i f)
    (j : ℕ) (hj : j<6) (i : Fin 9) (f : ℕ → ℤ) :
    eval (rawEvents catalogue (13+j)) i f = eval (targetHist j) i f := by
  have he := eval_polyRaw_eq (13+j) (by omega) i f
  rw [eval_poly_normalize,eval_map_poly] at he
  have hx : (((13+j:ℕ):ℤ)-13) = (j:ℤ) := by omega
  rw [hx,hs,hs,hs,←eval_map_poly,poly_target_values j hj] at he
  exact (catalogue_raw_eq_factored (13+j) (by omega) (by omega) i f).trans he.symm
end A146126Global
namespace A146126Fast
open A146126Shapes A146126Cert A146126Hist SignedHistogram

private theorem catalogue_indices :
    (List.range 274).map (fun p => catalogue.getD p []) = catalogue := by decide +kernel

private theorem eval_expandTwice (es : List (Event (Fin 3))) (a : Fin 3) (i : Fin 9) (f : ℕ → ℤ) :
    eval (es.map A146126Global.expandTwice) (a,i) f =
      eval es a (fun key => (ClusterNumeric.digit key i.val : ℤ)*f key) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,eval_cons,A146126Global.expandTwice] at *
    rw [ih]
    ring

theorem local_eval_of_checks
    (checks : ∀ p < 274, sortLocal (scalarRaw [catalogue.getD p []]) = localSummary p)
    (i : Fin 3 × Fin 9) (f : ℕ → ℤ) :
    2*eval (polyRaw catalogue) i f =
      eval ((List.range 274).flatMap (fun p => (localSummary p).map A146126Global.expandTwice)) i f := by
  rw [←eval_polyRaw_local,←catalogue_indices,List.flatMap_map,eval_flatMap,eval_flatMap,
    ←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have hpl := List.mem_range.mp hp
  have hs : catalogue.getD p [] ∈ catalogue := by
    have hm : catalogue.getD p [] ∈ (List.range 274).map (fun p => catalogue.getD p []) :=
      List.mem_map.mpr ⟨p,hp,rfl⟩
    simpa only [catalogue_indices] using hm
  have hb : ∀ s ∈ [catalogue.getD p []], shapeBox s := by
    intro s hmem
    have he := List.mem_singleton.mp hmem
    subst s
    exact catalogue_box hs
  try simp only [Function.comp_apply]
  rw [←fastPolyRaw_eq _ hb]
  rw [eval_expandTwice]
  exact (scalarRaw_sound _ hb i.1 i.2 f).trans
    (eval_of_sortLocal_eq (checks p hpl) i.1 (fun key => (ClusterNumeric.digit key i.2.val : ℤ)*f key))

end A146126Fast
namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_00 : scalarChunk 0 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_01 : scalarChunk 1 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_02 : scalarChunk 2 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_03 : scalarChunk 3 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_04 : scalarChunk 4 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_05 : scalarChunk 5 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_06 : scalarChunk 6 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_07 : scalarChunk 7 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_08 : scalarChunk 8 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_09 : scalarChunk 9 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_10 : scalarChunk 10 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_11 : scalarChunk 11 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_12 : scalarChunk 12 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_13 : scalarChunk 13 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_14 : scalarChunk 14 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_15 : scalarChunk 15 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_16 : scalarChunk 16 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_17 : scalarChunk 17 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_18 : scalarChunk 18 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_19 : scalarChunk 19 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_20 : scalarChunk 20 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_21 : scalarChunk 21 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_22 : scalarChunk 22 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_23 : scalarChunk 23 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_24 : scalarChunk 24 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_25 : scalarChunk 25 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_26 : scalarChunk 26 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_27 : scalarChunk 27 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_28 : scalarChunk 28 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_29 : scalarChunk 29 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_30 : scalarChunk 30 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_31 : scalarChunk 31 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_32 : scalarChunk 32 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_33 : scalarChunk 33 = true := by decide +kernel
end A146126Fast

namespace A146126Fast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def scalar_chunk_34 : scalarChunk 34 = true := by decide +kernel
end A146126Fast
namespace A146126Fast
open A146126Shapes SignedHistogram

theorem every_scalar_chunk (b : ℕ) (hb : b < 35) : scalarChunk b = true := by
  interval_cases b
  · exact scalar_chunk_00
  · exact scalar_chunk_01
  · exact scalar_chunk_02
  · exact scalar_chunk_03
  · exact scalar_chunk_04
  · exact scalar_chunk_05
  · exact scalar_chunk_06
  · exact scalar_chunk_07
  · exact scalar_chunk_08
  · exact scalar_chunk_09
  · exact scalar_chunk_10
  · exact scalar_chunk_11
  · exact scalar_chunk_12
  · exact scalar_chunk_13
  · exact scalar_chunk_14
  · exact scalar_chunk_15
  · exact scalar_chunk_16
  · exact scalar_chunk_17
  · exact scalar_chunk_18
  · exact scalar_chunk_19
  · exact scalar_chunk_20
  · exact scalar_chunk_21
  · exact scalar_chunk_22
  · exact scalar_chunk_23
  · exact scalar_chunk_24
  · exact scalar_chunk_25
  · exact scalar_chunk_26
  · exact scalar_chunk_27
  · exact scalar_chunk_28
  · exact scalar_chunk_29
  · exact scalar_chunk_30
  · exact scalar_chunk_31
  · exact scalar_chunk_32
  · exact scalar_chunk_33
  · exact scalar_chunk_34

theorem all_scalar_checks (p : ℕ) (hp : p < 274) :
    sortLocal (scalarRaw [catalogue.getD p []]) = localSummary p := by
  have hb : p/8 < 35 := by omega
  have hm : p%8 < min 8 (274-8*(p/8)) := by omega
  have he : 8*(p/8)+p%8=p := by omega
  have h := List.all_eq_true.mp (every_scalar_chunk (p/8) hb) (p%8) (List.mem_range.mpr hm)
  have ht : scalarCheck p = true := by simpa only [he] using h
  exact of_decide_eq_true ht

theorem local_eval (i : Fin 3 × Fin 9) (f : ℕ → ℤ) :
    2*eval (polyRaw catalogue) i f =
      eval ((List.range 274).flatMap (fun p => (localSummary p).map A146126Global.expandTwice)) i f := by
  exact local_eval_of_checks all_scalar_checks i f

end A146126Fast
namespace A146126Global
open A146126Fast A146126Shapes A146126Hist SignedHistogram
def GroupGood (lo hi : ℕ) : Prop := ∀ g, lo ≤ g → g < hi → groupCheck g = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem groupBlock (lo hi : ℕ)
    (h : (List.range (hi-lo)).all (fun t => groupCheck (lo+t)) = true) : GroupGood lo hi := by
  intro g ha hb
  have h' := List.all_eq_true.mp h (g-lo) (List.mem_range.mpr (by omega))
  simpa only [show lo+(g-lo)=g by omega] using h'
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem groupJoin {a b c : ℕ} (h : GroupGood a b) (k : GroupGood b c) : GroupGood a c := by
  intro g ha hc
  by_cases hb : g < b
  · exact h g ha hb
  · exact k g (by omega) hc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood0 : GroupGood 0 64 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood64 : GroupGood 64 128 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood128 : GroupGood 128 192 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood192 : GroupGood 192 256 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood256 : GroupGood 256 320 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood320 : GroupGood 320 384 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood384 : GroupGood 384 448 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood448 : GroupGood 448 512 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood512 : GroupGood 512 576 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood576 : GroupGood 576 640 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood640 : GroupGood 640 704 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood704 : GroupGood 704 768 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood768 : GroupGood 768 832 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood832 : GroupGood 832 896 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood896 : GroupGood 896 960 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood960 : GroupGood 960 1024 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood1024 : GroupGood 1024 1088 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood1088 : GroupGood 1088 1152 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood1152 : GroupGood 1152 1216 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood1216 : GroupGood 1216 1280 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def groupGood1280 : GroupGood 1280 1320 := groupBlock _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allGroups : GroupGood 0 1320 := (groupJoin (groupJoin (groupJoin (groupJoin (groupJoin groupGood0 groupGood64) (groupJoin groupGood128 groupGood192)) (groupJoin (groupJoin groupGood256 groupGood320) (groupJoin groupGood384 groupGood448))) (groupJoin (groupJoin (groupJoin groupGood512 groupGood576) (groupJoin groupGood640 groupGood704)) (groupJoin (groupJoin groupGood768 groupGood832) (groupJoin groupGood896 groupGood960)))) (groupJoin (groupJoin (groupJoin groupGood1024 groupGood1088) (groupJoin groupGood1152 groupGood1216)) groupGood1280))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sourceRows : (List.range 274).flatMap subIndices = List.range 2681 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem groupLength : ((List.range 1320).flatMap groupIndices).length = 2681 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem groupCoverage : seen ((List.range 1320).flatMap groupIndices) = 2^2681-1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedRaw (j : ℕ) (hj : j<6) (i : Fin 9) (f : ℕ → ℤ) :
    eval (rawEvents catalogue (13+j)) i f = eval (targetHist j) i f := by
  apply raw_to_target _ j hj i f
  intro i f
  have e := (local_eval i f).trans (global_eval sourceRows groupLength groupCoverage
    (fun g hg => allGroups g (Nat.zero_le g) hg) i f)
  omega
end A146126Global

namespace A146126Hist
open WeightedIndependent A146126Cert ClusterNumeric A146126Shapes

private theorem verified_spec (q j : ℕ) :
    KernelSpec (n:=13+j) (decodeQ q) (kernel q j) := by
  intro p hp
  rw [kernel_code _ _ _ hp]
  have e : (∀ i : Fin 9, p i ≤ digit q i.val) ↔
      (∀ u : Fin 3 × Fin 3, p (idx u) ≤ decodeQ q u) := by
    constructor
    · exact fun h u => h _
    · intro h i
      simpa only [decodeQ,idx_coord] using h (coord i)
  simp only [show A146126Cert.index = idx from rfl,←e] <;> rfl

private theorem sum_range_list (m : ℕ) (f : ℕ → ℤ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem recurrence_numeric (q pivot : ℕ) (hp : pivot<9) (_ : 0<digit q pivot)
    (j : ℕ) (hj : j<6) :
    (digit q pivot : ℤ) * actual q j = semanticRHS ClusterNumeric.hist q pivot (fun r => actual r j) j := by
  let i : Fin 9 := ⟨pivot,hp⟩
  have hr := recurrence_raw (n:=13+j) (by omega) (fun s hs => template_in_catalogue hs) (decodeQ_le q)
    (verified_spec q j) i
  have hh := A146126Global.certifiedRaw j hj i (kernel q j)
  rw [hh] at hr
  change (decodeQ q (coord i) : ℤ) * actual q j = _ at hr
  rw [show decodeQ q (coord i) = digit q pivot by simp [decodeQ,idx_coord,i]] at hr
  refine hr.trans ?_
  unfold targetHist SignedHistogram.eval
  rw [List.map_map, sum_range_list]
  apply Finset.sum_congr rfl; intro row _
  let e := ClusterNumeric.hist.get row
  have hcond : (∀ i : Fin 9, digit e.key i.val ≤ digit q i.val) ↔
      ∀ k < 9, digit e.key k ≤ digit q k := by
    exact ⟨fun h k hk => h ⟨k,hk⟩,fun h k => h _ k.isLt⟩
  change e.coeff j pivot * kernel q j e.key =
    if (∀ k < 9, digit e.key k ≤ digit q k) then
      e.coeff j pivot * actual (q-e.key) j else 0
  by_cases hc : ∀ k < 9, digit e.key k ≤ digit q k
  · simp only [kernel, if_pos (hcond.mpr hc), if_pos hc]
  · simp [kernel,hc,mt hcond.mp hc,e]

theorem answer_at (j : ℕ) (hj : j < 6) :
    OMA.S_oeis_a146126.a (13+j) = ([2829619,4281852,6235203,8794216,12073419,16197324] : List ℕ).getD j 0 := by
  have h := hash_six_values actual (fun q o j _ => A146126Sym.actual_fusedOrient q o j) (fun j _ => base j) recurrence_numeric j hj
  have htarget : decodeQ 10077695 = target := by
    funext i; revert i; decide +kernel
  change (A (@atomWeight (13+j)) atomConflict (decodeQ 10077695) : ℤ) = _ at h
  rw [htarget,←source_count_eq_A (by omega : 13 ≤ 13+j)] at h
  interval_cases j <;> norm_num [ClusterNumeric.hashAnswers] at h ⊢ <;> exact_mod_cast h

end A146126Hist

theorem OMA.solution : OMA.R_oeis_a146126_R1.H2 := by
  intro n hn hu
  have h := A146126Hist.answer_at (n-13) (by omega)
  simpa only [show 13+(n-13)=n by omega] using h
