import OMAStatements.S_oeis_a173419
import Mathlib

/-!
Disproof. The prime 3359 is computable from 1 in 7 operations
(1, 2, 4, 16, 15, 225, 3375, 3359 = 15^3 - 16), but 3358 is not computable in 7 operations.
This counterexample to the conjecture is due to Rosario Patane (2026, comment in OEIS A173419 and
hal-05756029). The non-reachability of 3358 is checked here by an exhaustive search replayed by the
kernel: the sets of values reachable after 0, 1, ..., 5 operations are enumerated (as sorted lists,
deduplicated with a search tree; 1, 2, 5, 20, 149, 1852 sets), and for each set after 5 operations
the two remaining operations are excluded by explicit checks.
-/

namespace OMA.P_oeis_a173419

open OMA.S_oeis_a173419

def ops (S : List ℤ) : List ℤ :=
  S.flatMap fun a => S.flatMap fun b => [a + b, a - b, a * b]

theorem mem_ops {S : List ℤ} {a b c : ℤ} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c = a + b ∨ c = a - b ∨ c = a * b) : c ∈ ops S := by
  unfold ops
  apply List.mem_flatMap.mpr
  refine ⟨a, ha, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b, hb, ?_⟩
  rcases hc with h | h | h <;> simp [h]

def ins (c : ℤ) : List ℤ → List ℤ
  | [] => [c]
  | x :: xs => if c < x then c :: x :: xs else if c = x then x :: xs else x :: ins c xs

theorem mem_ins (c z : ℤ) : ∀ l : List ℤ, z ∈ ins c l ↔ z = c ∨ z ∈ l
  | [] => by simp [ins]
  | x :: xs => by
    have ih := mem_ins c z xs
    unfold ins
    by_cases h1 : c < x
    · rw [if_pos h1]
      exact List.mem_cons
    · rw [if_neg h1]
      by_cases h2 : c = x
      · rw [if_pos h2]
        subst h2
        simp
      · rw [if_neg h2]
        simp only [List.mem_cons] at ih ⊢
        rw [ih]
        tauto

def lexcmp : List ℤ → List ℤ → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => if a < b then .lt else if b < a then .gt else lexcmp as bs

theorem lexcmp_eq : ∀ x y : List ℤ, lexcmp x y = .eq → x = y
  | [], [] => fun _ => rfl
  | [], _ :: _ => fun h => by simp [lexcmp] at h
  | _ :: _, [] => fun h => by simp [lexcmp] at h
  | a :: as, b :: bs => fun h => by
    simp only [lexcmp] at h
    by_cases h1 : a < b
    · rw [if_pos h1] at h
      exact absurd h (by decide)
    · rw [if_neg h1] at h
      by_cases h2 : b < a
      · rw [if_pos h2] at h
        exact absurd h (by decide)
      · rw [if_neg h2] at h
        have hab : a = b := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        rw [hab, lexcmp_eq as bs h]

inductive BT where
  | lf : BT
  | nd : BT → List ℤ → BT → BT

def BT.ins (x : List ℤ) : BT → BT
  | .lf => .nd .lf x .lf
  | .nd l v r =>
    match lexcmp x v with
    | .lt => .nd (BT.ins x l) v r
    | .eq => .nd l v r
    | .gt => .nd l v (BT.ins x r)

def BT.toL : BT → List (List ℤ)
  | .lf => []
  | .nd l v r => BT.toL l ++ v :: BT.toL r

theorem BT.mem_ins (x y : List ℤ) : ∀ t : BT, (y = x ∨ y ∈ t.toL) → y ∈ (t.ins x).toL
  | .lf => by
    intro h
    simp only [BT.ins, BT.toL, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    exact h
  | .nd l v r => by
    intro h
    have hl := BT.mem_ins x y l
    have hr := BT.mem_ins x y r
    unfold BT.ins
    split
    · simp only [BT.toL, List.mem_append, List.mem_cons] at h ⊢
      tauto
    · next hc =>
      have hxv := lexcmp_eq x v hc
      subst hxv
      simp only [BT.toL, List.mem_append, List.mem_cons] at h ⊢
      tauto
    · simp only [BT.toL, List.mem_append, List.mem_cons] at h ⊢
      tauto

theorem mem_foldl (y : List ℤ) : ∀ (l : List (List ℤ)) (t : BT),
    (y ∈ l ∨ y ∈ t.toL) → y ∈ (l.foldl (fun t x => t.ins x) t).toL
  | [], t => by
    intro h
    simpa using h
  | x :: xs, t => by
    intro h
    simp only [List.foldl_cons]
    apply mem_foldl y xs
    rcases h with h | h
    · rcases List.mem_cons.mp h with h | h
      · right
        exact BT.mem_ins x y t (Or.inl h)
      · left
        exact h
    · right
      exact BT.mem_ins x y t (Or.inr h)

def succs (S : List ℤ) : List (List ℤ) :=
  (ops S).filterMap fun c => if c ∈ S then none else some (ins c S)

def step (L : List (List ℤ)) : List (List ℤ) :=
  ((L.flatMap succs).foldl (fun t x => t.ins x) BT.lf).toL

theorem mem_step {L : List (List ℤ)} {S : List ℤ} (hS : S ∈ L) {c : ℤ} (hc : c ∈ ops S)
    (hcn : c ∉ S) : ins c S ∈ step L := by
  apply mem_foldl
  left
  apply List.mem_flatMap.mpr
  refine ⟨S, hS, ?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨c, hc, by simp [hcn]⟩

theorem lift (L : List (List ℤ)) (k : ℕ) (t : ℤ)
    (hnext : ∀ S ∈ step L, ∀ xs : List ℤ, (∀ z, z ∈ xs ↔ z ∈ S) → ¬ reachable k t xs)
    (ht : ∀ S ∈ L, t ∉ S) :
    ∀ S ∈ L, ∀ xs : List ℤ, (∀ z, z ∈ xs ↔ z ∈ S) → ¬ reachable (k + 1) t xs := by
  intro S hS xs hxs hr
  simp only [reachable] at hr
  rcases hr with hr | ⟨a, ha, b, hb, c, hc, hcn, hr⟩
  · exact ht S hS ((hxs t).mp hr)
  · have hcS : c ∉ S := fun hm => hcn ((hxs c).mpr hm)
    have hmem := mem_step hS (mem_ops ((hxs a).mp ha) ((hxs b).mp hb) hc) hcS
    apply hnext _ hmem (c :: xs) _ hr
    intro z
    rw [List.mem_cons, mem_ins, hxs z]

theorem lift' (L L' : List (List ℤ)) (k : ℕ) (t : ℤ)
    (hcl : ∀ S ∈ L, ∀ c ∈ ops S, c ∉ S → ins c S ∈ L')
    (hnext : ∀ S ∈ L', ∀ xs : List ℤ, (∀ z, z ∈ xs ↔ z ∈ S) → ¬ reachable k t xs)
    (ht : ∀ S ∈ L, t ∉ S) :
    ∀ S ∈ L, ∀ xs : List ℤ, (∀ z, z ∈ xs ↔ z ∈ S) → ¬ reachable (k + 1) t xs := by
  intro S hS xs hxs hr
  simp only [reachable] at hr
  rcases hr with hr | ⟨a, ha, b, hb, c, hc, hcn, hr⟩
  · exact ht S hS ((hxs t).mp hr)
  · have hcS : c ∉ S := fun hm => hcn ((hxs c).mpr hm)
    have hmem := hcl S hS c (mem_ops ((hxs a).mp ha) ((hxs b).mp hb) hc) hcS
    apply hnext _ hmem (c :: xs) _ hr
    intro z
    rw [List.mem_cons, mem_ins, hxs z]

def stepC : ℕ → List (List ℤ) → List (List ℤ)
  | 0, _ => []
  | f + 1, L => step (L.take 10) ++ stepC f (L.drop 10)

theorem mem_stepC : ∀ (f : ℕ) (L : List (List ℤ)), L.length ≤ 10 * f →
    ∀ S ∈ L, ∀ c ∈ ops S, c ∉ S → ins c S ∈ stepC f L
  | 0, L, hL, S, hS, _, _, _ => by
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp at hS
  | f + 1, L, hL, S, hS, c, hc, hcn => by
    simp only [stepC, List.mem_append]
    rw [← List.take_append_drop 10 L, List.mem_append] at hS
    rcases hS with hS | hS
    · exact Or.inl (mem_step hS hc hcn)
    · right
      apply mem_stepC f (L.drop 10) (by rw [List.length_drop]; omega) S hS c hc hcn

def fin (t : ℤ) (S : List ℤ) : Bool :=
  S.all (fun s => s != t) &&
    (ops S).all (fun c => c != t && (c + c != t && (c - c != t && (c * c != t &&
      S.all (fun s => c + s != t && (c - s != t && (c * s != t && (s + c != t &&
        (s - c != t && s * c != t)))))))))

def Good (t : ℤ) (S : List ℤ) : Prop :=
  (∀ s ∈ S, ¬ s = t) ∧ ∀ c ∈ ops S, ¬ c = t ∧ ¬ c + c = t ∧ ¬ c - c = t ∧ ¬ c * c = t ∧
    ∀ s ∈ S, ¬ c + s = t ∧ ¬ c - s = t ∧ ¬ c * s = t ∧ ¬ s + c = t ∧ ¬ s - c = t ∧ ¬ s * c = t

theorem good_of_fin (t : ℤ) (S : List ℤ) (hf : fin t S = true) : Good t S := by
  unfold Good
  simpa only [fin, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] using hf

def maxAbs : List ℤ → ℤ
  | [] => 2
  | s :: S => max |s| (maxAbs S)

theorem le_maxAbs : ∀ (S : List ℤ), ∀ s ∈ S, |s| ≤ maxAbs S
  | [], s, h => absurd h List.not_mem_nil
  | x :: S, s, h => by
    rcases List.mem_cons.mp h with h | h
    · rw [h]
      exact le_max_left _ _
    · exact le_trans (le_maxAbs S s h) (le_max_right _ _)

theorem two_le_maxAbs : ∀ S : List ℤ, 2 ≤ maxAbs S
  | [] => le_rfl
  | x :: S => le_trans (two_le_maxAbs S) (le_max_right _ _)

theorem abs_ops {S : List ℤ} {c : ℤ} (hc : c ∈ ops S) : |c| ≤ maxAbs S * maxAbs S := by
  unfold ops at hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
  have h1 := le_maxAbs S a ha
  have h2 := le_maxAbs S b hb
  have hM := two_le_maxAbs S
  obtain ⟨h1l, h1r⟩ := abs_le.mp h1
  obtain ⟨h2l, h2r⟩ := abs_le.mp h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h
  · rw [h]
    apply abs_le.mpr
    constructor <;> nlinarith
  · rw [h]
    apply abs_le.mpr
    constructor <;> nlinarith
  · rw [h, abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith)

def finS (t : ℤ) (S : List ℤ) : Bool :=
  S.all (fun s => s != t) &&
    (ops S).all (fun c => c + c != t && (c * c != t && S.all (fun s => c * s != t)))

theorem good_of_finS (t : ℤ) (S : List ℤ) (ht : maxAbs S * maxAbs S + maxAbs S < t)
    (hf : finS t S = true) : Good t S := by
  simp only [finS, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hf
  obtain ⟨hS, hops⟩ := hf
  have hM := two_le_maxAbs S
  refine ⟨hS, fun c hc => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hops c hc
  obtain ⟨hcl, hcr⟩ := abs_le.mp (abs_ops hc)
  refine ⟨fun h => by linarith, h1, fun h => by rw [sub_self] at h; nlinarith, h2, fun s hs => ?_⟩
  obtain ⟨hsl, hsr⟩ := abs_le.mp (le_maxAbs S s hs)
  refine ⟨fun h => by linarith, fun h => by linarith, h3 s hs, fun h => by linarith,
    fun h => by linarith, fun h => h3 s hs (by rw [mul_comm]; exact h)⟩

def fin2 (t : ℤ) (S : List ℤ) : Bool :=
  if maxAbs S * maxAbs S + maxAbs S < t then finS t S else fin t S

theorem good_of_fin2 (t : ℤ) (S : List ℤ) (hf : fin2 t S = true) : Good t S := by
  unfold fin2 at hf
  split_ifs at hf with h
  · exact good_of_finS t S h hf
  · exact good_of_fin t S hf

theorem fin_sound (t : ℤ) (S : List ℤ) (hf : Good t S) (xs : List ℤ)
    (hxs : ∀ z, z ∈ xs ↔ z ∈ S) : ¬ reachable 2 t xs := by
  obtain ⟨hS, hops⟩ := hf
  intro hr
  simp only [reachable] at hr
  rcases hr with hr | ⟨a, ha, b, hb, c, hc, hcn, hr⟩
  · exact hS t ((hxs t).mp hr) rfl
  · have hcops : c ∈ ops S := mem_ops ((hxs a).mp ha) ((hxs b).mp hb) hc
    obtain ⟨hc1, hc2, hc3, hc4, hcs⟩ := hops c hcops
    rcases hr with hr | ⟨a', ha', b', hb', c', hc', hcn', hr⟩
    · rcases List.mem_cons.mp hr with hr | hr
      · exact hc1 hr.symm
      · exact hS t ((hxs t).mp hr) rfl
    · simp only [List.mem_cons] at hr
      have hxs' : ∀ z, z ∈ c :: xs → z = c ∨ z ∈ S := fun z hz => by
        rcases List.mem_cons.mp hz with h | h
        · exact Or.inl h
        · exact Or.inr ((hxs z).mp h)
      rcases hr with hr | hr | hr
      · rw [← hr] at hc'
        rcases hxs' a' ha' with h1 | ha'S <;> rcases hxs' b' hb' with h2 | hb'S
        · rw [h1, h2] at hc'
          rcases hc' with h | h | h
          · exact hc2 h.symm
          · exact hc3 h.symm
          · exact hc4 h.symm
        · rw [h1] at hc'
          obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hcs b' hb'S
          rcases hc' with h | h | h
          · exact k1 h.symm
          · exact k2 h.symm
          · exact k3 h.symm
        · rw [h2] at hc'
          obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hcs a' ha'S
          rcases hc' with h | h | h
          · exact k4 h.symm
          · exact k5 h.symm
          · exact k6 h.symm
        · exact (hops t (mem_ops ha'S hb'S hc')).1 rfl
      · exact hc1 hr.symm
      · exact hS t ((hxs t).mp hr) rfl

def L0 : List (List ℤ) := [[1]]
def L1 : List (List ℤ) := step L0
def L2 : List (List ℤ) := step L1
def L3 : List (List ℤ) := step L2
def L4 : List (List ℤ) := step L3
def L5 : List (List ℤ) := stepC 15 L4

set_option maxHeartbeats 20000000 in
theorem chk5 : L5.all (fin2 3358) = true := by decide +kernel

theorem chkLen : L4.length ≤ 10 * 15 := by decide +kernel

theorem chk04 : (L0 ++ L1 ++ L2 ++ L3 ++ L4).all (fun S => S.all (fun s => s != 3358)) = true := by
  decide +kernel

theorem notin (S : List ℤ) (h : S ∈ L0 ++ L1 ++ L2 ++ L3 ++ L4) : (3358 : ℤ) ∉ S := by
  have := List.all_eq_true.mp chk04 S h
  rw [List.all_eq_true] at this
  intro hm
  have := this 3358 hm
  simp at this

theorem not7 : ¬ reachable 7 3358 [1] := by
  have h5 : ∀ S ∈ L5, ∀ xs : List ℤ, (∀ z, z ∈ xs ↔ z ∈ S) → ¬ reachable 2 3358 xs :=
    fun S hS xs hxs => fin_sound 3358 S (good_of_fin2 3358 S (List.all_eq_true.mp chk5 S hS)) xs hxs
  have h4 := lift' L4 L5 2 3358 (mem_stepC 15 L4 chkLen) h5 (fun S hS => notin S (by simp [hS]))
  have h3 := lift L3 3 3358 h4 (fun S hS => notin S (by simp [hS]))
  have h2 := lift L2 4 3358 h3 (fun S hS => notin S (by simp [hS]))
  have h1 := lift L1 5 3358 h2 (fun S hS => notin S (by simp [hS]))
  have h0 := lift L0 6 3358 h1 (fun S hS => notin S (by simp [hS]))
  exact h0 [1] (by simp [L0]) [1] (fun z => Iff.rfl)

theorem yes7 : reachable 7 ((3359 : ℕ) : ℤ) [1] := by
  refine Or.inr ⟨1, by simp, 1, by simp, 2, Or.inl (by norm_num), by simp, ?_⟩
  refine Or.inr ⟨2, by simp, 2, by simp, 4, Or.inl (by norm_num), by simp, ?_⟩
  refine Or.inr ⟨4, by simp, 4, by simp, 16, Or.inr (Or.inr (by norm_num)), by simp, ?_⟩
  refine Or.inr ⟨16, by simp, 1, by simp, 15, Or.inr (Or.inl (by norm_num)), by simp, ?_⟩
  refine Or.inr ⟨15, by simp, 15, by simp, 225, Or.inr (Or.inr (by norm_num)), by simp, ?_⟩
  refine Or.inr ⟨225, by simp, 15, by simp, 3375, Or.inr (Or.inr (by norm_num)), by simp, ?_⟩
  refine Or.inr ⟨3375, by simp, 16, by simp, 3359, Or.inr (Or.inl (by norm_num)), by simp, ?_⟩
  simp [reachable]

end OMA.P_oeis_a173419

open OMA.S_oeis_a173419 OMA.P_oeis_a173419 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a173419.main) := by
  intro h
  have h1 := h 3359 (by norm_num) 7 yes7
  have h2 : ((3359 : ℕ) : ℤ) - 1 = 3358 := by norm_num
  rw [h2] at h1
  exact not7 h1
