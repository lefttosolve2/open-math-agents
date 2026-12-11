import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @survexman
-- Depth-first enumeration of centrosymmetric permutations (row pairs i, rev i),
-- an incremental bitmask of the squared distances, and a swap witness found by search.

namespace A320574Small

open Finset

def gap (a b : ℕ) : ℕ := (a - b) + (b - a)

def lab {n : ℕ} (f : Fin n → Fin n) (i j : Fin n) : ℕ :=
  gap i.val j.val ^ 2 + gap (f i).val (f j).val ^ 2

def touch {n : ℕ} (f : Fin n → Fin n) (x y : Fin n) : List ℕ :=
  (List.finRange n).flatMap fun j =>
    (if j = x then [] else [lab f x j]) ++ (if j = y then [] else [lab f y j])

def mask : List ℕ → ℕ
  | [] => 0
  | c :: cs => mask cs ||| 2 ^ c

def swapF {n : ℕ} (f : Fin n → Fin n) (x y : Fin n) : Fin n → Fin n :=
  fun k => f (if k = x then y else if k = y then x else k)

def newLabels {n : ℕ} (m : ℕ) (f : Fin n → Fin n) (x y : Fin n) : List ℕ :=
  (touch (swapF f x y) x y).filter fun c => !(m.testBit c)

def good {n : ℕ} (m : ℕ) (f : Fin n → Fin n) (x y : Fin n) : Bool :=
  decide (x ≠ y ∧ ∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) &&
    decide (4 ≤ (newLabels m f x y).dedup.length)

def chkM {n : ℕ} (m : ℕ) (f : Fin n → Fin n) : Bool :=
  (List.finRange n).any fun x => (List.finRange n).any fun y => good m f x y

def visit {n : ℕ} : ℕ → List (Fin n) → List (Fin n) → List (Fin n) → ℕ → (Fin n → Fin n) → Bool
  | _, [], _, _, m, f => chkM m f
  | 0, _ :: _, _, _, _, _ => false
  | fuel+1, i :: rest, avail, done, m, f => avail.all fun j =>
      visit fuel (rest.filter fun k => decide (k ≠ i ∧ k ≠ i.rev))
        (avail.filter fun v => decide (v ≠ j ∧ v ≠ j.rev))
        (i :: i.rev :: done)
        (m ||| mask ((i.rev :: done).map (lab (fun k => if k = i then j else if k = i.rev then j.rev else f k) i)) |||
          mask (done.map (lab (fun k => if k = i then j else if k = i.rev then j.rev else f k) i.rev)))
        (fun k => if k = i then j else if k = i.rev then j.rev else f k)

/-! ## Soundness -/

theorem mask_mem : ∀ (xs : List ℕ) (c : ℕ), c ∈ xs → (mask xs).testBit c = true
  | [], c, h => by simp at h
  | d :: ds, c, h => by
    simp only [mask, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | h
    · right; exact Nat.testBit_two_pow_self
    · left; exact mask_mem ds c h

theorem gap_comm (a b : ℕ) : gap a b = gap b a := by unfold gap; omega

theorem lab_comm {n : ℕ} (f : Fin n → Fin n) (i j : Fin n) : lab f i j = lab f j i := by
  unfold lab; rw [gap_comm i.val, gap_comm (f i).val]

theorem lab_congr {n : ℕ} {f g : Fin n → Fin n} {i j : Fin n} (hi : f i = g i) (hj : f j = g j) :
    lab f i j = lab g i j := by
  unfold lab; rw [hi, hj]

theorem gap_sq (a b : ℕ) : ((gap a b : ℕ) : ℤ) ^ 2 = ((a : ℤ) - b) ^ 2 := by
  unfold gap
  by_cases h : a ≤ b
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h]; ring
  · have h' : b ≤ a := by omega
    rw [Nat.sub_eq_zero_of_le h', Nat.add_zero, Nat.cast_sub h']

theorem lab_cast {n : ℕ} (f : Fin n → Fin n) (i j : Fin n) :
    ((lab f i j : ℕ) : ℤ) = ((i : ℤ) - j) ^ 2 + ((f i : ℤ) - f j) ^ 2 := by
  unfold lab; push_cast; rw [gap_sq, gap_sq]

theorem mem_colors {n : ℕ} (τ : Equiv.Perm (Fin n)) (c : ℕ) :
    ((c : ℤ) ∈ (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
        (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)) ↔
      ∃ a b : Fin n, a < b ∧ c = lab τ a b := by
  simp only [mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨a, b, hab, e⟩
    refine ⟨a, b, hab, ?_⟩
    have := lab_cast τ a b
    exact_mod_cast (this.trans e).symm
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨a, b, hab, (lab_cast τ a b).symm⟩

theorem mem_colors_of_ne {n : ℕ} (τ : Equiv.Perm (Fin n)) {a b : Fin n} (h : a ≠ b) :
    ((lab τ a b : ℕ) : ℤ) ∈ (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
        (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2) := by
  rw [mem_colors]
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨a, b, h, rfl⟩
  · exact ⟨b, a, h, lab_comm _ _ _⟩

theorem swapF_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n) :
    swapF (⇑σ) x y = ⇑(σ * Equiv.swap x y) := by
  funext k
  simp only [swapF, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]

theorem mem_touch {n : ℕ} {f : Fin n → Fin n} {x y : Fin n} {c : ℕ} (h : c ∈ touch f x y) :
    ∃ a b : Fin n, a ≠ b ∧ c = lab f a b := by
  simp only [touch, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append] at h
  obtain ⟨j, h | h⟩ := h
  · by_cases e : j = x
    · simp [e] at h
    · simp only [e, if_false, List.mem_singleton] at h
      exact ⟨x, j, Ne.symm e, h⟩
  · by_cases e : j = y
    · simp [e] at h
    · simp only [e, if_false, List.mem_singleton] at h
      exact ⟨y, j, Ne.symm e, h⟩

def Concl (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card

theorem leaf {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ)
    (hm : ∀ a b : Fin n, a ≠ b → m.testBit (lab σ a b) = true)
    (ok : chkM m σ = true) :
    ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card := by
  simp only [chkM, List.any_eq_true, List.mem_finRange, true_and] at ok
  obtain ⟨x, y, hg⟩ := ok
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨hxy, hrev⟩, hcard⟩ := hg
  refine ⟨x, y, hxy, hrev, ?_⟩
  intro colors
  have sub : (newLabels m σ x y).dedup.toFinset.image (fun c : ℕ => (c : ℤ)) ⊆ colors (σ * Equiv.swap x y) \ colors σ := by
    intro z hz
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
    have hc' : c ∈ newLabels m σ x y := List.mem_dedup.mp (List.mem_toFinset.mp hc)
    simp only [newLabels, List.mem_filter, Bool.not_eq_true'] at hc'
    obtain ⟨ht, hb⟩ := hc'
    rw [mem_sdiff]
    constructor
    · obtain ⟨a, b, hab, rfl⟩ := mem_touch ht
      rw [swapF_eq]
      exact mem_colors_of_ne _ hab
    · intro hin
      obtain ⟨a, b, hab, e⟩ := (mem_colors σ c).mp hin
      have := hm a b hab.ne
      rw [← e] at this
      rw [this] at hb
      exact Bool.noConfusion hb
  have card : ((newLabels m σ x y).dedup.toFinset.image (fun c : ℕ => (c : ℤ))).card =
      (newLabels m σ x y).dedup.length := by
    rw [card_image_of_injective _ Nat.cast_injective, List.toFinset_card_of_nodup (List.nodup_dedup _)]
  have := card_le_card sub
  omega

theorem step_sound {n : ℕ} (σ : Equiv.Perm (Fin n)) (centro : ∀ k, σ k.rev = (σ k).rev) (fuel : ℕ)
    (ih : ∀ (todo avail done : List (Fin n)) (m : ℕ) (f : Fin n → Fin n),
      (∀ k, k ∈ todo ∨ k ∈ done) → (∀ k ∈ todo, σ k ∈ avail) → (∀ k ∈ done, f k = σ k) →
      (∀ a ∈ done, ∀ b ∈ done, a ≠ b → m.testBit (lab σ a b) = true) →
      visit fuel todo avail done m f = true → Concl n σ)
    (i : Fin n) (rest avail done : List (Fin n)) (m : ℕ) (f : Fin n → Fin n)
    (cover : ∀ k, k ∈ i :: rest ∨ k ∈ done) (hav : ∀ k ∈ i :: rest, σ k ∈ avail)
    (known : ∀ k ∈ done, f k = σ k)
    (hm : ∀ a ∈ done, ∀ b ∈ done, a ≠ b → m.testBit (lab σ a b) = true)
    (next : visit fuel (rest.filter fun k => decide (k ≠ i ∧ k ≠ i.rev))
        (avail.filter fun v => decide (v ≠ σ i ∧ v ≠ (σ i).rev))
        (i :: i.rev :: done)
        (m ||| mask ((i.rev :: done).map (lab (fun k => if k = i then σ i else if k = i.rev then (σ i).rev else f k) i)) ||| mask (done.map (lab (fun k => if k = i then σ i else if k = i.rev then (σ i).rev else f k) i.rev))) (fun k => if k = i then σ i else if k = i.rev then (σ i).rev else f k) = true) :
    Concl n σ := by
  set g : Fin n → Fin n := fun k => if k = i then σ i else if k = i.rev then (σ i).rev else f k
    with hg
  have gi : g i = σ i := by simp [g]
  have gri : g i.rev = σ i.rev := by
    by_cases e : i.rev = i
    · rw [e, gi]
    · simp [g, e, centro]
  have gd : ∀ k ∈ done, g k = σ k := by
    intro k hk
    by_cases e1 : k = i
    · rw [e1, gi]
    by_cases e2 : k = i.rev
    · rw [e2, gri]
    simp [g, e1, e2, known k hk]
  have gD : ∀ k ∈ i :: i.rev :: done, g k = σ k := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact gi
    rcases List.mem_cons.mp hk with rfl | hk
    · exact gri
    · exact gd k hk
  apply ih _ _ _ _ g _ _ gD _ next
  · intro k
    rcases cover k with hk | hk
    · rcases List.mem_cons.mp hk with rfl | hk
      · right; exact List.mem_cons_self ..
      · by_cases e1 : k = i
        · right; rw [e1]; exact List.mem_cons_self ..
        by_cases e2 : k = i.rev
        · right; rw [e2]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · left; simp [hk, e1, e2]
    · right; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk)
  · intro k hk
    simp only [List.mem_filter, decide_eq_true_eq] at hk
    obtain ⟨hk, e1, e2⟩ := hk
    simp only [List.mem_filter, decide_eq_true_eq]
    refine ⟨hav k (List.mem_cons_of_mem _ hk), σ.injective.ne e1, ?_⟩
    rw [← centro]
    exact σ.injective.ne e2
  · intro a ha b hb hab
    simp only [Nat.testBit_or, Bool.or_eq_true]
    have key : ∀ a ∈ i :: i.rev :: done, ∀ b ∈ i :: i.rev :: done, a ≠ b →
        (a = i ∧ b ∈ i.rev :: done) ∨ (a = i.rev ∧ b ∈ done) ∨ (a ∈ done ∧ b ∈ done) ∨
        (b = i ∧ a ∈ i.rev :: done) ∨ (b = i.rev ∧ a ∈ done) := by
      intro a ha b hb hab
      simp only [List.mem_cons] at ha hb ⊢
      rcases ha with h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) hab
      · exact Or.inl ⟨h1, Or.inl h2⟩
      · exact Or.inl ⟨h1, Or.inr h2⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, Or.inl h1⟩)))
      · exact absurd (h1.trans h2.symm) hab
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, Or.inr h1⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    have eqab : lab σ a b = lab g a b := (lab_congr (gD a ha) (gD b hb)).symm
    have eqba : lab σ a b = lab g b a := eqab.trans (lab_comm _ _ _)
    rcases key a ha b hb hab with ⟨rfl, hb'⟩ | ⟨rfl, hb'⟩ | ⟨ha', hb'⟩ | ⟨rfl, ha'⟩ | ⟨rfl, ha'⟩
    · left; right; rw [eqab]; exact mask_mem _ _ (List.mem_map_of_mem hb')
    · right; rw [eqab]; exact mask_mem _ _ (List.mem_map_of_mem hb')
    · left; left; exact hm a ha' b hb' hab
    · left; right; rw [eqba]; exact mask_mem _ _ (List.mem_map_of_mem ha')
    · right; rw [eqba]; exact mask_mem _ _ (List.mem_map_of_mem ha')


theorem visit_sound {n : ℕ} (σ : Equiv.Perm (Fin n)) (centro : ∀ k, σ k.rev = (σ k).rev) :
    ∀ (fuel : ℕ) (todo avail done : List (Fin n)) (m : ℕ) (f : Fin n → Fin n),
    (∀ k, k ∈ todo ∨ k ∈ done) →
    (∀ k ∈ todo, σ k ∈ avail) →
    (∀ k ∈ done, f k = σ k) →
    (∀ a ∈ done, ∀ b ∈ done, a ≠ b → m.testBit (lab σ a b) = true) →
    visit fuel todo avail done m f = true →
    ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card := by
  intro fuel
  induction fuel with
  | zero =>
    intro todo avail done m f cover hav known hm ok
    cases todo with
    | nil =>
      have hf : f = ⇑σ := funext fun k => known k ((cover k).resolve_left (by simp))
      subst hf
      exact leaf σ m (fun a b hab => hm a ((cover a).resolve_left (by simp)) b
        ((cover b).resolve_left (by simp)) hab) (by simpa [visit] using ok)
    | cons => simp [visit] at ok
  | succ fuel ih =>
    intro todo avail done m f cover hav known hm ok
    cases todo with
    | nil =>
      have hf : f = ⇑σ := funext fun k => known k ((cover k).resolve_left (by simp))
      subst hf
      exact leaf σ m (fun a b hab => hm a ((cover a).resolve_left (by simp)) b
        ((cover b).resolve_left (by simp)) hab) (by simpa [visit] using ok)
    | cons i rest =>
      have hj : σ i ∈ avail := hav i (List.mem_cons_self ..)
      have next := List.all_eq_true.mp (by simpa only [visit] using ok) (σ i) hj
      exact step_sound σ centro fuel ih i rest avail done m f cover hav known hm next

theorem solve {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : Fin.revPerm * σ * Fin.revPerm = σ)
    (ok : visit n (List.finRange n) (List.finRange n) [] 0 id = true) :
    ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card := by
  have centro : ∀ k, σ k.rev = (σ k).rev := by
    intro k
    have a := DFunLike.congr_fun hσ k.rev
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev] at a
    exact a.symm
  exact visit_sound σ centro n _ _ [] 0 id (fun k => Or.inl (List.mem_finRange k))
    (fun k _ => List.mem_finRange _) (by simp) (by simp) ok

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v6 : visit (n := 6) 6 (List.finRange 6) (List.finRange 6) [] 0 id = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v8 : visit (n := 8) 8 (List.finRange 8) (List.finRange 8) [] 0 id = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v10 : visit (n := 10) 10 (List.finRange 10) (List.finRange 10) [] 0 id = true := by decide +kernel

def W12 (j : Fin 12) : Bool :=
  visit 11 ((List.finRange 12).filter fun k => decide (k ≠ 0 ∧ k ≠ (0 : Fin 12).rev))
    ((List.finRange 12).filter fun v => decide (v ≠ j ∧ v ≠ j.rev))
    [0, (0 : Fin 12).rev]
    (0 ||| mask ([(0 : Fin 12).rev].map (lab (fun k => if k = 0 then j else if k = (0 : Fin 12).rev then j.rev else id k) 0)) |||
      mask (([] : List (Fin 12)).map (lab (fun k => if k = 0 then j else if k = (0 : Fin 12).rev then j.rev else id k) (0 : Fin 12).rev)))
    (fun k => if k = 0 then j else if k = (0 : Fin 12).rev then j.rev else id k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w12_0 : W12 (0 : Fin 12) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w12_1 : W12 (1 : Fin 12) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w12_2 : W12 (2 : Fin 12) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w12_3 : W12 (3 : Fin 12) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w12_4 : W12 (4 : Fin 12) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w12_5 : W12 (5 : Fin 12) = true := by decide +kernel

theorem W12_all (j : Fin 12) (hj : j.val < 6) : W12 j = true := by
  match j, hj with
  | ⟨0, _⟩, _ => exact w12_0
  | ⟨1, _⟩, _ => exact w12_1
  | ⟨2, _⟩, _ => exact w12_2
  | ⟨3, _⟩, _ => exact w12_3
  | ⟨4, _⟩, _ => exact w12_4
  | ⟨5, _⟩, _ => exact w12_5
  | ⟨k + 6, _⟩, h => exact absurd h (by simp)

theorem centro_of {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : Fin.revPerm * σ * Fin.revPerm = σ) :
    ∀ k, σ k.rev = (σ k).rev := by
  intro k
  have a := DFunLike.congr_fun hσ k.rev
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev] at a
  exact a.symm

theorem low12 (σ : Equiv.Perm (Fin 12)) (centro : ∀ k, σ k.rev = (σ k).rev) (h0 : (σ 0).val < 6) :
    Concl 12 σ :=
  step_sound σ centro 11 (visit_sound σ centro 11) 0 (List.finRange 12) (List.finRange 12) [] 0 id
    (fun k => Or.inl (List.mem_cons_of_mem _ (List.mem_finRange k))) (fun k _ => List.mem_finRange _)
    (by simp) (by simp) (W12_all (σ 0) h0)

theorem colors_rev {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
        (fun p => ((p.1 : ℤ) - p.2)^2 + ((((Fin.revPerm * ρ : Equiv.Perm (Fin n)) p.1 : ℕ) : ℤ) - (((Fin.revPerm * ρ : Equiv.Perm (Fin n)) p.2 : ℕ) : ℤ))^2) =
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
        (fun p => ((p.1 : ℤ) - p.2)^2 + ((ρ p.1 : ℤ) - ρ p.2)^2) := by
  apply Finset.image_congr
  intro p _
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
  have h1 := (ρ p.1).isLt
  have h2 := (ρ p.2).isLt
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

theorem solve12 (σ : Equiv.Perm (Fin 12)) (hσ : Fin.revPerm * σ * Fin.revPerm = σ) : Concl 12 σ := by
  have centro := centro_of σ hσ
  by_cases h0 : (σ 0).val < 6
  · exact low12 σ centro h0
  · let τ : Equiv.Perm (Fin 12) := Fin.revPerm * σ
    have cτ : ∀ k, τ k.rev = (τ k).rev := by
      intro k
      simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply, centro]
    have hτ : (τ 0).val < 6 := by
      simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
      omega
    obtain ⟨x, y, h1, h2, h3⟩ := low12 τ cτ hτ
    refine ⟨x, y, h1, h2, ?_⟩
    simp only at h3 ⊢
    rw [show τ * Equiv.swap x y = Fin.revPerm * (σ * Equiv.swap x y) from mul_assoc _ _ _] at h3
    rw [colors_rev, colors_rev] at h3
    exact h3

end A320574Small

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hev h6 h13 σ hσ
  have hn : n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 := by
    obtain ⟨k, rfl⟩ := hev
    omega
  rcases hn with rfl | rfl | rfl | rfl
  · exact A320574Small.solve σ hσ A320574Small.v6
  · exact A320574Small.solve σ hσ A320574Small.v8
  · exact A320574Small.solve σ hσ A320574Small.v10
  · exact A320574Small.solve12 σ hσ
