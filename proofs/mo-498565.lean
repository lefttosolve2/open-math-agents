import OMAStatements.S_mo_498565

namespace OMA.P498565

open Finset

section gen
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Number of injective assignments of the positions `L` avoiding `U`. -/
def cnt : List (α → Bool) → Finset α → ℕ
  | [], _ => 1
  | p :: L, U => ∑ a ∈ univ.filter (fun a => p a = true ∧ a ∉ U), cnt L (insert a U)

/-- The assignments themselves. -/
def G : List (α → Bool) → Finset α → Finset (List α)
  | [], _ => {[]}
  | p :: L, U => (univ.filter (fun a => p a = true ∧ a ∉ U)).biUnion
      (fun a => (G L (insert a U)).map ⟨List.cons a, List.cons_injective⟩)

theorem card_G : ∀ (L : List (α → Bool)) (U : Finset α), (G L U).card = cnt L U
  | [], U => by simp [G, cnt]
  | p :: L, U => by
    rw [G, cnt, card_biUnion]
    · refine sum_congr rfl fun a _ => ?_
      rw [card_map, card_G L]
    · intro a _ b _ hab
      rw [Function.onFun, disjoint_left]
      intro v hva hvb
      simp only [mem_map, Function.Embedding.coeFn_mk] at hva hvb
      obtain ⟨w, -, rfl⟩ := hva
      obtain ⟨w2, -, h⟩ := hvb
      exact hab (List.cons_eq_cons.mp h).1.symm

theorem mem_G : ∀ (L : List (α → Bool)) (U : Finset α) (v : List α),
    v ∈ G L U ↔ List.Forall₂ (fun p a => p a = true) L v ∧ v.Nodup ∧ ∀ x ∈ v, x ∉ U
  | [], U, v => by
    cases v <;> simp [G]
  | p :: L, U, v => by
    cases v with
    | nil => simp [G]
    | cons a w =>
      simp only [G, mem_biUnion, mem_filter, mem_univ, true_and, mem_map,
        Function.Embedding.coeFn_mk, List.forall₂_cons, List.nodup_cons, List.mem_cons,
        forall_eq_or_imp]
      constructor
      · rintro ⟨b, ⟨hb, hbU⟩, w2, hw2, h⟩
        obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp h
        obtain ⟨h1, h2, h3⟩ := (mem_G L _ _).mp hw2
        exact ⟨⟨hb, h1⟩, ⟨fun hm => (h3 b hm) (mem_insert_self _ _), h2⟩, hbU,
          fun x hx hxU => h3 x hx (mem_insert_of_mem hxU)⟩
      · rintro ⟨⟨hb, h1⟩, ⟨ha, h2⟩, haU, h3⟩
        refine ⟨a, ⟨hb, haU⟩, w, (mem_G L _ _).mpr ⟨h1, h2, fun x hx hxU => ?_⟩, rfl⟩
        rcases mem_insert.mp hxU with rfl | hxU
        · exact ha hx
        · exact h3 x hx hxU

end gen

def preds (n : ℕ) (σ : Equiv.Perm (Fin n)) : List (Fin n → Bool) :=
  List.ofFn (fun i a => decide (a ≠ i ∧ a ≠ σ i))

theorem ext_eq_cnt (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    OMA.S_mo_498565.extCount n σ = cnt (preds n σ) ∅ := by
  rw [← card_G, OMA.S_mo_498565.extCount]
  refine card_bij (fun (τ : Equiv.Perm (Fin n)) _ => List.ofFn (⇑τ)) ?_ ?_ ?_
  · intro τ hτ
    rw [mem_filter] at hτ
    rw [mem_G]
    refine ⟨?_, List.nodup_ofFn.mpr τ.injective, by simp⟩
    rw [preds, List.forall₂_iff_get]
    refine ⟨by simp, fun i h1 h2 => ?_⟩
    simpa using hτ.2 ⟨i, by simpa using h1⟩
  · intro a _ b _ h
    exact Equiv.ext (congrFun (List.ofFn_injective h))
  · intro v hv
    rw [mem_G] at hv
    obtain ⟨h1, h2, -⟩ := hv
    have hlen : v.length = n := by rw [← h1.length_eq]; simp [preds]
    let f : Fin n → Fin n := fun i => v.get (i.cast hlen.symm)
    have hf : Function.Injective f := by
      intro i j hij
      have := h2.injective_get hij
      ext; simpa using congrArg Fin.val this
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_univ _, fun i => ?_⟩
      rw [List.forall₂_iff_get] at h1
      have := h1.2 i.1 (by simp [preds]) (by omega)
      simpa [preds, f] using this
    · apply List.ext_get <;> simp [f, hlen]

theorem ext_conj (n : ℕ) (σ π : Equiv.Perm (Fin n)) :
    OMA.S_mo_498565.extCount n (π * σ * π⁻¹) = OMA.S_mo_498565.extCount n σ := by
  unfold OMA.S_mo_498565.extCount
  symm
  refine card_bij (fun (τ : Equiv.Perm (Fin n)) _ => π * τ * π⁻¹) ?_ ?_ ?_
  · intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    intro i
    have := hτ (π⁻¹ i)
    simp only [Equiv.Perm.mul_apply, ne_eq] at this ⊢
    constructor
    · intro h; apply this.1
      have := congrArg (fun x => (π⁻¹ : Equiv.Perm (Fin n)) x) h
      simpa using this
    · intro h; apply this.2
      have := congrArg (fun x => (π⁻¹ : Equiv.Perm (Fin n)) x) h
      simpa using this
  · intro a _ b _ h
    simpa using h
  · intro τ hτ
    refine ⟨π⁻¹ * τ * π, ?_, by group⟩
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    intro i
    have := hτ (π i)
    simp only [Equiv.Perm.mul_apply, ne_eq] at this ⊢
    constructor
    · intro h; apply this.1
      have := congrArg (fun x => π x) h
      simpa using this
    · intro h; apply this.2
      have := congrArg (fun x => π x) h
      simpa using this

theorem ext_of_type {n : ℕ} (σ r : Equiv.Perm (Fin n)) (h : σ.cycleType = r.cycleType) :
    OMA.S_mo_498565.extCount n σ = OMA.S_mo_498565.extCount n r := by
  obtain ⟨π, hπ⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr h.symm)
  rw [← hπ, ext_conj]

/-- Multisets of parts `≥ 2` with the given sum, for sums up to 8. -/
def parts : ℕ → List (Multiset ℕ)
  | 0 => [0]
  | 2 => [{2}]
  | 3 => [{3}]
  | 4 => [{4}, {2, 2}]
  | 5 => [{5}, {3, 2}]
  | 6 => [{6}, {4, 2}, {3, 3}, {2, 2, 2}]
  | 7 => [{7}, {5, 2}, {4, 3}, {3, 2, 2}]
  | 8 => [{8}, {6, 2}, {5, 3}, {4, 4}, {4, 2, 2}, {3, 3, 2}, {2, 2, 2, 2}]
  | _ => []

theorem parts_step0 : ∀ m ∈ List.range 9, ∀ a ∈ List.range 9, ∀ t ∈ parts m,
    (2 ≤ a ∧ a + m ≤ 8) → a ::ₘ t ∈ parts (a + m) := by decide

theorem parts_step (m : ℕ) (hm : m < 9) (a : ℕ) (ha9 : a < 9) (ha : 2 ≤ a) (h8 : a + m ≤ 8)
    (t : Multiset ℕ) (ht : t ∈ parts m) : a ::ₘ t ∈ parts (a + m) :=
  parts_step0 m (List.mem_range.mpr hm) a (List.mem_range.mpr ha9) t ht ⟨ha, h8⟩

theorem classify (s : Multiset ℕ) (h2 : ∀ x ∈ s, 2 ≤ x) (h8 : s.sum ≤ 8) :
    s ∈ parts s.sum := by
  induction s using Multiset.induction_on with
  | empty => decide
  | cons a t ih =>
    rw [Multiset.sum_cons] at h8 ⊢
    have ha := h2 a (Multiset.mem_cons_self _ _)
    exact parts_step t.sum (by omega) a (by omega) ha h8 t
      (ih (fun x hx => h2 x (Multiset.mem_cons_of_mem hx)) (by omega))

theorem type_mem {n : ℕ} (hn : n ≤ 8) (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i ≠ i) :
    σ.cycleType ∈ parts n := by
  have hs : σ.support = univ := by
    ext x; simp [Equiv.Perm.mem_support, hσ x]
  have hsum : σ.cycleType.sum = n := by
    rw [Equiv.Perm.sum_cycleType, hs, card_univ, Fintype.card_fin]
  have := classify σ.cycleType (fun x hx => Equiv.Perm.two_le_of_mem_cycleType hx) (by omega)
  rwa [hsum] at this

def r8a : Equiv.Perm (Fin 8) := ⟨![1,2,3,4,5,6,7,0], ![7,0,1,2,3,4,5,6], by decide, by decide⟩
def r8b : Equiv.Perm (Fin 8) := ⟨![1,2,3,4,5,0,7,6], ![5,0,1,2,3,4,7,6], by decide, by decide⟩
def r8c : Equiv.Perm (Fin 8) := ⟨![1,2,3,4,0,6,7,5], ![4,0,1,2,3,7,5,6], by decide, by decide⟩
def r8d : Equiv.Perm (Fin 8) := ⟨![1,2,3,0,5,6,7,4], ![3,0,1,2,7,4,5,6], by decide, by decide⟩
def r8e : Equiv.Perm (Fin 8) := ⟨![1,2,3,0,5,4,7,6], ![3,0,1,2,5,4,7,6], by decide, by decide⟩
def r8f : Equiv.Perm (Fin 8) := ⟨![1,2,0,4,5,3,7,6], ![2,0,1,5,3,4,7,6], by decide, by decide⟩
def r8g : Equiv.Perm (Fin 8) := ⟨![1,0,3,2,5,4,7,6], ![1,0,3,2,5,4,7,6], by decide, by decide⟩
def r7a : Equiv.Perm (Fin 7) := ⟨![1,2,3,4,5,6,0], ![6,0,1,2,3,4,5], by decide, by decide⟩
def r7b : Equiv.Perm (Fin 7) := ⟨![1,2,3,4,0,6,5], ![4,0,1,2,3,6,5], by decide, by decide⟩
def r7c : Equiv.Perm (Fin 7) := ⟨![1,2,3,0,5,6,4], ![3,0,1,2,6,4,5], by decide, by decide⟩
def r7d : Equiv.Perm (Fin 7) := ⟨![1,2,0,4,3,6,5], ![2,0,1,4,3,6,5], by decide, by decide⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem t8a : r8a.cycleType = {8} := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem t8b : r8b.cycleType = {6, 2} := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem t8c : r8c.cycleType = {5, 3} := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem t8d : r8d.cycleType = {4, 4} := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem t8e : r8e.cycleType = {4, 2, 2} := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem t8f : r8f.cycleType = {3, 3, 2} := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem t8g : r8g.cycleType = {2, 2, 2, 2} := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem t7a : r7a.cycleType = {7} := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem t7b : r7b.cycleType = {5, 2} := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem t7c : r7c.cycleType = {4, 3} := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem t7d : r7d.cycleType = {3, 2, 2} := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem c8a : cnt (preds 8 r8a) ∅ = 4738 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem c8b : cnt (preds 8 r8b) ∅ = 4740 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem c8c : cnt (preds 8 r8c) ∅ = 4738 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem c8d : cnt (preds 8 r8d) ∅ = 4740 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem c8e : cnt (preds 8 r8e) ∅ = 4744 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem c8f : cnt (preds 8 r8f) ∅ = 4740 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem c8g : cnt (preds 8 r8g) ∅ = 4752 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem c7a : cnt (preds 7 r7a) ∅ = 579 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem c7b : cnt (preds 7 r7b) ∅ = 580 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem c7c : cnt (preds 7 r7c) ∅ = 578 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem c7d : cnt (preds 7 r7d) ∅ = 580 := by decide +kernel

theorem val8 (σ : Equiv.Perm (Fin 8)) (hσ : ∀ i, σ i ≠ i) :
    4738 ≤ OMA.S_mo_498565.extCount 8 σ ∧ OMA.S_mo_498565.extCount 8 σ ≤ 4752 ∧
    (σ.cycleType = {2, 2, 2, 2} → OMA.S_mo_498565.extCount 8 σ = 4752) ∧
    (σ.cycleType = {8} ∨ σ.cycleType = {5, 3} → OMA.S_mo_498565.extCount 8 σ = 4738) := by
  have h := type_mem (by norm_num) σ hσ
  simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h
  · rw [ext_of_type σ r8a (h.trans t8a.symm), ext_eq_cnt, c8a]; simp only [h]; decide
  · rw [ext_of_type σ r8b (h.trans t8b.symm), ext_eq_cnt, c8b]; simp only [h]; decide
  · rw [ext_of_type σ r8c (h.trans t8c.symm), ext_eq_cnt, c8c]; simp only [h]; decide
  · rw [ext_of_type σ r8d (h.trans t8d.symm), ext_eq_cnt, c8d]; simp only [h]; decide
  · rw [ext_of_type σ r8e (h.trans t8e.symm), ext_eq_cnt, c8e]; simp only [h]; decide
  · rw [ext_of_type σ r8f (h.trans t8f.symm), ext_eq_cnt, c8f]; simp only [h]; decide
  · rw [ext_of_type σ r8g (h.trans t8g.symm), ext_eq_cnt, c8g]; simp only [h]; decide

theorem val7 (σ : Equiv.Perm (Fin 7)) (hσ : ∀ i, σ i ≠ i) :
    578 ≤ OMA.S_mo_498565.extCount 7 σ ∧
    (σ.cycleType = {4, 3} → OMA.S_mo_498565.extCount 7 σ = 578) ∧
    (σ.cycleType = {7} → OMA.S_mo_498565.extCount 7 σ = 579) := by
  have h := type_mem (by norm_num) σ hσ
  simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · rw [ext_of_type σ r7a (h.trans t7a.symm), ext_eq_cnt, c7a]; simp only [h]; decide
  · rw [ext_of_type σ r7b (h.trans t7b.symm), ext_eq_cnt, c7b]; simp only [h]; decide
  · rw [ext_of_type σ r7c (h.trans t7c.symm), ext_eq_cnt, c7c]; simp only [h]; decide
  · rw [ext_of_type σ r7d (h.trans t7d.symm), ext_eq_cnt, c7d]; simp only [h]; decide

end OMA.P498565

open OMA.P498565 in
theorem OMA.solution : type_of% @OMA.S_mo_498565.main := by
  refine ⟨⟨⟨r8g, by decide, ?_⟩, ?_⟩, ⟨⟨r8a, by decide, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · rw [ext_eq_cnt, c8g]
  · rintro m ⟨σ, hσ, rfl⟩; exact (val8 σ hσ).2.1
  · rw [ext_eq_cnt, c8a]
  · rintro m ⟨σ, hσ, rfl⟩; exact (val8 σ hσ).1
  · intro σ hσ ht; exact (val8 σ hσ).2.2.1 ht
  · intro σ hσ ht; exact (val8 σ hσ).2.2.2 ht
  · intro σ τ hσ hτ hσt hτt
    refine ⟨fun ρ hρ => ?_, ?_⟩
    · rw [(val7 σ hσ).2.1 hσt]; exact (val7 ρ hρ).1
    · rw [(val7 σ hσ).2.1 hσt, (val7 τ hτ).2.2 hτt]; norm_num
