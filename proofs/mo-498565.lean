import OMAStatements.S_mo_498565
import Mathlib

namespace E15b
open OMA.S_mo_498565

theorem extCount_conj {n : ℕ} (σ π : Equiv.Perm (Fin n)) :
    extCount n (π * σ * π⁻¹) = extCount n σ := by
  unfold extCount
  apply Finset.card_bij' (fun τ _ => π⁻¹ * τ * π) (fun τ _ => π * τ * π⁻¹)
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    intro i
    have h := hτ (π i)
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply, ne_eq] at h ⊢
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
    exact h
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    intro i
    have h := hτ (π⁻¹ i)
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply, ne_eq] at h ⊢
    constructor
    · intro he; apply h.1; rw [Equiv.eq_symm_apply]; exact he
    · intro he; apply h.2; exact π.injective he
  · intro τ _; simp [mul_assoc]
  · intro τ _; simp [mul_assoc]

theorem ext_of_ct {n : ℕ} (σ ρ : Equiv.Perm (Fin n)) (h : σ.cycleType = ρ.cycleType) :
    extCount n σ = extCount n ρ := by
  rw [← Equiv.Perm.isConj_iff_cycleType_eq] at h
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  rw [← hc, extCount_conj]

theorem ct_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : ∀ i, σ i ≠ i) : σ.cycleType.sum = n := by
  rw [Equiv.Perm.sum_cycleType]
  have : σ.support = Finset.univ := by
    ext i; simp [Equiv.Perm.mem_support, h i]
  rw [this, Finset.card_univ, Fintype.card_fin]

theorem ms_list (l : List ℕ) (h2 : ∀ a ∈ l, 2 ≤ a) (n : ℕ) (hs : l.sum = n) (hn : n ≤ 8) :
    (l = [] ∧ n = 0) ∨ (∃ a, l = [a] ∧ a = n) ∨ (∃ a b, l = [a, b] ∧ 2 ≤ a ∧ 2 ≤ b ∧ a + b = n) ∨
    (∃ a b c, l = [a, b, c] ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ a + b + c = n) ∨
    (∃ a b c d, l = [a, b, c, d] ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ 2 ≤ d ∧ a + b + c + d = n) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
  · left; simp at hs; exact ⟨rfl, hs.symm⟩
  · right; left; simp at hs; exact ⟨a, rfl, hs⟩
  · right; right; left
    simp at hs h2
    exact ⟨a, b, rfl, h2.1, h2.2, hs⟩
  · right; right; right; left
    simp at hs h2
    exact ⟨a, b, c, rfl, h2.1, h2.2.1, h2.2.2, by omega⟩
  · right; right; right; right
    simp at hs h2
    exact ⟨a, b, c, d, rfl, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, by omega⟩
  · exfalso
    simp at hs h2
    omega

theorem ms8 (m : Multiset ℕ) (h2 : ∀ a ∈ m, 2 ≤ a) (hs : m.sum = 8) :
    m = {8} ∨ m = {6, 2} ∨ m = {5, 3} ∨ m = {4, 4} ∨ m = {4, 2, 2} ∨ m = {3, 3, 2} ∨
      m = {2, 2, 2, 2} := by
  have h2' : ∀ a ∈ m.toList, 2 ≤ a := fun a ha => h2 a (by simpa using ha)
  have hs' : m.toList.sum = 8 := by rw [← Multiset.sum_coe, Multiset.coe_toList, hs]
  rw [← Multiset.coe_toList m]
  rcases ms_list m.toList h2' 8 hs' le_rfl with ⟨_, h⟩ | ⟨a, hl, ha⟩ | ⟨a, b, hl, ha, hb, hab⟩ |
      ⟨a, b, c, hl, ha, hb, hc, habc⟩ | ⟨a, b, c, d, hl, ha, hb, hc, hd, habcd⟩
  · omega
  · rw [hl, ha]; decide
  · rw [hl]
    have : a ≤ 6 := by omega
    obtain rfl : b = 8 - a := by omega
    interval_cases a <;> decide
  · rw [hl]
    have : a ≤ 4 := by omega
    have : b ≤ 4 := by omega
    obtain rfl : c = 8 - a - b := by omega
    interval_cases a <;> interval_cases b <;> first | decide | omega
  · rw [hl]
    obtain rfl : a = 2 := by omega
    obtain rfl : b = 2 := by omega
    obtain rfl : c = 2 := by omega
    obtain rfl : d = 2 := by omega
    decide

theorem ms7 (m : Multiset ℕ) (h2 : ∀ a ∈ m, 2 ≤ a) (hs : m.sum = 7) :
    m = {7} ∨ m = {5, 2} ∨ m = {4, 3} ∨ m = {3, 2, 2} := by
  have h2' : ∀ a ∈ m.toList, 2 ≤ a := fun a ha => h2 a (by simpa using ha)
  have hs' : m.toList.sum = 7 := by rw [← Multiset.sum_coe, Multiset.coe_toList, hs]
  rw [← Multiset.coe_toList m]
  rcases ms_list m.toList h2' 7 hs' (by norm_num) with ⟨_, h⟩ | ⟨a, hl, ha⟩ | ⟨a, b, hl, ha, hb, hab⟩ |
      ⟨a, b, c, hl, ha, hb, hc, habc⟩ | ⟨a, b, c, d, hl, ha, hb, hc, hd, habcd⟩
  · omega
  · rw [hl, ha]; decide
  · rw [hl]
    have : a ≤ 5 := by omega
    obtain rfl : b = 7 - a := by omega
    interval_cases a <;> decide
  · rw [hl]
    have : a ≤ 3 := by omega
    have : b ≤ 3 := by omega
    obtain rfl : c = 7 - a - b := by omega
    interval_cases a <;> interval_cases b <;> first | decide | omega
  · omega

theorem ct_classify8 (σ : Equiv.Perm (Fin 8)) (h : ∀ i, σ i ≠ i) :
    σ.cycleType = {8} ∨ σ.cycleType = {6, 2} ∨ σ.cycleType = {5, 3} ∨ σ.cycleType = {4, 4} ∨
      σ.cycleType = {4, 2, 2} ∨ σ.cycleType = {3, 3, 2} ∨ σ.cycleType = {2, 2, 2, 2} :=
  ms8 _ (fun _ ha => Equiv.Perm.two_le_of_mem_cycleType ha) (ct_sum σ h)

theorem ct_classify7 (σ : Equiv.Perm (Fin 7)) (h : ∀ i, σ i ≠ i) :
    σ.cycleType = {7} ∨ σ.cycleType = {5, 2} ∨ σ.cycleType = {4, 3} ∨ σ.cycleType = {3, 2, 2} :=
  ms7 _ (fun _ ha => Equiv.Perm.two_le_of_mem_cycleType ha) (ct_sum σ h)

theorem count_eq (n : ℕ) (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P]
    (Q : List (Fin n) → Bool) (hPQ : ∀ τ : Equiv.Perm (Fin n), P τ ↔ Q (List.ofFn τ) = true) :
    (Finset.univ.filter P).card = ((List.finRange n).permutations'.filter Q).length := by
  have hnd : ((List.finRange n).permutations'.filter Q).Nodup :=
    List.Nodup.filter _ ((List.permutations_perm_permutations' _).nodup_iff.mp
      (List.nodup_permutations _ (List.nodup_finRange n)))
  rw [← List.toFinset_card_of_nodup hnd]
  have hinj : Function.Injective (fun τ : Equiv.Perm (Fin n) => List.ofFn τ) := by
    intro a b h
    exact Equiv.ext (fun i => congrFun (List.ofFn_injective h) i)
  rw [← Finset.card_map ⟨fun τ : Equiv.Perm (Fin n) => List.ofFn τ, hinj⟩]
  congr 1
  ext l
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
    List.mem_toFinset, List.mem_filter, List.mem_permutations']
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨?_, (hPQ τ).mp hτ⟩
    rw [List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr τ.injective) (List.nodup_finRange n)]
    intro a
    simp only [List.mem_ofFn, List.mem_finRange, iff_true]
    exact ⟨τ.symm a, by simp⟩
  · rintro ⟨hl, hq⟩
    have hlen : l.length = n := by rw [hl.length_eq, List.length_finRange]
    have hnodup : l.Nodup := hl.nodup_iff.mpr (List.nodup_finRange n)
    let g : Fin n → Fin n := fun i => l[i.val]'(by rw [hlen]; exact i.2)
    have ginj : Function.Injective g := by
      intro i j h
      have := (List.Nodup.getElem_inj_iff hnodup).mp h
      exact Fin.ext this
    let τ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp ginj)
    have hτ : List.ofFn τ = l := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 h2
        simp [τ, g]
    refine ⟨τ, ?_, hτ⟩
    rw [hPQ, hτ]; exact hq

def Qs (n : ℕ) (σ : Equiv.Perm (Fin n)) (l : List (Fin n)) : Bool :=
  decide (∀ i : Fin n, l[i.val]? ≠ some i ∧ l[i.val]? ≠ some (σ i))

theorem extCount_list (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    extCount n σ = ((List.finRange n).permutations'.filter (Qs n σ)).length := by
  unfold extCount
  apply count_eq
  intro τ
  simp [Qs]

def mk8 (f g : Fin 8 → Fin 8) (h1 : ∀ i, g (f i) = i) (h2 : ∀ i, f (g i) = i) : Equiv.Perm (Fin 8) :=
  ⟨f, g, h1, h2⟩

def mk7 (f g : Fin 7 → Fin 7) (h1 : ∀ i, g (f i) = i) (h2 : ∀ i, f (g i) = i) : Equiv.Perm (Fin 7) :=
  ⟨f, g, h1, h2⟩

def r8 : Equiv.Perm (Fin 8) := mk8 ![1, 2, 3, 4, 5, 6, 7, 0] ![7, 0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
def r62 : Equiv.Perm (Fin 8) := mk8 ![1, 2, 3, 4, 5, 0, 7, 6] ![5, 0, 1, 2, 3, 4, 7, 6] (by decide) (by decide)
def r53 : Equiv.Perm (Fin 8) := mk8 ![1, 2, 3, 4, 0, 6, 7, 5] ![4, 0, 1, 2, 3, 7, 5, 6] (by decide) (by decide)
def r44 : Equiv.Perm (Fin 8) := mk8 ![1, 2, 3, 0, 5, 6, 7, 4] ![3, 0, 1, 2, 7, 4, 5, 6] (by decide) (by decide)
def r422 : Equiv.Perm (Fin 8) := mk8 ![1, 2, 3, 0, 5, 4, 7, 6] ![3, 0, 1, 2, 5, 4, 7, 6] (by decide) (by decide)
def r332 : Equiv.Perm (Fin 8) := mk8 ![1, 2, 0, 4, 5, 3, 7, 6] ![2, 0, 1, 5, 3, 4, 7, 6] (by decide) (by decide)
def r2222 : Equiv.Perm (Fin 8) := mk8 ![1, 0, 3, 2, 5, 4, 7, 6] ![1, 0, 3, 2, 5, 4, 7, 6] (by decide) (by decide)
def s7 : Equiv.Perm (Fin 7) := mk7 ![1, 2, 3, 4, 5, 6, 0] ![6, 0, 1, 2, 3, 4, 5] (by decide) (by decide)
def s52 : Equiv.Perm (Fin 7) := mk7 ![1, 2, 3, 4, 0, 6, 5] ![4, 0, 1, 2, 3, 6, 5] (by decide) (by decide)
def s43 : Equiv.Perm (Fin 7) := mk7 ![1, 2, 3, 0, 5, 6, 4] ![3, 0, 1, 2, 6, 4, 5] (by decide) (by decide)
def s322 : Equiv.Perm (Fin 7) := mk7 ![1, 2, 0, 4, 3, 6, 5] ![2, 0, 1, 4, 3, 6, 5] (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem c8 : r8.cycleType = {8} := by decide +kernel
set_option maxRecDepth 100000 in
theorem c62 : r62.cycleType = {6, 2} := by decide +kernel
set_option maxRecDepth 100000 in
theorem c53 : r53.cycleType = {5, 3} := by decide +kernel
set_option maxRecDepth 100000 in
theorem c44 : r44.cycleType = {4, 4} := by decide +kernel
set_option maxRecDepth 100000 in
theorem c422 : r422.cycleType = {4, 2, 2} := by decide +kernel
set_option maxRecDepth 100000 in
theorem c332 : r332.cycleType = {3, 3, 2} := by decide +kernel
set_option maxRecDepth 100000 in
theorem c2222 : r2222.cycleType = {2, 2, 2, 2} := by decide +kernel
set_option maxRecDepth 100000 in
theorem d7 : s7.cycleType = {7} := by decide +kernel
set_option maxRecDepth 100000 in
theorem d52 : s52.cycleType = {5, 2} := by decide +kernel
set_option maxRecDepth 100000 in
theorem d43 : s43.cycleType = {4, 3} := by decide +kernel
set_option maxRecDepth 100000 in
theorem d322 : s322.cycleType = {3, 2, 2} := by decide +kernel

set_option maxRecDepth 100000 in
theorem v8 : extCount 8 r8 = 4738 := by rw [extCount_list]; decide +kernel
set_option maxRecDepth 100000 in
theorem v62 : extCount 8 r62 = 4740 := by rw [extCount_list]; decide +kernel
set_option maxRecDepth 100000 in
theorem v53 : extCount 8 r53 = 4738 := by rw [extCount_list]; decide +kernel
set_option maxRecDepth 100000 in
theorem v44 : extCount 8 r44 = 4740 := by rw [extCount_list]; decide +kernel
set_option maxRecDepth 100000 in
theorem v422 : extCount 8 r422 = 4744 := by rw [extCount_list]; decide +kernel
set_option maxRecDepth 100000 in
theorem v332 : extCount 8 r332 = 4740 := by rw [extCount_list]; decide +kernel
set_option maxRecDepth 100000 in
theorem v2222 : extCount 8 r2222 = 4752 := by rw [extCount_list]; decide +kernel
set_option maxRecDepth 100000 in
theorem w7 : extCount 7 s7 = 579 := by rw [extCount_list]; decide +kernel
set_option maxRecDepth 100000 in
theorem w52 : extCount 7 s52 = 580 := by rw [extCount_list]; decide +kernel
set_option maxRecDepth 100000 in
theorem w43 : extCount 7 s43 = 578 := by rw [extCount_list]; decide +kernel
set_option maxRecDepth 100000 in
theorem w322 : extCount 7 s322 = 580 := by rw [extCount_list]; decide +kernel

set_option maxRecDepth 100000 in
theorem der2222 : ∀ i, r2222 i ≠ i := by decide +kernel
set_option maxRecDepth 100000 in
theorem der8 : ∀ i, r8 i ≠ i := by decide +kernel

theorem bounds8 (σ : Equiv.Perm (Fin 8)) (hσ : ∀ i, σ i ≠ i) :
    4738 ≤ extCount 8 σ ∧ extCount 8 σ ≤ 4752 := by
  rcases ct_classify8 σ hσ with h | h | h | h | h | h | h
  · rw [ext_of_ct σ r8 (h.trans c8.symm), v8]; norm_num
  · rw [ext_of_ct σ r62 (h.trans c62.symm), v62]; norm_num
  · rw [ext_of_ct σ r53 (h.trans c53.symm), v53]; norm_num
  · rw [ext_of_ct σ r44 (h.trans c44.symm), v44]; norm_num
  · rw [ext_of_ct σ r422 (h.trans c422.symm), v422]; norm_num
  · rw [ext_of_ct σ r332 (h.trans c332.symm), v332]; norm_num
  · rw [ext_of_ct σ r2222 (h.trans c2222.symm), v2222]; norm_num

theorem bounds7 (σ : Equiv.Perm (Fin 7)) (hσ : ∀ i, σ i ≠ i) : 578 ≤ extCount 7 σ := by
  rcases ct_classify7 σ hσ with h | h | h | h
  · rw [ext_of_ct σ s7 (h.trans d7.symm), w7]; norm_num
  · rw [ext_of_ct σ s52 (h.trans d52.symm), w52]; norm_num
  · rw [ext_of_ct σ s43 (h.trans d43.symm), w43]
  · rw [ext_of_ct σ s322 (h.trans d322.symm), w322]; norm_num

end E15b

open OMA.S_mo_498565 E15b in
theorem OMA.solution : type_of% @OMA.S_mo_498565.main := by
  refine ⟨⟨⟨r2222, der2222, v2222⟩, ?_⟩, ⟨⟨r8, der8, v8⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro m ⟨σ, hσ, rfl⟩; exact (bounds8 σ hσ).2
  · rintro m ⟨σ, hσ, rfl⟩; exact (bounds8 σ hσ).1
  · intro σ _ h; rw [ext_of_ct σ r2222 (h.trans c2222.symm), v2222]
  · intro σ _ h
    rcases h with h | h
    · rw [ext_of_ct σ r8 (h.trans c8.symm), v8]
    · rw [ext_of_ct σ r53 (h.trans c53.symm), v53]
  · intro σ τ hσ hτ h1 h2
    rw [ext_of_ct σ s43 (h1.trans d43.symm), w43, ext_of_ct τ s7 (h2.trans d7.symm), w7]
    refine ⟨fun ρ hρ => ?_, by norm_num⟩
    exact bounds7 ρ hρ
