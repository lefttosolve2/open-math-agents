import OMAStatements.S_mo_222569

namespace OMAAux

open TopologicalSpace

variable {n : ℕ}

abbrev E (n : ℕ) := Fin n → ℝ

abbrev BB (n : ℕ) := ↥(countableBasis (E n))

abbrev FT (n : ℕ) := Finset (Fin n) → Finset (BB n)

noncomputable def supp (x : E n) : Finset (Fin n) := Finset.univ.filter (fun i => 0 < x i)

def Phi (F : FT n) : Set (E n) := {x | ∃ b ∈ F (supp x), x ∈ (b : Set (E n))}

example : Countable (FT n) := inferInstance
example : Countable (Σ K : ℕ, Fin K → FT n) := inferInstance

theorem geomLemma (A : Set (E n)) (hA : A ⊆ stdSimplex ℝ (Fin n)) (t : ℝ) (ht0 : 0 < t) (_ht1 : t < 1) :
    ∃ F : FT n, (∀ a ∈ A, a ∈ Phi F) ∧
      (∀ x ∈ stdSimplex ℝ (Fin n), x ∈ Phi F → ∃ a ∈ A, ∀ i, (1 - t) * a i ≤ x i) := by
  classical
  let K : Finset (Fin n) → Set (E n) := fun T => {a | a ∈ A ∧ supp a = T}
  let O : E n → Set (E n) := fun p => {y | ∀ i, 0 < p i → (1 - t) * p i < y i}
  have hOopen : ∀ p, IsOpen (O p) := by
    intro p
    have : O p = ⋂ i, {y : E n | 0 < p i → (1 - t) * p i < y i} := by ext; simp [O]
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    by_cases h : 0 < p i
    · simp only [h, true_implies]
      exact isOpen_lt continuous_const (continuous_apply i)
    · simp [h]
  have hpO : ∀ p, p ∈ O p := by
    intro p i hi
    nlinarith
  have key : ∀ T, ∃ u : Finset {b : BB n // ∃ p ∈ closure (K T), (b : Set (E n)) ⊆ O p},
      closure (K T) ⊆ ⋃ i ∈ u, ((i.1 : BB n) : Set (E n)) := by
    intro T
    have hc : IsCompact (closure (K T)) :=
      (isCompact_stdSimplex ℝ (Fin n)).of_isClosed_subset isClosed_closure
        (closure_minimal (fun a ha => hA ha.1) (isClosed_stdSimplex ℝ (Fin n)))
    refine hc.elim_finite_subcover
      (fun i : {b : BB n // ∃ p ∈ closure (K T), (b : Set (E n)) ⊆ O p} => ((i.1 : BB n) : Set (E n)))
      (fun i => isOpen_of_mem_countableBasis i.1.2) ?_
    · intro p hp
      obtain ⟨v, hv, hpv, hvO⟩ := (isBasis_countableBasis (E n)).exists_subset_of_mem_open
        (hpO p) (hOopen p)
      exact Set.mem_iUnion.2 ⟨⟨⟨v, hv⟩, p, hp, hvO⟩, hpv⟩
  choose u hu using key
  refine ⟨fun T => (u T).map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_⟩
  · intro a ha
    have : a ∈ closure (K (supp a)) := subset_closure ⟨ha, rfl⟩
    have := hu _ this
    simp only [Set.mem_iUnion] at this
    obtain ⟨i, hi, hai⟩ := this
    exact ⟨i.1, Finset.mem_map.2 ⟨i, hi, rfl⟩, hai⟩
  · intro x hx hxF
    obtain ⟨b, hb, hxb⟩ := hxF
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hb
    obtain ⟨p, hp, hbO⟩ := i.2
    have hxO := hbO hxb
    let W : Set (E n) := {y | ∀ j, 0 < x j → (1 - t) * y j < x j}
    have hW : IsOpen W := by
      have : W = ⋂ j, {y : E n | 0 < x j → (1 - t) * y j < x j} := by ext; simp [W]
      rw [this]
      refine isOpen_iInter_of_finite fun j => ?_
      by_cases h : 0 < x j
      · simp only [h, true_implies]
        exact isOpen_lt (continuous_const.mul (continuous_apply j)) continuous_const
      · simp [h]
    have hpS : p ∈ stdSimplex ℝ (Fin n) :=
      closure_minimal (fun a ha => hA ha.1) (isClosed_stdSimplex ℝ (Fin n)) hp
    have hpW : p ∈ W := by
      intro j hj
      by_cases h : 0 < p j
      · exact hxO j h
      · have : p j = 0 := le_antisymm (not_lt.1 h) (hpS.1 j)
        rw [this]; linarith
    obtain ⟨k, hkW, hkK⟩ := mem_closure_iff.1 hp W hW hpW
    refine ⟨k, hkK.1, fun j => ?_⟩
    by_cases h : 0 < x j
    · exact (hkW j h).le
    · have hk : k ∈ stdSimplex ℝ (Fin n) := hA hkK.1
      have hs : supp k = supp x := hkK.2
      have : ¬ 0 < k j := by
        intro hk'
        have : j ∈ supp k := by simp [supp, hk']
        rw [hs] at this
        simp [supp] at this
        exact h this
      have : k j = 0 := le_antisymm (not_lt.1 this) (hk.1 j)
      rw [this]; simpa using hx.1 j

theorem countUpper (δ y : ℝ) (hδ : 0 < δ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (if ((k : ℝ) + 1) * δ ≤ y then δ else 0) ≤ max y 0 ∧
    min (y - δ) (K * δ) ≤ ∑ k ∈ Finset.range K, (if ((k : ℝ) + 1) * δ ≤ y then δ else 0) ∧
    ∑ k ∈ Finset.range K, (if ((k : ℝ) + 1) * δ ≤ y then δ else 0) ≤ K * δ := by
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Finset.sum_range_succ]
    push_cast
    split_ifs with h
    · refine ⟨?_, ?_, ?_⟩
      · have : (K + 1) * δ ≤ max y 0 := le_trans h (le_max_left _ _)
        nlinarith
      · have hm : min (y - δ) (K * δ) = K * δ := min_eq_right (by nlinarith)
        rw [hm] at h2
        have : min (y - δ) ((K + 1) * δ) ≤ (K + 1) * δ := min_le_right _ _
        nlinarith
      · nlinarith
    · refine ⟨by linarith, ?_, by nlinarith⟩
      push Not at h
      have : min (y - δ) ((K + 1) * δ) ≤ y - δ := min_le_left _ _
      have hm : min (y - δ) (K * δ) = y - δ := min_eq_left (by nlinarith)
      rw [hm] at h2
      linarith

theorem convStep (f : E n → ℝ) (hf : ConvexOn ℝ (stdSimplex ℝ (Fin n)) f) (M : ℝ)
    (hM : ∀ x ∈ stdSimplex ℝ (Fin n), |f x| ≤ M) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (a x : E n) (ha : a ∈ stdSimplex ℝ (Fin n)) (hx : x ∈ stdSimplex ℝ (Fin n))
    (hax : ∀ i, (1 - t) * a i ≤ x i) : f x ≤ (1 - t) * f a + t * M := by
  set z : E n := t⁻¹ • (x - (1 - t) • a) with hz
  have hzS : z ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [hz, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have := hax i
      exact mul_nonneg (inv_nonneg.2 ht0.le) (by linarith)
    · simp only [hz, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ha.2, hx.2]
      field_simp
      ring
  have hxe : x = (1 - t) • a + t • z := by
    ext i
    simp only [hz, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  have := hf.2 ha hzS (by linarith : (0:ℝ) ≤ 1 - t) ht0.le (by ring)
  rw [← hxe] at this
  simp only [smul_eq_mul] at this
  have hfz := (abs_le.1 (hM z hzS)).2
  nlinarith

end OMAAux

open OMAAux in
theorem OMA.solution : type_of% @OMA.S_mo_222569.main := by
  intro D
  let Dom := ℕ × ℕ × (Σ K : ℕ, Fin K → FT (D + 1))
  let Ψ : Dom → stdSimplex ℝ (Fin (D + 1)) → ℝ := fun p x =>
    -(p.1 : ℝ) + ∑ k : Fin p.2.2.1,
      (1 / ((p.2.1 : ℝ) + 1)) * (1 - Set.indicator (Phi (p.2.2.2 k)) 1 x.1)
  obtain ⟨e, he⟩ := exists_surjective_nat Dom
  refine ⟨fun j => Ψ (e j), ?_⟩
  intro f hf hb ε hε
  obtain ⟨M0, hM0⟩ := hb
  have key : ∃ p : Dom, ∀ x : stdSimplex ℝ (Fin (D + 1)), |f x.val - Ψ p x| ≤ ε := by
    set M : ℕ := ⌈M0⌉₊ with hMdef
    have hM : ∀ x ∈ stdSimplex ℝ (Fin (D + 1)), |f x| ≤ (M : ℝ) :=
      fun x hx => (hM0 x hx).trans (Nat.le_ceil _)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by linarith : (0:ℝ) < ε / 2)
    set δ : ℝ := 1 / ((m : ℝ) + 1) with hδdef
    have hδ : 0 < δ := by positivity
    set t : ℝ := δ / (2 * M + 2 * δ) with htdef
    have hM0' : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := by
      rw [htdef, div_lt_one (by positivity)]; linarith
    have h2Mt : 2 * M * t ≤ δ := by
      rw [htdef, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have hgl := fun k : ℕ => geomLemma
      {a | a ∈ stdSimplex ℝ (Fin (D + 1)) ∧ f a < -(M : ℝ) + ((k : ℝ) + 1) * δ}
      (fun a ha => ha.1) t ht0 ht1
    choose Fk hFk1 hFk2 using hgl
    set K : ℕ := 2 * M * (m + 1) with hKdef
    refine ⟨(M, m, ⟨K, fun k => Fk k⟩), fun x => ?_⟩
    have hx := x.2
    have hfx := abs_le.1 (hM x.1 hx)
    set y := f x.1 + M with hy
    have hKδ : (K : ℝ) * δ = 2 * M := by
      rw [hKdef, hδdef]; push_cast; field_simp
    have hup : ∀ k : ℕ, δ * (1 - Set.indicator (Phi (Fk k)) 1 x.1) ≤
        (if ((k : ℝ) + 1) * δ ≤ y then δ else 0) := by
      intro k
      by_cases hin : x.1 ∈ Phi (Fk k)
      · rw [Set.indicator_of_mem hin]; simp only [Pi.one_apply, sub_self, mul_zero]
        split_ifs <;> linarith
      · rw [Set.indicator_of_notMem hin]
        have : ¬ (f x.1 < -(M : ℝ) + ((k : ℝ) + 1) * δ) := fun h => hin (hFk1 k x.1 ⟨hx, h⟩)
        rw [if_pos (by rw [hy]; linarith)]; simp
    have hlow : ∀ k : ℕ, (if ((k : ℝ) + 1) * δ ≤ y - δ then δ else 0) ≤
        δ * (1 - Set.indicator (Phi (Fk k)) 1 x.1) := by
      intro k
      by_cases hin : x.1 ∈ Phi (Fk k)
      · rw [Set.indicator_of_mem hin]; simp only [Pi.one_apply, sub_self, mul_zero]
        obtain ⟨a, ⟨haS, hfa⟩, hax⟩ := hFk2 k x.1 hx hin
        have hc := convStep f hf M hM t ht0 ht1 a x.1 haS hx hax
        have hfa' := abs_le.1 (hM a haS)
        rw [if_neg]
        rw [hy]
        intro hcon
        nlinarith
      · rw [Set.indicator_of_notMem hin]; split_ifs <;> simp <;> linarith
    have hsum : ∑ k : Fin K, (1 / ((m : ℝ) + 1)) * (1 - Set.indicator (Phi (Fk k)) 1 x.1)
        = ∑ k ∈ Finset.range K, δ * (1 - Set.indicator (Phi (Fk k)) 1 x.1) :=
      Fin.sum_univ_eq_sum_range (fun k => δ * (1 - Set.indicator (Phi (Fk k)) 1 x.1)) K
    show |f x.1 - (-(M : ℝ) + ∑ k : Fin K, (1 / ((m : ℝ) + 1)) *
      (1 - Set.indicator (Phi (Fk k)) 1 x.1))| ≤ ε
    rw [hsum]
    have hS1 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range K) => hup k)
    have hS2 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range K) => hlow k)
    obtain ⟨u1, -, -⟩ := countUpper δ y hδ K
    obtain ⟨-, l2, -⟩ := countUpper δ (y - δ) hδ K
    have hy0 : 0 ≤ y := by rw [hy]; linarith
    rw [max_eq_left hy0] at u1
    have : min (y - δ - δ) (K * δ) = y - δ - δ := min_eq_left (by rw [hKδ, hy]; linarith)
    rw [this] at l2
    rw [abs_le]; constructor <;> linarith
  obtain ⟨p, hp⟩ := key
  obtain ⟨j, rfl⟩ := he p
  refine ⟨j + 1, fun N hN => ⟨fun i => if i = j then 1 else 0, fun x => ?_⟩⟩
  have hj : j ∈ Finset.range N := Finset.mem_range.2 (by omega)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', hj, if_true]
  exact hp x
