import OMAStatements.S_mo_293911
import Mathlib

namespace OMA.W2656
open OMA.S_mo_293911

universe u

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
    {gA : GradedAlgebra k A} {B : ℕ → Type u} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {E : ℕ → ℕ → ℕ → Type u} [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module k (E r p q)]

lemma toPage_lo (S : SerreSSBase gA B E) (p q t : ℕ)
    (hz : ∀ s (hs2 : 2 ≤ s) (_hsr : s < t + 3) (hsq : s ≤ q + 1), S.d s p q hs2 hsq = 0)
    (hq : t + 2 ≤ q + 1) (x : E 2 p q) :
    toPage S p q (t + 3) (by omega) hz x =
      S.step (t + 2) p q (by omega) hq
        ⟨toPage S p q (t + 2) (by omega) (fun s hs2 hsr hsq => hz s hs2 (by omega) hsq) x,
          (by rw [LinearMap.mem_ker, hz (t + 2) (by omega) (by omega) hq]; rfl)⟩ := by
  rw [toPage]
  simp only [dif_pos hq]
  rfl

lemma toPage_hi (S : SerreSSBase gA B E) (p q t : ℕ)
    (hz : ∀ s (hs2 : 2 ≤ s) (_hsr : s < t + 3) (hsq : s ≤ q + 1), S.d s p q hs2 hsq = 0)
    (hq : q + 1 < t + 2) (x : E 2 p q) :
    toPage S p q (t + 3) (by omega) hz x =
      S.step_hi (t + 2) p q (by omega) hq
        (toPage S p q (t + 2) (by omega) (fun s hs2 hsr hsq => hz s hs2 (by omega) hsq) x) := by
  rw [toPage]
  simp only [dif_neg (by omega : ¬ t + 2 ≤ q + 1)]
  rfl

lemma toPage_surj (S : SerreSSBase gA B E) (p q : ℕ) : ∀ (t : ℕ)
    (hz : ∀ s (hs2 : 2 ≤ s) (_hsr : s < t + 2) (hsq : s ≤ q + 1), S.d s p q hs2 hsq = 0),
    Function.Surjective (toPage S p q (t + 2) (by omega) hz) := by
  intro t
  induction t with
  | zero => intro hz y; exact ⟨y, rfl⟩
  | succ t ih =>
    intro hz y
    by_cases hq : t + 2 ≤ q + 1
    · obtain ⟨z, rfl⟩ := S.step_surj (t + 2) p q (by omega) hq y
      obtain ⟨x, hx⟩ := ih (fun s hs2 hsr hsq => hz s hs2 (by omega) hsq) z.1
      refine ⟨x, ?_⟩
      rw [toPage_lo S p q t hz hq x]
      congr 1
      exact Subtype.ext hx
    · obtain ⟨z, rfl⟩ := S.step_hi_surj (t + 2) p q (by omega) (by omega) y
      obtain ⟨x, hx⟩ := ih (fun s hs2 hsr hsq => hz s hs2 (by omega) hsq) z
      refine ⟨x, ?_⟩
      rw [toPage_hi S p q t hz (by omega) x, hx]

lemma toPage_inj (S : SerreSSBase gA B E) (q : ℕ) : ∀ (t : ℕ)
    (hz : ∀ s (hs2 : 2 ≤ s) (_hsr : s < t + 2) (hsq : s ≤ q + 1), S.d s 0 q hs2 hsq = 0),
    Function.Injective (toPage S 0 q (t + 2) (by omega) hz) := by
  intro t
  induction t with
  | zero => intro hz x y h; exact h
  | succ t ih =>
    intro hz x y h
    by_cases hq : t + 2 ≤ q + 1
    · rw [toPage_lo S 0 q t hz hq x, toPage_lo S 0 q t hz hq y] at h
      have h2 := S.step_zero_inj _ q _ hq h
      exact ih _ (congrArg Subtype.val h2)
    · rw [toPage_hi S 0 q t hz (by omega) x, toPage_hi S 0 q t hz (by omega) y] at h
      exact ih _ (S.step_hi_zero_inj _ _ _ _ h)

lemma toPage_act (S : SerreSSBase gA B E) (p q : ℕ) (a : gA.deg p) (b : B q) : ∀ (t : ℕ)
    (hz0 : ∀ s (hs2 : 2 ≤ s) (_hsr : s < t + 2) (hsq : s ≤ q + 1), S.d s 0 q hs2 hsq = 0)
    (hzp : ∀ s (hs2 : 2 ≤ s) (_hsr : s < t + 2) (hsq : s ≤ q + 1), S.d s p q hs2 hsq = 0),
    toPage S p q (t + 2) (by omega) hzp (S.prodE2 p q a b) =
      S.actE (t + 2) p q a (toPage S 0 q (t + 2) (by omega) hz0
        (S.prodE2 0 q ⟨1, gA.one_mem⟩ b)) := by
  intro t
  induction t with
  | zero => intro hz0 hzp; exact (S.actE_E2 p q a b).symm
  | succ t ih =>
    intro hz0 hzp
    by_cases hq : t + 2 ≤ q + 1
    · rw [toPage_lo S p q t hzp hq, toPage_lo S 0 q t hz0 hq, ← S.step_actE]
      congr 1
      exact Subtype.ext (ih _ _)
    · rw [toPage_hi S p q t hzp (by omega), toPage_hi S 0 q t hz0 (by omega), ih,
        S.step_hi_actE]

lemma toPage_zero_of (S : SerreSSBase gA B E) (p q t : ℕ) (x : E 2 p q) : ∀ (m : ℕ)
    (hz : ∀ s (hs2 : 2 ≤ s) (_hsr : s < t + m + 2) (hsq : s ≤ q + 1), S.d s p q hs2 hsq = 0),
    toPage S p q (t + 2) (by omega) (fun s hs2 hsr hsq => hz s hs2 (by omega) hsq) x = 0 →
    toPage S p q (t + m + 2) (by omega) hz x = 0 := by
  intro m
  induction m with
  | zero => intro hz h; exact h
  | succ m ih =>
    intro hz h0
    have h1 := ih (fun s hs2 hsr hsq => hz s hs2 (by omega) hsq) h0
    show toPage S p q (t + m + 3) (by omega) hz x = 0
    by_cases hq : t + m + 2 ≤ q + 1
    · rw [toPage_lo S p q (t + m) hz hq x]
      exact (congrArg _ (Subtype.ext h1)).trans (map_zero _)
    · rw [toPage_hi S p q (t + m) hz (by omega) x, h1, map_zero]

lemma toPage_zero_of' (S : SerreSSBase gA B E) (p q t : ℕ) (x : E 2 p q) (R : ℕ) (hR : t + 2 ≤ R)
    (hz : ∀ s (hs2 : 2 ≤ s) (_hsr : s < R) (hsq : s ≤ q + 1), S.d s p q hs2 hsq = 0)
    (h : toPage S p q (t + 2) (by omega) (fun s hs2 hsr hsq => hz s hs2 (by omega) hsq) x = 0) :
    toPage S p q R (by omega) hz x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, R = t + m + 2 := ⟨R - t - 2, by omega⟩
  exact toPage_zero_of S p q t x m hz h

lemma toPage_kill (S : SerreSSBase gA B E) (q t : ℕ) (hq : t + 2 ≤ q + 1) (y : E (t + 2) 0 q)
    (x : E 2 (t + 2) (q + 1 - (t + 2)))
    (hz : ∀ s (hs2 : 2 ≤ s) (_hsr : s < t + 3) (hsq : s ≤ q + 1 - (t + 2) + 1),
      S.d s (t + 2) (q + 1 - (t + 2)) hs2 hsq = 0)
    (hx : toPage S (t + 2) (q + 1 - (t + 2)) (t + 2) (by omega)
      (fun s hs2 hsr hsq => hz s hs2 (by omega) hsq) x = S.d (t + 2) 0 q (by omega) hq y) :
    toPage S (t + 2) (q + 1 - (t + 2)) (t + 3) (by omega) hz x = 0 := by
  by_cases hn : t + 2 ≤ q + 1 - (t + 2) + 1
  · rw [toPage_lo S _ _ t hz hn x]
    have hker : S.d (t + 2) 0 q (by omega) hq y ∈
        LinearMap.ker (S.d (t + 2) (t + 2) (q + 1 - (t + 2)) (by omega) hn) := by
      rw [LinearMap.mem_ker, hz (t + 2) (by omega) (by omega) hn]; rfl
    rw [← S.step_kill_im (t + 2) q (by omega) hq y hn hker]
    congr 1
    exact Subtype.ext hx
  · rw [toPage_hi S _ _ t hz (by omega) x, hx]
    exact S.step_hi_kill_im (t + 2) q (by omega) hq y (by omega)

variable {H : Type u} [AddCommGroup H] [Module k H] [Module A H] [IsScalarTower k A H]
    {gH : FilteredGradedModule gA H}

lemma F_anti (gH : FilteredGradedModule gA H) (n : ℕ) {p p' : ℕ} (h : p ≤ p') :
    gH.F p' n ≤ gH.F p n := by
  exact Nat.le_induction (m := p) (P := fun p' _ => gH.F p' n ≤ gH.F p n) le_rfl
    (fun m hm ih => (gH.F_antitone m n).trans ih) p' h

def elemF0 (BH : HomogeneousBasis gH) {q : ℕ} (i : {i : BH.ι // BH.bdeg i = q}) : gH.F 0 q :=
  ⟨BH.elem i.1, by
    rw [gH.F_zero]
    have h := BH.elem_mem i.1
    rw [i.2] at h
    exact h⟩

noncomputable def Psi (BH : HomogeneousBasis gH) (p q0 : ℕ) :
    ({i : BH.ι // BH.bdeg i = q0} →₀ gA.deg p) →ₗ[k] H :=
  Finsupp.lsum ℕ (fun i =>
    ((LinearMap.toSpanSingleton A H (BH.elem i.1)).restrictScalars k).comp (gA.deg p).subtype)

lemma Psi_single (BH : HomogeneousBasis gH) (p q0 : ℕ) (i : {i : BH.ι // BH.bdeg i = q0})
    (a : gA.deg p) : Psi BH p q0 (Finsupp.single i a) = a.1 • BH.elem i.1 := by
  simp [Psi]

lemma Psi_mem (BH : HomogeneousBasis gH) (p q0 : ℕ)
    (α : {i : BH.ι // BH.bdeg i = q0} →₀ gA.deg p) : Psi BH p q0 α ∈ gH.F p (q0 + p) := by
  induction α using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | single i a =>
    rw [Psi_single]
    exact gH.F_smul a.2 (elemF0 BH i).2

noncomputable def PsiF (BH : HomogeneousBasis gH) (p q0 : ℕ) :
    ({i : BH.ι // BH.bdeg i = q0} →₀ gA.deg p) →ₗ[k] gH.F p (q0 + p) :=
  LinearMap.codRestrict (gH.F p (q0 + p)) (Psi BH p q0) (Psi_mem BH p q0)

open Classical in
lemma Psi_combine (BH : HomogeneousBasis gH) (p q0 : ℕ)
    (α : {i : BH.ι // BH.bdeg i = q0} →₀ gA.deg p) (t : Finset BH.ι) (a : BH.ι → A)
    (ht : ∀ i ∈ t, BH.bdeg i < q0) :
    Psi BH p q0 α + ∑ i ∈ t, a i • BH.elem i =
      ∑ j ∈ (α.support.map (Function.Embedding.subtype _)) ∪ t,
        (if h : BH.bdeg j = q0 then (α ⟨j, h⟩).1 else a j) • BH.elem j := by
  rw [Finset.sum_union]
  · congr 1
    · rw [Finset.sum_map]
      simp only [Psi, Finsupp.lsum_apply, Finsupp.sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [i.2]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [dif_neg (ne_of_lt (ht j hj))]
  · rw [Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact absurd i.2 (ne_of_lt (ht _ hj'))

def RowOK (SS : ProductSerreSS gH B E) (q : ℕ) : Prop :=
  ∀ (r p : ℕ) (hr : 2 ≤ r) (hq : r ≤ q + 1), SS.base.d r p q hr hq = 0

def Good (BH : HomogeneousBasis gH) (SS : ProductSerreSS gH B E) (q : ℕ)
    (b : {i : BH.ι // BH.bdeg i = q} → B q) : Prop :=
  (∀ (y : B q), ∃ (s : Finset {i : BH.ι // BH.bdeg i = q})
      (c : {i : BH.ι // BH.bdeg i = q} → k), y = ∑ i ∈ s, c i • b i) ∧
  (∀ (s : Finset {i : BH.ι // BH.bdeg i = q}) (c : {i : BH.ι // BH.bdeg i = q} → k),
      (∑ i ∈ s, c i • b i) = 0 → ∀ i ∈ s, c i = 0) ∧
  (∀ (i : {i : BH.ι // BH.bdeg i = q}) hz, SS.grProj 0 q (elemF0 BH i) =
      toPage SS.base 0 q (q + 2) (by omega) hz (SS.base.prodE2 0 q ⟨1, gA.one_mem⟩ (b i)))

noncomputable def Phi (BH : HomogeneousBasis gH) (SS : ProductSerreSS gH B E) (p q0 : ℕ)
    (b : {i : BH.ι // BH.bdeg i = q0} → B q0) :
    ({i : BH.ι // BH.bdeg i = q0} →₀ gA.deg p) →ₗ[k] E 2 p q0 :=
  Finsupp.lsum ℕ (fun i => (SS.base.prodE2 p q0).flip (b i))

lemma Phi_single (BH : HomogeneousBasis gH) (SS : ProductSerreSS gH B E) (p q0 : ℕ)
    (b : {i : BH.ι // BH.bdeg i = q0} → B q0) (i : {i : BH.ι // BH.bdeg i = q0})
    (a : gA.deg p) : Phi BH SS p q0 b (Finsupp.single i a) = SS.base.prodE2 p q0 a (b i) := by
  simp [Phi]

lemma Phi_surj (BH : HomogeneousBasis gH) (SS : ProductSerreSS gH B E) (p q0 : ℕ)
    (b : {i : BH.ι // BH.bdeg i = q0} → B q0) (hg : Good BH SS q0 b) (x : E 2 p q0) :
    ∃ α, Phi BH SS p q0 b α = x := by
  suffices h : ∀ (a : gA.deg p) (bb : B q0),
      SS.base.prodE2 p q0 a bb ∈ LinearMap.range (Phi BH SS p q0 b) by
    obtain ⟨n, a, bb, rfl⟩ := SS.base.prodE2_span p q0 x
    exact Submodule.sum_mem _ (fun j _ => h _ _)
  intro a bb
  obtain ⟨s, c, rfl⟩ := hg.1 bb
  rw [map_sum]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [map_smul]
  exact Submodule.smul_mem _ _ ⟨Finsupp.single i a, Phi_single BH SS p q0 b i a⟩

lemma compat (BH : HomogeneousBasis gH) (SS : ProductSerreSS gH B E) (p q0 : ℕ)
    (b : {i : BH.ι // BH.bdeg i = q0} → B q0) (hg : Good BH SS q0 b) (hrow : RowOK SS q0)
    (α : {i : BH.ι // BH.bdeg i = q0} →₀ gA.deg p) :
    SS.grProj p q0 (PsiF BH p q0 α) =
      toPage SS.base p q0 (q0 + p + 2) (by omega) (fun s hs2 _ hsq => hrow s p hs2 hsq)
        (Phi BH SS p q0 b α) := by
  have h : (SS.grProj p q0).comp (PsiF BH p q0) =
      (toPage SS.base p q0 (q0 + p + 2) (by omega) (fun s hs2 _ hsq => hrow s p hs2 hsq)).comp
        (Phi BH SS p q0 b) := by
    apply Finsupp.lhom_ext
    intro i a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Phi_single]
    rw [← SS.grProj_prod p q0 a (elemF0 BH i) (b i) (fun s hs2 _ hsq => hrow s 0 hs2 hsq)
      (fun s hs2 _ hsq => hrow s p hs2 hsq) (hg.2.2 i _)]
    congr 1
    exact Subtype.ext (Psi_single BH p q0 i a)
  exact LinearMap.congr_fun h α

lemma F_struct (BH : HomogeneousBasis gH) (SS : ProductSerreSS gH B E) (Q : ℕ)
    (hQ : ∀ q', q' < Q → RowOK SS q' ∧ ∃ b, Good BH SS q' b) :
    ∀ (m p n : ℕ), n + 1 ≤ p + m → n < p + Q → ∀ h ∈ gH.F p n,
      ∃ (t : Finset BH.ι) (a : BH.ι → A), (∀ i ∈ t, BH.bdeg i + p ≤ n) ∧
        h = ∑ i ∈ t, a i • BH.elem i := by
  classical
  intro m
  induction m with
  | zero =>
    intro p n h1 h2 h hh
    have h0 : h = 0 := gH.F_top_bot n h (F_anti gH n (by omega) hh)
    exact ⟨∅, fun _ => 0, by simp, by simp [h0]⟩
  | succ m ih =>
    intro p n h1 h2 h hh
    by_cases hp : n + 1 ≤ p + m
    · exact ih p n hp h2 h hh
    · obtain ⟨q0, rfl⟩ : ∃ q0, n = q0 + p := ⟨n - p, by omega⟩
      obtain ⟨hrow, b0, hgood⟩ := hQ q0 (by omega)
      obtain ⟨x, hx⟩ := toPage_surj SS.base p q0 (q0 + p)
        (fun s hs2 _ hsq => hrow s p hs2 hsq) (SS.grProj p q0 ⟨h, hh⟩)
      obtain ⟨α, rfl⟩ := Phi_surj BH SS p q0 b0 hgood x
      have hc := compat BH SS p q0 b0 hgood hrow α
      have hker : SS.grProj p q0 (⟨h, hh⟩ - PsiF BH p q0 α) = 0 := by
        rw [map_sub, hc, hx, sub_self]
      have hmem := (SS.grProj_ker p q0 _).mp hker
      obtain ⟨t, a, ht, e⟩ := ih (p + 1) (q0 + p) (by omega) (by omega) _ hmem
      have ht' : ∀ i ∈ t, BH.bdeg i < q0 := fun i hi => by have := ht i hi; omega
      refine ⟨(α.support.map (Function.Embedding.subtype _)) ∪ t,
        fun j => if h : BH.bdeg j = q0 then (α ⟨j, h⟩).1 else a j, ?_, ?_⟩
      rotate_left
      · have e2 : h = Psi BH p q0 α + ∑ i ∈ t, a i • BH.elem i := by
          rw [← e]
          show h = Psi BH p q0 α + (h - Psi BH p q0 α)
          abel
        rw [e2]
        exact Psi_combine BH p q0 α t a ht'
      · intro j hj
        rcases Finset.mem_union.mp hj with hj | hj
        · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
          have hi2 : BH.bdeg i.1 = q0 := i.2
          exact le_of_eq (congrArg (· + p) hi2)
        · have := ht' j hj
          omega

lemma Psi_indep (BH : HomogeneousBasis gH) (SS : ProductSerreSS gH B E) (Q : ℕ)
    (hQ : ∀ q', q' < Q → RowOK SS q' ∧ ∃ b, Good BH SS q' b) (p q0 : ℕ) (hq0 : q0 ≤ Q)
    (α : {i : BH.ι // BH.bdeg i = q0} →₀ gA.deg p)
    (hα : Psi BH p q0 α ∈ gH.F (p + 1) (q0 + p)) : α = 0 := by
  classical
  obtain ⟨t, a, ht, e⟩ := F_struct BH SS Q hQ (q0 + p + 1) (p + 1) (q0 + p) (by omega) (by omega)
    _ hα
  have ht' : ∀ i ∈ t, BH.bdeg i < q0 := fun i hi => by have := ht i hi; omega
  have comb := Psi_combine BH p q0 α t (fun i => -a i) ht'
  have hzero : Psi BH p q0 α + ∑ i ∈ t, (-a i) • BH.elem i = 0 := by
    rw [e]; simp
  rw [hzero] at comb
  have lin := BH.linIndep _ _ comb.symm
  ext i
  by_contra hne
  have hi : i ∈ α.support := by
    rw [Finsupp.mem_support_iff]
    intro h0
    exact hne (by rw [h0]; rfl)
  have := lin i.1 (Finset.mem_union_left _ (Finset.mem_map_of_mem _ hi))
  rw [dif_pos i.2] at this
  exact hne (by simpa using this)

lemma d0_zero (BH : HomogeneousBasis gH) (SS : ProductSerreSS gH B E) (q : ℕ)
    (hQ : ∀ q', q' < q → RowOK SS q' ∧ ∃ b, Good BH SS q' b) (t : ℕ) (hq : t + 2 ≤ q + 1)
    (y : E (t + 2) 0 q) : SS.base.d (t + 2) 0 q (by omega) hq y = 0 := by
  obtain ⟨hrow, b0, hgood⟩ := hQ (q + 1 - (t + 2)) (by omega)
  obtain ⟨x, hx⟩ := toPage_surj SS.base (t + 2) (q + 1 - (t + 2)) t
    (fun s hs2 _ hsq => hrow s _ hs2 hsq) (SS.base.d (t + 2) 0 q (by omega) hq y)
  obtain ⟨α, rfl⟩ := Phi_surj BH SS (t + 2) _ b0 hgood x
  have hk := toPage_kill SS.base q t hq y _ (fun s hs2 _ hsq => hrow s _ hs2 hsq) hx
  have hk2 := toPage_zero_of' SS.base (t + 2) (q + 1 - (t + 2)) (t + 1) _
    (q + 1 - (t + 2) + (t + 2) + 2) (by omega) (fun s hs2 _ hsq => hrow s _ hs2 hsq) hk
  have hc := compat BH SS (t + 2) _ b0 hgood hrow α
  rw [hk2] at hc
  have hmem := (SS.grProj_ker _ _ _).mp hc
  have h0 := Psi_indep BH SS q hQ (t + 2) (q + 1 - (t + 2)) (by omega) α hmem
  rw [← hx, h0, map_zero, map_zero]

lemma row_ok (BH : HomogeneousBasis gH) (SS : ProductSerreSS gH B E) (q : ℕ)
    (hQ : ∀ q', q' < q → RowOK SS q' ∧ ∃ b, Good BH SS q' b) : RowOK SS q := by
  have key : ∀ (t p : ℕ) (hq : t + 2 ≤ q + 1), SS.base.d (t + 2) p q (by omega) hq = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro p hq
      have hz : ∀ p s (hs2 : 2 ≤ s) (_hsr : s < t + 2) (hsq : s ≤ q + 1),
          SS.base.d s p q hs2 hsq = 0 := by
        intro p s hs2 hsr hsq
        obtain ⟨t', rfl⟩ : ∃ t', s = t' + 2 := ⟨s - 2, by omega⟩
        exact ih t' (by omega) p hsq
      apply LinearMap.ext
      intro e
      obtain ⟨x, rfl⟩ := toPage_surj SS.base p q t (hz p) e
      obtain ⟨n, a, bb, rfl⟩ := SS.base.prodE2_span p q x
      rw [map_sum, map_sum, LinearMap.zero_apply]
      apply Finset.sum_eq_zero
      intro j _
      rw [toPage_act SS.base p q (a j) (bb j) t (hz 0) (hz p)]
      exact SS.base.d_actE_eq_zero (t + 2) p q (by omega) hq (a j) _ (d0_zero BH SS q hQ t hq _)
  intro r p hr hq
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
  exact key t p hq

lemma good_exists (BH : HomogeneousBasis gH) (SS : ProductSerreSS gH B E) (q : ℕ)
    (hQ : ∀ q', q' < q → RowOK SS q' ∧ ∃ b, Good BH SS q' b) (hrow : RowOK SS q) :
    ∃ b, Good BH SS q b := by
  classical
  have hz0 : ∀ s (hs2 : 2 ≤ s) (_hsr : s < q + 2) (hsq : s ≤ q + 1),
      SS.base.d s 0 q hs2 hsq = 0 := fun s hs2 _ hsq => hrow s 0 hs2 hsq
  have Tinj := toPage_inj SS.base q q hz0
  have Tsurj := toPage_surj SS.base 0 q q hz0
  have hbij := SS.base.prodE2_zero_bijective q
  have hex : ∀ e : E (q + 2) 0 q, ∃ b : B q,
      toPage SS.base 0 q (q + 2) (by omega) hz0 (SS.base.prodE2 0 q ⟨1, gA.one_mem⟩ b) = e := by
    intro e
    obtain ⟨x, rfl⟩ := Tsurj e
    obtain ⟨b, rfl⟩ := hbij.2 x
    exact ⟨b, rfl⟩
  choose β hβ using hex
  have hL : ∀ (s : Finset {i : BH.ι // BH.bdeg i = q}) (c : {i : BH.ι // BH.bdeg i = q} → k),
      SS.grProj 0 q (∑ i ∈ s, c i • elemF0 BH i) =
        toPage SS.base 0 q (q + 2) (by omega) hz0 (SS.base.prodE2 0 q ⟨1, gA.one_mem⟩
          (∑ i ∈ s, c i • β (SS.grProj 0 q (elemF0 BH i)))) := by
    intro s c
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hβ]
  have hone : (⟨1, gA.one_mem⟩ : gA.deg 0) ≠ 0 := by
    intro h
    exact gA.one_ne_zero (congrArg Subtype.val h)
  refine ⟨fun i => β (SS.grProj 0 q (elemF0 BH i)), ?_, ?_, fun i hz => (hβ _).symm⟩
  · intro y
    obtain ⟨h, hh⟩ := SS.grProj_surj 0 q
      (toPage SS.base 0 q (q + 2) (by omega) hz0 (SS.base.prodE2 0 q ⟨1, gA.one_mem⟩ y))
    obtain ⟨s, a, hs, e⟩ := BH.span_deg q h.1 (gH.F_le_deg 0 q h.2)
    let c : BH.ι → k := fun i =>
      if hi : a i ∈ gA.deg 0 then Classical.choose (gA.connected _ hi) else 0
    have hc : ∀ i ∈ s, BH.bdeg i = q → a i = algebraMap k A (c i) := by
      intro i hi hb
      have h0 : a i ∈ gA.deg 0 := by
        have := (hs i hi).2
        rwa [hb, Nat.sub_self] at this
      simp only [c, dif_pos h0]
      exact Classical.choose_spec (gA.connected _ h0)
    refine ⟨s.subtype (fun i => BH.bdeg i = q), fun i => c i.1, ?_⟩
    apply hbij.1
    apply Tinj
    show toPage SS.base 0 q (q + 2) (by omega) hz0 (SS.base.prodE2 0 q ⟨1, gA.one_mem⟩ y) = _
    rw [← hL, ← hh]
    have hker : SS.grProj 0 q
        (h - ∑ i ∈ s.subtype (fun i => BH.bdeg i = q), c i.1 • elemF0 BH i) = 0 := by
      rw [SS.grProj_ker]
      have e1 : ((h - ∑ i ∈ s.subtype (fun i => BH.bdeg i = q), c i.1 • elemF0 BH i :
          gH.F 0 (q + 0)) : H) =
          ∑ i ∈ s.filter (fun i => ¬ BH.bdeg i = q), a i • BH.elem i := by
        have e2 : ((∑ i ∈ s.subtype (fun i => BH.bdeg i = q), c i.1 • elemF0 BH i :
            gH.F 0 (q + 0)) : H) = ∑ i ∈ s.filter (fun i => BH.bdeg i = q), a i • BH.elem i := by
          rw [Submodule.coe_sum]
          rw [← Finset.sum_subtype_eq_sum_filter]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_subtype] at hi
          rw [hc i.1 hi i.2, algebraMap_smul]
          rfl
        rw [Submodule.coe_sub, e2, e, ← Finset.sum_filter_add_sum_filter_not s
          (fun i => BH.bdeg i = q)]
        abel
      rw [e1]
      refine Submodule.sum_mem _ (fun i hi => ?_)
      rw [Finset.mem_filter] at hi
      have h1 := gH.F_smul (hs i hi.1).2 (elemF0 BH (⟨i, rfl⟩ : {j : BH.ι // BH.bdeg j = BH.bdeg i})).2
      have e3 : BH.bdeg i + (q - BH.bdeg i) = q := by have := (hs i hi.1).1; omega
      rw [e3] at h1
      have h4 : 1 ≤ q - BH.bdeg i + 0 := by have := (hs i hi.1).1; have := hi.2; omega
      exact F_anti gH q h4 h1
    rw [map_sub, sub_eq_zero] at hker
    exact hker
  · intro s c h0
    have hg : SS.grProj 0 q (∑ i ∈ s, c i • elemF0 BH i) = 0 := by
      rw [hL, h0, map_zero, map_zero]
    have hmem := (SS.grProj_ker 0 q _).mp hg
    have hα := Psi_indep BH SS q hQ 0 q le_rfl
      (∑ i ∈ s, Finsupp.single i (c i • (⟨1, gA.one_mem⟩ : gA.deg 0))) (by
        have e1 : Psi BH 0 q (∑ i ∈ s, Finsupp.single i (c i • (⟨1, gA.one_mem⟩ : gA.deg 0))) =
            ((∑ i ∈ s, c i • elemF0 BH i : gH.F 0 (q + 0)) : H) := by
          rw [map_sum, Submodule.coe_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Psi_single]
          simp [elemF0]
        rw [e1]
        exact hmem)
    intro i hi
    have h2 := DFunLike.congr_fun hα i
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq', hi,
      if_true, Finsupp.zero_apply, smul_eq_zero] at h2
    exact h2.resolve_right hone

theorem aux : type_of% @OMA.S_mo_293911.main := by
  intro k A H _ _ _ _ _ _ _ B _ _ E _ _ gA gH BH SS
  have all : ∀ q, RowOK SS q ∧ ∃ b, Good BH SS q b := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
      have hrow := row_ok BH SS q ih
      exact ⟨hrow, good_exists BH SS q ih hrow⟩
  choose b hb using fun q => (all q).2
  exact ⟨fun r p q hr hq => (all q).1 r p hr hq, b, fun q => (hb q).1, fun q => (hb q).2.1⟩

end OMA.W2656

theorem OMA.solution : type_of% @OMA.S_mo_293911.main := OMA.W2656.aux
