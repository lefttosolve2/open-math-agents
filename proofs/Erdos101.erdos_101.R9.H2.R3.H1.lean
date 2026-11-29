import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3
import Mathlib

namespace OMAProof60104
open Matrix
open scoped Classical

lemma cramer (b0 b1 b2 w : Fin 3 → ℝ) :
    (b0 ⬝ᵥ (b1 ⨯₃ b2)) • w = (w ⬝ᵥ (b1 ⨯₃ b2)) • b0 + (w ⬝ᵥ (b2 ⨯₃ b0)) • b1 +
      (w ⬝ᵥ (b0 ⨯₃ b1)) • b2 := by
  ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

lemma prop_of_cross (p v : Fin 3 → ℝ) (hp : p ≠ 0) (h : v ⨯₃ p = 0) :
    v = ((p ⬝ᵥ v) / (p ⬝ᵥ p)) • p := by
  have hpp : p ⬝ᵥ p ≠ 0 := fun h0 => hp (dotProduct_self_eq_zero.mp h0)
  have id : p ⨯₃ (v ⨯₃ p) = (p ⬝ᵥ p) • v - (p ⬝ᵥ v) • p := by
    ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  rw [h, map_zero] at id
  ext i
  have hi := congrFun id i
  simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  field_simp
  linarith

lemma exists_avoid (N : Finset (Fin 3 → ℝ)) (hN : ∀ n ∈ N, n ≠ 0) :
    ∃ z : Fin 3 → ℝ, ∀ n ∈ N, z ⬝ᵥ n ≠ 0 := by
  let P : (Fin 3 → ℝ) → Polynomial ℝ := fun n =>
    Polynomial.C (n 2) * Polynomial.X ^ 2 + Polynomial.C (n 1) * Polynomial.X + Polynomial.C (n 0)
  have hP : ∀ n ∈ N, P n ≠ 0 := by
    intro n hn h0
    apply hN n hn
    have c0 := congrArg (fun q => Polynomial.coeff q 0) h0
    have c1 := congrArg (fun q => Polynomial.coeff q 1) h0
    have c2 := congrArg (fun q => Polynomial.coeff q 2) h0
    simp [P, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at c0 c1 c2
    ext i; fin_cases i <;> simp [c0, c1, c2]
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (N.biUnion fun n => (P n).roots.toFinset)
  refine ⟨![1, t, t ^ 2], fun n hn h => ht ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨n, hn, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP n hn)]
  simp [P, dotProduct, Fin.sum_univ_three] at h ⊢
  linarith [h]

lemma e_cross_ne (p : Fin 3 → ℝ) (hp : p ≠ 0) :
    ∃ i : Fin 3, (Pi.single i 1 : Fin 3 → ℝ) ⨯₃ p ≠ 0 := by
  by_contra h
  push Not at h
  apply hp
  have h0 := congrFun (h 0) 1
  have h0' := congrFun (h 0) 2
  have h1 := congrFun (h 1) 0
  have h1' := congrFun (h 1) 2
  simp [cross_apply] at h0 h0' h1 h1'
  ext i; fin_cases i <;> simp_all

lemma aux1 (a c x : ℝ) (ha : a ≠ 0) : x = -(c / a) ↔ a * x + c = 0 := by
  constructor
  · intro h; rw [h]; field_simp; try ring
  · intro h; field_simp; linarith

lemma aux2 (a b c x y : ℝ) (hb : b ≠ 0) : y = -(a / b) * x + -(c / b) ↔ a * x + b * y + c = 0 := by
  constructor
  · intro h; rw [h]; field_simp; try ring
  · intro h; field_simp; linarith

theorem main : OMA.R_Erdos101_erdos_101_R9_H2_R3.H1 := by
  intro V W p hp hV0 hVprop hV4 hW hWprop
  have hp0 : p ≠ 0 := hV0 p hp
  have hpp : p ⬝ᵥ p ≠ 0 := fun h0 => hp0 (dotProduct_self_eq_zero.mp h0)
  -- generic z
  obtain ⟨i0, hi0⟩ := e_cross_ne p hp0
  have hcross : ∀ v ∈ V.erase p, v ⨯₃ p ≠ 0 := by
    intro v hv h
    obtain ⟨hvp, hvV⟩ := Finset.mem_erase.mp hv
    exact hVprop v hvV p hp hvp _ (prop_of_cross p v hp0 h)
  obtain ⟨z, hz⟩ := exists_avoid (insert ((Pi.single i0 1 : Fin 3 → ℝ) ⨯₃ p)
    ((V.erase p).image (fun v => v ⨯₃ p))) (by
      intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hn
      · exact hi0
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hn
        exact hcross v hv)
  set r : Fin 3 → ℝ := p ⨯₃ z with hr
  have trip : ∀ v, r ⬝ᵥ v = z ⬝ᵥ (v ⨯₃ p) := by
    intro v
    rw [hr, dotProduct_comm, triple_product_permutation, triple_product_permutation]
  have hrp : r ⬝ᵥ p = 0 := by rw [trip, cross_self, dotProduct_zero]
  have hrv : ∀ v ∈ V.erase p, r ⬝ᵥ v ≠ 0 := by
    intro v hv
    rw [trip]
    exact hz _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))
  have hr0 : r ≠ 0 := by
    intro h
    have := hz _ (Finset.mem_insert_self _ _)
    rw [← trip, h, zero_dotProduct] at this
    exact this rfl
  set m : Fin 3 → ℝ := p ⨯₃ r with hm
  have hmp : m ⬝ᵥ p = 0 := by rw [hm, dotProduct_comm, dot_self_cross]
  have hmr : m ⬝ᵥ r = 0 := by rw [hm, dotProduct_comm, dot_cross_self]
  have hm0 : m ≠ 0 := by
    intro h
    have h' : r ⨯₃ p = 0 := by rw [← cross_anticomm, ← hm, h, neg_zero]
    have hrr := prop_of_cross p r hp0 h'
    rw [dotProduct_comm] at hrp
    rw [hrp, zero_div, zero_smul] at hrr
    exact hr0 hrr
  set D : ℝ := m ⬝ᵥ m with hD
  have hD0 : D ≠ 0 := fun h0 => hm0 (dotProduct_self_eq_zero.mp h0)
  set α : (Fin 3 → ℝ) → ℝ := fun w => (w ⬝ᵥ m) / D with hα
  set β : (Fin 3 → ℝ) → ℝ := fun w => (w ⬝ᵥ (r ⨯₃ m)) / D with hβ
  set γ : (Fin 3 → ℝ) → ℝ := fun w => (w ⬝ᵥ (m ⨯₃ p)) / D with hγ
  have hdec : ∀ w, w = α w • m + β w • p + γ w • r := by
    intro w
    have hc := cramer m p r w
    rw [← hm] at hc
    ext i
    have hi := congrFun hc i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hα, hβ, hγ] at hi ⊢
    field_simp
    linarith
  have hdot : ∀ w v, w ⬝ᵥ v = α w * (m ⬝ᵥ v) + β w * (p ⬝ᵥ v) + γ w * (r ⬝ᵥ v) := by
    intro w v
    conv_lhs => rw [hdec w]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hwp : ∀ w, w ⬝ᵥ p = β w * (p ⬝ᵥ p) := by
    intro w; rw [hdot, hmp, hrp]; ring
  set X : (Fin 3 → ℝ) → ℝ := fun v => (m ⬝ᵥ v) / (r ⬝ᵥ v) with hX
  set Y : (Fin 3 → ℝ) → ℝ := fun v => (p ⬝ᵥ v) / (r ⬝ᵥ v) with hY
  have hline : ∀ w, ∀ v ∈ V.erase p, (w ⬝ᵥ v = 0 ↔ α w * X v + β w * Y v + γ w = 0) := by
    intro w v hv
    have hrv' := hrv v hv
    have : w ⬝ᵥ v = (r ⬝ᵥ v) * (α w * X v + β w * Y v + γ w) := by
      rw [hdot]; simp only [hX, hY]; field_simp
    rw [this, mul_eq_zero]
    exact ⟨fun h => h.resolve_left hrv', Or.inr⟩
  set F : (Fin 3 → ℝ) → ℝ × ℝ := fun v => (X v, Y v) with hF
  have hFinj : Set.InjOn F (V.erase p : Set (Fin 3 → ℝ)) := by
    intro u hu v hv huv
    by_contra hne
    have hu' := hrv u hu
    have hv' := hrv v hv
    simp only [hF, Prod.mk.injEq, hX, hY] at huv
    obtain ⟨h1, h2⟩ := huv
    rw [div_eq_div_iff hu' hv'] at h1 h2
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (r ⬝ᵥ u) / (r ⬝ᵥ v) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℝ, w = u - l • v := ⟨_, rfl⟩
    have e1 : m ⬝ᵥ w = 0 := by
      rw [hw, dotProduct_sub, dotProduct_smul, smul_eq_mul, hl]; field_simp; linarith
    have e2 : p ⬝ᵥ w = 0 := by
      rw [hw, dotProduct_sub, dotProduct_smul, smul_eq_mul, hl]; field_simp; linarith
    have e3 : r ⬝ᵥ w = 0 := by
      rw [hw, dotProduct_sub, dotProduct_smul, smul_eq_mul, hl]; field_simp; ring
    have hww : w ⬝ᵥ w = 0 := by rw [hdot, e1, e2, e3]; ring
    have hw0 : w = 0 := dotProduct_self_eq_zero.mp hww
    rw [hw, sub_eq_zero] at hw0
    exact hVprop u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) hne l hw0
  have hcnt : ∀ φ : ℝ × ℝ → Prop, (((V.erase p).image F).filter φ).card =
      ((V.erase p).filter (fun v => φ (F v))).card := by
    intro φ
    rw [Finset.filter_image]
    exact Finset.card_image_of_injOn (hFinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  have hplane : ∀ w, ((V.erase p).filter (fun v => w ⬝ᵥ v = 0)).card +
      (if w ⬝ᵥ p = 0 then 1 else 0) = (V.filter (fun v => w ⬝ᵥ v = 0)).card := by
    intro w
    rw [Finset.filter_erase]
    split_ifs with h
    · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, h⟩)]
      have : 0 < (V.filter (fun v => w ⬝ᵥ v = 0)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, h⟩⟩
      omega
    · rw [Finset.erase_eq_of_notMem (by simp [h])]; simp
  set cx : (Fin 3 → ℝ) → ℝ := fun w => -(γ w / α w) with hcx
  set lf : (Fin 3 → ℝ) → ℝ × ℝ := fun w => (-(α w / β w), -(γ w / β w)) with hlf
  have hβ0 : ∀ w, w ⬝ᵥ p = 0 → β w = 0 := by
    intro w h; rw [hwp] at h; exact (mul_eq_zero.mp h).resolve_right hpp
  have hβne : ∀ w, w ⬝ᵥ p ≠ 0 → β w ≠ 0 := by
    intro w h hb; apply h; rw [hwp, hb, zero_mul]
  have hα0 : ∀ w ∈ W, w ⬝ᵥ p = 0 → α w ≠ 0 := by
    intro w hw hwp0 ha
    have hb := hβ0 w hwp0
    obtain ⟨hw0, hw4⟩ := hW w hw
    have hpl := hplane w
    rw [if_pos hwp0, hw4] at hpl
    obtain ⟨v, hv⟩ : ((V.erase p).filter (fun v => w ⬝ᵥ v = 0)).Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨hvV, hwv⟩ := Finset.mem_filter.mp hv
    have hg : γ w = 0 := by
      rw [hdot, ha, hb] at hwv
      simp only [zero_mul, zero_add, mul_eq_zero] at hwv
      exact hwv.resolve_right (hrv v hvV)
    apply hw0
    rw [hdec w, ha, hb, hg]; simp
  have hprop : ∀ w1 ∈ W, ∀ w2 ∈ W, ∀ (u : Fin 3 → ℝ) (a1 a2 : ℝ), a1 ≠ 0 →
      w1 = a1 • u → w2 = a2 • u → w1 = w2 := by
    intro w1 h1 w2 h2 u a1 a2 ha e1 e2
    by_contra hne
    apply hWprop w2 h2 w1 h1 (Ne.symm hne) (a2 / a1)
    rw [e1, e2, smul_smul, div_mul_cancel₀ _ ha]
  have hrepC : ∀ w ∈ W, w ⬝ᵥ p = 0 → w = α w • (m - cx w • r) := by
    intro w hw h0
    have ha := hα0 w hw h0
    have hb := hβ0 w h0
    conv_lhs => rw [hdec w]
    rw [hb]; ext i
    simp only [hcx, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp; ring
  have hrepL : ∀ w, w ⬝ᵥ p ≠ 0 → w = β w • (p - (lf w).1 • m - (lf w).2 • r) := by
    intro w h0
    have hb := hβne w h0
    conv_lhs => rw [hdec w]
    ext i
    simp only [hlf, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp; ring
  have hcxinj : Set.InjOn cx ↑(W.filter (fun w => w ⬝ᵥ p = 0)) := by
    intro w1 h1 w2 h2 he
    obtain ⟨h1W, h1p⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
    obtain ⟨h2W, h2p⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
    have e1 := hrepC w1 h1W h1p
    have e2 := hrepC w2 h2W h2p
    rw [he] at e1
    exact hprop w1 h1W w2 h2W _ _ _ (hα0 w1 h1W h1p) e1 e2
  have hlfinj : Set.InjOn lf ↑(W.filter (fun w => w ⬝ᵥ p ≠ 0)) := by
    intro w1 h1 w2 h2 he
    obtain ⟨h1W, h1p⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
    obtain ⟨h2W, h2p⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
    have e1 := hrepL w1 h1p
    have e2 := hrepL w2 h2p
    rw [he] at e1
    exact hprop w1 h1W w2 h2W _ _ _ (hβne w1 h1p) e1 e2
  have hvert : ∀ x, ∀ v ∈ V.erase p, (X v = x ↔ (m - x • r) ⬝ᵥ v = 0) := by
    intro x v hv
    have hrv' := hrv v hv
    have key : (m - x • r) ⬝ᵥ v = (r ⬝ᵥ v) * (X v - x) := by
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hX]; field_simp
    rw [key, mul_eq_zero, sub_eq_zero]
    exact ⟨Or.inr, fun h => h.resolve_left hrv'⟩
  have hnonv : ∀ μ b : ℝ, ∀ v ∈ V.erase p, (Y v = μ * X v + b ↔ (p - μ • m - b • r) ⬝ᵥ v = 0) := by
    intro μ b v hv
    have hrv' := hrv v hv
    have key : (p - μ • m - b • r) ⬝ᵥ v = (r ⬝ᵥ v) * (Y v - (μ * X v + b)) := by
      rw [sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, hX, hY]; field_simp; ring
    rw [key, mul_eq_zero, sub_eq_zero]
    exact ⟨Or.inr, fun h => h.resolve_left hrv'⟩
  have hcv : ∀ w ∈ W, w ⬝ᵥ p = 0 → ∀ v ∈ V.erase p, (w ⬝ᵥ v = 0 ↔ X v = cx w) := by
    intro w hw h0 v hv
    rw [hline w v hv, hβ0 w h0, zero_mul, add_zero, hcx]
    exact (aux1 _ _ _ (hα0 w hw h0)).symm
  have hlv : ∀ w, w ⬝ᵥ p ≠ 0 → ∀ v ∈ V.erase p, (w ⬝ᵥ v = 0 ↔ Y v = (lf w).1 * X v + (lf w).2) := by
    intro w h0 v hv
    rw [hline w v hv, hlf]
    exact (aux2 _ _ _ _ _ (hβne w h0)).symm
  refine ⟨(V.erase p).image F, (W.filter (fun w => w ⬝ᵥ p ≠ 0)).image lf,
    (W.filter (fun w => w ⬝ᵥ p = 0)).image cx,
    Equiv.ofBijective (fun v => ⟨F v.1, Finset.mem_image_of_mem F v.2⟩) ⟨?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    simp only [Subtype.mk.injEq] at h
    exact Subtype.ext (hFinj (Finset.mem_coe.mpr a.2) (Finset.mem_coe.mpr b.2) h)
  · rintro ⟨q, hq⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨⟨v, hv⟩, rfl⟩
  · exact Finset.card_image_of_injOn hcxinj
  · intro x
    rw [hcnt]
    have hfe : (V.erase p).filter (fun v => (F v).1 = x) =
        (V.erase p).filter (fun v => (m - x • r) ⬝ᵥ v = 0) :=
      Finset.filter_congr (fun v hv => hvert x v hv)
    rw [hfe]
    have hwp0 : (m - x • r) ⬝ᵥ p = 0 := by
      rw [sub_dotProduct, smul_dotProduct, hmp, hrp]; simp
    have hw0 : m - x • r ≠ 0 := by
      intro h
      have : (m - x • r) ⬝ᵥ m = D := by
        rw [sub_dotProduct, smul_dotProduct, dotProduct_comm r m, hmr, hD]; simp
      rw [h, zero_dotProduct] at this
      exact hD0 this.symm
    have := hplane (m - x • r)
    rw [if_pos hwp0] at this
    have := hV4 _ hw0
    omega
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hwW, hwp0⟩ := Finset.mem_filter.mp hw
    rw [hcnt]
    have hfe : (V.erase p).filter (fun v => (F v).1 = cx w) =
        (V.erase p).filter (fun v => w ⬝ᵥ v = 0) :=
      Finset.filter_congr (fun v hv => (hcv w hwW hwp0 v hv).symm)
    rw [hfe]
    have := hplane w
    rw [if_pos hwp0, (hW w hwW).2] at this
    omega
  · intro μ b
    rw [hcnt]
    have hfe : (V.erase p).filter (fun v => (F v).2 = μ * (F v).1 + b) =
        (V.erase p).filter (fun v => (p - μ • m - b • r) ⬝ᵥ v = 0) :=
      Finset.filter_congr (fun v hv => hnonv μ b v hv)
    rw [hfe]
    have hwp0 : (p - μ • m - b • r) ⬝ᵥ p ≠ 0 := by
      rw [sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, hmp, hrp]; simpa using hpp
    have hw0 : p - μ • m - b • r ≠ 0 := by
      intro h; rw [h, zero_dotProduct] at hwp0; exact hwp0 rfl
    have := hplane (p - μ • m - b • r)
    rw [if_neg hwp0] at this
    have := hV4 _ hw0
    omega
  · intro l hl
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hwW, hwp0⟩ := Finset.mem_filter.mp hw
    rw [hcnt]
    have hfe : (V.erase p).filter (fun v => (F v).2 = (lf w).1 * (F v).1 + (lf w).2) =
        (V.erase p).filter (fun v => w ⬝ᵥ v = 0) :=
      Finset.filter_congr (fun v hv => (hlv w hwp0 v hv).symm)
    rw [hfe]
    have := hplane w
    rw [if_neg hwp0, (hW w hwW).2] at this
    omega
  · rintro ⟨v, hv⟩
    rw [← Finset.card_filter_add_card_filter_not (fun w => w ⬝ᵥ p = 0), add_comm]
    congr 1
    · rw [Finset.filter_image, Finset.card_image_of_injOn
        (hlfinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))), Finset.filter_filter,
        Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro w hwW
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, (hlv w h2 v hv).mp h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨(hlv w h2 v hv).mpr h1, h2⟩
    · rw [Finset.filter_filter]
      split_ifs with hC
      · obtain ⟨w0, hw0, hcx0⟩ := Finset.mem_image.mp hC
        obtain ⟨hw0W, hw0p⟩ := Finset.mem_filter.mp hw0
        have hc' : cx w0 = X v := hcx0
        rw [Finset.card_eq_one]
        refine ⟨w0, ?_⟩
        ext w
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hwW, hwv, hwp0⟩
          have e := (hcv w hwW hwp0 v hv).mp hwv
          exact hcxinj (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hwW, hwp0⟩))
            (Finset.mem_coe.mpr hw0) (e.symm.trans hc'.symm)
        · intro h
          rw [h]
          exact ⟨hw0W, (hcv w0 hw0W hw0p v hv).mpr hc'.symm, hw0p⟩
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        rintro w hw
        obtain ⟨hwW, hwv, hwp0⟩ := Finset.mem_filter.mp hw
        apply hC
        exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwW, hwp0⟩,
          ((hcv w hwW hwp0 v hv).mp hwv).symm⟩

end OMAProof60104

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R3.H1 := OMAProof60104.main
