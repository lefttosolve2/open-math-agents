import OMAReductions.R_Erdos82_erdos_82_R3
import Mathlib

-- Polynomial-size nearly regular induced subgraphs, following the density
-- argument of Alon, Krivelevich and Sudakov (SIAM J. Discrete Math., 2008).

open Finset Filter
open scoped BigOperators Classical

section
variable {V : Type*} (G : SimpleGraph V)

private noncomputable def deg (S : Finset V) (v : V) : ℝ :=
  (S.filter (G.Adj v)).card

private noncomputable def adjWeight (u v : V) : ℝ := if G.Adj u v then 1 else 0

private noncomputable def cross (S T : Finset V) : ℝ :=
  ∑ v ∈ S, deg G T v

private lemma deg_eq_sum (S : Finset V) (u : V) :
    deg G S u = ∑ v ∈ S, adjWeight G u v := by
  simp [deg, adjWeight, Finset.sum_boole]

private lemma cross_comm (S T : Finset V) : cross G S T = cross G T S := by
  simp only [cross, deg_eq_sum]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by
    unfold adjWeight
    rw [G.adj_comm (u := u) (v := v)]

private lemma cross_insert (S T : Finset V) (v : V) (hv : v ∉ S) :
    cross G (insert v S) T = deg G T v + cross G S T := by
  simp [cross, hv]

private lemma deg_insert (S : Finset V) (u v : V) (hv : v ∉ S) :
    deg G (insert v S) u = adjWeight G u v + deg G S u := by
  simp [deg_eq_sum, hv]

private lemma cross_self_insert (S : Finset V) (v : V) (hv : v ∉ S) :
    cross G (insert v S) (insert v S) = cross G S S + 2 * deg G S v := by
  rw [cross_insert G S _ v hv, cross_comm G S, cross_insert G S _ v hv,
    deg_insert G S v v hv]
  simp [adjWeight]
  ring

private lemma cross_union (S T R : Finset V) (h : Disjoint S T) :
    cross G (S ∪ T) R = cross G S R + cross G T R :=
  sum_union h

private lemma deg_nonneg (S : Finset V) (u : V) : 0 ≤ deg G S u := by
  unfold deg
  positivity

private lemma deg_mono {S T : Finset V} (h : S ⊆ T) (v : V) :
    deg G S v ≤ deg G T v := by
  unfold deg
  exact_mod_cast card_le_card (filter_subset_filter _ h)

private lemma cross_nonneg (S T : Finset V) : 0 ≤ cross G S T :=
  sum_nonneg fun v _ => deg_nonneg G T v

private lemma cross_self_le (S : Finset V) : cross G S S ≤ (S.card : ℝ)^2 := by
  calc
    _ ≤ ∑ _v ∈ S, (S.card : ℝ) :=
      sum_le_sum fun v _ => by
        unfold deg
        exact_mod_cast card_le_card (filter_subset (G.Adj v) S)
    _ = _ := by simp [pow_two]

-- Average the assumed quadratic bound over all subsets of B, keeping A fixed.
-- The variance of the cardinality of a half-sample of B is B.card / 4.
private lemma cross_half_sample (A B : Finset V) (hAB : Disjoint A B)
    (C : ℝ)
    (h : ∀ X ⊆ B, cross G (A ∪ X) (A ∪ X) ≤ C * ((A ∪ X).card : ℝ)^2) :
    4 * cross G A A + 4 * cross G A B + cross G B B ≤
      C * ((2 * (A.card : ℝ) + (B.card : ℝ))^2 + (B.card : ℝ)) := by
  induction B using Finset.induction_on generalizing A with
  | empty =>
    have h0 := h ∅ (empty_subset _)
    simp [cross, deg] at h0 ⊢
    nlinarith
  | @insert v B hv ih =>
    have hvA : v ∉ A := fun ha => (disjoint_left.mp hAB) ha (mem_insert_self _ _)
    have hAB' : Disjoint A B := hAB.mono_right (subset_insert _ _)
    have hABv : Disjoint (insert v A) B := by
      rw [disjoint_left]
      intro w hw hwB
      rcases mem_insert.mp hw with rfl | hwA
      · exact hv hwB
      · exact disjoint_left.mp hAB' hwA hwB
    have h₀ := ih A hAB' fun X hX => h X (hX.trans (subset_insert _ _))
    have h₁ := ih (insert v A) hABv fun X hX => by
      rw [Finset.insert_union, ← Finset.union_insert]
      exact h (insert v X) (insert_subset_insert _ hX)
    rw [cross_self_insert G A v hvA, cross_insert G A B v hvA,
      card_insert_of_notMem hvA, Nat.cast_add, Nat.cast_one] at h₁
    rw [cross_self_insert G B v hv, cross_comm G A (insert v B),
      cross_insert G B A v hv, cross_comm G B A,
      card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
    nlinarith only [h₀, h₁]

private lemma cross_rows_bound (S A : Finset V) (hA : A ⊆ S) (C : ℝ)
    (h : ∀ T, A ⊆ T → T ⊆ S → cross G T T ≤ C * (T.card : ℝ)^2) :
    cross G S S + 2 * cross G A S ≤
      C * (((S.card : ℝ) + (A.card : ℝ))^2 + ((S.card : ℝ) - (A.card : ℝ))) := by
  let B := S \ A
  have hd : Disjoint A B := disjoint_sdiff
  have hu : A ∪ B = S := union_sdiff_of_subset hA
  have hc : (B.card : ℝ) + (A.card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hA
  have hsum := cross_half_sample G A B hd C fun X hX =>
    h _ subset_union_left (union_subset hA (hX.trans sdiff_subset))
  have hAS : cross G A S = cross G A A + cross G A B := by
    rw [← hu, cross_comm G A, cross_union G A B A hd, cross_comm G B A]
  have hBS : cross G B S = cross G A B + cross G B B := by
    rw [← hu, cross_comm G B, cross_union G A B B hd]
  rw [← hu, cross_union G A B _ hd, hu, hAS, hBS]
  have hBc : (B.card : ℝ) = (S.card : ℝ) - (A.card : ℝ) := by linarith
  rw [hBc] at hsum
  ring_nf at hsum ⊢
  linarith only [hsum, cross_nonneg G A A]

end

section
variable {V : Type*} (G : SimpleGraph V)

private lemma norm_rows_bound
    (S A : Finset V) (hA : A ⊆ S) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 16)
    (hS : 0 < (S.card : ℝ)) (hE : 0 < cross G S S)
    (hsmall : 1 / (S.card : ℝ) ≤ (t / 32)^2)
    (hr₁ : t / 32 ≤ (A.card : ℝ) / S.card)
    (hr₂ : (A.card : ℝ) / S.card ≤ 2 * (t / 32))
    (hcap : ∀ T ⊆ S, t / 32 ≤ (T.card : ℝ) / S.card →
      cross G T T / cross G S S ≤ (1 + (t / 32)^2) * ((T.card : ℝ) / S.card)^2) :
    cross G A S / cross G S S < (1 + t) * ((A.card : ℝ) / S.card) := by
  let m : ℝ := S.card
  let a : ℝ := A.card
  let E := cross G S S
  let b := t / 32
  have hh := cross_rows_bound G S A hA ((1 + b^2) * E / m^2) (fun T hAT hTS => by
    have hc : (A.card : ℝ) ≤ T.card := by exact_mod_cast card_le_card hAT
    have h := (div_le_iff₀ hE).mp
      (hcap T hTS (hr₁.trans (div_le_div_of_nonneg_right hc hS.le)))
    refine h.trans_eq ?_
    change (1 + b^2) * ((T.card : ℝ) / m)^2 * E =
      (1 + b^2) * E / m^2 * (T.card : ℝ)^2
    field_simp)
  change E + 2 * cross G A S ≤ (1 + b^2) * E / m^2 * ((m + a)^2 + (m - a)) at hh
  have hdiv := div_le_div_of_nonneg_right hh hE.le
  change (E + 2 * cross G A S) / E ≤
    ((1 + b^2) * E / m^2 * ((m + a)^2 + (m - a))) / E at hdiv
  rw [add_div, div_self (show E ≠ 0 from hE.ne'), mul_div_assoc] at hdiv
  have hn : 1 + 2 * (cross G A S / E) ≤
      (1 + b^2) * ((1 + a / m)^2 + (1 - a / m) / m) := by
    refine hdiv.trans_eq ?_
    field_simp [show m ≠ 0 from hS.ne', show E ≠ 0 from hE.ne']
  let r := a / m
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hr0 : 0 ≤ r := div_nonneg ha0 hS.le
  have hb : 0 < b := by dsimp [b]; positivity
  have hb' : b ≤ 1 / 32 := by dsimp [b]; linarith
  change b ≤ r at hr₁
  change r ≤ 2 * b at hr₂
  have hr : r ≤ 1 := by linarith
  have hvar : (1 - r) / m ≤ b^2 := by
    exact (div_le_div_of_nonneg_right (by linarith) hS.le).trans hsmall
  have hrsq : r^2 ≤ 4 * b^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 2*b-r by linarith)
      (show 0 ≤ 2*b+r by linarith)]
  have hsum : (1 + r)^2 + (1 - r) / m ≤ 5 := by
    have hb2 : b^2 ≤ 1 := by nlinarith [mul_nonneg hb.le (show 0 ≤ 1-b by linarith)]
    nlinarith only [hvar, hb2, sq_nonneg r, hr, hr0, mul_nonneg hr0 (sub_nonneg.mpr hr)]
  have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg b)
  have htr := mul_le_mul_of_nonneg_left hr₁ ht.le
  change 1 + 2 * (cross G A S / E) ≤
    (1 + b^2) * ((1 + r)^2 + (1 - r) / m) at hn
  change cross G A S / E < (1 + t) * r
  have hstrict : 10 * b^2 < 2 * t * b := by
    dsimp [b]
    nlinarith only [mul_pos ht ht]
  nlinarith only [hn, hvar, hrsq, hmul, htr, hstrict]

private lemma cross_remove (S A : Finset V) (hA : A ⊆ S) :
    cross G S S - 2 * cross G A S ≤ cross G (S \ A) (S \ A) := by
  let R := S \ A
  have hd : Disjoint A R := disjoint_sdiff
  have hu : A ∪ R = S := union_sdiff_of_subset hA
  have e₁ : cross G S S = cross G A S + cross G R S := by
    conv_lhs => rw [← hu]
    rw [cross_union G A R _ hd, hu]
  have e₂ : cross G R S = cross G A R + cross G R R := by
    rw [cross_comm G R S, ← hu, cross_union G A R _ hd]
  have e₃ : cross G A S = cross G A A + cross G A R := by
    rw [cross_comm G A S, ← hu, cross_union G A R _ hd, cross_comm G R A]
  change _ ≤ cross G R R
  linarith only [e₁, e₂, e₃, cross_nonneg G A A]

private lemma normalized_ceil {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x)
    (hsmall : 1 / m ≤ x) :
    x ≤ (⌈x*m⌉₊ : ℝ) / m ∧ (⌈x*m⌉₊ : ℝ) / m ≤ 2*x := by
  constructor
  · exact (le_div_iff₀ hm).mpr (Nat.le_ceil _)
  · apply (div_le_iff₀ hm).mpr
    have h₁ := (div_le_iff₀ hm).mp hsmall
    have h₂ := Nat.ceil_lt_add_one (mul_nonneg hx hm.le)
    linarith

end

section
variable {V : Type*} (G : SimpleGraph V)

-- Trim the high-degree vertices, then maximize the surplus above a low-degree
-- threshold among sets within a fixed deletion budget.
private lemma regular_of_cap (S : Finset V) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 16)
    (hS : 0 < (S.card : ℝ)) (hE : 0 < cross G S S)
    (hsmall : 1 / (S.card : ℝ) ≤ (t / 32)^2)
    (hcap : ∀ T ⊆ S, t / 32 ≤ (T.card : ℝ) / S.card →
      cross G T T / cross G S S ≤ (1 + (t / 32)^2) * ((T.card : ℝ) / S.card)^2) :
    ∃ U ⊆ S, (S.card : ℝ) / 2 ≤ U.card ∧
      ∀ v ∈ U, (1 - 4*t) * cross G S S / S.card ≤ deg G U v ∧
        deg G U v ≤ (1 + t) * cross G S S / S.card := by
  let m : ℝ := S.card
  let E := cross G S S
  let b := t / 32
  let a := ⌈b*m⌉₊
  let k := ⌈t*m⌉₊
  let r : ℝ := (a : ℝ) / m
  let s : ℝ := (k : ℝ) / m
  have hb : 0 < b := by dsimp [b]; positivity
  have hb' : b ≤ t := by dsimp [b]; linarith
  have hb₂ : b^2 ≤ b := by
    nlinarith only [mul_nonneg hb.le (show 0 ≤ 1-b by linarith)]
  obtain ⟨hr₁, hr₂⟩ := normalized_ceil hS hb.le (hsmall.trans hb₂)
  obtain ⟨hs₁, hs₂⟩ := normalized_ceil hS ht.le (hsmall.trans (hb₂.trans hb'))
  change b ≤ r at hr₁
  change r ≤ 2*b at hr₂
  change t ≤ s at hs₁
  change s ≤ 2*t at hs₂
  have haS : a ≤ S.card := by
    have hh : r ≤ 1 := by dsimp [b] at hr₂; linarith
    have h' := (div_le_iff₀ hS).mp hh
    exact_mod_cast (show (a : ℝ) ≤ (S.card : ℝ) by simpa [m] using h')
  let H := S.filter fun v => (1 + t)*E/m < deg G S v
  have hHS : H ⊆ S := filter_subset _ _
  have hHa : H.card ≤ a := by
    by_contra! hh
    obtain ⟨A, hAH, hAa⟩ := exists_subset_card_eq hh.le
    have hrow := norm_rows_bound G S A (hAH.trans hHS) ht ht' hS hE hsmall
      (by simpa [r, m, hAa] using hr₁) (by simpa [r, m, hAa] using hr₂) hcap
    have hsum : (a : ℝ) * ((1+t)*E/m) ≤ cross G A S := by
      calc
        _ = ∑ _v ∈ A, (1+t)*E/m := by simp [hAa]
        _ ≤ _ := sum_le_sum fun v hv => (mem_filter.mp (hAH hv)).2.le
    have h' := (div_lt_iff₀ hE).mp hrow
    rw [hAa] at h'
    change cross G A S < (1+t)*((a : ℝ)/m)*E at h'
    ring_nf at hsum h'
    exact (not_lt_of_ge hsum) h'
  obtain ⟨A, hHA, hAS, hAa⟩ := exists_subsuperset_card_eq hHS hHa haS
  let R := S \ A
  have hRS : R ⊆ S := sdiff_subset
  have hRc : (R.card : ℝ) / m = 1 - r := by
    have hc : (R.card : ℝ) + (a : ℝ) = m := by
      change (R.card : ℝ) + (a : ℝ) = (S.card : ℝ)
      exact_mod_cast (show R.card + a = S.card by rw [← hAa]; exact card_sdiff_add_card_eq_card hAS)
    calc
      _ = (m - (a : ℝ))/m := by rw [show (R.card : ℝ) = m - (a : ℝ) by linarith]
      _ = _ := by rw [sub_div, div_self (show m ≠ 0 from hS.ne')]
  have hRdeg : ∀ v ∈ R, deg G R v ≤ (1+t)*E/m := by
    intro v hv
    apply (deg_mono G hRS v).trans
    apply le_of_not_gt
    intro hv'
    exact (mem_sdiff.mp hv).2 (hHA (mem_filter.mpr ⟨hRS hv, hv'⟩))
  have hrow := norm_rows_bound G S A hAS ht ht' hS hE hsmall
    (by simpa [r, m, hAa] using hr₁) (by simpa [r, m, hAa] using hr₂) hcap
  have hRmass : 1 - 2*(1+t)*r ≤ cross G R R / E := by
    have hrem := div_le_div_of_nonneg_right (cross_remove G S A hAS) hE.le
    change (E - 2 * cross G A S) / E ≤ cross G R R / E at hrem
    rw [sub_div, div_self hE.ne', mul_div_assoc] at hrem
    rw [hAa] at hrow
    change cross G A S / E < (1+t)*r at hrow
    linarith only [hrem, hrow]
  let F := R.powerset.filter fun T => R.card ≤ T.card + k
  let score (T : Finset V) := cross G T T / E - 2*(1-4*t)*((T.card : ℝ)/m)
  have hRF : R ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, by omega⟩
  obtain ⟨U, hUF, hmax⟩ := F.exists_max_image score ⟨R, hRF⟩
  have hUR : U ⊆ R := mem_powerset.mp (mem_filter.mp hUF).1
  have hUk : R.card ≤ U.card + k := (mem_filter.mp hUF).2
  have hUc : 1 - r - s ≤ (U.card : ℝ)/m := by
    have h := div_le_div_of_nonneg_right
      (show (R.card : ℝ) ≤ (U.card : ℝ) + (k : ℝ) by exact_mod_cast hUk) hS.le
    rw [add_div, hRc] at h
    linarith only [h, show s = (k : ℝ)/m from rfl]
  have hr₂' : r ≤ t/16 := by dsimp [b] at hr₂; linarith
  have hUhalf : 1/2 ≤ (U.card : ℝ)/m := by linarith
  have hstrict : R.card < U.card + k := by
    by_contra! hle
    have heq : R.card = U.card + k := le_antisymm hUk hle
    have hrat : (U.card : ℝ)/m = 1-r-s := by
      have h := congrArg (fun n : ℕ => (n : ℝ)/m) heq
      change (R.card : ℝ)/m = ((U.card + k : ℕ) : ℝ)/m at h
      rw [Nat.cast_add, add_div, hRc] at h
      linarith only [h, show s = (k : ℝ)/m from rfl]
    have hcapU := hcap U (hUR.trans hRS) (show b ≤ (U.card : ℝ)/m by linarith)
    rw [hrat] at hcapU
    have hsur := hmax R hRF
    change cross G R R / E - 2*(1-4*t)*((R.card : ℝ)/m) ≤
      cross G U U / E - 2*(1-4*t)*((U.card : ℝ)/m) at hsur
    rw [hRc, hrat] at hsur
    have hr0 : 0 ≤ r := hr₁.trans' hb.le
    have hz0 : 0 ≤ r+s := by linarith
    have hz₁ : r+s ≤ 1 := by linarith
    have hz₂ : r+s ≤ (17/8)*t := by linarith
    have hsq : (r+s)^2 ≤ 5*t^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hz₂)
        (show 0 ≤ (17/8)*t+(r+s) by linarith), sq_nonneg t]
    have hvar : b^2*(1-r-s)^2 ≤ t^2/1024 := by
      have hh : (1-r-s)^2 ≤ 1 := by
        nlinarith only [mul_nonneg hz0 (show 0 ≤ 2-(r+s) by linarith)]
      calc
        _ ≤ b^2*1 := mul_le_mul_of_nonneg_left hh (sq_nonneg b)
        _ = _ := by dsimp [b]; ring
    have htr := mul_le_mul_of_nonneg_left hr₂' ht.le
    have hts := mul_le_mul_of_nonneg_left hs₁ ht.le
    change cross G U U / E ≤ (1+b^2)*(1-r-s)^2 at hcapU
    nlinarith only [hRmass, hsur, hcapU, hsq, hvar, htr, hts, mul_pos ht ht]
  refine ⟨U, hUR.trans hRS, ?_, ?_⟩
  · have hh := (le_div_iff₀ hS).mp hUhalf
    linarith only [hh, show m = (S.card : ℝ) from rfl]
  intro v hv
  refine ⟨?_, (deg_mono G hUR v).trans (hRdeg v (hUR hv))⟩
  have hvF : U.erase v ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans hUR), by rw [card_erase_of_mem hv]; omega⟩
  have hsur := hmax (U.erase v) hvF
  have he : cross G U U = cross G (U.erase v) (U.erase v) + 2 * deg G U v := by
    have h := cross_self_insert G (U.erase v) v (notMem_erase _ _)
    rw [insert_erase hv] at h
    rw [← insert_erase hv, deg_insert G (U.erase v) v v (notMem_erase _ _),
      show adjWeight G v v = 0 by simp [adjWeight], zero_add, insert_erase hv]
    exact h
  have hc : (U.card : ℝ) = ((U.erase v).card : ℝ) + 1 := by
    exact_mod_cast (card_erase_add_one hv).symm
  change cross G (U.erase v) (U.erase v) / E - 2*(1-4*t)*(((U.erase v).card : ℝ)/m) ≤
    cross G U U / E - 2*(1-4*t)*((U.card : ℝ)/m) at hsur
  rw [he, hc, add_div, add_div, mul_div_assoc] at hsur
  apply (div_le_iff₀ hS).mpr
  have hd : (1-4*t)*(1/m) ≤ deg G U v / E := by linarith only [hsur]
  have hdm := (le_div_iff₀ hE).mp hd
  calc
    (1-4*t)*E = ((1-4*t)*(1/m)*E)*m := by
      field_simp [show m ≠ 0 from hS.ne']
    _ ≤ deg G U v * m := mul_le_mul_of_nonneg_right hdm hS.le

end

section
variable {V : Type*} (G : SimpleGraph V)

private lemma exists_indep_of_max_degree (S : Finset V) {D : ℝ}
    (hdeg : ∀ v ∈ S, deg G S v ≤ D) :
    ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ (S.card : ℝ) ≤ (I.card : ℝ)*(D+1) := by
  let F : Finset (Finset V) := S.powerset.filter fun (T : Finset V) => G.IsIndepSet (T : Set V)
  have hF : F.Nonempty := ⟨∅, by simp [F, SimpleGraph.isIndepSet_iff]⟩
  obtain ⟨I, hI, hmax⟩ := F.exists_max_image card hF
  have hIS : I ⊆ S := mem_powerset.mp (mem_filter.mp hI).1
  have hi : G.IsIndepSet (I : Set V) := (mem_filter.mp hI).2
  let C (v : V) := insert v (S.filter (G.Adj v))
  have hcover : S ⊆ I.biUnion C := by
    intro w hw
    by_contra hn
    have hwI : w ∉ I := fun h => hn (mem_biUnion.mpr ⟨w, h, mem_insert_self _ _⟩)
    have hna : ∀ u ∈ I, ¬ G.Adj w u := by
      intro u hu hadj
      exact hn (mem_biUnion.mpr ⟨u, hu, mem_insert_of_mem
        (mem_filter.mpr ⟨hw, hadj.symm⟩)⟩)
    have hind : G.IsIndepSet ((insert w I : Finset V) : Set V) := by
      apply G.isClique_compl.mp
      rw [coe_insert]
      exact (G.isClique_compl.mpr hi).insert fun v hv hne =>
        (G.compl_adj w v).mpr ⟨hne, hna v hv⟩
    have hc := hmax (insert w I) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hw hIS), hind⟩)
    rw [card_insert_of_notMem hwI] at hc
    omega
  refine ⟨I, hIS, hi, ?_⟩
  calc
    (S.card : ℝ) ≤ ((I.biUnion C).card : ℝ) := by exact_mod_cast card_le_card hcover
    _ ≤ ∑ v ∈ I, ((C v).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _v ∈ I, (D+1) := by
      apply sum_le_sum
      intro v hv
      have hh := hdeg v (hIS hv)
      simpa [C, G.irrefl, deg] using add_le_add_right hh 1
    _ = _ := by simp [mul_add]

private lemma sparse_indep (S : Finset V) {D : ℝ} (hD : 0 < D)
    (hs : cross G S S ≤ (S.card : ℝ) * D) :
    ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ (S.card : ℝ) ≤ 2*(I.card : ℝ)*(2*D+1) := by
  let L := S.filter fun v => deg G S v ≤ 2*D
  let H := S.filter fun v => ¬ deg G S v ≤ 2*D
  have hH : (H.card : ℝ)*(2*D) ≤ (S.card : ℝ)*D := by
    calc
      _ = ∑ _v ∈ H, 2*D := by simp
      _ ≤ cross G H S := sum_le_sum fun v hv => (le_of_not_ge (mem_filter.mp hv).2)
      _ ≤ cross G S S := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun v _ _ => deg_nonneg G S v
      _ ≤ _ := hs
  have hHc : 2*(H.card : ℝ) ≤ S.card := by
    apply le_of_mul_le_mul_right _ hD
    linarith only [hH]
  have hcard : (L.card : ℝ) + (H.card : ℝ) = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) (p := fun v => deg G S v ≤ 2*D)
  have hLS : L ⊆ S := filter_subset _ _
  obtain ⟨I, hIL, hi, hc⟩ := exists_indep_of_max_degree G L fun v hv =>
      (deg_mono G hLS v).trans (mem_filter.mp hv).2
  exact ⟨I, hIL.trans hLS, hi, by linarith only [hHc, hcard, hc]⟩

end

private lemma small_exponent {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ b^(-e) ≤ 1+b^2 := by
  let L := -Real.log b
  have hL : 0 < L := neg_pos.mpr (Real.log_neg hb hb')
  have hp : 1 < 1+b^2 := by nlinarith only [mul_pos hb hb]
  let e := min 1 (Real.log (1+b^2) / L)
  have he : 0 < e := lt_min (by norm_num) (div_pos (Real.log_pos hp) hL)
  refine ⟨e, he, min_le_left _ _, ?_⟩
  have h := (le_div_iff₀ hL).mp (min_le_right 1 (Real.log (1+b^2)/L))
  rw [Real.rpow_def_of_pos hb, ← Real.exp_log (lt_trans zero_lt_one hp), Real.exp_le_exp]
  change e*L ≤ Real.log (1+b^2) at h
  dsimp [L] at h
  nlinarith only [h]

-- Maximizing the scaled density bounds the density of every large subset.
private lemma density_cap {V : Type*} (G : SimpleGraph V) (W : Finset V)
    {b e : ℝ} (hb : 0 < b) (he : 0 < e) (he' : e ≤ 1) (hbe : b^(-e) ≤ 1+b^2)
    (hW : 0 < (W.card : ℝ)) (hdense : (W.card : ℝ)^(2-e/2) ≤ cross G W W) :
    ∃ S ⊆ W, (W.card : ℝ)^(e/2) ≤ S.card ∧ 0 < cross G S S ∧
      ∀ T ⊆ S, b ≤ (T.card : ℝ)/S.card →
        cross G T T / cross G S S ≤ (1+b^2)*((T.card : ℝ)/S.card)^2 := by
  let f (T : Finset V) := cross G T T / (T.card : ℝ)^(2-e)
  obtain ⟨S, hSM, hm⟩ := W.powerset.exists_max_image f ⟨W, mem_powerset.mpr Subset.rfl⟩
  have hSW := mem_powerset.mp hSM
  have hl : (W.card : ℝ)^(e/2) ≤ f S := by
    refine le_trans ?_ (hm W (mem_powerset.mpr Subset.rfl))
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hW _)).mpr
    rw [← Real.rpow_add hW, show e/2+(2-e) = 2-e/2 by ring]
    exact hdense
  have hp : 0 < f S := (Real.rpow_pos_of_pos hW _).trans_le hl
  have hS0 : 0 < S.card := by
    by_contra! h
    have hz : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    have hne : 2-e ≠ 0 := by linarith
    simp [f, hz, Real.zero_rpow hne] at hp
  have hS : 0 < (S.card : ℝ) := by exact_mod_cast hS0
  have hE : 0 < cross G S S := (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hS _)).mp hp
  refine ⟨S, hSW, hl.trans ?_, hE, ?_⟩
  · have hS₁ : 1 ≤ (S.card : ℝ) := by exact_mod_cast hS0
    calc
      f S ≤ (S.card : ℝ)^2 / (S.card : ℝ)^(2-e) :=
        div_le_div_of_nonneg_right (cross_self_le G S) (by positivity)
      _ = (S.card : ℝ)^e := by
        rw [← Real.rpow_two (S.card : ℝ), ← Real.rpow_sub hS 2 (2-e), show 2-(2-e)=e by ring]
      _ ≤ _ := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hS₁ he'
  intro T hTS hratio
  let r : ℝ := (T.card : ℝ)/S.card
  have hr : 0 < r := hb.trans_le hratio
  have hbound := hm T (mem_powerset.mpr (hTS.trans hSW))
  have hspos := Real.rpow_pos_of_pos hS (2-e)
  have hT : 0 < (T.card : ℝ) := (div_pos_iff_of_pos_right hS).mp hr
  have hTpos := Real.rpow_pos_of_pos hT (2-e)
  have hmax := (div_le_div_iff₀ hTpos hspos).mp hbound
  calc
    cross G T T / cross G S S ≤ r^(2-e) := by
      rw [show r^(2-e) = (T.card : ℝ)^(2-e)/(S.card : ℝ)^(2-e) from Real.div_rpow hT.le hS.le _]
      apply (div_le_div_iff₀ hE hspos).mpr
      rwa [mul_comm ((T.card : ℝ)^(2-e))]
    _ = r^2*r^(-e) := by
      rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_two]
    _ ≤ _ := by
      have hh := (Real.rpow_le_rpow_of_nonpos hb hratio (neg_nonpos.mpr he.le)).trans hbe
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hh (sq_nonneg r)

theorem OMA.solution : OMA.R_Erdos82_erdos_82_R3.H1 := by
  intro q hq
  let Q : ℝ := q
  have hQ : 1 ≤ Q := by
    change (1 : ℝ) ≤ (q : ℝ)
    exact_mod_cast hq
  let t : ℝ := 1/(8*(Q+1))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t ≤ 1/16 := by
    apply div_le_div_of_nonneg_left (by norm_num) _ <;> linarith
  let b := t/32
  have hb : 0 < b := by dsimp [b]; positivity
  have hb' : b < 1 := by dsimp [b]; linarith
  obtain ⟨e, he, he', hbe⟩ := small_exponent hb hb'
  let α := e/4
  have hα : 0 < α := by dsimp [α]; positivity
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)^α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hlim (max 6 (1/b^2))
  refine ⟨α, hα, max N 1, ?_⟩
  intro n hn G
  let W : Finset (Fin n) := univ
  let x : ℝ := n
  have hx₁ : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (le_max_right N 1).trans hn
  have hx : 0 < x := by linarith
  have hW : (W.card : ℝ) = x := by simp [W, x]
  have hgrow := hN n ((le_max_left N 1).trans hn)
  have h6 : 6 ≤ x^α := (le_max_left _ _).trans hgrow
  have hbnd : 1/b^2 ≤ x^α := (le_max_right _ _).trans hgrow
  have hxα : x^α * x^α = x^(e/2) := by
    rw [← Real.rpow_add hx, show α+α=e/2 by dsimp [α]; ring]
  have hlarge : 6*x^α ≤ x^(e/2) := by
    rw [← hxα]
    exact mul_le_mul_of_nonneg_right h6 (by positivity)
  by_cases hd : x^(2-e/2) ≤ cross G W W
  · obtain ⟨S, hSW, hsize, hE, hcap⟩ := density_cap G W hb he he' hbe (hW ▸ hx)
      (by rwa [hW])
    rw [hW] at hsize
    have hS : 0 < (S.card : ℝ) := (Real.rpow_pos_of_pos hx _).trans_le hsize
    have hp : 1 / (S.card : ℝ) ≤ b^2 := by
      have hxb : x^α ≤ x^(e/2) := by
        apply Real.rpow_le_rpow_of_exponent_le hx₁
        dsimp [α]
        linarith
      have hh := (hbnd.trans hxb).trans hsize
      exact (div_le_iff₀ hS).mpr (by
        have h := (div_le_iff₀ (show 0 < b^2 by positivity)).mp hh
        simpa [mul_comm] using h)
    obtain ⟨U, _, hU, hdeg⟩ := regular_of_cap G S ht ht' hS hE hp hcap
    refine ⟨U, by linarith only [hU, hsize, hlarge, Real.rpow_nonneg hx.le α], ?_⟩
    intro u hu v hv
    have htQ : (8*(Q+1))*t = 1 := by
      dsimp [t]
      field_simp [show Q+1 ≠ 0 by linarith]
    have hcoef : Q*(1+t) ≤ (Q+1)*(1-4*t) := by
      nlinarith only [htQ, mul_nonneg ht.le (show 0 ≤ 3*Q+4 by linarith)]
    have hreal : Q * deg G U u ≤ (Q+1) * deg G U v := calc
      _ ≤ Q * ((1+t)*cross G S S/S.card) :=
        mul_le_mul_of_nonneg_left (hdeg u hu).2 (by linarith)
      _ ≤ (Q+1) * ((1-4*t)*cross G S S/S.card) := by
        have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hE.le) hS.le
        simpa only [mul_div_assoc, mul_assoc] using hh
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdeg v hv).1 (by linarith)
    unfold deg Q at hreal
    exact_mod_cast hreal
  · let D := x^(1-e/2)
    have hD : 0 < D := Real.rpow_pos_of_pos hx _
    have hD₁ : 1 ≤ D := Real.one_le_rpow hx₁ (by linarith)
    have hDprod : x*D = x^(2-e/2) := by
      change x * x^(1-e/2) = _
      rw [mul_comm x, ← Real.rpow_add_one hx.ne', show (1-e/2)+1=2-e/2 by ring]
    obtain ⟨I, -, hi, hI⟩ := sparse_indep G W hD (by
      rw [hW, hDprod]
      exact (lt_of_not_ge hd).le)
    have hcancel : x^(e/2) ≤ 6*(I.card : ℝ) := by
      apply le_of_mul_le_mul_right _ hD
      have hp : x^(e/2)*D = x := by
        rw [show D = x^(1-e/2) from rfl, ← Real.rpow_add hx,
          show e/2+(1-e/2)=1 by ring, Real.rpow_one]
      rw [hp]
      calc
        x ≤ 2*(I.card : ℝ)*(2*D+1) := by simpa only [hW] using hI
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left (show 2*D+1 ≤ 3*D by linarith)
            (show 0 ≤ 2*(I.card : ℝ) by positivity)
          linarith only [h]
    refine ⟨I, by linarith only [hlarge, hcancel], ?_⟩
    have hz (v : Fin n) (hv : v ∈ I) : I.filter (G.Adj v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hwI, ha⟩ := mem_filter.mp hw
      exact hi hv hwI ha.ne ha
    intro u hu v hv
    simp [hz u hu, hz v hv]
