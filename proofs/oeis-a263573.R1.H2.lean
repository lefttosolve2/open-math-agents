import OMAReductions.R_oeis_a263573_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases

namespace OMA.A263573Finite

open OMA.S_oeis_a263573 Finset
open scoped BigOperators

private def limit : ℕ := 401120980260

private noncomputable def primorial (k : ℕ) : ℕ := ∏ i ∈ range k, Nat.nth Nat.Prime i

private def smallPrime (i : ℕ) : ℕ :=
  ([2,3,5,7,11,13,17,19,23,29,31,37] : List ℕ).getD i 0

private theorem prime_at {i : ℕ} (hi : i < 12) : Nat.nth Nat.Prime i = smallPrime i := by
  have nth_eq {i p : ℕ} (h : Nat.count Nat.Prime p = i) (hp : p.Prime) :
      Nat.nth Nat.Prime i = p := h ▸ Nat.nth_count hp
  interval_cases i <;> apply nth_eq <;> decide +kernel

private def smallPrimorial (k : ℕ) : ℕ := ∏ i ∈ range k, smallPrime i

private theorem smallPrimorial_eq {k : ℕ} (hk : k ≤ 12) : primorial k = smallPrimorial k := by
  classical
  exact prod_congr rfl fun i hi => prime_at ((mem_range.mp hi).trans_le hk)

private theorem nth_pos (i : ℕ) : 1 ≤ Nat.nth Nat.Prime i :=
  (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).one_lt.le

private theorem primorial_pos (k : ℕ) : 1 ≤ primorial k :=
  one_le_prod' fun i _ => nth_pos i

private theorem primorial_mono : Monotone primorial := by
  intro a b hab
  exact prod_le_prod_of_subset_of_one_le' (range_mono hab) fun i _ _ => nth_pos i

private def candidateProduct (s : Finset ℕ) : ℕ := ∏ k ∈ s, smallPrimorial k

private def candidates : Finset ℕ :=
  (((Icc 1 11).powerset).filter (fun s => candidateProduct s ≤ limit)).image candidateProduct

private theorem candidate_iff {n : ℕ} : n ∈ candidates ↔ IsPrimorialProd n ∧ n ≤ limit := by
  classical
  constructor
  · intro hn
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hn
    obtain ⟨hs, hsize⟩ := mem_filter.mp hs
    have hsub := mem_powerset.mp hs
    refine ⟨⟨s, fun hz => ?_, ?_⟩, hsize⟩
    · have h := (mem_Icc.mp (hsub hz)).1
      omega
    · exact prod_congr rfl fun k hk =>
        (smallPrimorial_eq ((mem_Icc.mp (hsub hk)).2.trans (by decide))).symm
  · rintro ⟨⟨s, hz, hprod⟩, hsize⟩
    have hsub : s ⊆ Icc 1 11 := by
      intro k hk
      have hpos : 1 ≤ k := by
        by_contra! h
        have : k = 0 := by omega
        exact hz (this ▸ hk)
      refine mem_Icc.mpr ⟨hpos, ?_⟩
      by_contra! hlarge
      have hbig : limit < primorial 12 := by rw [smallPrimorial_eq le_rfl]; decide +kernel
      have hlow : primorial k ≤ n := hprod.symm ▸ single_le_prod' (fun i _ => primorial_pos i) hk
      exact (not_lt_of_ge hsize) ((hbig.trans_le (primorial_mono (by omega))).trans_le hlow)
    have heq : candidateProduct s = n := by
      rw [hprod]
      exact prod_congr rfl fun k hk =>
        (smallPrimorial_eq ((mem_Icc.mp (hsub hk)).2.trans (by decide))).symm
    exact mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_powerset.mpr hsub, heq ▸ hsize⟩, heq⟩

private def subsetProducts : List ℕ → List ℕ
  | [] => [1]
  | q :: qs =>
    let tail := subsetProducts qs
    tail ++ tail.map (q * ·)

private def weight (w : ℕ × ℕ) : ℕ := w.1 ^ w.2

private theorem mul_eq_prod_mem {a b : ℕ} (factors : List (ℕ × ℕ))
    (hp : ∀ p ∈ factors, Nat.Prime p.1) (hab : a.Coprime b)
    (he : a * b = (factors.map weight).prod) : a ∈ subsetProducts (factors.map weight) := by
  induction factors generalizing a b with
  | nil =>
    have ha : a = 1 := Nat.dvd_one.mp ⟨b, he.symm⟩
    simp [ha, subsetProducts]
  | cons w ws ih =>
    obtain ⟨p,e⟩ := w
    have hprime := hp (p,e) (by simp)
    have ht w (hw : w ∈ ws) := hp w (List.mem_cons_of_mem _ hw)
    change a * b = p^e * (ws.map weight).prod at he
    have hd : p^e ∣ a*b := he ▸ dvd_mul_right _ _
    have hpos : 0 < p^e := pow_pos hprime.pos _
    change a ∈ subsetProducts (p^e :: ws.map weight)
    rw [subsetProducts, List.mem_append]
    by_cases hpa : p ∣ a
    · have hcop := hprime.coprime_iff_not_dvd.mpr fun hpb =>
        hprime.ne_one (Nat.eq_one_of_dvd_coprimes hab hpa hpb)
      obtain ⟨u, hu⟩ := (hcop.pow_left e).dvd_of_dvd_mul_right hd
      have hc : u.Coprime b := hab.coprime_dvd_left (hu ▸ dvd_mul_left _ _)
      have hu' : u*b = (ws.map weight).prod :=
        Nat.eq_of_mul_eq_mul_left hpos (by simpa only [hu, mul_assoc] using he)
      exact Or.inr (List.mem_map.mpr ⟨u, ih ht hc hu', hu.symm⟩)
    · have hcop := hprime.coprime_iff_not_dvd.mpr hpa
      obtain ⟨v,hv⟩ := (hcop.pow_left e).dvd_of_dvd_mul_left hd
      have hc : a.Coprime v := hab.coprime_dvd_right (hv ▸ dvd_mul_left _ _)
      have hv' : a*v = (ws.map weight).prod :=
        Nat.eq_of_mul_eq_mul_left hpos (by simpa only [hv, mul_left_comm] using he)
      exact Or.inl (ih ht hc hv')

private def good (n a : ℕ) : Bool :=
  let b := 2*n/a
  let c := Nat.sqrt (a^2+b^2)
  decide (0 < a ∧ 0 < b ∧ a^2+b^2 = c^2 ∧ a.Coprime b ∧ 2*n = a*b)

private structure Entry where
  n : ℕ
  factors : List (ℕ × ℕ)
  area : Bool

private def Entry.checked (r : Entry) : Bool :=
  r.factors.all (fun w => decide (Nat.Prime w.1)) &&
    decide ((r.factors.map weight).prod = 2*r.n) &&
    ((subsetProducts (r.factors.map weight)).any (good r.n) == r.area)

private theorem Entry.area_iff {r : Entry} (hr : r.checked = true) :
    IsArea r.n ↔ r.area = true := by
  simp only [Entry.checked, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨hpr,hprod⟩,hbool⟩ := hr
  have hpr' w (hw : w ∈ r.factors) := of_decide_eq_true (List.all_eq_true.mp hpr w hw)
  have hprod' : (r.factors.map weight).prod = 2*r.n := of_decide_eq_true hprod
  rw [← hbool, List.any_eq_true]
  constructor
  · rintro ⟨a,b,c,ha,hb,hsq,hcop,hab⟩
    have hin := mul_eq_prod_mem r.factors hpr' hcop (hab.symm.trans hprod'.symm)
    refine ⟨a, hin, ?_⟩
    have he : 2*r.n/a = b := by rw [hab, Nat.mul_div_cancel_left _ ha]
    have hc : Nat.sqrt (a^2+b^2) = c := by rw [hsq, pow_two, Nat.sqrt_eq]
    simpa only [good, he, hc, decide_eq_true_eq] using And.intro ha ⟨hb, hsq, hcop, hab⟩
  · rintro ⟨a, _, hgood⟩
    exact ⟨a, 2*r.n/a, Nat.sqrt (a^2+(2*r.n/a)^2), of_decide_eq_true hgood⟩

end OMA.A263573Finite

namespace OMA.A263573Finite

private def block0 : List Entry :=
[
  ⟨1, [(2, 1)], false⟩,
  ⟨2, [(2, 2)], false⟩,
  ⟨6, [(2, 2), (3, 1)], true⟩,
  ⟨12, [(2, 3), (3, 1)], false⟩,
  ⟨30, [(2, 2), (3, 1), (5, 1)], true⟩,
  ⟨60, [(2, 3), (3, 1), (5, 1)], true⟩,
  ⟨180, [(2, 3), (3, 2), (5, 1)], true⟩,
  ⟨210, [(2, 2), (3, 1), (5, 1), (7, 1)], true⟩,
  ⟨360, [(2, 4), (3, 2), (5, 1)], false⟩,
  ⟨420, [(2, 3), (3, 1), (5, 1), (7, 1)], false⟩,
  ⟨1260, [(2, 3), (3, 2), (5, 1), (7, 1)], false⟩,
  ⟨2310, [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)], true⟩,
  ⟨2520, [(2, 4), (3, 2), (5, 1), (7, 1)], false⟩,
  ⟨4620, [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1)], true⟩,
  ⟨6300, [(2, 3), (3, 2), (5, 2), (7, 1)], false⟩,
  ⟨12600, [(2, 4), (3, 2), (5, 2), (7, 1)], false⟩,
  ⟨13860, [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1)], false⟩,
  ⟨27720, [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1)], false⟩,
  ⟨30030, [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1)], false⟩,
  ⟨37800, [(2, 4), (3, 3), (5, 2), (7, 1)], false⟩,
  ⟨60060, [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1)], true⟩,
  ⟨69300, [(2, 3), (3, 2), (5, 2), (7, 1), (11, 1)], false⟩,
  ⟨75600, [(2, 5), (3, 3), (5, 2), (7, 1)], false⟩,
  ⟨138600, [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1)], false⟩,
  ⟨180180, [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)], false⟩,
  ⟨360360, [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)], false⟩,
  ⟨415800, [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1)], false⟩,
  ⟨485100, [(2, 3), (3, 2), (5, 2), (7, 2), (11, 1)], false⟩,
  ⟨510510, [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)], true⟩,
  ⟨831600, [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1)], false⟩,
  ⟨900900, [(2, 3), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1)], false⟩,
  ⟨970200, [(2, 4), (3, 2), (5, 2), (7, 2), (11, 1)], false⟩,
  ⟨1021020, [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)], false⟩,
  ⟨1801800, [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1)], false⟩,
  ⟨2910600, [(2, 4), (3, 3), (5, 2), (7, 2), (11, 1)], false⟩,
  ⟨3063060, [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)], false⟩,
  ⟨5405400, [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1)], false⟩,
  ⟨5821200, [(2, 5), (3, 3), (5, 2), (7, 2), (11, 1)], false⟩,
  ⟨6126120, [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)], false⟩,
  ⟨6306300, [(2, 3), (3, 2), (5, 2), (7, 2), (11, 1), (13, 1)], false⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block0_checked : block0.all Entry.checked = true := by decide +kernel

private def block1 : List Entry :=
[
  ⟨9699690, [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)], false⟩,
  ⟨10810800, [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1)], true⟩,
  ⟨12612600, [(2, 4), (3, 2), (5, 2), (7, 2), (11, 1), (13, 1)], false⟩,
  ⟨14553000, [(2, 4), (3, 3), (5, 3), (7, 2), (11, 1)], false⟩,
  ⟨15315300, [(2, 3), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)], false⟩,
  ⟨19399380, [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)], false⟩,
  ⟨29106000, [(2, 5), (3, 3), (5, 3), (7, 2), (11, 1)], false⟩,
  ⟨30630600, [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)], false⟩,
  ⟨37837800, [(2, 4), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1)], false⟩,
  ⟨58198140, [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)], false⟩,
  ⟨69369300, [(2, 3), (3, 2), (5, 2), (7, 2), (11, 2), (13, 1)], false⟩,
  ⟨75675600, [(2, 5), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1)], false⟩,
  ⟨87318000, [(2, 5), (3, 4), (5, 3), (7, 2), (11, 1)], false⟩,
  ⟨91891800, [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)], false⟩,
  ⟨107207100, [(2, 3), (3, 2), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1)], false⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block1_checked : block1.all Entry.checked = true := by decide +kernel

private def block2 : List Entry :=
[
  ⟨116396280, [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)], true⟩,
  ⟨138738600, [(2, 4), (3, 2), (5, 2), (7, 2), (11, 2), (13, 1)], false⟩,
  ⟨174636000, [(2, 6), (3, 4), (5, 3), (7, 2), (11, 1)], false⟩,
  ⟨183783600, [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)], false⟩,
  ⟨189189000, [(2, 4), (3, 3), (5, 3), (7, 2), (11, 1), (13, 1)], false⟩,
  ⟨214414200, [(2, 4), (3, 2), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1)], false⟩,
  ⟨223092870, [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)], false⟩,
  ⟨290990700, [(2, 3), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)], false⟩,
  ⟨378378000, [(2, 5), (3, 3), (5, 3), (7, 2), (11, 1), (13, 1)], false⟩,
  ⟨416215800, [(2, 4), (3, 3), (5, 2), (7, 2), (11, 2), (13, 1)], false⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block2_checked : block2.all Entry.checked = true := by decide +kernel

private def block3 : List Entry :=
[
  ⟨446185740, [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)], false⟩,
  ⟨581981400, [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)], false⟩,
  ⟨643242600, [(2, 4), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1)], false⟩,
  ⟨832431600, [(2, 5), (3, 3), (5, 2), (7, 2), (11, 2), (13, 1)], false⟩,
  ⟨1135134000, [(2, 5), (3, 4), (5, 3), (7, 2), (11, 1), (13, 1)], false⟩,
  ⟨1179278100, [(2, 3), (3, 2), (5, 2), (7, 2), (11, 2), (13, 1), (17, 1)], false⟩,
  ⟨1286485200, [(2, 5), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1)], false⟩,
  ⟨1338557220, [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)], false⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block3_checked : block3.all Entry.checked = true := by decide +kernel

private def block4 : List Entry :=
[
  ⟨1745944200, [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)], false⟩,
  ⟨2036934900, [(2, 3), (3, 2), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1)], false⟩,
  ⟨2081079000, [(2, 4), (3, 3), (5, 3), (7, 2), (11, 2), (13, 1)], false⟩,
  ⟨2270268000, [(2, 6), (3, 4), (5, 3), (7, 2), (11, 1), (13, 1)], false⟩,
  ⟨2358556200, [(2, 4), (3, 2), (5, 2), (7, 2), (11, 2), (13, 1), (17, 1)], false⟩,
  ⟨2677114440, [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)], false⟩,
  ⟨3216213000, [(2, 4), (3, 3), (5, 3), (7, 2), (11, 1), (13, 1), (17, 1)], false⟩,
  ⟨3491888400, [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)], false⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block4_checked : block4.all Entry.checked = true := by decide +kernel

private def block5 : List Entry :=
[
  ⟨4073869800, [(2, 4), (3, 2), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1)], false⟩,
  ⟨4162158000, [(2, 5), (3, 3), (5, 3), (7, 2), (11, 2), (13, 1)], false⟩,
  ⟨6432426000, [(2, 5), (3, 3), (5, 3), (7, 2), (11, 1), (13, 1), (17, 1)], false⟩,
  ⟨6469693230, [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1)], false⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block5_checked : block5.all Entry.checked = true := by decide +kernel

private def block6 : List Entry :=
[
  ⟨6692786100, [(2, 3), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)], false⟩,
  ⟨7075668600, [(2, 4), (3, 3), (5, 2), (7, 2), (11, 2), (13, 1), (17, 1)], false⟩,
  ⟨12221609400, [(2, 4), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1)], false⟩,
  ⟨12486474000, [(2, 5), (3, 4), (5, 3), (7, 2), (11, 2), (13, 1)], false⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block6_checked : block6.all Entry.checked = true := by decide +kernel

private def block7 : List Entry :=
[
  ⟨12939386460, [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1)], false⟩,
  ⟨13385572200, [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)], false⟩,
  ⟨14151337200, [(2, 5), (3, 3), (5, 2), (7, 2), (11, 2), (13, 1), (17, 1)], false⟩,
  ⟨14567553000, [(2, 4), (3, 3), (5, 3), (7, 3), (11, 2), (13, 1)], false⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block7_checked : block7.all Entry.checked = true := by decide +kernel

private def block8 : List Entry :=
[
  ⟨15330615300, [(2, 3), (3, 2), (5, 2), (7, 2), (11, 2), (13, 2), (17, 1)], false⟩,
  ⟨19297278000, [(2, 5), (3, 4), (5, 3), (7, 2), (11, 1), (13, 1), (17, 1)], false⟩,
  ⟨22406283900, [(2, 3), (3, 2), (5, 2), (7, 2), (11, 2), (13, 1), (17, 1), (19, 1)], false⟩,
  ⟨24443218800, [(2, 5), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1)], false⟩,
  ⟨24972948000, [(2, 6), (3, 4), (5, 3), (7, 2), (11, 2), (13, 1)], false⟩,
  ⟨29135106000, [(2, 5), (3, 3), (5, 3), (7, 3), (11, 2), (13, 1)], false⟩,
  ⟨30661230600, [(2, 4), (3, 2), (5, 2), (7, 2), (11, 2), (13, 2), (17, 1)], false⟩,
  ⟨35378343000, [(2, 4), (3, 3), (5, 3), (7, 2), (11, 2), (13, 1), (17, 1)], false⟩,
  ⟨38594556000, [(2, 6), (3, 4), (5, 3), (7, 2), (11, 1), (13, 1), (17, 1)], false⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block8_checked : block8.all Entry.checked = true := by decide +kernel

private def block9 : List Entry :=
[
  ⟨38818159380, [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1)], false⟩,
  ⟨40156716600, [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)], false⟩,
  ⟨44812567800, [(2, 4), (3, 2), (5, 2), (7, 2), (11, 2), (13, 1), (17, 1), (19, 1)], false⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block9_checked : block9.all Entry.checked = true := by decide +kernel

private def block10 : List Entry :=
[
  ⟨46849502700, [(2, 3), (3, 2), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)], false⟩,
  ⟨61108047000, [(2, 4), (3, 3), (5, 3), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1)], false⟩,
  ⟨70756686000, [(2, 5), (3, 3), (5, 3), (7, 2), (11, 2), (13, 1), (17, 1)], false⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block10_checked : block10.all Entry.checked = true := by decide +kernel

private def block11 : List Entry :=
[
  ⟨77636318760, [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1)], false⟩,
  ⟨80313433200, [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)], false⟩,
  ⟨87405318000, [(2, 5), (3, 4), (5, 3), (7, 3), (11, 2), (13, 1)], false⟩,
  ⟨91983691800, [(2, 4), (3, 3), (5, 2), (7, 2), (11, 2), (13, 2), (17, 1)], false⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block11_checked : block11.all Entry.checked = true := by decide +kernel

private def block12 : List Entry :=
[
  ⟨93699005400, [(2, 4), (3, 2), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)], false⟩,
  ⟨122216094000, [(2, 5), (3, 3), (5, 3), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1)], false⟩,
  ⟨134437703400, [(2, 4), (3, 3), (5, 2), (7, 2), (11, 2), (13, 1), (17, 1), (19, 1)], false⟩,
  ⟨174810636000, [(2, 6), (3, 4), (5, 3), (7, 3), (11, 2), (13, 1)], false⟩,
  ⟨183967383600, [(2, 5), (3, 3), (5, 2), (7, 2), (11, 2), (13, 2), (17, 1)], false⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block12_checked : block12.all Entry.checked = true := by decide +kernel

private def block13 : List Entry :=
[
  ⟨194090796900, [(2, 3), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1)], false⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block13_checked : block13.all Entry.checked = true := by decide +kernel

private def block14 : List Entry :=
[
  ⟨200560490130, [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1)], true⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block14_checked : block14.all Entry.checked = true := by decide +kernel

private def block15 : List Entry :=
[
  ⟨212270058000, [(2, 5), (3, 4), (5, 3), (7, 2), (11, 2), (13, 1), (17, 1)], false⟩,
  ⟨247648401000, [(2, 4), (3, 3), (5, 3), (7, 3), (11, 2), (13, 1), (17, 1)], false⟩,
  ⟨268875406800, [(2, 5), (3, 3), (5, 2), (7, 2), (11, 2), (13, 1), (17, 1), (19, 1)], false⟩,
  ⟨281097016200, [(2, 4), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)], false⟩,
  ⟨291281690700, [(2, 3), (3, 2), (5, 2), (7, 2), (11, 2), (13, 2), (17, 1), (19, 1)], false⟩,
  ⟨366648282000, [(2, 5), (3, 4), (5, 3), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1)], false⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block15_checked : block15.all Entry.checked = true := by decide +kernel

private def block16 : List Entry :=
[
  ⟨388181593800, [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1)], false⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block16_checked : block16.all Entry.checked = true := by decide +kernel

private def block17 : List Entry :=
[
  ⟨401120980260, [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1)], true⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block17_checked : block17.all Entry.checked = true := by decide +kernel

private def table : List Entry :=
  block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17

private theorem table_checked : table.all Entry.checked = true := by
  simp [table, List.all_append, block0_checked, block1_checked, block2_checked, block3_checked, block4_checked, block5_checked, block6_checked, block7_checked, block8_checked, block9_checked, block10_checked, block11_checked, block12_checked, block13_checked, block14_checked, block15_checked, block16_checked, block17_checked]

end OMA.A263573Finite

namespace OMA.A263573Finite

open OMA.S_oeis_a263573 Finset

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem keys : (table.map Entry.n).toFinset = candidates := by decide +kernel

private def hits : Finset ℕ := ((table.filter Entry.area).map Entry.n).toFinset

private theorem hit_iff {n : ℕ} (hn : n ≤ limit) : n ∈ hits ↔ n ∈ S := by
  classical
  constructor
  · intro hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    obtain ⟨hrt, harea⟩ := List.mem_filter.mp hr
    have hchecked := List.all_eq_true.mp table_checked r hrt
    have hc : r.n ∈ candidates := keys ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hrt, rfl⟩)
    exact ⟨(Entry.area_iff hchecked).mpr harea, (candidate_iff.mp hc).1⟩
  · rintro ⟨harea, hprod⟩
    have hc : n ∈ candidates := candidate_iff.mpr ⟨hprod, hn⟩
    rw [← keys] at hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    have hchecked := List.all_eq_true.mp table_checked r hr
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,
      List.mem_filter.mpr ⟨hr, (Entry.area_iff hchecked).mp harea⟩, rfl⟩)

private theorem nth_hit {t i : ℕ} (ht : t ≤ limit) (hm : t ∈ hits)
    (hc : (hits.filter (· < t)).card = i) : Nat.nth (fun n => n ∈ S) i = t := by
  classical
  have he : (range t).filter (fun n => n ∈ S) = hits.filter (· < t) := by
    apply Finset.ext
    intro n
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hn, hs⟩
      exact ⟨(hit_iff (hn.le.trans ht)).mpr hs, hn⟩
    · rintro ⟨hs, hn⟩
      exact ⟨hn, (hit_iff (hn.le.trans ht)).mp hs⟩
  have hcount : Nat.count (fun n => n ∈ S) t = i :=
    (Nat.count_eq_card_filter_range (fun n => n ∈ S) t).trans
      ((congrArg Finset.card he).trans hc)
  exact hcount ▸ Nat.nth_count ((hit_iff ht).mp hm)

theorem largest_checked : Nat.nth (fun n => n ∈ S) 12 = limit :=
  nth_hit le_rfl (by decide +kernel) (by decide +kernel)

theorem second_largest_checked : Nat.nth (fun n => n ∈ S) 11 = 200560490130 :=
  nth_hit (by decide) (by decide +kernel) (by decide +kernel)

end OMA.A263573Finite

theorem OMA.solution : OMA.R_oeis_a263573_R1.H2 :=
  OMA.A263573Finite.second_largest_checked
