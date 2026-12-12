import OMAStatements.S_mo_448180
import Mathlib

/-!
# Proof of mo-448180

Encodes descent sets of permutations in `{0, ..., n - 1}` as `n - 1`-bit binary
masks, builds the single-pass histogram `hist n` over `(List.range n).permutations'`
for `1 ≤ n ≤ 6`, proves `beta n S = (hist n).getD (setMask n S) 0` via binary
uniqueness (`bitSum_inj`), and certifies maximality at the odd and even subsets
via `decide +kernel`.
-/

namespace OMA.P_mo_448180

open OMA.S_mo_448180

private def bitSum (k : ℕ) (f : ℕ → Bool) : ℕ :=
  ∑ i ∈ Finset.range k, if f i then 2 ^ i else 0

private lemma bitSum_lt (k : ℕ) (f : ℕ → Bool) : bitSum k f < 2 ^ k := by
  induction k with
  | zero => simp [bitSum]
  | succ k ih =>
      rw [bitSum, Finset.sum_range_succ]
      change bitSum k f + (if f k then 2 ^ k else 0) < 2 ^ (k + 1)
      rw [pow_succ']
      cases f k <;> simp <;> omega

private lemma bitSum_inj {k : ℕ} {f g : ℕ → Bool} (h : bitSum k f = bitSum k g) :
    ∀ i < k, f i = g i := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
      rw [bitSum, Finset.sum_range_succ, bitSum, Finset.sum_range_succ] at h
      change bitSum k f + (if f k then 2 ^ k else 0) =
        bitSum k g + (if g k then 2 ^ k else 0) at h
      have hf := bitSum_lt k f
      have hg := bitSum_lt k g
      have hk : f k = g k := by
        cases hfk : f k <;> cases hgk : g k <;> simp [hfk, hgk] at h <;> first | rfl | omega
      have hrest : bitSum k f = bitSum k g := by
        rw [hk] at h
        omega
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
      · exact ih hrest i hik
      · exact hk

private def listBitSum : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, f => listBitSum k f + if f k then 2 ^ k else 0

private lemma listBitSum_eq_bitSum (k : ℕ) (f : ℕ → Bool) :
    listBitSum k f = bitSum k f := by
  induction k with
  | zero => simp [listBitSum, bitSum]
  | succ k ih =>
      rw [listBitSum, ih]
      conv_rhs => rw [bitSum, Finset.sum_range_succ]
      rfl

private def descBool (l : List ℕ) (i : ℕ) : Bool :=
  decide (l.getD (i + 1) 0 < l.getD i 0)

def descMask (n : ℕ) (l : List ℕ) : ℕ :=
  listBitSum (n - 1) (descBool l)

def setMask (n : ℕ) (S : Finset ℕ) : ℕ :=
  bitSum (n - 1) (fun i => decide (i + 1 ∈ S))

private lemma descSet_eq_iff (n : ℕ) (l : List ℕ) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 (n - 1)) :
    descSet n l = S ↔ descMask n l = setMask n S := by
  rw [descMask, setMask, listBitSum_eq_bitSum]
  constructor
  · intro h
    subst h
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 : 1 ≤ i + 1 := by omega
    have h2 : i + 1 ≤ n - 1 := by omega
    simp [descBool, descSet, Finset.mem_filter, Finset.mem_Icc, h1, h2]
  · intro h
    have hbit := bitSum_inj h
    ext j
    simp only [descSet, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hlt⟩
      have hj : j - 1 < n - 1 := by omega
      have hb := hbit (j - 1) hj
      have hj_eq : j - 1 + 1 = j := by omega
      simp only [descBool, hj_eq, decide_eq_decide] at hb
      exact hb.mp hlt
    · intro hjS
      have hjI := hS hjS
      simp only [Finset.mem_Icc] at hjI
      have hj : j - 1 < n - 1 := by omega
      have hb := hbit (j - 1) hj
      have hj_eq : j - 1 + 1 = j := by omega
      simp only [descBool, hj_eq, decide_eq_decide] at hb
      exact ⟨hjI, hb.mpr hjS⟩

private lemma setMask_lt (n : ℕ) (S : Finset ℕ) : setMask n S < 2 ^ (n - 1) :=
  bitSum_lt (n - 1) _

private def incAt : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: t, 0 => (a + 1) :: t
  | a :: t, i + 1 => a :: incAt t i

private lemma incAt_length (acc : List ℕ) (k : ℕ) : (incAt acc k).length = acc.length := by
  induction acc generalizing k with
  | nil => simp [incAt]
  | cons a t ih =>
      cases k with
      | zero => simp [incAt]
      | succ k => simp [incAt, ih]

private lemma getD_cons_succ (a : ℕ) (t : List ℕ) (m : ℕ) :
    (a :: t).getD (m + 1) 0 = t.getD m 0 := rfl

private lemma getD_cons_zero (a : ℕ) (t : List ℕ) :
    (a :: t).getD 0 0 = a := rfl

private lemma incAt_getD (acc : List ℕ) (k m : ℕ) (hm : m < acc.length) :
    (incAt acc k).getD m 0 = acc.getD m 0 + if k = m then 1 else 0 := by
  induction acc generalizing k m with
  | nil => simp at hm
  | cons a t ih =>
      cases k with
      | zero =>
          cases m with
          | zero => simp [incAt]
          | succ m => simp [incAt]
      | succ k =>
          cases m with
          | zero => simp [incAt]
          | succ m =>
              simp only [incAt, getD_cons_succ]
              simp only [List.length_cons, Nat.succ_lt_succ_iff] at hm
              rw [ih k m hm]
              simp

private lemma foldl_incAt_getD (n : ℕ) (L : List (List ℕ)) (acc : List ℕ) (m : ℕ)
    (hm : m < acc.length) :
    (L.foldl (fun a l => incAt a (descMask n l)) acc).getD m 0 =
      acc.getD m 0 + (L.filter (fun l => decide (descMask n l = m))).length := by
  induction L generalizing acc with
  | nil => simp
  | cons l t ih =>
      have hlen : m < (incAt acc (descMask n l)).length := by
        rw [incAt_length]; exact hm
      rw [List.foldl_cons, ih (incAt acc (descMask n l)) hlen, incAt_getD acc (descMask n l) m hm]
      rw [List.filter_cons]
      by_cases hdm : descMask n l = m
      · simp [hdm]; omega
      · simp [hdm]

private lemma replicate_getD (K m : ℕ) : (List.replicate K 0).getD m 0 = 0 := by
  induction K generalizing m with
  | zero => cases m <;> rfl
  | succ K ih =>
      cases m with
      | zero => simp [List.replicate]
      | succ m =>
          simp only [List.replicate, getD_cons_succ]
          exact ih m

def hist (n : ℕ) : List ℕ :=
  ((List.range n).permutations').foldl (fun a l => incAt a (descMask n l))
    (List.replicate (2 ^ (n - 1)) 0)

lemma beta_eq_hist (n : ℕ) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 (n - 1)) :
    beta n S = (hist n).getD (setMask n S) 0 := by
  have hlt : setMask n S < (List.replicate (2 ^ (n - 1)) 0).length := by
    rw [List.length_replicate]
    exact setMask_lt n S
  rw [hist, foldl_incAt_getD n ((List.range n).permutations') _ _ hlt, replicate_getD, zero_add]
  rw [beta]
  congr 1
  refine List.filter_congr ?_
  intro l _
  simp only [decide_eq_decide]
  exact descSet_eq_iff n l hS

def oddMask (n : ℕ) : ℕ :=
  listBitSum (n - 1) (fun i => decide (Odd (i + 1)))

def evenMask (n : ℕ) : ℕ :=
  listBitSum (n - 1) (fun i => decide (Even (i + 1)))

lemma oddMask_eq (n : ℕ) :
    oddMask n = setMask n ((Finset.Icc 1 (n - 1)).filter Odd) := by
  rw [oddMask, setMask, listBitSum_eq_bitSum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.mem_range] at hi
  have h1 : 1 ≤ i + 1 := by omega
  have h2 : i + 1 ≤ n - 1 := by omega
  simp [Finset.mem_filter, Finset.mem_Icc, h1, h2]

lemma evenMask_eq (n : ℕ) :
    evenMask n = setMask n ((Finset.Icc 1 (n - 1)).filter Even) := by
  rw [evenMask, setMask, listBitSum_eq_bitSum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.mem_range] at hi
  have h1 : 1 ≤ i + 1 := by omega
  have h2 : i + 1 ≤ n - 1 := by omega
  simp [Finset.mem_filter, Finset.mem_Icc, h1, h2]

def checkHist (n : ℕ) : Bool :=
  let h := hist n
  let om := oddMask n
  let em := evenMask n
  (List.range (2 ^ (n - 1))).all (fun m => decide (h.getD m 0 ≤ h.getD om 0 ∧ h.getD m 0 ≤ h.getD em 0))

lemma check_1 : checkHist 1 = true := by decide +kernel
lemma check_2 : checkHist 2 = true := by decide +kernel
lemma check_3 : checkHist 3 = true := by decide +kernel
lemma check_4 : checkHist 4 = true := by decide +kernel
lemma check_5 : checkHist 5 = true := by decide +kernel
lemma check_6 : checkHist 6 = true := by decide +kernel

lemma checkHist_sound {n : ℕ} (hc : checkHist n = true) {m : ℕ} (hm : m < 2 ^ (n - 1)) :
    (hist n).getD m 0 ≤ (hist n).getD (oddMask n) 0 ∧
      (hist n).getD m 0 ≤ (hist n).getD (evenMask n) 0 := by
  simp only [checkHist, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  exact hc m hm

end OMA.P_mo_448180

theorem OMA.solution : type_of% @OMA.S_mo_448180.main := by
  intro n hn S hS
  rw [Finset.mem_powerset] at hS
  have hom : (Finset.Icc 1 (n - 1)).filter Odd ⊆ Finset.Icc 1 (n - 1) := Finset.filter_subset _ _
  have hem : (Finset.Icc 1 (n - 1)).filter Even ⊆ Finset.Icc 1 (n - 1) := Finset.filter_subset _ _
  rw [OMA.P_mo_448180.beta_eq_hist n hS,
    OMA.P_mo_448180.beta_eq_hist n hom, ← OMA.P_mo_448180.oddMask_eq,
    OMA.P_mo_448180.beta_eq_hist n hem, ← OMA.P_mo_448180.evenMask_eq]
  have hm : OMA.P_mo_448180.setMask n S < 2 ^ (n - 1) := OMA.P_mo_448180.setMask_lt n S
  rw [Finset.mem_Icc] at hn
  have hc : OMA.P_mo_448180.checkHist n = true := by
    rcases hn with ⟨h1, h6⟩
    interval_cases n
    · exact OMA.P_mo_448180.check_1
    · exact OMA.P_mo_448180.check_2
    · exact OMA.P_mo_448180.check_3
    · exact OMA.P_mo_448180.check_4
    · exact OMA.P_mo_448180.check_5
    · exact OMA.P_mo_448180.check_6
  exact OMA.P_mo_448180.checkHist_sound hc hm
