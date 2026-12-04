import OMAStatements.S_oeis_a160348

open OMA.S_oeis_a160348

namespace OMA.A160348Proof

lemma iter_add {α : Type*} (f : α → α) (a b : ℕ) (x : α) :
    Nat.iterate f (a + b) x = Nat.iterate f a (Nat.iterate f b x) :=
  Function.iterate_add_apply f a b x

lemma iter_succ_right {α : Type*} (f : α → α) (k : ℕ) (x : α) :
    Nat.iterate f (k + 1) x = Nat.iterate f k (f x) := iter_add f k 1 x

def oddIndex (x : ℕ) : ℕ := (x / 2 ^ padicValNat 2 x - 1) / 2

lemma oddIndex_double (x : ℕ) (hx : x ≠ 0) : oddIndex (2 * x) = oddIndex x := by
  unfold oddIndex
  have hv := padicValNat_base_mul (by decide : 1 < (2 : ℕ)) hx
  rw [hv, pow_succ, Nat.mul_comm (2 ^ padicValNat 2 x) 2, ← Nat.div_div_eq_div_mul]
  simp

lemma oddIndex_odd (n : ℕ) : oddIndex (2 * n + 1) = n := by
  have hv : padicValNat 2 (2 * n + 1) = 0 :=
    padicValNat.eq_zero_iff.mpr (Or.inr (Or.inr (by omega)))
  unfold oddIndex
  rw [hv, pow_zero, Nat.div_one]
  omega

lemma reaches_zero_aux (k x : ℕ) (hx : 0 < x)
    (hk : Nat.iterate collatzStep k x = 1) :
    ∃ j : ℕ, Nat.iterate indexStep j (oddIndex x) = 0 := by
  induction k generalizing x with
  | zero =>
    change x = 1 at hk
    subst x
    exact ⟨0, oddIndex_odd 0⟩
  | succ k ih =>
    rw [iter_succ_right] at hk
    by_cases he : x % 2 = 0
    · have hh : collatzStep x = x / 2 := if_pos he
      have hx' : 0 < x / 2 := by omega
      have heq : oddIndex x = oddIndex (x / 2) :=
        calc
          oddIndex x = oddIndex (2 * (x / 2)) := congrArg oddIndex (by omega)
          _ = _ := oddIndex_double _ (by omega)
      rw [hh] at hk
      rw [heq]
      exact ih _ hx' hk
    · let n := x / 2
      have hxn : x = 2 * n + 1 := by dsimp [n]; omega
      have hh : collatzStep x = 2 * (3 * n + 2) := by
        unfold collatzStep
        rw [if_neg he, hxn]
        omega
      obtain ⟨j, hj⟩ := ih _ (by rw [hh]; omega) hk
      rw [hh, oddIndex_double _ (by omega)] at hj
      refine ⟨j + 1, ?_⟩
      rw [iter_succ_right, hxn, oddIndex_odd]
      exact hj

lemma reaches_zero (hc : CollatzConjecture) (n : ℕ) :
    ∃ k : ℕ, Nat.iterate indexStep k n = 0 := by
  obtain ⟨k, hk⟩ := hc (2 * n + 1) (by omega)
  simpa only [oddIndex_odd] using reaches_zero_aux k (2 * n + 1) (by omega) hk

noncomputable def firstMissing (l : List ℕ) : ℕ := sInf {i : ℕ | i ∉ l}

lemma list_bound (l : List ℕ) : ∃ b : ℕ, ∀ x ∈ l, x < b := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max (a + 1) b, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · exact lt_of_lt_of_le (hb _ hx) (le_max_right _ _)

lemma firstMissing_notMem (l : List ℕ) : firstMissing l ∉ l := by
  obtain ⟨b, hb⟩ := list_bound l
  exact Nat.sInf_mem (s := {i : ℕ | i ∉ l}) ⟨b, fun h => (Nat.lt_irrefl b) (hb b h)⟩

lemma extend_spec (h : ∀ n : ℕ, ∃ k : ℕ, Nat.iterate indexStep k n = 0)
    (l : List ℕ) (hz : 0 ∈ l) :
    ∃ t : List ℕ, extendLabels l = l ++ t ∧ firstMissing l ∈ t ∧ t.Nodup ∧ l.Disjoint t := by
  classical
  let n := firstMissing l
  have hn : n ∉ l := firstMissing_notMem l
  have hit : ∃ k : ℕ, Nat.iterate indexStep k n ∈ l := by
    obtain ⟨k, hk⟩ := h n
    exact ⟨k, hk ▸ hz⟩
  let k := Nat.find hit
  let t := ((List.range k).map (fun j => Nat.iterate indexStep j n)).reverse
  have hk : Nat.iterate indexStep k n ∈ l := Nat.find_spec hit
  have hmin : ∀ j < k, Nat.iterate indexStep j n ∉ l := fun _ hj => Nat.find_min hit hj
  have hpos : 0 < k := by
    by_contra! h0
    have h0' : k = 0 := by omega
    rw [h0'] at hk
    exact hn hk
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · change (if q : ∃ j, Nat.iterate indexStep j n ∈ l then
        l ++ ((List.range (Nat.find q)).map (fun j => Nat.iterate indexStep j n)).reverse
      else l) = l ++ t
    rw [dif_pos hit]
  · apply List.mem_reverse.mpr
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr hpos, rfl⟩
  · apply List.nodup_reverse.mpr
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj he
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    have no_lt (a b : ℕ) (hab : a < b) (hb : b < k)
        (eq : Nat.iterate indexStep a n = Nat.iterate indexStep b n) : False := by
      apply hmin (k - b + a) (by omega)
      rw [iter_add, eq, ← iter_add, show k - b + b = k by omega]
      exact hk
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (no_lt i j hij hj' he).elim
    · exact hij
    · exact (no_lt j i hij hi' he.symm).elim
  · intro x hx ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
    exact hmin j (List.mem_range.mp hj) hx

lemma stage_succ (s : ℕ) : stage (s + 1) = extendLabels (stage s) :=
  Function.iterate_succ_apply' extendLabels s [0]

lemma stage_spec (h : ∀ n : ℕ, ∃ k : ℕ, Nat.iterate indexStep k n = 0) (s : ℕ) :
    (stage s).Nodup ∧ s < (stage s).length ∧ ∀ n ≤ s, n ∈ stage s := by
  induction s with
  | zero =>
    change ([0] : List ℕ).Nodup ∧ 0 < ([0] : List ℕ).length ∧ ∀ n ≤ 0, n ∈ ([0] : List ℕ)
    simp
  | succ s ih =>
    obtain ⟨hn, hl, ha⟩ := ih
    obtain ⟨t, ht, hm, hd, hdis⟩ := extend_spec h (stage s) (ha 0 (Nat.zero_le _))
    rw [stage_succ, ht]
    refine ⟨hn.append hd hdis, ?_, ?_⟩
    · have hp : 0 < t.length := by cases t <;> simp_all
      rw [List.length_append]
      omega
    · intro n hns
      by_cases hnl : n ∈ stage s
      · exact List.mem_append.mpr (Or.inl hnl)
      · have he : firstMissing (stage s) = n := by
          have hle : firstMissing (stage s) ≤ n :=
            Nat.sInf_le (s := {i : ℕ | i ∉ stage s}) hnl
          have hgt : s < firstMissing (stage s) :=
            lt_of_not_ge (fun hh => firstMissing_notMem _ (ha _ hh))
          omega
        exact List.mem_append.mpr (Or.inr (he ▸ hm))

lemma stage_stable (h : ∀ n : ℕ, ∃ k : ℕ, Nat.iterate indexStep k n = 0)
    {s t j n : ℕ} (hst : s ≤ t) (hj : (stage s)[j]? = some n) :
    (stage t)[j]? = some n := by
  induction t with
  | zero =>
    have : s = 0 := by omega
    simpa only [this] using hj
  | succ t ih =>
    by_cases hst' : s ≤ t
    · have hj' := ih hst'
      obtain ⟨l, hl, _⟩ := extend_spec h (stage t) ((stage_spec h t).2.2 0 (Nat.zero_le _))
      rw [stage_succ, hl, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj').choose]
      exact hj'
    · have : s = t + 1 := by omega
      simpa only [this] using hj

lemma label_eq (h : ∀ n : ℕ, ∃ k : ℕ, Nat.iterate indexStep k n = 0)
    {s j n : ℕ} (hj : (stage s)[j]? = some n) : a160348 n = j := by
  let S : Set ℕ := {k | ∃ t : ℕ, (stage t)[k]? = some n}
  have hmem : sInf S ∈ S := Nat.sInf_mem ⟨j, s, hj⟩
  obtain ⟨t, ht⟩ := hmem
  let u := max s t
  have hj' := stage_stable h (le_max_left s t) hj
  have ht' := stage_stable h (le_max_right s t) ht
  obtain ⟨_, hj''⟩ := List.getElem?_eq_some_iff.mp hj'
  obtain ⟨_, ht''⟩ := List.getElem?_eq_some_iff.mp ht'
  exact ((stage_spec h u).1.getElem_inj_iff).mp (ht''.trans hj''.symm)

lemma labeling (h : ∀ n : ℕ, ∃ k : ℕ, Nat.iterate indexStep k n = 0) :
    Function.Bijective a160348 := by
  constructor
  · intro a b hab
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ((stage_spec h a).2.2 a le_rfl)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ((stage_spec h b).2.2 b le_rfl)
    rw [label_eq h hi, label_eq h hj] at hab
    subst j
    have hi' := stage_stable h (le_max_left a b) hi
    have hj' := stage_stable h (le_max_right a b) hj
    exact Option.some.inj (hi'.symm.trans hj')
  · intro j
    have hj := (stage_spec h j).2.1
    exact ⟨(stage j)[j], label_eq h (List.getElem?_eq_some_iff.mpr ⟨hj, rfl⟩)⟩

end OMA.A160348Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a160348.main := by
  intro hc
  exact OMA.A160348Proof.labeling (OMA.A160348Proof.reaches_zero hc)
