import OMAReductions.R_mo_515645_R1_H1_R1
import Mathlib

/-!
Reduction mo-515645.R1.H1.R1.H1.R1 of step mo-515645.R1.H1.R1.H1 (the remaining capped
electrical corrections from rank k to k+1 with 2(n-k) < k and n ≤ 34).

main proves the pair with n ≤ 10, (10,7), by an exact rational certificate checked by the
kernel, through the lemma glue, which turns the statement into local split and merge
conditions; children can reuse glue for further pairs. The statement forces the potential: it is the unique solution (up to a
constant) of the column balance, so a certificate is the exact potential itself. Its size
grows fast (49-digit denominators at (10,7), 319 digits at (13,9), about 2700 at (17,12)), so
exact certificates for n ≥ 17 would exceed the 512 KiB file limit.

* H1: the pair with 11 ≤ n ≤ 13, (13,9): an exact certificate of 220 values with
  319-digit denominators, kept out of main for the memory of its kernel check.
* H2: the pairs with 14 ≤ n ≤ 20.
* H3: the pairs with 21 ≤ n ≤ 28.
* H4: the pairs with 29 ≤ n ≤ 34.
Each is H1 of the parent restricted to its range of n, word for word otherwise.
-/

open Finset

namespace OMA.R_mo_515645_R1_H1_R1_H1_R1

open OMA.R_mo_515645_R1_H1_R1

variable {n k : ℕ}

lemma glue_sum_ite_image {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] (p : α → Prop)
    (g : β → α) (hg : Function.Injective g)
    (hp : ∀ x, p x ↔ ∃ y, g y = x) (f : α → ℚ) :
    ∑ x, @ite ℚ (p x) (Classical.propDecidable (p x)) (f x) 0 = ∑ y, f (g y) := by
  classical
  rw [← sum_filter]
  have h : univ.filter p = univ.image g := by
    ext x
    simp [hp]
  rw [h, sum_image (fun x _ y _ hxy => hg hxy)]

lemma glue_gsplit_eq (s : Fin k → Fin (n + 1)) (a : Fin k) (x : Fin ((s a).val - 1)) :
    (fun jj : Fin (k + 1) => if jj = (a).castSucc then Fin.ofNat (n + 1) (x.val + 1) else if jj = (a).succ then Fin.ofNat (n + 1) (((s) (a)).val - (x.val + 1)) else (s) ⟨if jj.val ≤ (a).val then jj.val else jj.val - 1, by split <;> omega⟩) = (fun jj : Fin (k + 1) => if jj = (a).castSucc then (⟨(x).val + 1, by have ht := (x).isLt; have hs := ((s) (a)).isLt; omega⟩ : Fin (n + 1)) else if jj = (a).succ then (⟨((s) (a)).val - ((x).val + 1), by have hs := ((s) (a)).isLt; omega⟩ : Fin (n + 1)) else (s) ((fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) jj)) := by
  funext jj
  have h1 := x.isLt
  have h2 := (s a).isLt
  by_cases hc : jj = a.castSucc
  · subst hc
    simp only [if_true]
    apply Fin.ext
    simp [Nat.mod_eq_of_lt (show x.val + 1 < n + 1 by omega)]
  · by_cases hs : jj = a.succ
    · subst hs
      simp only [hc, if_true, if_false]
      apply Fin.ext
      simp [Nat.mod_eq_of_lt (show (s a).val - (x.val + 1) < n + 1 by omega)]
    · simp only [hc, hs, if_false]

lemma glue_sum_fin_pred (m : ℕ) (f : ℕ → ℚ) :
    ∑ x : Fin (m - 1), f (x.val + 1) = ∑ j ∈ Ioo 0 m, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun x => f (x + 1)) (m - 1)]
  apply Finset.sum_nbij' (fun i => i + 1) (fun j => j - 1)
  · intro i hi
    simp only [mem_range, mem_Ioo] at hi ⊢
    omega
  · intro i hi
    simp only [mem_range, mem_Ioo] at hi ⊢
    omega
  · intro i hi
    simp
  · intro i hi
    simp only [mem_Ioo] at hi ⊢
    omega
  · intro i hi
    rfl

lemma glue_mg_bound (t : Fin (k + 1) → Fin (n + 1)) (hS : ∑ i, (t i).val = n) (a : Fin k) :
    (t a.castSucc).val + (t a.succ).val ≤ n := by
  have h := sum_le_sum_of_subset (f := fun i => (t i).val) (subset_univ {a.castSucc, a.succ})
  rw [sum_pair (canonical_double_distinct a)] at h
  omega

lemma glue_fiber_mg (t : Fin (k + 1) → Fin (n + 1)) (a b : Fin k)
    (ht : (t a.castSucc).val + (t a.succ).val ≤ n) :
    ((fun jj : Fin k => if jj.val < (a).val then (t) jj.castSucc else if jj.val = (a).val then Fin.ofNat (n + 1) (((t) (a).castSucc).val + ((t) (a).succ).val) else (t) jj.succ) b).val = ∑ i ∈ univ.filter (fun i => (fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) i = b), (t i).val := by
  rcases lt_trichotomy b.val a.val with h | h | h
  · have hf : univ.filter (fun i => (fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) i = b) = {b.castSucc} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, Fin.val_castSucc]
      split_ifs <;> omega
    rw [hf, sum_singleton]
    simp [h]
  · have hb : b = a := Fin.ext h
    subst hb
    rw [standard_merge_double_fiber, sum_pair (canonical_double_distinct b)]
    simp [Nat.mod_eq_of_lt (show (t b.castSucc).val + (t b.succ).val < n + 1 by omega)]
  · have hf : univ.filter (fun i => (fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) i = b) = {b.succ} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, Fin.val_succ]
      split_ifs <;> omega
    rw [hf, sum_singleton]
    simp [show ¬ b.val < a.val by omega, show b.val ≠ a.val by omega]

lemma glue_mg_sum (t : Fin (k + 1) → Fin (n + 1)) (hS : ∑ i, (t i).val = n) (a : Fin k) :
    ∑ j, ((fun jj : Fin k => if jj.val < (a).val then (t) jj.castSucc else if jj.val = (a).val then Fin.ofNat (n + 1) (((t) (a).castSucc).val + ((t) (a).succ).val) else (t) jj.succ) j).val = n := by
  calc ∑ j, ((fun jj : Fin k => if jj.val < (a).val then (t) jj.castSucc else if jj.val = (a).val then Fin.ofNat (n + 1) (((t) (a).castSucc).val + ((t) (a).succ).val) else (t) jj.succ) j).val
      = ∑ j, ∑ i ∈ univ.filter (fun i => (fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) i = j), (t i).val :=
        sum_congr rfl fun j _ => glue_fiber_mg t a j (glue_mg_bound t hS a)
    _ = ∑ i, (t i).val :=
        Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin (k + 1))))
          (t := (univ : Finset (Fin k))) (g := (fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k))) (fun i _ => mem_univ _) (fun i => (t i).val)
    _ = n := hS

lemma glue_mg_pos (t : Fin (k + 1) → Fin (n + 1)) (hP : ∀ i, 0 < (t i).val)
    (hS : ∑ i, (t i).val = n) (a b : Fin k) : 0 < ((fun jj : Fin k => if jj.val < (a).val then (t) jj.castSucc else if jj.val = (a).val then Fin.ofNat (n + 1) (((t) (a).castSucc).val + ((t) (a).succ).val) else (t) jj.succ) b).val := by
  rw [glue_fiber_mg t a b (glue_mg_bound t hS a)]
  obtain ⟨i, hi⟩ := standard_merge_surjective a b
  exact sum_pos (fun i _ => hP i) ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩

lemma glue_mg_injective (t : Fin (k + 1) → Fin (n + 1)) (hP : ∀ i, 0 < (t i).val)
    (hS : ∑ i, (t i).val = n) : Function.Injective (fun a : Fin k => (fun jj : Fin k => if jj.val < (a).val then (t) jj.castSucc else if jj.val = (a).val then Fin.ofNat (n + 1) (((t) (a).castSucc).val + ((t) (a).succ).val) else (t) jj.succ)) := by
  intro a b h
  apply standard_merge_eq_only a b
  apply monotone_eq_of_weighted_fiber_sums (fun i => (t i).val) hP (standard_merge_monotone a)
    (standard_merge_monotone b)
  intro j
  rw [← glue_fiber_mg t a j (glue_mg_bound t hS a), ← glue_fiber_mg t b j (glue_mg_bound t hS b)]
  exact congrArg (fun r : Fin k → Fin (n + 1) => (r j).val) h

lemma glue_col_alg (k : ℕ) (V μ : ℚ) (hV : 0 ≤ V) (X D : Fin k → ℚ)
    (h : ∑ i, X i / D i = min 1 (μ * ∑ i, 1 / D i)) :
    ∑ i, V / D i * X i = min V (μ * ∑ i, V / D i * 1) := by
  have e1 : ∑ i, V / D i * X i = V * ∑ i, X i / D i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have e2 : μ * ∑ i, V / D i * 1 = V * (μ * ∑ i, 1 / D i) := by
    rw [mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [e1, e2, h, mul_min_of_nonneg _ _ hV, mul_one]


/- Interface. split s a j: part a of s cut into (j, s a - j). merge t i: parts i, i+1 of t joined.
D s = ∑ (2^(s i) - 2). M s = (∑ a, ∑ 0<j<s a, C(s a, j) q(split s a j)) / D s. -/
open scoped Classical in
lemma glue (n k : ℕ) (μ : ℚ) (hμ : 1 ≤ μ) (q : (Fin (k + 1) → Fin (n + 1)) → ℚ)
    (hA : ∀ s : Fin k → Fin (n + 1), (∀ i, 0 < (s i).val) → ∑ i, (s i).val = n →
      ∀ a : Fin k, ∀ j : ℕ, 0 < j → j < (s a).val →
        q (fun jj => if jj = a.castSucc then Fin.ofNat (n + 1) j
            else if jj = a.succ then Fin.ofNat (n + 1) ((s a).val - j)
            else s ⟨if jj.val ≤ a.val then jj.val else jj.val - 1, by split <;> omega⟩) ≤
          1 + (∑ a' : Fin k, ∑ j' ∈ Ioo 0 (s a').val, ((s a').val.choose j' : ℚ) *
              q (fun jj => if jj = a'.castSucc then Fin.ofNat (n + 1) j'
                else if jj = a'.succ then Fin.ofNat (n + 1) ((s a').val - j')
                else s ⟨if jj.val ≤ a'.val then jj.val else jj.val - 1, by split <;> omega⟩)) /
            ∑ i, ((2 : ℚ) ^ (s i).val - 2))
    (hB : ∀ t : Fin (k + 1) → Fin (n + 1), (∀ i, 0 < (t i).val) → ∑ i, (t i).val = n →
      let mg (i : Fin k) : Fin k → Fin (n + 1) := fun jj =>
        if jj.val < i.val then t jj.castSucc
        else if jj.val = i.val then Fin.ofNat (n + 1) ((t i.castSucc).val + (t i.succ).val)
        else t jj.succ
      let D (s : Fin k → Fin (n + 1)) : ℚ := ∑ i, ((2 : ℚ) ^ (s i).val - 2)
      let M (s : Fin k → Fin (n + 1)) : ℚ := (∑ a' : Fin k, ∑ j' ∈ Ioo 0 (s a').val,
          ((s a').val.choose j' : ℚ) *
            q (fun jj => if jj = a'.castSucc then Fin.ofNat (n + 1) j'
              else if jj = a'.succ then Fin.ofNat (n + 1) ((s a').val - j')
              else s ⟨if jj.val ≤ a'.val then jj.val else jj.val - 1, by split <;> omega⟩)) / D s
      ∑ i : Fin k, (1 + M (mg i) - q t) / D (mg i) = min 1 (μ * ∑ i : Fin k, 1 / D (mg i))) :
  let a (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := a
  let v := b
  let E := joins
  let c s t := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0)) 0
  let L t := ∑ s, c s t
  let m (q : (Fin (k + 1) → Fin (n + 1)) → ℚ) s := (∑ t, c s t * q t) / w s
  ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q, (∀ s t, E s t → q t ≤ 1 + m q s) ∧
    ∀ t, ∑ s, c s t * (1 + m q s - q t) = min (v t) (μ * L t) := by
  intro a b joins w v E c L m
  have ha : a = (fun s : (Fin k → Fin (n + 1)) => ((univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card : ℚ)) := by
    funext s
    exact congrArg (fun x : ℕ => (x : ℚ)) (block_shape_count_formula s).symm
  have hb : b = (fun t : (Fin (k + 1) → Fin (n + 1)) => ((univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card : ℚ)) := by
    funext t
    exact congrArg (fun x : ℕ => (x : ℚ)) (block_shape_count_formula t).symm
  have hE : E = (fun (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) => (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)) := by
    funext s t
    apply propext
    change (0 < a s ∧ 0 < b t ∧ _) ↔ (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)
    simp only [ha, hb, Nat.cast_pos]
  have hNa : ∀ s, 0 < a s → 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card := fun s hs => by
    simp only [ha, Nat.cast_pos] at hs
    exact hs
  have hNb : ∀ t, 0 < b t → 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card := fun t ht => by
    simp only [hb, Nat.cast_pos] at ht
    exact ht
  have hbnn : ∀ t, 0 ≤ b t := fun t => Nat.cast_nonneg _
  have hEa : ∀ s t, E s t → 0 < a s := fun s t h => h.1
  have hEb : ∀ s t, E s t → 0 < b t := fun s t h => h.2.1
  have hout : ∀ s, 0 < a s → ∀ t, E s t ↔
      ∃ x : (Σ i : Fin k, Fin ((s i).val - 1)), (fun jj : Fin (k + 1) => if jj = (x.1).castSucc then Fin.ofNat (n + 1) (x.2.val + 1) else if jj = (x.1).succ then Fin.ofNat (n + 1) (((s) (x.1)).val - (x.2.val + 1)) else (s) ⟨if jj.val ≤ (x.1).val then jj.val else jj.val - 1, by split <;> omega⟩) = t := by
    intro s hs t
    have key := congrArg (fun F => t ∈ F) (outgoing_shape_neighbors_as_image s (hNa s hs))
    simp only [mem_filter, mem_univ, true_and, mem_image, eq_iff_iff] at key
    rw [hE]
    simp only [glue_gsplit_eq]
    exact key
  have hinj : ∀ s, 0 < a s → Function.Injective
      (fun x : (Σ i : Fin k, Fin ((s i).val - 1)) => (fun jj : Fin (k + 1) => if jj = (x.1).castSucc then Fin.ofNat (n + 1) (x.2.val + 1) else if jj = (x.1).succ then Fin.ofNat (n + 1) (((s) (x.1)).val - (x.2.val + 1)) else (s) ⟨if jj.val ≤ (x.1).val then jj.val else jj.val - 1, by split <;> omega⟩)) := by
    intro s hs x y h
    apply refine_shape_injective s (hNa s hs)
    simpa only [glue_gsplit_eq] using h
  have hbin : ∀ s, 0 < a s → ∀ x : (Σ i : Fin k, Fin ((s i).val - 1)),
      v ((fun jj : Fin (k + 1) => if jj = (x.1).castSucc then Fin.ofNat (n + 1) (x.2.val + 1) else if jj = (x.1).succ then Fin.ofNat (n + 1) (((s) (x.1)).val - (x.2.val + 1)) else (s) ⟨if jj.val ≤ (x.1).val then jj.val else jj.val - 1, by split <;> omega⟩)) = ((s x.1).val.choose (x.2.val + 1) : ℚ) * w s := by
    intro s hs x
    rw [glue_gsplit_eq]
    change b _ = _ * a s
    simp only [ha, hb]
    exact_mod_cast refinement_shape_binomial s (hNa s hs) x.1 x.2
  have hden : ∀ s, 0 < a s →
      ∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0 = w s * (∑ ii, ((2 : ℚ) ^ ((s) ii).val - 2)) := by
    intro s hs
    have hsP := positive_shape_entries (hNa s hs)
    rw [glue_sum_ite_image (E s) _ (hinj s hs) (hout s hs) v, Fintype.sum_sigma, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    refine (sum_congr rfl fun x _ => hbin s hs ⟨i, x⟩).trans ?_
    rw [← sum_mul, mul_comm]
    congr 1
    have h := sum_interior_binomial (s i).val (hsP i)
    have h2 : 2 ≤ 2 ^ (s i).val := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (hsP i)
    have h3 : ((∑ j : Fin ((s i).val - 1), (s i).val.choose (j.val + 1) : ℕ) : ℚ) =
        ((2 ^ (s i).val - 2 : ℕ) : ℚ) := by rw [h]
    rw [Nat.cast_sub h2, Nat.cast_sum, Nat.cast_pow] at h3
    simpa using h3
  have hm : ∀ s, 0 < a s → m q s = (∑ a' : Fin k, ∑ j' ∈ Ioo 0 (s a').val,
      ((s a').val.choose j' : ℚ) * q ((fun jj : Fin (k + 1) => if jj = (a').castSucc then Fin.ofNat (n + 1) (j') else if jj = (a').succ then Fin.ofNat (n + 1) (((s) (a')).val - (j')) else (s) ⟨if jj.val ≤ (a').val then jj.val else jj.val - 1, by split <;> omega⟩))) / (∑ ii, ((2 : ℚ) ^ ((s) ii).val - 2)) := by
    intro s hs
    have hw : w s ≠ 0 := hs.ne'
    have h1 : ∑ t, c s t * q t =
        ∑ t, @ite ℚ (E s t) (Classical.propDecidable _) (v t / (∑ ii, ((2 : ℚ) ^ ((s) ii).val - 2)) * q t) 0 := by
      refine sum_congr rfl fun t _ => ?_
      change @ite ℚ (E s t) (Classical.propDecidable _) (w s * v t / _) 0 * q t = _
      rw [hden s hs]
      by_cases h : E s t
      · rw [if_pos h, if_pos h, mul_div_mul_left _ _ hw]
      · rw [if_neg h, if_neg h, zero_mul]
    have h2 : ∀ i : Fin k, ∑ x : Fin ((s i).val - 1),
        v ((fun jj : Fin (k + 1) => if jj = (i).castSucc then Fin.ofNat (n + 1) (x.val + 1) else if jj = (i).succ then Fin.ofNat (n + 1) (((s) (i)).val - (x.val + 1)) else (s) ⟨if jj.val ≤ (i).val then jj.val else jj.val - 1, by split <;> omega⟩)) / (∑ ii, ((2 : ℚ) ^ ((s) ii).val - 2)) * q ((fun jj : Fin (k + 1) => if jj = (i).castSucc then Fin.ofNat (n + 1) (x.val + 1) else if jj = (i).succ then Fin.ofNat (n + 1) (((s) (i)).val - (x.val + 1)) else (s) ⟨if jj.val ≤ (i).val then jj.val else jj.val - 1, by split <;> omega⟩)) =
        w s / (∑ ii, ((2 : ℚ) ^ ((s) ii).val - 2)) * ∑ j' ∈ Ioo 0 (s i).val, ((s i).val.choose j' : ℚ) * q ((fun jj : Fin (k + 1) => if jj = (i).castSucc then Fin.ofNat (n + 1) (j') else if jj = (i).succ then Fin.ofNat (n + 1) (((s) (i)).val - (j')) else (s) ⟨if jj.val ≤ (i).val then jj.val else jj.val - 1, by split <;> omega⟩)) := by
      intro i
      rw [← glue_sum_fin_pred, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [hbin s hs ⟨i, x⟩]
      ring
    show (∑ t, c s t * q t) / w s = _
    rw [h1, glue_sum_ite_image (E s) _ (hinj s hs) (hout s hs) (fun t => v t / (∑ ii, ((2 : ℚ) ^ ((s) ii).val - 2)) * q t),
      Fintype.sum_sigma]
    refine (congrArg (· / w s) (sum_congr rfl fun i _ => h2 i)).trans ?_
    rw [← mul_sum, div_mul_eq_mul_div, div_div, mul_comm ((∑ ii, ((2 : ℚ) ^ ((s) ii).val - 2))) (w s), mul_div_mul_left _ _ hw]
  have hin : ∀ t, 0 < b t → ∀ s, E s t ↔ ∃ i : Fin k, (fun jj : Fin k => if jj.val < (i).val then (t) jj.castSucc else if jj.val = (i).val then Fin.ofNat (n + 1) (((t) (i).castSucc).val + ((t) (i).succ).val) else (t) jj.succ) = s := by
    intro t ht s
    have ht' := hNb t ht
    have hP := positive_shape_entries ht'
    have hS := block_shape_sum_of_positive ht'
    rw [hE]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := joins_standard_merge h
      exact ⟨i, funext fun j => Fin.ext ((glue_fiber_mg t i j (glue_mg_bound t hS i)).trans (hi j).symm)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨realization_positive_shape (fun j => glue_mg_pos t hP hS i j) (glue_mg_sum t hS i), ht',
        (fun ii : Fin (k + 1) => (⟨if ii.val ≤ (i).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)), standard_merge_monotone i, standard_merge_surjective i,
        fun j => glue_fiber_mg t i j (glue_mg_bound t hS i)⟩
  have hcol : ∀ t, 0 < b t → ∀ F : (Fin k → Fin (n + 1)) → ℚ,
      ∑ s, c s t * F s = ∑ i : Fin k, v t / (∑ ii, ((2 : ℚ) ^ (((fun jj : Fin k => if jj.val < (i).val then (t) jj.castSucc else if jj.val = (i).val then Fin.ofNat (n + 1) (((t) (i).castSucc).val + ((t) (i).succ).val) else (t) jj.succ)) ii).val - 2)) * F ((fun jj : Fin k => if jj.val < (i).val then (t) jj.castSucc else if jj.val = (i).val then Fin.ofNat (n + 1) (((t) (i).castSucc).val + ((t) (i).succ).val) else (t) jj.succ)) := by
    intro t ht F
    have ht' := hNb t ht
    have hP := positive_shape_entries ht'
    have hS := block_shape_sum_of_positive ht'
    have h1 : ∑ s, c s t * F s =
        ∑ s, @ite ℚ (E s t) (Classical.propDecidable _) (v t / (∑ ii, ((2 : ℚ) ^ ((s) ii).val - 2)) * F s) 0 := by
      refine sum_congr rfl fun s _ => ?_
      change @ite ℚ (E s t) (Classical.propDecidable _) (w s * v t / _) 0 * F s = _
      by_cases h : E s t
      · rw [if_pos h, if_pos h, hden s (hEa s t h), mul_div_mul_left _ _ (hEa s t h).ne']
      · rw [if_neg h, if_neg h, zero_mul]
    rw [h1, glue_sum_ite_image (fun s => E s t) (fun i : Fin k => (fun jj : Fin k => if jj.val < (i).val then (t) jj.castSucc else if jj.val = (i).val then Fin.ofNat (n + 1) (((t) (i).castSucc).val + ((t) (i).succ).val) else (t) jj.succ)) (glue_mg_injective t hP hS)
      (hin t ht) (fun s => v t / (∑ ii, ((2 : ℚ) ^ ((s) ii).val - 2)) * F s)]
  refine ⟨μ, hμ, q, ?_, ?_⟩
  · intro s t h
    have hs := hEa s t h
    obtain ⟨x, rfl⟩ := (hout s hs t).1 h
    rw [hm s hs]
    have hsP := positive_shape_entries (hNa s hs)
    have hsS := block_shape_sum_of_positive (hNa s hs)
    exact hA s hsP hsS x.1 (x.2.val + 1) (by omega) (by have := x.2.isLt; omega)
  · intro t
    by_cases ht : 0 < b t
    · have ht' := hNb t ht
      have hP := positive_shape_entries ht'
      have hS := block_shape_sum_of_positive ht'
      have hpos : ∀ i : Fin k, 0 < a ((fun jj : Fin k => if jj.val < (i).val then (t) jj.castSucc else if jj.val = (i).val then Fin.ofNat (n + 1) (((t) (i).castSucc).val + ((t) (i).succ).val) else (t) jj.succ)) := fun i => hEa _ t ((hin t ht _).2 ⟨i, rfl⟩)
      have hL : L t = ∑ i : Fin k, v t / (∑ ii, ((2 : ℚ) ^ (((fun jj : Fin k => if jj.val < (i).val then (t) jj.castSucc else if jj.val = (i).val then Fin.ofNat (n + 1) (((t) (i).castSucc).val + ((t) (i).succ).val) else (t) jj.succ)) ii).val - 2)) * 1 := by
        exact (sum_congr rfl fun s _ => (mul_one (c s t)).symm).trans (hcol t ht (fun _ => 1))
      rw [hcol t ht, hL]
      refine glue_col_alg k (v t) μ (hbnn t) (fun i : Fin k => 1 + m q ((fun jj : Fin k => if jj.val < (i).val then (t) jj.castSucc else if jj.val = (i).val then Fin.ofNat (n + 1) (((t) (i).castSucc).val + ((t) (i).succ).val) else (t) jj.succ)) - q t)
        (fun i : Fin k => (∑ ii, ((2 : ℚ) ^ (((fun jj : Fin k => if jj.val < (i).val then (t) jj.castSucc else if jj.val = (i).val then Fin.ofNat (n + 1) (((t) (i).castSucc).val + ((t) (i).succ).val) else (t) jj.succ)) ii).val - 2))) ?_
      simp only [hm _ (hpos _)]
      exact hB t hP hS
    · have hb0 : b t = 0 := le_antisymm (not_lt.mp ht) (hbnn t)
      have hc0 : ∀ s, c s t = 0 := fun s => if_neg (fun h => ht (hEb s t h))
      change ∑ s, c s t * _ = min (b t) (μ * ∑ s, c s t)
      simp only [hc0, zero_mul, sum_const_zero, mul_zero, hb0, min_self]

/-- The only H1 pair with n ≤ 10 is (10,7). -/
lemma small_pairs (n k : ℕ) (hkn : k < n)
    (hst : k.factorial * Nat.stirlingSecond n k ≤ (k + 1).factorial * Nat.stirlingSecond n (k + 1))
    (hd : 2 * (n - k) < k) (hs : ¬ (k = 2 * (n - k) + 1 ∧ 5 ≤ n - k)) (hn : n ≤ 10) :
    n = 10 ∧ k = 7 := by
  interval_cases n <;> interval_cases k <;> first | omega | (exfalso; revert hst; decide)

/- Finite certificates for the local conditions hA, hB of `glue`. The term
`Nat.rec ... k n` lists the compositions of n into k positive parts; `cmp_mem` shows every
composition is listed, `liftP`/`liftA` move a check over that list to all functions
`Fin k → Fin (n + 1)` that are compositions, and the list check itself is `decide +kernel`. -/

theorem cmp_mem : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) →
    l ∈ Nat.rec (motive := fun _ => ℕ → List (List ℕ)) (fun m => if m = 0 then [[]] else [])
      (fun _ r m => (List.range m).flatMap (fun a => (r (m - (a + 1))).map (List.cons (a + 1))))
      l.length l.sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x l ih =>
    intro h
    have hx : 0 < x := h x (by simp)
    have hl := ih (fun y hy => h y (by simp [hy]))
    rw [List.length_cons, List.sum_cons]
    refine List.mem_flatMap.mpr ⟨x - 1, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨l, ?_, by rw [Nat.sub_add_cancel hx]⟩⟩
    rw [show x + l.sum - (x - 1 + 1) = l.sum by omega]
    exact hl

theorem liftP (n k : ℕ) (P : (Fin k → Fin (n + 1)) → Prop)
    (h : ∀ l ∈ Nat.rec (motive := fun _ => ℕ → List (List ℕ)) (fun m => if m = 0 then [[]] else [])
      (fun _ r m => (List.range m).flatMap (fun a => (r (m - (a + 1))).map (List.cons (a + 1)))) k n,
      P (fun i => Fin.ofNat (n + 1) (l.getD i 0)))
    (s : Fin k → Fin (n + 1)) (hpos : ∀ i, 0 < (s i).val) (hsum : ∑ i, (s i).val = n) : P s := by
  have hl := cmp_mem (List.ofFn fun i => (s i).val) (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hpos i)
  rw [List.length_ofFn, List.sum_ofFn, hsum] at hl
  have e : (fun i : Fin k => Fin.ofNat (n + 1) ((List.ofFn fun i => (s i).val).getD i 0)) = s := by
    funext i
    apply Fin.ext
    simp
  have := h _ hl
  rwa [e] at this

theorem ex_of_eq {α : Type} (a : α) (p : α → Prop) (h : ∀ x, x = a → p x) : ∃ x, p x :=
  ⟨a, h a rfl⟩

theorem liftA (n k : ℕ) (P : (Fin k → Fin (n + 1)) → Fin k → ℕ → Prop)
    (h : ∀ l ∈ Nat.rec (motive := fun _ => ℕ → List (List ℕ)) (fun m => if m = 0 then [[]] else [])
      (fun _ r m => (List.range m).flatMap (fun a => (r (m - (a + 1))).map (List.cons (a + 1)))) k n,
      ∀ a ∈ List.finRange k, ∀ j ∈ List.range (Fin.ofNat (n + 1) (l.getD a 0)).val, 0 < j →
        P (fun i => Fin.ofNat (n + 1) (l.getD i 0)) a j) :
    ∀ s : Fin k → Fin (n + 1), (∀ i, 0 < (s i).val) → ∑ i, (s i).val = n →
      ∀ a : Fin k, ∀ j : ℕ, 0 < j → j < (s a).val → P s a j :=
  liftP n k (fun s => ∀ a : Fin k, ∀ j : ℕ, 0 < j → j < (s a).val → P s a j)
    (fun l hl a j hj0 hj => h l hl a (List.mem_finRange a) j (List.mem_range.mpr hj) hj0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_10_7_A (q : (Fin 8 → Fin 11) → ℚ) (hq : q = fun f => mkRat ((fun c : ℕ => ((if c < 287383825 then (if c < 286339345 then (if c < 286331425 then (if c < 286331185 then (if c < 286331170 then (0)
        else (363342222500197922937200792681250382785536851624))
        else (if c < 286331410 then (-91060529260295592280361771330895748769199324102)
        else (380603070157326248437118472233540676911007999424)))
        else (if c < 286335250 then (if c < 286331665 then (153540022621875858729131068651206427591704796936)
        else (-67735322999322413755420257748512980463958141512))
        else (if c < 286335265 then (380245513591952077017686680013637173723921567908)
        else (if c < 286335505 then (175410595919490146807404589612323429021709752252)
        else (174006505744003677840143979213211176144852005008)))))
        else (if c < 286400785 then (if c < 286396705 then (if c < 286396690 then (-69782393469776339536156438533832521197365148826)
        else (380167654704125729769540563854081599562941145816))
        else (if c < 286396945 then (174819160041823232228843621753763616823775637072)
        else (195683467566569079175313813563557389176202893492)))
        else (if c < 287379730 then (if c < 286462225 then (172342266620499654994835107126915210526287983940)
        else (-69782393469776339536156438533832521197365148826))
        else (if c < 287379745 then (381685891321497748187077902109469232227549689816)
        else (if c < 287379985 then (176406777724158174152310787525638668813624645992)
        else (196759242517628445688512436957552267508508293932))))))
        else (if c < 319885585 then (if c < 303108385 then (if c < 288428305 then (if c < 287445265 then (195683467566569079175313813563557389176202893492)
        else (174006505744003677840143979213211176144852005008))
        else (if c < 303108370 then (-67735322999322413755420257748512980463958141512)
        else (362077491736011733369693088340178417472565676372)))
        else (if c < 303112465 then (if c < 303108625 then (156024831523663023927632955510614672053073316292)
        else (176406777724158174152310787525638668813624645992))
        else (if c < 303173905 then (174819160041823232228843621753763616823775637072)
        else (if c < 304156945 then (175410595919490146807404589612323429021709752252)
        else (153540022621875858729131068651206427591704796936)))))
        else (if c < 554770705 then (if c < 554766625 then (if c < 554766610 then (-91060529260295592280361771330895748769199324102)
        else (555679268430912478978885518795420790711451443252))
        else (if c < 554766865 then (362077491736011733369693088340178417472565676372)
        else (381685891321497748187077902109469232227549689816)))
        else (if c < 555815185 then (if c < 554832145 then (380167654704125729769540563854081599562941145816)
        else (380245513591952077017686680013637173723921567908))
        else (if c < 571543825 then (380603070157326248437118472233540676911007999424)
        else (if c < 823202065 then (363342222500197922937200792681250382785536851624)
        else (0))))))) : ℤ))
      ((List.ofFn fun i => (f i).val).foldr (fun x c => x + 16 * c) 0)) 1824364103277564589438909867472213114055735019075) :
    (∀ s : Fin 7 → Fin 11, (∀ i, 0 < (s i).val) → ∑ i, (s i).val = 10 →
      ∀ a : Fin 7, ∀ j : ℕ, 0 < j → j < (s a).val →
        q (fun jj => if jj = a.castSucc then Fin.ofNat 11 j
            else if jj = a.succ then Fin.ofNat 11 ((s a).val - j)
            else s ⟨if jj.val ≤ a.val then jj.val else jj.val - 1, by split <;> omega⟩) ≤
          1 + (∑ a' : Fin 7, ∑ j' ∈ Ioo 0 (s a').val, ((s a').val.choose j' : ℚ) *
              q (fun jj => if jj = a'.castSucc then Fin.ofNat 11 j'
                else if jj = a'.succ then Fin.ofNat 11 ((s a').val - j')
                else s ⟨if jj.val ≤ a'.val then jj.val else jj.val - 1, by split <;> omega⟩)) /
            ∑ i, ((2 : ℚ) ^ (s i).val - 2)) := by
  subst hq
  refine liftA 10 7 _ ?_
  rw [show (Nat.rec (motive := fun _ => ℕ → List (List ℕ)) (fun m => if m = 0 then [[]] else [])
      (fun _ r m => (List.range m).flatMap (fun a => (r (m - (a + 1))).map (List.cons (a + 1)))) 7 10) =
    [[1, 1, 1, 1, 1, 1, 4], [1, 1, 1, 1, 1, 2, 3], [1, 1, 1, 1, 1, 3, 2], [1, 1, 1, 1, 1, 4, 1], [1, 1, 1, 1, 2, 1, 3], [1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 2, 3, 1], [1, 1, 1, 1, 3, 1, 2], [1, 1, 1, 1, 3, 2, 1], [1, 1, 1, 1, 4, 1, 1], [1, 1, 1, 2, 1, 1, 3], [1, 1, 1, 2, 1, 2, 2], [1, 1, 1, 2, 1, 3, 1], [1, 1, 1, 2, 2, 1, 2], [1, 1, 1, 2, 2, 2, 1], [1, 1, 1, 2, 3, 1, 1], [1, 1, 1, 3, 1, 1, 2], [1, 1, 1, 3, 1, 2, 1], [1, 1, 1, 3, 2, 1, 1], [1, 1, 1, 4, 1, 1, 1], [1, 1, 2, 1, 1, 1, 3], [1, 1, 2, 1, 1, 2, 2], [1, 1, 2, 1, 1, 3, 1], [1, 1, 2, 1, 2, 1, 2], [1, 1, 2, 1, 2, 2, 1], [1, 1, 2, 1, 3, 1, 1], [1, 1, 2, 2, 1, 1, 2], [1, 1, 2, 2, 1, 2, 1], [1, 1, 2, 2, 2, 1, 1], [1, 1, 2, 3, 1, 1, 1], [1, 1, 3, 1, 1, 1, 2], [1, 1, 3, 1, 1, 2, 1], [1, 1, 3, 1, 2, 1, 1], [1, 1, 3, 2, 1, 1, 1], [1, 1, 4, 1, 1, 1, 1], [1, 2, 1, 1, 1, 1, 3], [1, 2, 1, 1, 1, 2, 2], [1, 2, 1, 1, 1, 3, 1], [1, 2, 1, 1, 2, 1, 2], [1, 2, 1, 1, 2, 2, 1], [1, 2, 1, 1, 3, 1, 1], [1, 2, 1, 2, 1, 1, 2], [1, 2, 1, 2, 1, 2, 1], [1, 2, 1, 2, 2, 1, 1], [1, 2, 1, 3, 1, 1, 1], [1, 2, 2, 1, 1, 1, 2], [1, 2, 2, 1, 1, 2, 1], [1, 2, 2, 1, 2, 1, 1], [1, 2, 2, 2, 1, 1, 1], [1, 2, 3, 1, 1, 1, 1], [1, 3, 1, 1, 1, 1, 2], [1, 3, 1, 1, 1, 2, 1], [1, 3, 1, 1, 2, 1, 1], [1, 3, 1, 2, 1, 1, 1], [1, 3, 2, 1, 1, 1, 1], [1, 4, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 3], [2, 1, 1, 1, 1, 2, 2], [2, 1, 1, 1, 1, 3, 1], [2, 1, 1, 1, 2, 1, 2], [2, 1, 1, 1, 2, 2, 1], [2, 1, 1, 1, 3, 1, 1], [2, 1, 1, 2, 1, 1, 2], [2, 1, 1, 2, 1, 2, 1], [2, 1, 1, 2, 2, 1, 1], [2, 1, 1, 3, 1, 1, 1], [2, 1, 2, 1, 1, 1, 2], [2, 1, 2, 1, 1, 2, 1], [2, 1, 2, 1, 2, 1, 1], [2, 1, 2, 2, 1, 1, 1], [2, 1, 3, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 2], [2, 2, 1, 1, 1, 2, 1], [2, 2, 1, 1, 2, 1, 1], [2, 2, 1, 2, 1, 1, 1], [2, 2, 2, 1, 1, 1, 1], [2, 3, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 2], [3, 1, 1, 1, 1, 2, 1], [3, 1, 1, 1, 2, 1, 1], [3, 1, 1, 2, 1, 1, 1], [3, 1, 2, 1, 1, 1, 1], [3, 2, 1, 1, 1, 1, 1], [4, 1, 1, 1, 1, 1, 1]] from rfl]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_10_7_B (q : (Fin 8 → Fin 11) → ℚ) (hq : q = fun f => mkRat ((fun c : ℕ => ((if c < 287383825 then (if c < 286339345 then (if c < 286331425 then (if c < 286331185 then (if c < 286331170 then (0)
        else (363342222500197922937200792681250382785536851624))
        else (if c < 286331410 then (-91060529260295592280361771330895748769199324102)
        else (380603070157326248437118472233540676911007999424)))
        else (if c < 286335250 then (if c < 286331665 then (153540022621875858729131068651206427591704796936)
        else (-67735322999322413755420257748512980463958141512))
        else (if c < 286335265 then (380245513591952077017686680013637173723921567908)
        else (if c < 286335505 then (175410595919490146807404589612323429021709752252)
        else (174006505744003677840143979213211176144852005008)))))
        else (if c < 286400785 then (if c < 286396705 then (if c < 286396690 then (-69782393469776339536156438533832521197365148826)
        else (380167654704125729769540563854081599562941145816))
        else (if c < 286396945 then (174819160041823232228843621753763616823775637072)
        else (195683467566569079175313813563557389176202893492)))
        else (if c < 287379730 then (if c < 286462225 then (172342266620499654994835107126915210526287983940)
        else (-69782393469776339536156438533832521197365148826))
        else (if c < 287379745 then (381685891321497748187077902109469232227549689816)
        else (if c < 287379985 then (176406777724158174152310787525638668813624645992)
        else (196759242517628445688512436957552267508508293932))))))
        else (if c < 319885585 then (if c < 303108385 then (if c < 288428305 then (if c < 287445265 then (195683467566569079175313813563557389176202893492)
        else (174006505744003677840143979213211176144852005008))
        else (if c < 303108370 then (-67735322999322413755420257748512980463958141512)
        else (362077491736011733369693088340178417472565676372)))
        else (if c < 303112465 then (if c < 303108625 then (156024831523663023927632955510614672053073316292)
        else (176406777724158174152310787525638668813624645992))
        else (if c < 303173905 then (174819160041823232228843621753763616823775637072)
        else (if c < 304156945 then (175410595919490146807404589612323429021709752252)
        else (153540022621875858729131068651206427591704796936)))))
        else (if c < 554770705 then (if c < 554766625 then (if c < 554766610 then (-91060529260295592280361771330895748769199324102)
        else (555679268430912478978885518795420790711451443252))
        else (if c < 554766865 then (362077491736011733369693088340178417472565676372)
        else (381685891321497748187077902109469232227549689816)))
        else (if c < 555815185 then (if c < 554832145 then (380167654704125729769540563854081599562941145816)
        else (380245513591952077017686680013637173723921567908))
        else (if c < 571543825 then (380603070157326248437118472233540676911007999424)
        else (if c < 823202065 then (363342222500197922937200792681250382785536851624)
        else (0))))))) : ℤ))
      ((List.ofFn fun i => (f i).val).foldr (fun x c => x + 16 * c) 0)) 1824364103277564589438909867472213114055735019075) :
    (∀ t : Fin 8 → Fin 11, (∀ i, 0 < (t i).val) → ∑ i, (t i).val = 10 →
      let mg (i : Fin 7) : Fin 7 → Fin 11 := fun jj =>
        if jj.val < i.val then t jj.castSucc
        else if jj.val = i.val then Fin.ofNat 11 ((t i.castSucc).val + (t i.succ).val)
        else t jj.succ
      let D (s : Fin 7 → Fin 11) : ℚ := ∑ i, ((2 : ℚ) ^ (s i).val - 2)
      let M (s : Fin 7 → Fin 11) : ℚ := (∑ a' : Fin 7, ∑ j' ∈ Ioo 0 (s a').val,
          ((s a').val.choose j' : ℚ) *
            q (fun jj => if jj = a'.castSucc then Fin.ofNat 11 j'
              else if jj = a'.succ then Fin.ofNat 11 ((s a').val - j')
              else s ⟨if jj.val ≤ a'.val then jj.val else jj.val - 1, by split <;> omega⟩)) / D s
      ∑ i : Fin 7, (1 + M (mg i) - q t) / D (mg i) = min 1 ((28 / 25 : ℚ) * ∑ i : Fin 7, 1 / D (mg i))) := by
  subst hq
  refine liftP 10 8 _ ?_
  rw [show (Nat.rec (motive := fun _ => ℕ → List (List ℕ)) (fun m => if m = 0 then [[]] else [])
      (fun _ r m => (List.range m).flatMap (fun a => (r (m - (a + 1))).map (List.cons (a + 1)))) 8 10) =
    [[1, 1, 1, 1, 1, 1, 1, 3], [1, 1, 1, 1, 1, 1, 2, 2], [1, 1, 1, 1, 1, 1, 3, 1], [1, 1, 1, 1, 1, 2, 1, 2], [1, 1, 1, 1, 1, 2, 2, 1], [1, 1, 1, 1, 1, 3, 1, 1], [1, 1, 1, 1, 2, 1, 1, 2], [1, 1, 1, 1, 2, 1, 2, 1], [1, 1, 1, 1, 2, 2, 1, 1], [1, 1, 1, 1, 3, 1, 1, 1], [1, 1, 1, 2, 1, 1, 1, 2], [1, 1, 1, 2, 1, 1, 2, 1], [1, 1, 1, 2, 1, 2, 1, 1], [1, 1, 1, 2, 2, 1, 1, 1], [1, 1, 1, 3, 1, 1, 1, 1], [1, 1, 2, 1, 1, 1, 1, 2], [1, 1, 2, 1, 1, 1, 2, 1], [1, 1, 2, 1, 1, 2, 1, 1], [1, 1, 2, 1, 2, 1, 1, 1], [1, 1, 2, 2, 1, 1, 1, 1], [1, 1, 3, 1, 1, 1, 1, 1], [1, 2, 1, 1, 1, 1, 1, 2], [1, 2, 1, 1, 1, 1, 2, 1], [1, 2, 1, 1, 1, 2, 1, 1], [1, 2, 1, 1, 2, 1, 1, 1], [1, 2, 1, 2, 1, 1, 1, 1], [1, 2, 2, 1, 1, 1, 1, 1], [1, 3, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1, 2], [2, 1, 1, 1, 1, 1, 2, 1], [2, 1, 1, 1, 1, 2, 1, 1], [2, 1, 1, 1, 2, 1, 1, 1], [2, 1, 1, 2, 1, 1, 1, 1], [2, 1, 2, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1, 1]] from rfl]
  decide +kernel

theorem cert_10_7 : ∃ q : (Fin 8 → Fin 11) → ℚ,
    (∀ s : Fin 7 → Fin 11, (∀ i, 0 < (s i).val) → ∑ i, (s i).val = 10 →
      ∀ a : Fin 7, ∀ j : ℕ, 0 < j → j < (s a).val →
        q (fun jj => if jj = a.castSucc then Fin.ofNat 11 j
            else if jj = a.succ then Fin.ofNat 11 ((s a).val - j)
            else s ⟨if jj.val ≤ a.val then jj.val else jj.val - 1, by split <;> omega⟩) ≤
          1 + (∑ a' : Fin 7, ∑ j' ∈ Ioo 0 (s a').val, ((s a').val.choose j' : ℚ) *
              q (fun jj => if jj = a'.castSucc then Fin.ofNat 11 j'
                else if jj = a'.succ then Fin.ofNat 11 ((s a').val - j')
                else s ⟨if jj.val ≤ a'.val then jj.val else jj.val - 1, by split <;> omega⟩)) /
            ∑ i, ((2 : ℚ) ^ (s i).val - 2)) ∧
    (∀ t : Fin 8 → Fin 11, (∀ i, 0 < (t i).val) → ∑ i, (t i).val = 10 →
      let mg (i : Fin 7) : Fin 7 → Fin 11 := fun jj =>
        if jj.val < i.val then t jj.castSucc
        else if jj.val = i.val then Fin.ofNat 11 ((t i.castSucc).val + (t i.succ).val)
        else t jj.succ
      let D (s : Fin 7 → Fin 11) : ℚ := ∑ i, ((2 : ℚ) ^ (s i).val - 2)
      let M (s : Fin 7 → Fin 11) : ℚ := (∑ a' : Fin 7, ∑ j' ∈ Ioo 0 (s a').val,
          ((s a').val.choose j' : ℚ) *
            q (fun jj => if jj = a'.castSucc then Fin.ofNat 11 j'
              else if jj = a'.succ then Fin.ofNat 11 ((s a').val - j')
              else s ⟨if jj.val ≤ a'.val then jj.val else jj.val - 1, by split <;> omega⟩)) / D s
      ∑ i : Fin 7, (1 + M (mg i) - q t) / D (mg i) = min 1 ((28 / 25 : ℚ) * ∑ i : Fin 7, 1 / D (mg i))) :=
  ex_of_eq _ _ fun q hq => ⟨cert_10_7_A q hq, cert_10_7_B q hq⟩

open scoped Classical in
lemma small_ranks (n k : ℕ) (hkn : k < n)
    (hst : k.factorial * Nat.stirlingSecond n k ≤ (k + 1).factorial * Nat.stirlingSecond n (k + 1))
    (hd : 2 * (n - k) < k) (hs : ¬ (k = 2 * (n - k) + 1 ∧ 5 ≤ n - k)) (hn : n ≤ 10) :
  let a (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := a
  let v := b
  let E := joins
  let c s t := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0)) 0
  let L t := ∑ s, c s t
  let m (q : (Fin (k + 1) → Fin (n + 1)) → ℚ) s := (∑ t, c s t * q t) / w s
  ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q, (∀ s t, E s t → q t ≤ 1 + m q s) ∧
    ∀ t, ∑ s, c s t * (1 + m q s - q t) = min (v t) (μ * L t) := by
  obtain ⟨rfl, rfl⟩ := small_pairs n k hkn hst hd hs hn
  obtain ⟨q, hA, hB⟩ := cert_10_7
  exact glue 10 7 (28 / 25) (by norm_num) q hA hB

/- The H1 pairs with 11 ≤ n ≤ 13: (13,9). -/
open scoped Classical in
def H1 : Prop :=
  ∀ (n k : ℕ), k < n →
    k.factorial * Nat.stirlingSecond n k ≤ (k + 1).factorial * Nat.stirlingSecond n (k + 1) →
    2 * (n - k) < k → ¬ (k = 2 * (n - k) + 1 ∧ 5 ≤ n - k) → 11 ≤ n → n ≤ 13 →
  let a (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := a
  let v := b
  let E := joins
  let c s t := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0)) 0
  let L t := ∑ s, c s t
  let m (q : (Fin (k + 1) → Fin (n + 1)) → ℚ) s := (∑ t, c s t * q t) / w s
  ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q, (∀ s t, E s t → q t ≤ 1 + m q s) ∧
    ∀ t, ∑ s, c s t * (1 + m q s - q t) = min (v t) (μ * L t)

/- The H1 pairs with 14 ≤ n ≤ 20: (17,12) and (20,14). -/
open scoped Classical in
def H2 : Prop :=
  ∀ (n k : ℕ), k < n →
    k.factorial * Nat.stirlingSecond n k ≤ (k + 1).factorial * Nat.stirlingSecond n (k + 1) →
    2 * (n - k) < k → ¬ (k = 2 * (n - k) + 1 ∧ 5 ≤ n - k) → 14 ≤ n → n ≤ 20 →
  let a (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := a
  let v := b
  let E := joins
  let c s t := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0)) 0
  let L t := ∑ s, c s t
  let m (q : (Fin (k + 1) → Fin (n + 1)) → ℚ) s := (∑ t, c s t * q t) / w s
  ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q, (∀ s t, E s t → q t ≤ 1 + m q s) ∧
    ∀ t, ∑ s, c s t * (1 + m q s - q t) = min (v t) (μ * L t)

/- The H1 pairs with 21 ≤ n ≤ 28: (23,16), (24,17), (26,18), (27,19), (28,20). -/
open scoped Classical in
def H3 : Prop :=
  ∀ (n k : ℕ), k < n →
    k.factorial * Nat.stirlingSecond n k ≤ (k + 1).factorial * Nat.stirlingSecond n (k + 1) →
    2 * (n - k) < k → ¬ (k = 2 * (n - k) + 1 ∧ 5 ≤ n - k) → 21 ≤ n → n ≤ 28 →
  let a (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := a
  let v := b
  let E := joins
  let c s t := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0)) 0
  let L t := ∑ s, c s t
  let m (q : (Fin (k + 1) → Fin (n + 1)) → ℚ) s := (∑ t, c s t * q t) / w s
  ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q, (∀ s t, E s t → q t ≤ 1 + m q s) ∧
    ∀ t, ∑ s, c s t * (1 + m q s - q t) = min (v t) (μ * L t)

/- The H1 pairs with 29 ≤ n ≤ 34: (29,20), (30,21), (31,22), (32,22), (33,23), (34,24). -/
open scoped Classical in
def H4 : Prop :=
  ∀ (n k : ℕ), k < n →
    k.factorial * Nat.stirlingSecond n k ≤ (k + 1).factorial * Nat.stirlingSecond n (k + 1) →
    2 * (n - k) < k → ¬ (k = 2 * (n - k) + 1 ∧ 5 ≤ n - k) → 29 ≤ n → n ≤ 34 →
  let a (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := a
  let v := b
  let E := joins
  let c s t := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0)) 0
  let L t := ∑ s, c s t
  let m (q : (Fin (k + 1) → Fin (n + 1)) → ℚ) s := (∑ t, c s t * q t) / w s
  ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q, (∀ s t, E s t → q t ≤ 1 + m q s) ∧
    ∀ t, ∑ s, c s t * (1 + m q s - q t) = min (v t) (μ * L t)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_515645_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n k hkn hst hd hs hn
  by_cases h10 : n ≤ 10
  · exact small_ranks n k hkn hst hd hs h10
  · by_cases h13 : n ≤ 13
    · exact h1 n k hkn hst hd hs (by omega) h13
    · by_cases h20 : n ≤ 20
      · exact h2 n k hkn hst hd hs (by omega) h20
      · by_cases h28 : n ≤ 28
        · exact h3 n k hkn hst hd hs (by omega) h28
        · exact h4 n k hkn hst hd hs (by omega) hn

end OMA.R_mo_515645_R1_H1_R1_H1_R1
