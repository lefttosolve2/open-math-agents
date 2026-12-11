import OMAReductions.R_mo_478719_R1

-- Reduction mo-478719.R1.H3.R1 of step mo-478719.R1.H3
-- Credit: @para1lel

namespace OMA.R_mo_478719_R1_H3_R1

open OMA.S_mo_478719
open Classical

noncomputable section
open scoped BigOperators

/-- In the positive-bound uncountable case, find arbitrarily large supports on which
at most `n-k` of the `n+1` distinct held-out values are predicted by the set mapping. -/
def H1 : Prop :=
  ∀ (k n : ℕ) (X : Type), Cardinal.mk X = Cardinal.aleph k → 0 < k → k < n →
    ∀ (F : Finset X → Finset X) (m : ℕ), ∃ s : Finset X, m ≤ s.card ∧
      ∀ t : Finset X, t ⊆ s → t.card = n + 1 →
        ∃ u : Finset X, u.card ≤ n-k ∧ ∀ x ∈ t, x ∈ F (t.erase x) → x ∈ u

/-- In the zero-bound uncountable case, find arbitrarily large finite free sets
for a finite-valued set mapping on the `n`-element subsets. Komjáth and Shelah's
relative consistency result for four-element inputs obstructs this hypothesis
(Two consistency results on set mappings, Theorem 1, arXiv:math/9807182). -/
def H2 : Prop :=
  ∀ (k n : ℕ) (X : Type), Cardinal.mk X = Cardinal.aleph k → 2 ≤ n → n ≤ k →
    ∀ (F : Finset X → Finset X) (m : ℕ), ∃ s : Finset X, m ≤ s.card ∧
      ∀ t : Finset X, t ⊆ s → t.card = n → ∀ x ∈ s, x ∉ t → x ∉ F t

theorem sum_coe_finset {X : Type} (s : Finset X) (f : X → ℝ) :
    ∑ x : s, f x.val = ∑ x ∈ s, f x := by
  classical
  exact Finset.sum_attach s f

private theorem uniform_win {X : Type} (s : Finset X) (g : List X → Finset X)
    (n : ℕ) (l : List X) :
    win s (fun _ => (s.card : ℝ)⁻¹) g n l = (s.card : ℝ)⁻¹ ^ (n+1) *
      ∑ a : Fin (n+1) → s,
        if (a (Fin.last n)).val ∈ g ((List.ofFn fun i : Fin n =>
          (a i.castSucc).val).reverse ++ l) then (1 : ℝ) else 0 := by
  classical
  induction n generalizing l with
  | zero =>
      rw [win]
      let e : (Fin 1 → s) ≃ s := Equiv.funUnique (Fin 1) s
      rw [Fintype.sum_equiv e _ (fun x => if x.val ∈ g l then (1 : ℝ) else 0)
        (fun a => by simp [e, Equiv.funUnique])]
      rw [sum_coe_finset s (fun x => if x ∈ g l then (1 : ℝ) else 0), pow_one, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by split <;> simp_all
  | succ n ih =>
      let e : s × (Fin (n+1) → s) ≃ (Fin (n+2) → s) := Fin.consEquiv (fun _ => ↥s)
      rw [win, ← sum_coe_finset s (fun x => (s.card : ℝ)⁻¹ *
        win s (fun _ => (s.card : ℝ)⁻¹) g n (x :: l))]
      simp_rw [ih]
      rw [← Fintype.sum_equiv e (fun q =>
        if (q.2 (Fin.last n)).val ∈ g ((List.ofFn fun i : Fin n =>
          (q.2 i.castSucc).val).reverse ++ (q.1.val :: l)) then (1 : ℝ) else 0) _]
      · rw [Fintype.sum_prod_type, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [pow_succ' ((s.card : ℝ)⁻¹) (n+1), mul_assoc]
      · rintro ⟨x, a⟩
        let b : Fin (n+2) → s := Fin.cons (α := fun _ => ↥s) x a
        change (if (a (Fin.last n)).val ∈ g ((List.ofFn fun i : Fin n =>
          (a i.castSucc).val).reverse ++ (x.val :: l)) then (1 : ℝ) else 0) =
          (if (b (Fin.last (n+1))).val ∈ g ((List.ofFn fun i : Fin (n+1) =>
            (b i.castSucc).val).reverse ++ l) then 1 else 0)
        have hlast : Fin.last (n+1) = (Fin.last n).succ := rfl
        have hlist : (List.ofFn fun i : Fin (n+1) =>
            (b i.castSucc).val).reverse ++ l =
            (List.ofFn fun i : Fin n => (a i.castSucc).val).reverse ++ (x.val :: l) := by
          rw [List.ofFn_succ]
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
          rfl
        rw [hlist, hlast]
        simp only [b, Fin.cons_succ]

private theorem greedy_support {X : Type} [Infinite X] (F : Finset X → Finset X)
    (m : ℕ) : ∃ s : Finset X, s.card = m ∧
      ∀ t : Finset X, t ⊆ s → t.Nonempty → ∃ x ∈ t, x ∉ F (t.erase x) := by
  classical
  induction m with
  | zero =>
      refine ⟨∅, rfl, fun t h ht => ?_⟩
      rw [Finset.subset_empty.mp h] at ht
      exact (Finset.not_nonempty_empty ht).elim
  | succ m ih =>
      obtain ⟨s, hs, hsprop⟩ := ih
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (s ∪ s.powerset.biUnion F)
      have hxs : x ∉ s := fun h => hx (Finset.mem_union_left _ h)
      refine ⟨insert x s, by simp [hxs, hs], ?_⟩
      intro t ht htn
      by_cases hxt : x ∈ t
      · refine ⟨x, hxt, fun h => hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_))⟩
        refine ⟨t.erase x, Finset.mem_powerset.mpr ?_, h⟩
        intro y hy
        exact (Finset.mem_insert.mp (ht (Finset.mem_of_mem_erase hy))).resolve_left
          (Finset.ne_of_mem_erase hy)
      · exact hsprop t (fun y hy => (Finset.mem_insert.mp (ht hy)).resolve_left
          (fun eq => hxt (eq ▸ hy))) htn

private theorem collision_bound {Y : Type} [Fintype Y] (n : ℕ)
    (C : Finset (Fin (n+1) → Y)) (hC : ∀ a ∈ C, ¬ Function.Injective a) :
    C.card ≤ (n+1)^2 * (Fintype.card Y)^n := by
  classical
  let U (ij : Fin (n+1) × Fin (n+1)) : Finset (Fin (n+1) → Y) :=
    Finset.univ.filter fun a => ij.1 ≠ ij.2 ∧ a ij.1 = a ij.2
  have hU (ij : Fin (n+1) × Fin (n+1)) : (U ij).card ≤ (Fintype.card Y)^n := by
    let f (a : Fin (n+1) → Y) (i : Fin n) := a (ij.2.succAbove i)
    calc
      (U ij).card ≤ (Finset.univ : Finset (Fin n → Y)).card := by
        apply Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _)
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hother (i : Fin (n+1)) (hi : i ≠ ij.2) : a i = b i := by
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          exact congrFun hab j
        funext i
        by_cases hi : i = ij.2
        · rw [hi, ← ha'.2, ← hb'.2]
          exact hother _ ha'.1
        · exact hother i hi
      _ = (Fintype.card Y)^n := by simp
  calc
    _ ≤ (Finset.univ.biUnion U).card := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨i, j, hij, hne⟩ : ∃ i j, a i = a j ∧ i ≠ j := by
        by_contra h
        apply hC a ha
        intro i j hij
        by_contra hne
        exact h ⟨i, j, hij, hne⟩
      exact Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hij⟩⟩
    _ ≤ ∑ ij, (U ij).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin (n+1) × Fin (n+1), (Fintype.card Y)^n :=
      Finset.sum_le_sum fun ij _ => hU ij
    _ = _ := by simp [pow_two]

private theorem uniform_bound {X : Type} (n r : ℕ) (s : Finset X) (hs : 0 < s.card)
    (g : List X → Finset X) (F : Finset X → Finset X)
    (henv : ∀ l, l.length = n → g l ⊆ F l.toFinset)
    (hgood : ∀ t : Finset X, t ⊆ s → t.card = n+1 →
      ∃ u : Finset X, u.card ≤ r ∧ ∀ x ∈ t, x ∈ F (t.erase x) → x ∈ u) :
    win s (fun _ => (s.card : ℝ)⁻¹) g n [] ≤
      (r : ℝ) / (n+1) + ((n+1) : ℝ)^2 / (s.card : ℝ) := by
  classical
  let T := Fin (n+1) → s
  let support (a : T) : Finset X := Finset.univ.image fun i => (a i).val
  let score (a : T) (i : Fin (n+1)) : ℝ :=
    if ¬ Function.Injective a ∨ (a i).val ∈ F ((support a).erase (a i).val) then 1 else 0
  have hraw (a : T) :
      (if (a (Fin.last n)).val ∈ g ((List.ofFn fun i : Fin n =>
        (a i.castSucc).val).reverse ++ []) then (1 : ℝ) else 0) ≤ score a (Fin.last n) := by
    by_cases ha : Function.Injective a
    · let l := (List.ofFn fun i : Fin n => (a i.castSucc).val).reverse
      have hlen : l.length = n := by simp [l]
      have hset : l.toFinset = (support a).erase (a (Fin.last n)).val := by
        ext x
        simp only [l, List.mem_toFinset, List.mem_reverse, List.mem_ofFn, support,
          Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨fun h => Fin.castSucc_ne_last i (ha (Subtype.ext h)), ⟨_, rfl⟩⟩
        · rintro ⟨hne, i, rfl⟩
          exact Fin.lastCases (fun h => (h rfl).elim) (fun j _ => ⟨j, rfl⟩) i hne
      simp only [List.append_nil]
      change (if (a (Fin.last n)).val ∈ g l then (1 : ℝ) else 0) ≤ score a (Fin.last n)
      by_cases h : (a (Fin.last n)).val ∈ g l
      · have hout := henv l hlen h
        rw [if_pos h]
        dsimp only [score]
        rw [← hset, if_pos (Or.inr hout)]
      · rw [if_neg h]
        dsimp only [score]
        split <;> norm_num
    · rw [show score a (Fin.last n) = 1 from if_pos (Or.inl ha)]
      split <;> norm_num
  have hsymm (i : Fin (n+1)) : ∑ a : T, score a (Fin.last n) = ∑ a : T, score a i := by
    let e := Equiv.swap (Fin.last n) i
    let E : T ≃ T := Equiv.arrowCongr e.symm (Equiv.refl s)
    refine Fintype.sum_equiv E _ _ fun a => ?_
    have hE : E a = a ∘ e := rfl
    have hsup : support (E a) = support a := by
      ext x
      simp only [support, Finset.mem_image, Finset.mem_univ, true_and, hE, Function.comp_apply]
      exact ⟨fun ⟨j,h⟩ => ⟨e j,h⟩, fun ⟨j,h⟩ => ⟨e.symm j, by simpa using h⟩⟩
    have hinj : Function.Injective (E a) ↔ Function.Injective a := by
      rw [hE]
      refine ⟨?_, fun h => h.comp e.injective⟩
      intro h x y hxy
      have heq : e.symm x = e.symm y := h (by simpa [Function.comp_apply] using hxy)
      exact e.symm.injective heq
    have hEi : E a i = a (Fin.last n) := by simp [hE, e]
    simp only [score, hinj, hsup, hEi]
  have hpoint (a : T) : ∑ i, score a i ≤ (r : ℝ) +
      if Function.Injective a then 0 else ((n+1) : ℝ) := by
    by_cases ha : Function.Injective a
    · have hval : Function.Injective (fun i => (a i).val) :=
        fun _ _ h => ha (Subtype.ext h)
      have hcard : (support a).card = n+1 := by
        simpa [support] using Finset.card_image_of_injective Finset.univ hval
      have hsub : support a ⊆ s := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact (a i).property
      obtain ⟨u, hu, hmem⟩ := hgood _ hsub hcard
      have hle : (Finset.univ.filter fun i => (a i).val ∈ F ((support a).erase (a i).val)).card ≤ r :=
        (Finset.card_le_card_of_injOn (fun i => (a i).val) (fun i hi =>
          hmem _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
            (Finset.mem_filter.mp hi).2) hval.injOn).trans hu
      simp only [ha, ↓reduceIte, add_zero, score, not_true_eq_false, false_or,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hle
    · simp only [score, ha, not_false_eq_true, true_or, if_true, if_false,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one]
      exact le_add_of_nonneg_left (by positivity)
  let M : ℝ := s.card
  let N : ℝ := n+1
  have hM : 0 < M := by dsimp [M]; exact_mod_cast hs
  have hN : 0 < N := by dsimp [N]; positivity
  have hcount : (Fintype.card T : ℝ) = M^(n+1) := by simp [T, M]
  have hcoll : ((Finset.univ.filter fun a : T => ¬ Function.Injective a).card : ℝ) ≤
      N^2 * M^n := by
    let C := Finset.univ.filter fun a : T => ¬ Function.Injective a
    have hnat := collision_bound (Y := s) n C (fun a ha => (Finset.mem_filter.mp ha).2)
    rw [Fintype.card_coe] at hnat
    change _ ≤ ((n : ℝ)+1)^2 * (s.card : ℝ)^n
    exact_mod_cast hnat
  have hbnd : N * (∑ a : T, score a (Fin.last n)) ≤
      M^(n+1) * r + N * (N^2 * M^n) := calc
    _ = ∑ i : Fin (n+1), ∑ a : T, score a i := by
      simp only [← hsymm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one, N]
    _ = ∑ a : T, ∑ i, score a i := Finset.sum_comm
    _ ≤ ∑ a : T, ((r : ℝ) + if Function.Injective a then 0 else N) :=
      Finset.sum_le_sum fun a _ => hpoint a
    _ = M^(n+1) * r + N * ((Finset.univ.filter fun a : T => ¬ Function.Injective a).card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcount]
      congr 1
      rw [show (∑ a : T, if Function.Injective a then (0 : ℝ) else N) =
          ∑ a : T, if ¬ Function.Injective a then N else 0 by
        apply Finset.sum_congr rfl
        intro a _
        by_cases h : Function.Injective a <;> simp [h]]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm N]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hcoll hN.le) _
  have hu := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset T)) => hraw a)
  have hwp : win s (fun _ => (s.card : ℝ)⁻¹) g n [] ≤
      M⁻¹^(n+1) * ∑ a : T, score a (Fin.last n) := by
    rw [uniform_win]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  apply hwp.trans
  rw [inv_pow, inv_mul_eq_div]
  apply (div_le_iff₀ (pow_pos hM _)).mpr
  refine (show _ ≤ (M^(n+1) * r + N * (N^2 * M^n)) / N from
    (le_div_iff₀ hN).mpr (by simpa [mul_comm] using hbnd)).trans_eq ?_
  change _ = ((r : ℝ) / N + N^2 / M) * M^(n+1)
  rw [pow_succ]
  field_simp

private theorem upper_of_supports {X : Type} {n r : ℕ} {p : ℝ}
    (hp : p ∈ guarantees X n)
    (h : ∀ (F : Finset X → Finset X) (m : ℕ), ∃ s : Finset X, m ≤ s.card ∧
      ∀ t : Finset X, t ⊆ s → t.card = n+1 →
        ∃ u : Finset X, u.card ≤ r ∧ ∀ x ∈ t, x ∈ F (t.erase x) → x ∈ u) :
    p ≤ (r : ℝ) / (n+1) := by
  classical
  obtain ⟨g, hg⟩ := hp
  let F (s : Finset X) : Finset X :=
    Finset.univ.biUnion fun a : Fin n → s => g (List.ofFn fun i => (a i).val)
  have henv (l : List X) (hl : l.length = n) : g l ⊆ F l.toFinset := by
    let a (i : Fin n) : l.toFinset :=
      ⟨l.get (Fin.cast hl.symm i), List.mem_toFinset.mpr (List.get_mem _ _)⟩
    have hlist : (List.ofFn fun i => (a i).val) = l := by
      subst n
      simp [a]
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hlist.symm ▸ hx⟩
  by_contra! hn
  have hpos : 0 < p - (r : ℝ) / (n+1) := sub_pos.mpr hn
  obtain ⟨m, hm⟩ := exists_nat_gt (((n+1) : ℝ)^2 / (p - (r : ℝ)/(n+1)))
  obtain ⟨s, hs, hsprop⟩ := h F (m+1)
  have hspos : 0 < s.card := by omega
  have hsreal : (0 : ℝ) < s.card := by exact_mod_cast hspos
  have hmass : ∑ _ ∈ s, (s.card : ℝ)⁻¹ = 1 := by simp [ne_of_gt hsreal]
  have hw := (hg s (fun _ => (s.card : ℝ)⁻¹) (fun _ _ => by positivity) hmass).trans
    (uniform_bound n r s hspos g F henv hsprop)
  have hlt : ((n+1) : ℝ)^2 / (s.card : ℝ) < p - (r : ℝ)/(n+1) := by
    apply (div_lt_iff₀ hsreal).mpr
    have hms : (m : ℝ) < s.card := by exact_mod_cast (show m < s.card by omega)
    have hq := (div_lt_iff₀ hpos).mp hm
    calc
      _ < (m : ℝ) * (p - (r : ℝ)/(n+1)) := hq
      _ < _ := by rw [mul_comm (m : ℝ)]; exact mul_lt_mul_of_pos_left hms hpos
  linarith

theorem main : H1 → H2 → OMA.R_mo_478719_R1.H3 := by
  classical
  intro h1 h2 k n X hX hcase p hp
  let : Infinite X := Cardinal.aleph0_le_mk_iff.mp (hX ▸ Cardinal.aleph0_le_aleph k)
  by_cases hk : k = 0
  · subst k
    apply upper_of_supports hp
    intro F m
    obtain ⟨s, hs, hprop⟩ := greedy_support F m
    refine ⟨s, hs.ge, fun t ht hc => ?_⟩
    obtain ⟨x, hx, hmiss⟩ := hprop t ht (Finset.card_pos.mp (by omega))
    exact ⟨t.erase x, by rw [Finset.card_erase_of_mem hx, hc]; omega,
      fun y hy hhit => Finset.mem_erase.mpr ⟨fun he => hmiss (he ▸ hhit), hy⟩⟩
  by_cases hn : n = 0
  · subst n
    obtain ⟨g, hg⟩ := hp
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (g [])
    simpa [win, hx] using hg {x} (fun _ => 1) (fun _ _ => zero_le_one) (by simp)
  by_cases hkn : k < n
  · exact upper_of_supports hp (h1 k n X hX (Nat.pos_of_ne_zero hk) hkn)
  apply upper_of_supports hp
  intro F m
  have hn1 := hcase.resolve_right hk
  have hnk := Nat.le_of_not_gt hkn
  obtain ⟨s, hs, hfree⟩ := h2 k n X hX (by omega) hnk F m
  refine ⟨s, hs, fun t ht hc => ⟨∅, by simp, ?_⟩⟩
  intro x hx hhit
  exact (hfree (t.erase x) ((Finset.erase_subset _ _).trans ht)
    (by rw [Finset.card_erase_of_mem hx, hc]; omega) x (ht hx) (by simp) hhit).elim

end

end OMA.R_mo_478719_R1_H3_R1
