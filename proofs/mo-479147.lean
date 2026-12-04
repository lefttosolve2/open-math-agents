import OMAStatements.S_mo_479147
import Mathlib.Data.List.Nodup

open PowerSeries OMA.S_mo_479147

namespace OMA.MO479147Proof

inductive ForestCode : ℕ → List ℕ → Prop
  | empty : ForestCode 0 []
  | node {k j : ℕ} {w : List ℕ} :
      ForestCode (k + j) w → ForestCode (k + 1) (j :: w)

lemma slots_le_length {k : ℕ} {w : List ℕ} (h : ForestCode k w) :
    k ≤ w.length := by
  induction h with
  | empty => simp
  | node h ih => simp only [List.length_cons]; omega

lemma forests_nodup (n k : ℕ) : (forests n k).Nodup := by
  induction n generalizing k with
  | zero => cases k <;> simp [forests]
  | succ n ih =>
    cases k with
    | zero => simp [forests]
    | succ k =>
      apply List.nodup_flatMap.mpr
      constructor
      · intro j _
        exact (ih (k + j)).map fun _ _ e => (List.cons.inj e).2
      · apply (List.nodup_range (n := n + 1)).imp
        intro i j h w hi hj
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hi
        obtain ⟨v, _, e⟩ := List.mem_map.mp hj
        exact h (List.cons.inj e).1.symm

lemma mem_forests (n k : ℕ) (w : List ℕ) :
    w ∈ forests n k ↔ w.length = n ∧ ForestCode k w := by
  induction n generalizing k w with
  | zero =>
    cases k <;> cases w <;> simp [forests]
    · exact .empty
    · intro h; cases h
  | succ n ih =>
    cases k with
    | zero =>
      constructor
      · simp [forests]
      · rintro ⟨hl, hc⟩
        cases hc
        simp at hl
    | succ k =>
      constructor
      · intro hw
        obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hw
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hj
        obtain ⟨hl, hc⟩ := (ih _ _).mp hu
        exact ⟨by simp [hl], .node hc⟩
      · rintro ⟨hl, hc⟩
        cases hc with
        | @node _ j u h =>
          have hu : u.length = n := by simpa using hl
          have hj := slots_le_length h
          apply List.mem_flatMap.mpr
          refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
          exact List.mem_map.mpr ⟨u, (ih _ _).mpr ⟨hu, h⟩, rfl⟩

def joinForests : PlaneForest → PlaneForest → PlaneForest
  | .empty, t => t
  | .node c s, t => .node c (joinForests s t)

def takeRoots : ℕ → PlaneForest → PlaneForest
  | 0, _ => .empty
  | _ + 1, .empty => .empty
  | j + 1, .node c s => .node c (takeRoots j s)

def dropRoots : ℕ → PlaneForest → PlaneForest
  | 0, t => t
  | _ + 1, .empty => .empty
  | j + 1, .node _ s => dropRoots j s

/-- Decode from right to left. At a vertex of arity j the first j trees of the
decoded suffix become its children, while the other trees stay its siblings. -/
def decode : List ℕ → PlaneForest
  | [] => .empty
  | j :: w => .node (takeRoots j (decode w)) (dropRoots j (decode w))

lemma preorder_join (f g : PlaneForest) :
    preorder (joinForests f g) = preorder f ++ preorder g := by
  induction f with
  | empty => simp [joinForests, preorder]
  | node c s _ ih => simp [joinForests, preorder, ih, List.append_assoc]

lemma join_empty (f : PlaneForest) : joinForests f .empty = f := by
  induction f <;> simp [joinForests, *]

lemma split_join (f g : PlaneForest) :
    takeRoots (roots f) (joinForests f g) = f ∧
    dropRoots (roots f) (joinForests f g) = g := by
  induction f with
  | empty => simp [joinForests, roots, takeRoots, dropRoots]
  | node c s _ ih => simp [joinForests, roots, takeRoots, dropRoots, ih]

lemma join_split (j : ℕ) (f : PlaneForest) :
    joinForests (takeRoots j f) (dropRoots j f) = f := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih => cases f <;> simp [takeRoots, dropRoots, joinForests, ih]

lemma roots_split (j : ℕ) (f : PlaneForest) (h : j ≤ roots f) :
    roots (takeRoots j f) = j ∧ roots (dropRoots j f) = roots f - j := by
  induction j generalizing f with
  | zero => simp [takeRoots, dropRoots, roots]
  | succ j ih =>
    cases f with
    | empty => simp [roots] at h
    | node c s =>
      have h' : j ≤ roots s := by simpa [roots] using h
      simp [takeRoots, dropRoots, roots, (ih s h').1, (ih s h').2]

lemma decode_prepend (f : PlaneForest) (w : List ℕ) :
    decode (preorder f ++ w) = joinForests f (decode w) := by
  induction f generalizing w with
  | empty => simp [preorder, joinForests]
  | node c s hc hs =>
    simp only [preorder, List.cons_append, List.append_assoc, decode, hc, hs,
      (split_join _ _).1, (split_join _ _).2, joinForests]

lemma decode_preorder (f : PlaneForest) : decode (preorder f) = f := by
  simpa [decode, join_empty] using decode_prepend f []

lemma decode_valid {k : ℕ} {w : List ℕ} (h : ForestCode k w) :
    roots (decode w) = k ∧ preorder (decode w) = w := by
  induction h with
  | empty => simp [decode, roots, preorder]
  | @node k j w _ ih =>
    obtain ⟨hr, hp⟩ := ih
    obtain ⟨ht, hd⟩ := roots_split j (decode w) (by omega)
    have hc := congrArg preorder (join_split j (decode w))
    rw [preorder_join, hp] at hc
    simp [decode, roots, preorder, ht, hd, hr, hc]

lemma preorder_valid (f : PlaneForest) (k : ℕ) (w : List ℕ) (h : ForestCode k w) :
    ForestCode (roots f + k) (preorder f ++ w) := by
  induction f generalizing k w with
  | empty => simpa [roots, preorder] using h
  | node c s hc hs =>
    have hrest := hc _ _ (hs _ _ h)
    have hnode := ForestCode.node (k := roots s + k) (j := roots c)
      (by simpa only [Nat.add_comm (roots s + k) (roots c)] using hrest)
    simpa [roots, preorder, List.append_assoc, Nat.add_right_comm] using hnode

lemma forest_interpretation (n k : ℕ) (w : List ℕ) :
    w ∈ forests n k ↔ w.length = n ∧
      ∃! f : PlaneForest, roots f = k ∧ preorder f = w := by
  rw [mem_forests, and_congr_right_iff]
  intro _
  constructor
  · intro h
    refine ⟨decode w, decode_valid h, ?_⟩
    rintro f ⟨_, hp⟩
    rw [← hp, decode_preorder]
  · rintro ⟨f, ⟨rfl, rfl⟩, _⟩
    simpa using preorder_valid f 0 [] ForestCode.empty

variable {R : Type*} [CommRing R]

lemma sum_blocks (a : ℕ → R) (n k : ℕ) (js : List ℕ) :
    (((js.flatMap fun j => (forests n (k + j)).map (j :: ·)).map (weight a)).sum) =
      (js.map fun j => a j * forestWeight a n (k + j)).sum := by
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih, List.map_map]
    congr 1
    simpa [weight, forestWeight, Function.comp_def] using
      (List.sum_map_mul_left (forests n (k + j)) (weight a) (a j))

lemma range_total (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]

lemma forest_step (a : ℕ → R) (n k : ℕ) :
    forestWeight a (n + 1) (k + 1) =
      ∑ j ∈ Finset.range (n + 1), a j * forestWeight a n (k + j) := by
  change (((List.range (n + 1)).flatMap fun j =>
    (forests n (k + j)).map (j :: ·)).map (weight a)).sum = _
  rw [sum_blocks, range_total]

lemma substitution_coeff (U V : PowerSeries R) (hU : constantCoeff U = 0)
    (hfactor : ∃ Q, U = X * Q) (n k : ℕ) :
    coeff n (V.subst U * U ^ k) =
      ∑ j ∈ Finset.range (n + 1), coeff j V * coeff n (U ^ (k + j)) := by
  classical
  have hs : HasSubst U := .of_constantCoeff_zero hU
  have hrewrite : (V * X ^ k).subst U = V.subst U * U ^ k := by
    rw [subst_mul hs, subst_pow hs, subst_X hs]
  rw [← hrewrite, coeff_subst' hs]
  simp only [smul_eq_mul]
  let f : ℕ → R := fun i => coeff i (V * X ^ k) * coeff n (U ^ i)
  change (∑ᶠ i, f i) = _
  have hsupp : Function.support f ⊆ (Finset.range (k + (n + 1)) : Set ℕ) := by
    intro i hi
    by_contra h
    have hlt : n < i := by
      simp only [Finset.coe_range, Set.mem_Iio, not_lt] at h
      omega
    obtain ⟨Q, hQ⟩ := hfactor
    have hz : coeff n (U ^ i) = 0 := by
      rw [hQ, mul_pow, coeff_X_pow_mul', if_neg (by omega)]
    exact hi (by simp [f, hz])
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_range_add]
  have hpre : ∑ i ∈ Finset.range k, f i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [f, coeff_mul_X_pow', Nat.not_le.mpr (Finset.mem_range.mp hi)]
  rw [hpre, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  simp [f, coeff_mul_X_pow']

lemma forest_coeff (A U : PowerSeries R) (hU : constantCoeff U = 0)
    (h : U = X * A.subst U) (n k : ℕ) :
    coeff n (U ^ k) = forestWeight (fun j => coeff j A) n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [forestWeight, forests, weight]
    | succ k => simp [forestWeight, forests, hU]
  | succ n ih =>
    cases k with
    | zero => simp [forestWeight, forests, coeff_one]
    | succ k =>
      have he : U ^ (k + 1) = X * (A.subst U * U ^ k) := by
        calc
          U ^ (k + 1) = U * U ^ k := pow_succ' _ _
          _ = (X * A.subst U) * U ^ k := congrArg (· * U ^ k) h
          _ = _ := mul_assoc _ _ _
      rw [he, coeff_succ_X_mul, substitution_coeff U A hU ⟨_, h⟩, forest_step]
      simp only [ih]

lemma inverse_coefficients (A B : PowerSeries R) (h : LaurentInverse A B) :
    constantCoeff A * constantCoeff B = 1 ∧
    ∀ n, constantCoeff A * coeff (n + 1) B =
      -inverseTreeWeight (fun j => coeff j A) n := by
  obtain ⟨U, h0, hBU, hBA⟩ := h
  have hs : HasSubst U := .of_constantCoeff_zero h0
  have hU : U = X * A.subst U := by
    calc
      U = (B * A.subst U) * U := by rw [hBA, one_mul]
      _ = (B * U) * A.subst U := by ac_rfl
      _ = _ := by rw [hBU]
  let V := mk fun i => coeff (i + 1) A
  have ha : A = X * V + C (constantCoeff A) := eq_X_mul_shift_add_const A
  have hsub : A.subst U = U * V.subst U + C (constantCoeff A) := by
    nth_rw 1 [ha]
    rw [subst_add hs, subst_mul hs, subst_X hs, subst_C]
    rfl
  have hseries : C (constantCoeff A) * B + X * V.subst U = 1 := by
    calc
      C (constantCoeff A) * B + X * V.subst U
          = B * (U * V.subst U + C (constantCoeff A)) := by
            rw [mul_add, ← mul_assoc, hBU, mul_comm B (C _), add_comm]
      _ = 1 := by rw [← hsub, hBA]
  constructor
  · simpa using congrArg constantCoeff hseries
  · intro n
    have he := congrArg (coeff (n + 1)) hseries
    simp only [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_one, Nat.succ_ne_zero,
      if_false] at he
    have hv := substitution_coeff U V h0 ⟨_, hU⟩ n 0
    simp only [pow_zero, mul_one, zero_add, V, coeff_mk] at hv
    rw [hv] at he
    simp only [forest_coeff A U h0 hU] at he
    exact eq_neg_of_add_eq_zero_left he

end OMA.MO479147Proof

theorem OMA.solution : type_of% @OMA.S_mo_479147.main := by
  exact ⟨fun n k => ⟨OMA.MO479147Proof.forests_nodup n k,
    OMA.MO479147Proof.forest_interpretation n k⟩, fun _ _ A B h =>
      OMA.MO479147Proof.inverse_coefficients A B h⟩
