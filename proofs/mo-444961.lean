import OMAStatements.S_mo_444961
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.OfFn

/-
The crux is the fresh extension property.
∀ (A B : List Nat) (N : Nat), (∀ a ∈ A, a ∉ B) →
  ∃ x : Nat, (∀ y ∈ N :: (A ++ B), y < x) ∧
    (∀ a ∈ A, radoEdge x a) ∧ (∀ b ∈ B, ¬ radoEdge x b).
-/

open OMA.S_mo_444961

private theorem edge_symm (u v : Nat) : radoEdge u v ↔ radoEdge v u := by
  unfold radoEdge
  exact or_comm

private theorem edge_of_lt {u v : Nat} (h : u < v) :
    radoEdge u v ↔ Nat.testBit v u = true := by
  simp [radoEdge, h, Nat.not_lt_of_ge (Nat.le_of_lt h)]

private def bitMask : List Nat → Nat
  | [] => 0
  | a :: A => 2 ^ a ||| bitMask A

private theorem testBit_bitMask (A : List Nat) (i : Nat) :
    Nat.testBit (bitMask A) i = true ↔ i ∈ A := by
  induction A with
  | nil => simp [bitMask]
  | cons a A ih =>
      simp only [bitMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
        decide_eq_true_eq, ih, List.mem_cons]
      exact or_congr eq_comm Iff.rfl

private theorem fresh_extension (A B : List Nat) (N : Nat)
    (hdisj : ∀ a ∈ A, a ∉ B) :
    ∃ x : Nat, (∀ y ∈ N :: (A ++ B), y < x) ∧ (∀ a ∈ A, radoEdge x a) ∧
      (∀ b ∈ B, ¬ radoEdge x b) := by
  let L := N :: (A ++ B)
  let k := L.max (by simp [L]) + 1
  have hlt (a : Nat) (ha : a ∈ L) : a < k :=
    Nat.lt_succ_of_le (List.le_max_of_mem ha)
  let x := bitMask (k :: A)
  have hpow : 2 ^ k ≤ x := by
    apply Nat.le_of_testBit
    intro i hi
    have hki : k = i := by simpa [Nat.testBit_two_pow] using hi
    exact (testBit_bitMask _ _).2 (List.mem_cons.mpr (Or.inl hki.symm))
  have hkx : k < x := Nat.lt_of_lt_of_le Nat.lt_two_pow_self hpow
  have hbit (a : Nat) (ha : a ∈ L) : radoEdge x a ↔ a ∈ A := by
    rw [edge_symm x a, edge_of_lt (Nat.lt_trans (hlt a ha) hkx)]
    simpa [x, Nat.ne_of_lt (hlt a ha)] using testBit_bitMask (k :: A) a
  refine ⟨x, fun y hy => Nat.lt_trans (hlt y hy) hkx, ?_, ?_⟩
  · intro a ha
    exact (hbit a (by simp [L, ha])).2 ha
  · intro b hb he
    exact hdisj b ((hbit b (by simp [L, hb])).1 he) hb

private theorem shatters (n : Nat) :
    ∃ a : Fin n → Nat, ∀ S : Fin n → Bool, ∃ b : Nat,
      ∀ i : Fin n, radoEdge (a i) b ↔ S i = true := by
  refine ⟨Fin.val, ?_⟩
  intro S
  let indices := List.ofFn (fun i : Fin n => i)
  let A := (indices.filter S).map Fin.val
  let B := (indices.filter (fun i => !S i)).map Fin.val
  have memA (i : Fin n) : i.val ∈ A ↔ S i = true := by
    simp [A, indices, List.mem_map, List.mem_ofFn, Fin.val_inj]
  have memB (i : Fin n) : i.val ∈ B ↔ S i = false := by
    simp [B, indices, List.mem_map, List.mem_ofFn, Fin.val_inj]
  have hdisj : ∀ a ∈ A, a ∉ B := by
    intro a ha hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    have htrue := (memA i).1 ha
    have hfalse := (memB i).1 hb
    simp [htrue] at hfalse
  obtain ⟨b, _, hA, hB⟩ := fresh_extension A B 0 hdisj
  refine ⟨b, fun i => (edge_symm i.val b).trans ?_⟩
  constructor
  · intro he
    cases hS : S i with
    | false => exact (hB i.val ((memB i).2 hS) he).elim
    | true => rfl
  · intro hi
    exact hA i.val ((memA i).2 hi)

private theorem coords_disjoint (seq : Nat → Nat × Nat) (hs : IsPairIndiscernible seq)
    (h0 : (seq 0).1 ≠ (seq 0).2) (i j : Nat) : (seq i).1 ≠ (seq j).2 := by
  have hne (k : Nat) : (seq k).1 ≠ (seq k).2 := fun h => h0 ((hs.2 k 0).1 h)
  intro heq
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hcross (a b : Nat) (hab : a < b) : (seq a).1 = (seq b).2 :=
      ((hs.1 i j a b hij hab).2.2.1).1 heq
    apply hne 1
    calc
      (seq 1).1 = (seq 2).2 := hcross 1 2 (by decide)
      _ = (seq 0).1 := (hcross 0 2 (by decide)).symm
      _ = (seq 1).2 := hcross 0 1 (by decide)
  · exact hne i heq
  · have hcross (a b : Nat) (hab : a < b) : (seq a).2 = (seq b).1 :=
      ((hs.1 j i a b hji hab).2.2.2).1 heq.symm
    apply hne 1
    calc
      (seq 1).1 = (seq 0).2 := (hcross 0 1 (by decide)).symm
      _ = (seq 2).1 := hcross 0 2 (by decide)
      _ = (seq 1).2 := (hcross 1 2 (by decide)).symm

private theorem pair_consistent (seq : Nat → Nat × Nat) (hs : IsPairIndiscernible seq)
    (h0 : (seq 0).1 ≠ (seq 0).2) (I : List Nat) :
    ∃ x : Nat, ∀ i ∈ I, radoFormula x (seq i) := by
  let A := I.map (fun i => (seq i).1)
  let B := I.map (fun i => (seq i).2)
  have hdisj : ∀ a ∈ A, a ∉ B := by
    intro a ha hb
    obtain ⟨i, _, hi⟩ := List.mem_map.mp ha
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hb
    exact coords_disjoint seq hs h0 i j (hi.trans hj.symm)
  obtain ⟨x, _, hA, hB⟩ := fresh_extension A B 0 hdisj
  exact ⟨x, fun i hi => ⟨hA _ (List.mem_map.mpr ⟨i, hi, rfl⟩),
    hB _ (List.mem_map.mpr ⟨i, hi, rfl⟩)⟩⟩

private theorem eval_swap {M : List Nat} {a b : Nat}
    (ha : ∀ m ∈ M, a ≠ m) (hb : ∀ m ∈ M, b ≠ m)
    (hmatch : ∀ m ∈ M, radoEdge a m ↔ radoEdge b m)
    (θ : GraphFormula2) (hθ : paramsIn M θ) :
    evalFormula2 θ (a, b) ↔ evalFormula2 θ (b, a) := by
  induction θ with
  | varEq => exact eq_comm
  | varEdge => exact edge_symm _ _
  | eqParam1 m => exact iff_of_false (ha m hθ) (hb m hθ)
  | eqParam2 m => exact iff_of_false (hb m hθ) (ha m hθ)
  | edgeParam1 m => exact hmatch m hθ
  | edgeParam2 m => exact (hmatch m hθ).symm
  | not φ ih => exact not_congr (ih hθ)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ hθ.1) (ihψ hθ.2)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ hθ.1) (ihψ hθ.2)

private theorem swapped_witnesses (M : List Nat) :
    ∃ d : Nat × Nat, d.1 ≠ d.2 ∧
      ∀ θ : GraphFormula2, paramsIn M θ → evalFormula2 θ d →
        ∃ d₁ d₂ : Nat × Nat, evalFormula2 θ d₁ ∧ evalFormula2 θ d₂ ∧
          ∀ x : Nat, ¬ (radoFormula x d₁ ∧ radoFormula x d₂) := by
  obtain ⟨a, hlargeA, _, hnoA⟩ := fresh_extension [] M 0 (by simp)
  obtain ⟨b, hlargeB, _, hnoB⟩ := fresh_extension [] M a (by simp)
  have hab : a < b := hlargeB a (by simp)
  have ha (m : Nat) (hm : m ∈ M) : a ≠ m :=
    (Nat.ne_of_lt (hlargeA m (by simp [hm]))).symm
  have hb (m : Nat) (hm : m ∈ M) : b ≠ m :=
    (Nat.ne_of_lt (hlargeB m (by simp [hm]))).symm
  have hmatch (m : Nat) (hm : m ∈ M) : radoEdge a m ↔ radoEdge b m :=
    iff_of_false (hnoA m hm) (hnoB m hm)
  refine ⟨(a, b), Nat.ne_of_lt hab, ?_⟩
  intro θ hθ ht
  refine ⟨(a, b), (b, a), ht, (eval_swap ha hb hmatch θ hθ).1 ht, ?_⟩
  exact fun x h => h.1.2 h.2.1

theorem OMA.solution : type_of% @OMA.S_mo_444961.main := by
  refine ⟨edge_symm, ?_, ?_, shatters, pair_consistent, swapped_witnesses⟩
  · intro u
    simp [radoEdge]
  · intro A B hdisj
    obtain ⟨x, _, hA, hB⟩ := fresh_extension A B 0 hdisj
    exact ⟨x, hA, hB⟩
