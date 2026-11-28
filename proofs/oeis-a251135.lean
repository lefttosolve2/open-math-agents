import OMAStatements.S_oeis_a251135
import Mathlib

namespace OMA.S_oeis_a251135

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def BB : ℕ := 81

section fastvec
/-! Fast transfer-vector kit.  States are `Fin N`; the (sparse) transition relation is given by an explicit
adjacency list `adj : List (List ℕ)`; vectors are `List ℕ`; one step is a fold over the lists.  Only Nat.add
on literals is evaluated by the kernel. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def Chain {S : Type} (R : S → S → Prop) (n : ℕ) :=
  {y : Fin (n + 1) → S // ∀ i : Fin n, R (y i.castSucc) (y i.succ)}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def chainEquiv {S S' : Type} {R : S → S → Prop} {R' : S' → S' → Prop} (e : S ≃ S')
    (h : ∀ a b, R a b ↔ R' (e a) (e b)) (n : ℕ) : Chain R n ≃ Chain R' n where
  toFun y := ⟨fun i => e (y.1 i), fun i => (h _ _).1 (y.2 i)⟩
  invFun y := ⟨fun i => e.symm (y.1 i), fun i => (h _ _).2 (by simpa using y.2 i)⟩
  left_inv y := by apply Subtype.ext; funext i; simp
  right_inv y := by apply Subtype.ext; funext i; simp

section generic
variable {S : Type} [Fintype S] [DecidableEq S] (R : S → S → Prop) [DecidableRel R]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
instance (n : ℕ) : Fintype (Chain R n) := by unfold Chain; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def V : ℕ → S → ℕ
  | 0, _ => 1
  | n + 1, s => ∑ t, if R s t then V n t else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cardStart (n : ℕ) (s : S) :
    Fintype.card {y : Chain R n // y.1 0 = s} = V R n s := by
  induction n generalizing s with
  | zero =>
    simp only [V]
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨⟨fun _ => s, fun i => i.elim0⟩, rfl⟩, ?_⟩
    rintro ⟨⟨y, hy⟩, h0⟩
    apply Subtype.ext; apply Subtype.ext
    funext j
    have : j = 0 := Fin.ext (by have := j.2; omega)
    subst this; exact h0
  | succ n ih =>
    have e : {y : Chain R (n + 1) // y.1 0 = s} ≃
        Σ t : S, {z : Chain R n // z.1 0 = t ∧ R s t} :=
      { toFun := fun y => ⟨y.1.1 1, ⟨⟨fun j => y.1.1 j.succ, fun i => y.1.2 i.succ⟩, rfl, by
          have h := y.1.2 0
          have h0 : y.1.1 (Fin.castSucc 0) = s := y.2
          rw [h0] at h
          exact h⟩⟩
        invFun := fun p => ⟨⟨Fin.cons s p.2.1.1, by
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · have h2 := p.2.2.2
            rw [← p.2.2.1] at h2
            simpa using h2
          · simpa using p.2.1.2 j⟩, rfl⟩
        left_inv := by
          rintro ⟨⟨y, hy⟩, h0⟩
          apply Subtype.ext; apply Subtype.ext
          funext j
          refine Fin.cases ?_ (fun k => ?_) j
          · simpa using h0.symm
          · simp
        right_inv := by
          rintro ⟨t, ⟨⟨z, hz⟩, h1, h2⟩⟩
          simp only [Fin.cons_succ]
          have : (Fin.cons s z : Fin (n + 2) → S) 1 = t := by
            have : (1 : Fin (n + 2)) = Fin.succ 0 := rfl
            rw [this, Fin.cons_succ]; exact h1
          subst this
          rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp only [V]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : R s t
    · simp only [h, if_true, and_true]
      exact ih t
    · simp only [h, if_false, and_false]
      simp [Fintype.card_eq_zero_iff]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cardChain (n : ℕ) : Fintype.card (Chain R n) = ∑ s, V R n s := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (fun y : Chain R n => y.1 0)), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro s _
  exact cardStart R n s

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rec_gen (m : ℕ) (c : ℕ → ℤ)
    (h0 : ∀ s, ∑ j ∈ Finset.range (m + 1), c j * (V R j s : ℤ) = 0) :
    ∀ n s, ∑ j ∈ Finset.range (m + 1), c j * (V R (n + j) s : ℤ) = 0 := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    intro s
    have : ∀ j, (V R (n + 1 + j) s : ℤ) = ∑ t, if R s t then (V R (n + j) t : ℤ) else 0 := by
      intro j
      rw [show n + 1 + j = (n + j) + 1 by omega]
      simp [V]
    simp only [this, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro t _
    by_cases h : R s t
    · have := ih t
      simp only [h, if_true]
      simpa [← Finset.mul_sum] using this
    · simp [h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rec_total (m : ℕ) (c : ℕ → ℤ)
    (h0 : ∀ s, ∑ j ∈ Finset.range (m + 1), c j * (V R j s : ℤ) = 0) (n : ℕ) :
    ∑ j ∈ Finset.range (m + 1), c j * (∑ s, (V R (n + j) s : ℤ)) = 0 := by
  have h := Finset.sum_eq_zero (s := (Finset.univ : Finset S)) (fun s _ => rec_gen R m c h0 n s)
  rw [Finset.sum_comm] at h
  simpa [Finset.mul_sum] using h
end generic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- one transfer step: new[s] = sum of old[t] over the neighbours t of s -/
def stepL (adj : List (List ℕ)) (v : List ℕ) : List ℕ :=
  adj.map fun l => (l.map fun t => v.getD t 0).sum

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def iterL (adj : List (List ℕ)) (N : ℕ) : ℕ → List ℕ
  | 0 => List.replicate N 1
  | n + 1 => stepL adj (iterL adj N n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem length_iterL (adj : List (List ℕ)) (N : ℕ) (hlen : adj.length = N) (n : ℕ) :
    (iterL adj N n).length = N := by
  cases n <;> simp [iterL, stepL, hlen]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem V_eq_iterL (N : ℕ) (R : Fin N → Fin N → Prop) [DecidableRel R] (adj : List (List ℕ))
    (hlen : adj.length = N) (hnd : ∀ s : Fin N, (adj.getD s []).Nodup)
    (hmem : ∀ s t : Fin N, R s t ↔ t.val ∈ adj.getD s [])
    (hlt : ∀ s : Fin N, ∀ t ∈ adj.getD s [], t < N) :
    ∀ n (s : Fin N), V R n s = (iterL adj N n).getD s 0 := by
  intro n
  induction n with
  | zero => intro s; simp [V, iterL, List.getD_eq_getElem?_getD]
  | succ n ih =>
    intro s
    have hs : (s : ℕ) < adj.length := by rw [hlen]; exact s.2
    have e1 : (iterL adj N (n + 1)).getD s 0 =
        ((adj.getD s []).map fun t => (iterL adj N n).getD t 0).sum := by
      simp [iterL, stepL, List.getD_eq_getElem?_getD, List.getElem?_map, hs,
        List.getElem?_eq_getElem hs]
    rw [e1, ← List.sum_toFinset _ (hnd s)]
    simp only [V]
    have : ∀ t : Fin N, (if R s t then V R n t else 0) =
        if t.val ∈ (adj.getD s []).toFinset then (iterL adj N n).getD t 0 else 0 := by
      intro t
      by_cases h : R s t
      · have := (hmem s t).1 h
        rw [if_pos h, if_pos (List.mem_toFinset.2 this), ih t]
      · rw [if_neg h, if_neg (by rw [List.mem_toFinset]; exact mt (hmem s t).2 h)]
    simp only [this]
    set F := (adj.getD s []).toFinset with hF
    set g : ℕ → ℕ := fun x => (iterL adj N n).getD x 0 with hg
    rw [show (∑ t : Fin N, if t.val ∈ F then (iterL adj N n).getD t 0 else 0) =
        ∑ t : Fin N, (fun x : ℕ => if x ∈ F then g x else 0) t.val from rfl,
      Fin.sum_univ_eq_sum_range (fun x : ℕ => if x ∈ F then g x else 0) N,
      Finset.sum_ite_mem, Finset.inter_eq_right.2]
    intro t ht
    exact Finset.mem_range.2 (hlt s t (List.mem_toFinset.1 ht))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sum_getD (l : List ℕ) (N : ℕ) (h : l.length = N) : ∑ s : Fin N, l.getD s 0 = l.sum := by
  subst h
  rw [← Fin.sum_univ_getElem l]
  apply Finset.sum_congr rfl
  intro i _
  simp [List.getD_eq_getElem?_getD]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem testBit_foldl_land (l : List ℕ) : ∀ (init t : ℕ),
    (l.foldl (· &&& ·) init).testBit t = true ↔ (init.testBit t = true ∧ ∀ x ∈ l, x.testBit t = true) := by
  induction l with
  | nil => intro init t; simp
  | cons x l ih =>
    intro init t
    simp only [List.foldl_cons, ih, Nat.testBit_and, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    tauto

/-- the adjacency lists `adj` describe the relation `R` on `Fin N` (sorted/duplicate-free not needed, only nodup) -/
structure AdjOK (N : ℕ) (R : Fin N → Fin N → Prop) (adj : List (List ℕ)) : Prop where
  len : adj.length = N
  nodup : ∀ s : Fin N, (adj.getD s []).Nodup
  mem : ∀ s t : Fin N, R s t ↔ t.val ∈ adj.getD s []
  lt : ∀ s : Fin N, ∀ t ∈ adj.getD s [], t < N

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem testBit_foldl_lor (l : List ℕ) : ∀ (init t : ℕ),
    (l.foldl (fun a x => a ||| 2 ^ x) init).testBit t = true ↔ (init.testBit t = true ∨ t ∈ l) := by
  induction l with
  | nil => intro init t; simp
  | cons x l ih =>
    intro init t
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h.symm)
      · exact Or.inr h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- build `AdjOK` from a bitmask description of the relation and an explicit literal adjacency list -/
theorem adjOK_of_mask (N : ℕ) (R : Fin N → Fin N → Prop) (mask : ℕ → ℕ) (adj : List (List ℕ))
    (hR : ∀ s t : Fin N, R s t ↔ (mask s).testBit t = true)
    (hlen : adj.length = N)
    (hadj : ∀ s < N, (adj.getD s []).foldl (fun a x => a ||| 2 ^ x) 0 = mask s)
    (hnd : ∀ s < N, (adj.getD s []).Nodup)
    (hlt : ∀ s < N, ∀ t ∈ adj.getD s [], t < N) : AdjOK N R adj where
  len := hlen
  nodup := fun s => hnd s s.2
  mem := fun s t => by
    rw [hR, ← hadj s s.2, testBit_foldl_lor]
    simp
  lt := fun s => hlt s s.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem V_eq_iterL' (N : ℕ) (R : Fin N → Fin N → Prop) [DecidableRel R] (adj : List (List ℕ))
    (H : AdjOK N R adj) (n : ℕ) (s : Fin N) :
    V R n s = (iterL adj N n).getD s 0 :=
  V_eq_iterL N R adj H.len H.nodup H.mem H.lt n s

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sum_V_eq (N : ℕ) (R : Fin N → Fin N → Prop) [DecidableRel R] (adj : List (List ℕ))
    (H : AdjOK N R adj) (n : ℕ) :
    ∑ s, V R n s = (iterL adj N n).sum := by
  simp only [V_eq_iterL' N R adj H n]
  exact sum_getD _ N (length_iterL _ N H.len n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- linear combination of the vectors `f j` (j in L) with natural coefficients `c j`, as a list fold -/
def comb (N : ℕ) (c : ℕ → ℕ) (f : ℕ → List ℕ) (L : List ℕ) : List ℕ :=
  L.foldl (fun acc j => List.zipWith (· + ·) acc ((f j).map (c j * ·))) (List.replicate N 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem foldl_comb_getD (N : ℕ) (c : ℕ → ℕ) (f : ℕ → List ℕ) (hf : ∀ j, (f j).length = N) (L : List ℕ) :
    ∀ (acc : List ℕ), acc.length = N → ∀ s < N,
      (L.foldl (fun acc j => List.zipWith (· + ·) acc ((f j).map (c j * ·))) acc).getD s 0 =
        acc.getD s 0 + (L.map fun j => c j * (f j).getD s 0).sum := by
  induction L with
  | nil => intro acc _ s _; simp
  | cons j L ih =>
    intro acc hacc s hs
    have hl : (List.zipWith (· + ·) acc ((f j).map (c j * ·))).length = N := by simp [hacc, hf]
    rw [List.foldl_cons, ih _ hl s hs]
    have h1 : s < acc.length := by omega
    have h2 : s < (f j).length := by rw [hf]; exact hs
    simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_map, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2]
    ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem comb_getD (N : ℕ) (c : ℕ → ℕ) (f : ℕ → List ℕ) (hf : ∀ j, (f j).length = N) (L : List ℕ)
    (s : ℕ) (hs : s < N) :
    (comb N c f L).getD s 0 = (L.map fun j => c j * (f j).getD s 0).sum := by
  unfold comb
  rw [foldl_comb_getD N c f hf L _ (by simp) s hs]
  simp [List.getD_eq_getElem?_getD, hs]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sum_range_eq_list (K : ℕ) (g : ℕ → ℕ) :
    ∑ j ∈ Finset.range K, g j = ((List.range K).map g).sum := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- componentwise recurrence from a kernel-checked equality of two Nat vectors (positive/negative parts) -/
theorem h0_of_chk (N : ℕ) (R : Fin N → Fin N → Prop) [DecidableRel R] (adj : List (List ℕ))
    (H : AdjOK N R adj) (K : ℕ) (cp cn : ℕ → ℕ)
    (chk : comb N cp (iterL adj N) (List.range (K + 1)) = comb N cn (iterL adj N) (List.range (K + 1)))
    (s : Fin N) :
    ∑ j ∈ Finset.range (K + 1), ((cp j : ℤ) - cn j) * (V R j s : ℤ) = 0 := by
  have hf : ∀ j, (iterL adj N j).length = N := length_iterL adj N H.len
  have h := congrArg (fun l => l.getD s 0) chk
  simp only [comb_getD N _ _ hf _ s s.2] at h
  simp only [V_eq_iterL' N R adj H, sub_mul, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  have h' : ∑ j ∈ Finset.range (K + 1), cp j * (iterL adj N j).getD s 0 =
      ∑ j ∈ Finset.range (K + 1), cn j * (iterL adj N j).getD s 0 := by
    rw [sum_range_eq_list, sum_range_eq_list]; exact h
  exact_mod_cast h'
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-! Packed vectors: a vector of N naturals below 2^128 is one big Nat (digit t = bits 128t..128t+127), so a lookup is
two GMP operations instead of a linear list walk. -/
def dg (v t : ℕ) : ℕ := (v >>> (128 * t)) % 2 ^ 128

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pack : List ℕ → ℕ
  | [] => 0
  | x :: l => x + 2 ^ 128 * pack l

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem dg_pack (l : List ℕ) (h : ∀ x ∈ l, x < 2 ^ 128) : ∀ t, dg (pack l) t = l.getD t 0 := by
  induction l with
  | nil => intro t; simp [dg, pack]
  | cons x l ih =>
    intro t
    have hx : x < 2 ^ 128 := h x (by simp)
    have hl : ∀ y ∈ l, y < 2 ^ 128 := fun y hy => h y (by simp [hy])
    have hd : (x + 2 ^ 128 * pack l) / 2 ^ 128 = pack l := by
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add]
    cases t with
    | zero =>
      simp only [dg, pack, Nat.mul_zero, Nat.shiftRight_zero, Nat.add_mul_mod_self_left]
      rw [Nat.mod_eq_of_lt hx]; simp
    | succ t =>
      have : dg (pack (x :: l)) (t + 1) = dg (pack l) t := by
        simp only [dg, pack, show 128 * (t + 1) = 128 + 128 * t by ring, Nat.shiftRight_add]
        rw [show (x + 2 ^ 128 * pack l) >>> 128 = pack l by rw [Nat.shiftRight_eq_div_pow]; exact hd]
      rw [this, ih hl t]; simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def stepP (adj : List (List ℕ)) (v : ℕ) : ℕ := pack (adj.map fun l => (l.map fun t => dg v t).sum)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def iterP (adj : List (List ℕ)) (N : ℕ) : ℕ → ℕ
  | 0 => pack (List.replicate N 1)
  | n + 1 => stepP adj (iterP adj N n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def unpackN (N v : ℕ) : List ℕ := (List.range N).map (dg v)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem iterL_bound (adj : List (List ℕ)) (N Δ : ℕ) (hΔ : ∀ l ∈ adj, l.length ≤ Δ) (h1 : 1 ≤ Δ) :
    ∀ n, ∀ x ∈ iterL adj N n, x ≤ Δ ^ n := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have := List.eq_of_mem_replicate (show x ∈ List.replicate N 1 from hx)
    rw [this]; simp
  | succ n ih =>
    intro x hx
    simp only [iterL, stepL, List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    have hv : ∀ t, (iterL adj N n).getD t 0 ≤ Δ ^ n := by
      intro t
      by_cases ht : t < (iterL adj N n).length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
        exact ih _ (List.getElem_mem ht)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
    calc (l.map fun t => (iterL adj N n).getD t 0).sum
        ≤ (l.map fun t => (iterL adj N n).getD t 0).length • Δ ^ n :=
          List.sum_le_card_nsmul _ _ (by intro y hy; obtain ⟨t, _, rfl⟩ := List.mem_map.1 hy; exact hv t)
      _ ≤ Δ * Δ ^ n := by
          simp only [List.length_map, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (hΔ l hl)
      _ = Δ ^ (n + 1) := by ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem iterP_eq (adj : List (List ℕ)) (N Δ : ℕ) (hΔ : ∀ l ∈ adj, l.length ≤ Δ) (h1 : 1 ≤ Δ) (K : ℕ)
    (hK : Δ ^ K < 2 ^ 128) : ∀ n ≤ K, iterP adj N n = pack (iterL adj N n) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have hb : ∀ x ∈ iterL adj N n, x < 2 ^ 128 := fun x hx =>
      lt_of_le_of_lt ((iterL_bound adj N Δ hΔ h1 n x hx).trans (Nat.pow_le_pow_right h1 (by omega))) hK
    simp only [iterP, stepP, iterL, stepL, ih (by omega)]
    congr 1
    apply List.map_congr_left
    intro l _
    congr 1
    apply List.map_congr_left
    intro t _
    exact dg_pack _ hb t

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem unpack_iterP (adj : List (List ℕ)) (N Δ : ℕ) (hlen : adj.length = N) (hΔ : ∀ l ∈ adj, l.length ≤ Δ)
    (h1 : 1 ≤ Δ) (K : ℕ) (hK : Δ ^ K < 2 ^ 128) (n : ℕ) (hn : n ≤ K) :
    unpackN N (iterP adj N n) = iterL adj N n := by
  have hb : ∀ x ∈ iterL adj N n, x < 2 ^ 128 := fun x hx =>
    lt_of_le_of_lt ((iterL_bound adj N Δ hΔ h1 n x hx).trans (Nat.pow_le_pow_right h1 hn)) hK
  apply List.ext_getElem
  · simp [unpackN, length_iterL adj N hlen n]
  · intro i h1' h2'
    simp only [unpackN, List.getElem_map, List.getElem_range]
    rw [iterP_eq adj N Δ hΔ h1 K hK n hn, dg_pack _ hb, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2']
    simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- same as `h0_of_chk`, with the vectors computed in packed form (fast kernel evaluation) -/
theorem h0_of_chkP (N : ℕ) (R : Fin N → Fin N → Prop) [DecidableRel R] (adj : List (List ℕ))
    (H : AdjOK N R adj) (Δ : ℕ) (hΔ : ∀ l ∈ adj, l.length ≤ Δ) (h1 : 1 ≤ Δ) (Kb : ℕ) (hKb : Δ ^ Kb < 2 ^ 128)
    (K : ℕ) (hle : K ≤ Kb) (cp cn : ℕ → ℕ)
    (chk : comb N cp (fun j => unpackN N (iterP adj N j)) (List.range (K + 1)) =
      comb N cn (fun j => unpackN N (iterP adj N j)) (List.range (K + 1)))
    (s : Fin N) :
    ∑ j ∈ Finset.range (K + 1), ((cp j : ℤ) - cn j) * (V R j s : ℤ) = 0 := by
  have hf : ∀ j, (unpackN N (iterP adj N j)).length = N := by intro j; simp [unpackN]
  have h := congrArg (fun l => l.getD s 0) chk
  simp only [comb_getD N _ _ hf _ s s.2] at h
  have e : ∀ c : ℕ → ℕ, ((List.range (K + 1)).map fun j => c j * (unpackN N (iterP adj N j)).getD s 0).sum =
      ((List.range (K + 1)).map fun j => c j * (iterL adj N j).getD s 0).sum := by
    intro c
    congr 1
    apply List.map_congr_left
    intro j hj
    rw [unpack_iterP adj N Δ H.len hΔ h1 Kb hKb j (by simp at hj; omega)]
  rw [e, e] at h
  simp only [V_eq_iterL' N R adj H, sub_mul, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  have h' : ∑ j ∈ Finset.range (K + 1), cp j * (iterL adj N j).getD s 0 =
      ∑ j ∈ Finset.range (K + 1), cn j * (iterL adj N j).getD s 0 := by
    rw [sum_range_eq_list, sum_range_eq_list]; exact h
  exact_mod_cast h'
end fastvec

open PowerSeries in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem gf_gen (b : ℕ → ℚ) (m q : ℕ) (d p : ℕ → ℚ) (D N : PowerSeries ℚ)
    (hD : D = ∑ j ∈ Finset.range (m + 1), C (d j) * X ^ j)
    (hN : N = ∑ j ∈ Finset.range (q + 1), C (p j) * X ^ j) (hD0 : d 0 ≠ 0) (hp : ∀ n, q < n → p n = 0)
    (hb : ∀ n, ∑ j ∈ Finset.range (m + 1), d j * (if j ≤ n then b (n - j) else 0) =
      if n ≤ q then p n else 0) :
    mk b = N * D⁻¹ := by
  have hc : constantCoeff D ≠ 0 := by
    rw [hD]
    simp only [map_sum, map_mul, map_pow, constantCoeff_C, constantCoeff_X]
    rw [Finset.sum_eq_single 0]
    · simpa using hD0
    · intro j _ hj; simp [hj]
    · intro h; exfalso; exact h (by simp)
  rw [eq_mul_inv_iff_mul_eq hc, hD, hN]
  ext n
  simp only [Finset.mul_sum, map_sum]
  have : ∀ j ∈ Finset.range (m + 1), coeff n (mk b * (C (d j) * X ^ j)) =
      d j * (if j ≤ n then b (n - j) else 0) := by
    intro j _
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
    simp
  rw [Finset.sum_congr rfl this, hb n]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single n]
  · by_cases h : n ≤ q
    · simp [h]
    · simp [h, hp n (by omega)]
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; simp at h; simp [hp n (by omega)]

section fastvec2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def incB : ℕ → List ℕ → Bool
  | _, [] => true
  | p, x :: r => decide (p ≤ x) && incB (x + 1) r

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem incB_ge : ∀ (l : List ℕ) (p : ℕ), incB p l = true → ∀ y ∈ l, p ≤ y
  | [], p, _, y, hy => by simp at hy
  | x :: r, p, h, y, hy => by
    simp only [incB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1
    · have := incB_ge r (x + 1) h.2 y hy
      omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem incB_nodup : ∀ (l : List ℕ) (p : ℕ), incB p l = true → l.Nodup
  | [], p, _ => List.nodup_nil
  | x :: r, p, h => by
    simp only [incB, Bool.and_eq_true, decide_eq_true_eq] at h
    refine List.nodup_cons.2 ⟨?_, incB_nodup r _ h.2⟩
    intro hx
    have := incB_ge r (x + 1) h.2 x hx
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def chkA (N : ℕ) (mask : ℕ → ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | s, l :: r => (l.foldl (fun a x => a ||| 2 ^ x) 0 == mask s) && incB 0 l &&
      l.all (fun x => decide (x < N)) && chkA N mask (s + 1) r

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chkA_sound (N : ℕ) (mask : ℕ → ℕ) : ∀ (adj : List (List ℕ)) (s0 : ℕ), chkA N mask s0 adj = true →
    ∀ i < adj.length, (adj.getD i []).foldl (fun a x => a ||| 2 ^ x) 0 = mask (s0 + i) ∧
      (adj.getD i []).Nodup ∧ ∀ t ∈ adj.getD i [], t < N := by
  intro adj
  induction adj with
  | nil => intro s0 _ i hi; simp at hi
  | cons l r ih =>
    intro s0 h i hi
    simp only [chkA, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero]
      exact ⟨h1, incB_nodup _ _ h2, h3⟩
    | succ i =>
      have := ih (s0 + 1) h4 i (by simpa using hi)
      simp only [List.getD_cons_succ]
      rw [show s0 + (i + 1) = s0 + 1 + i by omega]
      exact this

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem adjOK_of_chk (N : ℕ) (R : Fin N → Fin N → Prop) (mask : ℕ → ℕ) (adj : List (List ℕ))
    (hR : ∀ s t : Fin N, R s t ↔ (mask s).testBit t = true)
    (hlen : adj.length = N) (hc : chkA N mask 0 adj = true) : AdjOK N R adj where
  len := hlen
  nodup := fun s => (chkA_sound N mask adj 0 hc s (by rw [hlen]; exact s.2)).2.1
  mem := fun s t => by
    have h := (chkA_sound N mask adj 0 hc s (by rw [hlen]; exact s.2)).1
    rw [zero_add] at h
    rw [hR, ← h, testBit_foldl_lor]
    simp
  lt := fun s => (chkA_sound N mask adj 0 hc s (by rw [hlen]; exact s.2)).2.2
end fastvec2

section fastvec3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-! Chunked packed vectors: chunk c is one Nat holding the BB digits (128 bits each) of states c*BB .. c*BB+BB-1. -/
def dgC (v : List ℕ) (t : ℕ) : ℕ := dg (v.getD (t / BB) 0) (t % BB)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def stepC (adjC : List (List (List ℕ))) (v : List ℕ) : List ℕ :=
  adjC.map fun ch => pack (ch.map fun l => (l.map fun t => dgC v t).sum)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def iterC (adjC : List (List (List ℕ))) (N : ℕ) : ℕ → List ℕ
  | 0 => List.replicate (N / BB) (pack (List.replicate BB 1))
  | n + 1 => stepC adjC (iterC adjC N n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def unpackC (N : ℕ) (v : List ℕ) : List ℕ := (List.range N).map (dgC v)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem getD_map_zero {α : Type} (f : α → ℕ) (d : α) (hd : f d = 0) (l : List α) (i : ℕ) :
    (l.map f).getD i 0 = f (l.getD i d) := by
  rw [← hd, List.getD_map]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem flatten_getD {α : Type} (d : α) : ∀ (cs : List (List α)) (hB : 0 < BB), (∀ c ∈ cs, c.length = BB) →
    ∀ t, cs.flatten.getD t d = (cs.getD (t / BB) []).getD (t % BB) d
  | [], _, _, t => by simp
  | c :: r, hB, h, t => by
    have hc : c.length = BB := h c (by simp)
    have hr : ∀ x ∈ r, x.length = BB := fun x hx => h x (by simp [hx])
    by_cases ht : t < BB
    · rw [List.flatten_cons, List.getD_append _ _ _ _ (by omega), Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]
      simp
    · have e : t = (t - BB) + BB := by omega
      have h1 : t / BB = (t - BB) / BB + 1 := by
        conv_lhs => rw [e]
        rw [Nat.add_div_right _ hB]
      have h2 : t % BB = (t - BB) % BB := by
        conv_lhs => rw [e]
        rw [Nat.add_mod_right]
      rw [List.flatten_cons, List.getD_append_right _ _ _ _ (by omega), h1, h2, hc]
      simp only [List.getD_cons_succ]
      exact flatten_getD d r hB hr (t - BB)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem iterC_eq (adjC : List (List (List ℕ))) (N Δ : ℕ) (hB : 0 < BB) (hNB : N = N / BB * BB)
    (hch : ∀ ch ∈ adjC, ch.length = BB) (hΔ : ∀ l ∈ adjC.flatten, l.length ≤ Δ) (h1 : 1 ≤ Δ) (K : ℕ)
    (hK : Δ ^ K < 2 ^ 128) : ∀ n ≤ K, ∀ t, dgC (iterC adjC N n) t = (iterL adjC.flatten N n).getD t 0 := by
  intro n
  induction n with
  | zero =>
    intro _ t
    simp only [iterC, iterL, dgC]
    by_cases ht : t < N
    · have h1' : t / BB < N / BB := by
        rw [Nat.div_lt_iff_lt_mul hB]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos h1', List.getD_eq_getElem?_getD,
        List.getElem?_replicate, if_pos ht]
      rw [Option.getD_some]
      have hb : ∀ x ∈ List.replicate BB 1, x < 2 ^ 128 := by
        intro x hx; rw [List.eq_of_mem_replicate hx]; norm_num
      rw [dg_pack _ hb, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos (Nat.mod_lt _ hB)]
    · have h2 : ¬ t / BB < N / BB := by
        rw [Nat.div_lt_iff_lt_mul hB]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_neg h2, List.getD_eq_getElem?_getD,
        List.getElem?_replicate, if_neg ht]
      simp [dg]
  | succ n ih =>
    intro hn t
    have ih' := ih (by omega)
    have hb : ∀ ch ∈ adjC, ∀ x ∈ ch.map (fun l => (l.map fun t => dgC (iterC adjC N n) t).sum), x < 2 ^ 128 := by
      intro ch hch' x hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
      have hl' : l ∈ adjC.flatten := List.mem_flatten.2 ⟨ch, hch', hl⟩
      have hmem : (l.map fun t => dgC (iterC adjC N n) t).sum ∈ iterL adjC.flatten N (n + 1) := by
        simp only [iterL, stepL, List.mem_map]
        exact ⟨l, hl', by simp [ih']⟩
      have := iterL_bound adjC.flatten N Δ hΔ h1 (n + 1) _ hmem
      exact lt_of_le_of_lt (this.trans (Nat.pow_le_pow_right h1 hn)) hK
    show dg ((stepC adjC (iterC adjC N n)).getD (t / BB) 0) (t % BB) = _
    simp only [stepC]
    rw [getD_map_zero _ [] (by simp [pack]) _ _]
    set ch := adjC.getD (t / BB) [] with hch0
    have hchm : ch ∈ adjC ∨ ch = [] := by
      by_cases hh : t / BB < adjC.length
      · left
        rw [hch0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh]
        exact List.getElem_mem hh
      · right
        rw [hch0, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    have hbc : ∀ x ∈ ch.map (fun l => (l.map fun t => dgC (iterC adjC N n) t).sum), x < 2 ^ 128 := by
      rcases hchm with h | h
      · exact hb ch h
      · intro x hx; rw [h] at hx; simp at hx
    rw [dg_pack _ hbc, getD_map_zero _ [] (by simp) _ _, hch0]
    rw [← flatten_getD [] adjC hB hch t]
    simp only [iterL, stepL]
    rw [getD_map_zero _ [] (by simp) _ _]
    congr 2
    funext s
    exact ih' s

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem unpack_iterC (adjC : List (List (List ℕ))) (N Δ : ℕ) (hB : 0 < BB) (hNB : N = N / BB * BB)
    (hch : ∀ ch ∈ adjC, ch.length = BB) (hlen : adjC.flatten.length = N)
    (hΔ : ∀ l ∈ adjC.flatten, l.length ≤ Δ) (h1 : 1 ≤ Δ) (K : ℕ)
    (hK : Δ ^ K < 2 ^ 128) (n : ℕ) (hn : n ≤ K) :
    unpackC N (iterC adjC N n) = iterL adjC.flatten N n := by
  apply List.ext_getElem
  · simp [unpackC, length_iterL adjC.flatten N hlen n]
  · intro i h1' h2'
    simp only [unpackC, List.getElem_map, List.getElem_range]
    rw [iterC_eq adjC N Δ hB hNB hch hΔ h1 K hK n hn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2']
    simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h0_of_chkC (N : ℕ) (R : Fin N → Fin N → Prop) [DecidableRel R] (adjC : List (List (List ℕ)))
    (H : AdjOK N R adjC.flatten) (hB : 0 < BB) (hNB : N = N / BB * BB)
    (hch : ∀ ch ∈ adjC, ch.length = BB) (Δ : ℕ)
    (hΔ : ∀ l ∈ adjC.flatten, l.length ≤ Δ) (h1 : 1 ≤ Δ) (Kb : ℕ) (hKb : Δ ^ Kb < 2 ^ 128)
    (K : ℕ) (hle : K ≤ Kb) (cp cn : ℕ → ℕ)
    (chk : comb N cp (fun j => unpackC N (iterC adjC N j)) (List.range (K + 1)) =
      comb N cn (fun j => unpackC N (iterC adjC N j)) (List.range (K + 1)))
    (s : Fin N) :
    ∑ j ∈ Finset.range (K + 1), ((cp j : ℤ) - cn j) * (V R j s : ℤ) = 0 := by
  have hf : ∀ j, (unpackC N (iterC adjC N j)).length = N := by intro j; simp [unpackC]
  have h := congrArg (fun l => l.getD s 0) chk
  simp only [comb_getD N _ _ hf _ s s.2] at h
  have e : ∀ c : ℕ → ℕ, ((List.range (K + 1)).map fun j => c j * (unpackC N (iterC adjC N j)).getD s 0).sum =
      ((List.range (K + 1)).map fun j => c j * (iterL adjC.flatten N j).getD s 0).sum := by
    intro c
    congr 1
    apply List.map_congr_left
    intro j hj
    rw [unpack_iterC adjC N Δ hB hNB hch H.len hΔ h1 Kb hKb j (by simp at hj; omega)]
  rw [e, e] at h
  simp only [V_eq_iterL' N R adjC.flatten H, sub_mul, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  have h' : ∑ j ∈ Finset.range (K + 1), cp j * (iterL adjC.flatten N j).getD s 0 =
      ∑ j ∈ Finset.range (K + 1), cn j * (iterL adjC.flatten N j).getD s 0 := by
    rw [sum_range_eq_list, sum_range_eq_list]; exact h
  exact_mod_cast h'
end fastvec3


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def PO (u v : Fin 7 → Fin 3) : Prop :=
  ∀ j : Fin 6, ¬ (((u j.castSucc : Fin 3) : ℕ) + ((v j.succ : Fin 3) : ℕ) > max ((u j.succ : Fin 3) : ℕ) ((v j.castSucc : Fin 3) : ℕ))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem aeq (n : ℕ) : a n = Nat.card (Chain PO n) := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
abbrev St := Fin 7 → Fin 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def N : ℕ := 3 ^ 7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def e0 : St ≃ Fin N := finFunctionFinEquiv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def RN : Fin N → Fin N → Prop := fun i j => PO (e0.symm i) (e0.symm j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
instance : DecidableRel RN := fun i j => by unfold RN PO; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def dig (x j : ℕ) : ℕ := x / 3 ^ j % 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
abbrev loc (a b c d : ℕ) : Prop := ¬ (a + d > max b c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
instance (a b c d : ℕ) : Decidable (loc a b c d) := by unfold loc; infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tabL : List ℕ := [13706924039287830005247216022628089023688704793332566115973391548196613069600220719619233844625993911475456994530228928073188001326004912453796569066287339752691606601372490117221098755557873880543887645411258656907049677294148501656016524715328470900243868638499016254883443604285377265270112270357383760641856416198338172765665208676480300688649662451547637424219839429608337430846210664903251722467493037883192728431214103005508578646700192475859819412901324769579510653899742974160015297838691879631316965049841403992411219526240544255271860904275695616667502049327517408797714990690977996277518712201885456855063437700163606799413897317692075620043747127, 14059513725185909233678012576264824432658189161006715726673671716638969675892187812085323461208013047461963926865411665772819847019278350716273651228764184505172419632919049348532252421295697002872990864585824795991475392465702160862602158791607016775491299343026322139253435722723586326756160174418023857378624426904404749557064956809637350224049010681812528419055076456736526175048042450495618326260869064581152669998576523661598831473624956269451068786866632159150687776829639899540337234760587490682926404665271407953630800735918757612320654753903366243462807568281279914490260713924186433480798936309972542561946098477016689932517791782455858915736190783, 22521666186739810716017129863546474247925813985186306383480395759255528226899398031271474259176472311138130302909797370563984143657840869015723623128208458564711932390036470899999940399003451938771468124775412134017692556582989981820657376622292117781429636251681663364133246565240603802421309871873386179061056683850002592550658912005406539073633368208169912295100765107813056035892005304712416817301893705332191267615274619407764899319819287315641053762034009508858938727147166108668063720886082155921552955435591503022900749768195878181491707144967461286550140023171580051111358071521188926359524314904062599527129957121490685127011258936786658012354838527, 1674801008015876335046283629774493192605050746452210650826330800101193879886843689213925678764590895935907928592118004073251267043048831746766140271765012574283861899846156348727979912254659831063240291079189160651022147064879881231281761862323092907425295846504702950757462562581493042058727544288040459499648050853816239759148803632495985293146904093758232225467375878858896534958700981563741368018536126815309722444971498116428700927892628019558434526335210100463091333917010395556529200379004152495144838173292518815793010745971513445981770785731435477277701215030371902039592185357740076715581064513413657107692638690052144882243498707627970654539107366, 1718874718753136238600133198979085118726236292411479352163865821156488455673339575772186880837343287934221295134015846285705247754708011529575775542074618168343963528789476252641874120471887721354378193476009928036575361461324088632104966121857911141831224684570616186303711577386269174744483532295620471591744052192074561858073772149140616485071822622541343599821780507249920127983929954762787193492708130152554715140891800698439982531258223493757340698080873524159488474283247511229069442494241103876596018125221269310945458397181290115612870016934894305627114404899592215251160400761891131365991092526924542821052971287158780273881485515723443566500662823, 2776643776447373923892522859889291345634689395433928184264706326483558274549240853170455730583400695893742092139564059384600784834528326317007022029505152425786402623429153946575335117685357088341687850999708345289852506975985066251861868350693548767573516798152533839413687932700896359202627244477540761802048084310274292232273016548611765091269867313336016584327491588634486360589425311539887004872836210246434539842979062666710741012032514874531088819976795692873019843072938287370035253259927937031424336971511281194604202026215930186759251565817906186013030961760879732328797570461516442975831764851185799941700953617718029673193168910014793453577993791, 176294842949039614215398276818367704484742183837074805350140084221178303145983546233044808291009567993253466167591368849815922846636719131238541081238422376240406515773279615655576832868911561164551609587283069542212857585776829603292817038139272937623715352263652942184996059219104530743023952030320048368384005353033288395699874066578524767699674115132445497417618513564094372100915892796183301896688013348979970783681210328045126413462381896795624686982653694785588561464948462690160968460947805525804719807715001980609790604839106678524396924813835313397652759476881252846272861616604218601640112054043542853441330388426541566551947232381891647846221828, 176294842949039614215398276818367704484742183837074805350140084221178303145983546233044808291009567993253466167591368849815922846636719131238541081238422376240406515773279615655576832868911561164551609587283069542212857585776829603292817038139272937623715352263652942184996059219104530743023952030320048368384005353033288395699874066578524767699674115132445497417618513564094372100915892796183301896688013348979970783681210328045126413462381896795624686982653694785588561464948462690160968460947805525804719807715001980609790604839106678524396924813835313397652759476881252846272861616604218601640112054043542853441330388426541566551947232381891647846221828, 308515975160819324876946984432143482848298821714880909362745147387062030505471205907828414509266743988193565793284895487177864981614258479667446892167239158420711402603239327397259457520595232037965316777745371698872500775109451805762429816743727640841501866461392648823743103633432928800291916053060084644672009367808254692474779616512418343474429701481779620480832398737165151176602812393320778319204023360714948871442118074078971223559168319392343202219643965874779982563659809707781694806658659670158259663501253466067133558468436687417694618424211798445892329084542192480977507829057382552870196094576199993522328179746447741465907656668310383730888199, 19749844128647687797537064571401784984082557015551574817363822049949596627577640014272343243493342843439606821306337182372516856638902938275682129790085399579211975664899333908765470935281712966175851566851360042895152824883056284082342281342172484812657043720393610642007205508276562894140322630576410990030594274387361726747198411286663322992288850434060273478516276054792758762003410180621844248347385704560073935633183596636027809026681415972221283387197117334566866552814919382988181190977069419314811759046355480608676303786012709096099826851983065684426441491198949045068684277199803074060428872157249556835277319585879201892628849119164694044095017471, 19750445522021107654972187171812317570167140061108015418701664656525709869408692684703456094657517963740691334971254400898919865379848683107693421066574469455320784507755731638639898027810183727506421238484669665826617901848059524199013644999208744225321129767807645802068417493752146326752229982982854247828170855513302850823094150167270557363319734469159885029572163338162908533596790218617958497114787420333728116004626879565681039031084353240900697527005066323973308746821066540012628984973578209233797817019102114590540965197594870773054782781749389050797047631040991273536040031982689033238623512088416146777280325148373367977079789108276783860534214655, 22521666186739810716017129863546474247925813985186306383480395759255528226899398031271474259176472311138130302909797370563984143657840869015723623128208458564711932390036470899999940399003451938771468124775412134017692556582989981820657376622292117781429636251681663364133246565240603802421309871873386179061056683850002592550658912005406539073633368208169912295100765107813056035892005304712416817301893705332191267615274619407764899319819287315641053762034009508858938727147166108668063720886082155921552955435591503022900749768195878181491707144967461286550140023171580051111358071521188926359524314904062599527129957121490685127011258936786658012354838527, 38573746842008043299660541956816654331459406393572945185060937421013401819862689370597719202169825561748884288830969545067982524723164615724229531056747522291567186336135642726925231708944925968570344605250033338502202208410948108374184564591326390407394134915848938301175005894843607373120025444524582172685398781067411430500126638948392079402796313811022141944020284913512693606641499594515487346625675794537662887104319159789205751157148248890547561119228148647581349925532493521221786807321603397465124658202070243038048352262088810938970182668084671114659438305989810288990209121044725413890576834982057998786528656852371510486072739142635882545381880, 38574921438440503958713515785743475788655857654425368234548911261982372995313964117533486489599855093586939979582760987502363401170324273599251584331140236893342203607339544543086222124039595424294113495158841195790219936858220061727058321733975334572753677977204475723169560553975606264940156992193416660571290541079015188460860503949578084033716009192076070754676314763845017379284819981226647988749507270658081208142294321761184716009497735743437041861040549017515807335700749687285161404971034627775644302680091012533877769081585220464272830968409521439602028422868799016465513329605049552910488241097617744767003277091617928619765981308870432968114687, 43987461799219220874816919480536750549903267662390780275132370447001549474787997997549146967175937803347562963837727725129442069682027761700873072732769121872621789314919113412930054880276447399421158194945447578975912621887381111769331235060310048549528104703520916274077429834226499772106328650182736838760520674549131871522510429414687423311672325088580030257661865095192961719705161946254886895364949233545704551131840688640254755635933153858164300132581453675495553391025162907315307373550143898650166057399796849315830473321040313058876198865319818775057287001248855222667306375578682156662247621596927222794053339539112688678225883317678780920889343, 75174171677482179390325051316573260572880694555075167230325822014155228881583803889106395521890037635564208114652315800376092618218104001411409561133734513601105357049716234303386566058845166321208954163702866433134620625405014583920457129532426583010755926754395007651498184447929076488419050805407224697072640742640509486967360075904296378860504387451443881985910421268721449172504749514281095925214471706772546430410366206653750550367158584926767475993623675805274250768394628055974249563598739873257246593329247733082676447770209619369491220790420796325767480255278558419469347860744897274329991395823742750375695311770760556367498639011227054899648, 75174171677482179390325051316573260572880694555075167230325822014155228881583803889106395521890037635564208114652315800376092618218104001411409561133734513601105357049716234303386566058845166321208954163702866433134620625405014583920457129532426583010755926754395007651498184447929076488419050805407224697072640742640509486967360075904296378860504387451443881985910421268721449172504749514281095925214471706772546430410366206653750550367158584926767475993623675805274250768394628055974249563598739873257246593329247733082676447770209619369491220790420796325767480255278558419469347860744897274329991395823742750375695311770760556367498639011227054899648, 85745539569628110867089511657966375340942042226882612622090390734895807943056526311011982392155824178065424880775297709803980642655024876609889030668165929576260797884832579752300301910870267835128963342973582025294176650852594759784271413372924071246643478954231805602490116635919102869602979824917615670098480847074331133572145086578338057137762816936803177890179074259635402962388229914726875039697756790537435772186823954464434221512540260932094152305227005215390942282700122626345628408479812667934046895516173195547427823237895347093325923714073720809078532166177105697207224903662148453532646435861456574647277464988523759606678135122180859494911, 22477678725267684770482873353310425970950568240247335494265819214215868649426342058621616787952926603637249685099804656278170331845770688110282198425027818382834549667391622111935945438681208095622626497217352655361476241294744643214527362140074882712024147928609411975876629161930051990287814340404089238223008267010715089170739463004294360180307123064274841103749968783631441107613159985205687365382635776106703858053033909269867015858410924821161140497562937117878673915569463113330494810917929908016350156507748609799646143364571523836346795554959819736045076521503387783912103325411792763911194573623477966478565229312257176539773397042074198079950553087, 22477678725268323624531503755230780739676136992151710822471223027026577158225596939352046972758985397467631633472440620073145072774304737133762875946656888526052472348279931984018927047038742944429264804060585045267165225425513846308853222125809346299637786593066013379873233883382403144141190243087156624322045486492152662555993359174873933291977946157170822936580368833412572286660076722475623274543682846319557946611424635988328232856491405141563194939370004111614477259741987971203097028666443701000488937940167753975889481176920452038534070217784187494391878276529664913131188174807451910058500674643286617080079246894880217097183717676308270793258696703, 22521666186739810716017129863546474247925813985186306383480395759255528226899398031271474259176472311138130302909797370563984143657840869015723623128208458564711932390036470899999940399003451938771468124775412134017692556582989981820657376622292117781429636251681663364133246565240603802421309871873386179061056683850002592550658912005406539073633368208169912295100765107813056035892005304712416817301893705332191267615274619407764899319819287315641053762034009508858938727147166108668063720886082155921552955435591503022900749768195878181491707144967461286550140023171580051111358071521188926359524314904062599527129957121490685127011258936786658012354838527, 167471756974366929533178098470224651634390984223004582608559089664886796978018137980738677914863075918768646880929602691897265590404837565210690017277562402135076006578654768413712693376296719686085616088452913834824725762887330177455654389321748368195209998344939533580121440070968728156613527552364597163653953787700767451290884367352538716771076525520315156947751953121720239329037022707766794244125847034312258841980094102644516177601664530258692640099958139808420949795710155471563722748645051970333134656543346723684703215571949879735131273354236818090524973067987230856285450090666243246598294617205414671516469299937466362165872050440501198336, 167471756974371689366757090374486022894717852160333810296017812053710935833946729475972676994374083539389239924887521304518802001217379772924716271109165557742194633120212004966569418892895651004656574962404590247538916425768832709627305067134849656779186316767321123916657346277430151448277173525294994153379761241999484036519133024419506599819065708386649936752923443208194741259563791401615761119507965484513219541883990007650904134027811755164794868576117913528743524054846212802772623988193033239872571216163988969813644824629353445694668858901984785917448714133148735670456383228467973478146440783260383584427243781104537231950006085508015325183, 167799489101319085551899086730702792621662395529705966267911277067728689648657414281480838229360023054551489351709563400856769150262967341520429254579959893037897597498781570053984796330701102415234790984023039106623517613157998882309084887580646291645422837017579346021713488204211989524690742594101087747357236388634732772026454030706638846474704388628645162290643738059263027479040912801232908138702112914967662348454594327666190538394065683811820236362585029089248776143491150507760199789056228114703592178576821267548644992351425347723569518933894086245928881422539263410429525202036003301308278541837074604312863587056031717312085387435093000191, 1247761813731253750692907667126468563233062901179321895915056248544688926621454699333581699964742915304616787060040876043064498985698284431777623472505236109980218912073453823310251575465443053188261534548797130408599793605195284637624194557888016516799617180868596586623347369874809927865988474682069299682760518074015958163228733732076353312464517246875097228771834076009252480343572580170059009480641715606888121994564449375938125785262581654427722140240906586962613032426206540066001922146057485193640969225269164744000394897020825828843278021097177785697518006025096475896769818957228554313770706082065591060626088692032488738423268179968, 1247761813731253750692907667126468563233062901179321895915056248544688926621454699333581699964742915304616787060040876043064498985698284431777623472505236109980218912073453823310251575465443053188261534548797130408599793605195284637624194557888016516799617180868596586623347369874809927865988474682069299682760518074015958163228733732076353312464517246875097228771834076009252480343572580170059009480641715606888121994564449375938125785262581654427722140240906586962613032426206540066001922146057485193640969225269164744000394897020825828843278021097177785697518006025096475896769818957228554313770706082065591060626088692032488738423268179968, 1250203608357276597578991123674151815082956704845646481381839481636056363676496227122728609343107146855029035334889054789898651542993752647390042298957091525799081263688954013325503341892344955525471534271176940466810592609252082355745155601467867867481373023511516470538057518498260311979282130411408523738002126296107519238583257735694804122894259286928071643133253566369484820288092587241085774433734554657586721262841471022551652162093024862697686058766387181899410443336372875954116313419788440279030441489416210190448424234263607214837985516309056952125369975694785175589057427741427537499969758405292899899333444891293248728058015252479, 22521666018940321614698044311647456917464594748536870571502720575807792800705111937682099508760976654853096249058678283389268141764384383052963837456427330868872427715649849343552510189337001493169326842146554338255124390750373309532031342819486661783856038568841182602918317296343930734015506711410821382617984641413775016522363564882758935501177322876311551957356648331598013813888372933499589107244147606525960842367338374245551566642549472978903349917413268487788806035011022883534030850744720970403283379270897770017867800667660929154767663585560686532671615215857634837353523720932530040501505993797736207002301358967859581874448622866740488189490757631, 22521666018940321614698044311647456917465111820630159060285362744356405224554853158319764761923777602272621300467625344211179577532188007367486667227884677291270972885517727560266245353272796179053638331041181515753385465288760195829435808461714953278831055923912618716455878173629925401758272372187962164466087389676369277540649412131589719193798162070333760949127281218237481115365424533376632000004776336895658237251329996381017616452752835443828185287005394107334338015189750471680248688104931487291453706646458344994068777288523956627687399613557619632242736158761653997546174949911317521268283456185201798120915123398665100268505499876898860847989784575, 22521666186739810716017129863546474247925813985186306383480395759255528226899398031271474259176472311138130302909797370563984143657840869015723623128208458564711932390036470899999940399003451938771468124775412134017692556582989981820657376622292117781429636251681663364133246565240603802421309871873386179061056683850002592550658912005406539073633368208169912295100765107813056035892005304712416817301893705332191267615274619407764899319819287315641053762034009508858938727147166108668063720886082155921552955435591503022900749768195878181491707144967461286550140023171580051111358071521188926359524314904062599527129957121490685127011258936786658012354838527, 9314742746630881708703869012550679352657960138078996355151273775699699798997298994105664626194715565381156000568074438663461842357804628081294042747266738682093416131618378675071848116681882977247356549568511401019040211460242497120869615817556608210527723917782151286497581702588902816222296013789344759517201747566706068597371028461401771210773280013758027000595528203099026670704325164994366196696857792324755089503222027030787484713472575843350399901821949927847365557556800891388987377088999045815909022975323550862546086911660935308204807577057005017118509138787660830998645406421523766190199898418602553921874810950563670261760, 9314742746630881708703869012550679352658173994084426579361910430217703032190035003354009134596616595155016016192073350555974580310351305918771946636469654392150147682661866230476806779344362267616552782982109607416898566717948445649747752598799019150089615951749528772376367953056248913291749888663217014647775029032823882345598788961435484366862623580717755211519027984051237580599346683764863604760033033070079581385072583695795929943385931787903626298211809331804599528222780515825343282018959670439637792559120436405354398110344458783353502473130424725468152638149637859735994507991286094916092854603776272373543667540616972075007, 9314742816031123799160975260757161582643804291788298254724052151428144729252693720478793876422964479128789480628003929150031760917816909504616242523846465297214697343306634276056872275847235909627755001828082565824682572279689578924535680196376167723977426495312697464587220889830079377389112196217107593613467542835918578196865227795470421830605597588929106524895329906180039954714105229338841653143595159446417787438631589226552868062700408249734616930889879110615138174591086050095818521943089304769205272455089393634133987477071399699470156017980867317312994786199287888285700090900376138610412372644905408140252226972562105565183, 3852487305466002096549932275805054975608144981155195555097963061370338566206848784621326385465445477685554112921255993832239284127043312145286529777904494734939105023646187024273533660075711439583194570454146675579379164214701306354708055302460996380192494222080572307875366975324310498579198485842225645637804225252635715683049609061086933888879417457006072704708057416211030512985752042130006925786751992440487217844468500804394335886296541588141302467960990132170374509398452760286455011837389118371427267766990509414083830297136010174834944149758523455094265844416552175684008231800186589784003869879042048, 3852487305466002096549932275805054975608144981155195555097963061370338566206848784621326385465445477685554112921255993832239284127043312145286529777904494734939105023646187024273533660075711439583194570454146675579379164214701306354708055302460996380192494222080572307875366975324310498579198485842225645637804225252635715683049609061086933888879417457006072704708057416211030512985752042130006925786751992440487217844468500804394335886296541588141302467960990132170374509398452760286455011837389118371427267766990509414083830297136010174834944149758523455094265844416552175684008231800186589784003869879042048, 3852487334169269478406293788274468539591718767601653390894890385945837575081709742273179069617237040610419953836603682915206066364013255849766455993131536170002967908736191151342514853894617804085355907368583205305573956968105048646974295682720810532574299897734928129170886709468616958702606217950014716067207472986850373777204536446220265292085272590422728211742368041880372378706420503048039889034036572293988864428435047105122164319853206028544054588555585571389470927753418261779629840501200530941737820412756774279494348828624454152340691444492416338929097185232628446203969300190378133422162195473498111, 22521666186739810716017120548803658216802014824211045626318813115451236438601143307219322831031743717439110166182044940330238569552657512026134832068346602178375824588243670116013365448574603546741340919465771317607448101812218108068309927843574840326323769752178143142818773576037339788195457286086933828291883131833804468298218832733084808461226944643022311569440297647848106213404415536137975554131268259105813627412528449573642894916613456373336129995136336193679450942523739773674677949166074158696969541311207514456638904553184714563344567544258035283641273695467549737562586316640298442015968450825420902972917498384788394310151117699737490611637321727, 22521666186739810716017120548803658216802014824211045626318813115451236438601143307219322831031743717439110166182044940330511123372606586612470596285619094731563915533793836121517615885637703690617098728885241962193434992739813572681588408166609052510379372306699411944151389393215056206532023539154127930416477010790607631763418735299336014936182918391933772558607909715353706931963815581405267359246096410729743183411039875336987155921274298485837950720484105304000099364248955755056755969985764091581071487687357907055130051837056484475804003586225264150625972889604815899172286113506208767065323842724091287888887092333765164207936320482158861362590121983, 22521666186739810716017129863546474247925813985186306383480395759255528226899398031271474259176472311138130302909797370563984143657840869015723623128208458564711932390036470899999940399003451938771468124775412134017692556582989981820657376622292117781429636251681663364133246565240603802421309871873386179061056683850002592550658912005406539073633368208169912295100765107813056035892005304712416817301893705332191267615274619407764899319819287315641053762034009508858938727147166108668063720886082155921552955435591503022900749768195878181491707144967461286550140023171580051111358071521188926359524314904062599527129957121490685127011258936786658012354838527, 1593351416465458475814110825721720110621241576680763187074941743764118617998645732682205330439483533769256903370389726995826261350700846402295183538379368122733962484919786328632181256758917534409475068878873598015857212520143165321812159888096408038723314051231167449658624159207132983111062584575641650101270128305779084201230390835989121515934978548578822238551522762997126477763983131797132942435212829565355826863967511316896599336760655635649734828852188164548229639224102301288645116025533381843122923953398752919920142009263684172791891369977996478986340497950571527384193826816, 1593351416465458475814110825721720110621241576680763187074941743764118617998645732682205330439483533769256903370389726995845543850116214663003824463252539796658401273033568245164020508255510458668635122216987131206623037549961994133940940050427692855616322969684633792086754913134668814196031348972442214982791241607838030090664756006392359388800577313304957420897090842431609077347806325275796659185483436043764534346184066185680910479844138028574130302460538981440935380464478350466003972429651879946218347984382927554858857376334891482014899486531991780341678003987966337600846823423, 1593351416465458475814111484716420452687365569411769295579188089364794741187817286665966818199483376215017056186356390575574624947162515513945828735692417856298057331268262488403009171954762944302239451538427841928525549262575557377640165984716835720520043224135185265861574887091307997662057517446812211767490656825261796172288805239140083546356262491976614403921385828458489713063828261155710727676841944823411447003144789381832174656244443281404439173298414473396302210598128674999322506929065880911424383589175943406810517696422435965444396672955994787781992233336207222578234785791, 112725617869571565241310783712718231942696997343465804316869042012748931578689708513660060427933511780547442010820120465517136894148505695292941086960023543347591290607482931879459868816067022751645357397286269941456880570133052184271324150594510563519247759005270403370479415183921772542535307837527635029076486648153685342525607090450341928601761586301830509738776304150404176954736034784380870094146460821575354398843826372880344122232325121422585949803345019150098650742036478899870993298291288403200838729728, 112725617869571565241310783712718231942696997343465804316869042012748931578689708513660060427933511780547442010820120465517136894148505695292941086960023543347591290607482931879459868816067022751645357397286269941456880570133052184271324150594510563519247759005270403370479415183921772542535307837527635029076486648153685342525607090450341928601761586301830509738776304150404176954736034784380870094146460821575354398843826372880344122232325121422585949803345019150098650742036478899870993298291288403200838729728, 112725617869571565241310830334941051828061928822216629880804846837218579370161655872963901225925706751726982007711565924839718431632465932287846753501911611685326862389246590270876501998377943589651665170378622413724783376871820427311803070549109554159607867192025460467561148404774497262530255301302540516871782870769320684405967302206962818809038719632424814190446287244695402155172292353809209194588055776977511396681001625744066331982511911610627977296777594255407049301237123016417012270740646694135791615999, 22521666186739810716017129863546474247925813985186306383480395759255528225306046614806015783362360826421709850222431801152214848078652779650928881940391171898745114190553094684982884212647061363196843177612896620071863820890572125522600045354029629378420464296918719061893795026812761873895761173512963628269166951964999216283375213817195332074729836471565914452514178353715109990778431502757366156044041956484207668459079541966650218085668716830445591341505654862635609030559186604518037436094291785860415064490797186604247269618987970826454957038479772738387152699936958770181977621406240649394481882544924429173831317850379421979683084888082348289736835071, 22521666186739810716017129863546474247925813985186306383480395759255528225306046614806015783362360826421709850222431801152214848078652779650928881940391171898745114190553094684982884212647061363196843177612896620071863820890572125522600045354029629378420464296918719061893795026812761873895761173512963628269166951964999216283375213817195332074729836471565914452514218270521300685174664630211626892815363305509416377609909592911498962323503272097802582283318558467815191251632719100511065307329376255802767154096401684732747795811451762543014409927410376001552682470205971257714217684526856120695828863558810673936408828196024233572792174698508120639569657855, 22521666186739810716017129863546474247925813985186306383480395759255528226899398031271474259176472311138130302909797370563984143657840869015723623128208458564711932390036470899999940399003451938771468124775412134017692556582989981820657376622292117781429636251681663364133246565240603802421309871873386179061056683850002592550658912005406539073633368208169912295100765107813056035892005304712416817301893705332191267615274619407764899319819287315641053762034009508858938727147166108668063720886082155921552955435591503022900749768195878181491707144967461286550140023171580051111358071521188926359524314904062599527129957121490685127011258936786658012354838527, 7975054838978857957869783595079038148815929134873574372267239147002092942803273626491270047623139782174684591222199316502612324087929401875810613266791845235325047022544594812207862462550740232244474787341938178224363923580729457960020537974770352841508559483026093477187668206448480962753526469193673294960399932301765982740678159037634664264931153477684239211937805952908627752931393027066600853574056220987426007578406090900189667655680, 7975054838978857957869783595079038148815929134873574372267239147002092942803273626491270047623139782174684591222199316502612324087929401875810613266791845235325047022544594812207862462550740232244474787341938178224363923580729457960020537974770352841508559483026093477187668206448480962753526469193673294960399932301765982740678159037634664264931153477684239211937820087685145980006029693446606796922182840858601012530071063749800008613887, 7975054838978857957869783595079038148815929134873574372267239147002092943367488761318118323875971614518937350748146290561474995443284105875630084237401365691741820338695355818455664737390057540900825684807418526691288993393970109201605650784885019821709886980841347925777256289930194351608431522864880360956238794237301100891415162717067858756153598763756850431348717233286605102660510814000306243542621599170963477008725517984745855647743, 2824013958708217496949108842204627863351353911851577524683401930862693830161406592685650418186807774264135221930373715447565143210892345531602761804021946418731205495419229966343708480722679662415086916004384270763163648, 2824013958708217496949108842204627863351353911851577524683401930862693830161406592685650418186807774264135221930373715447565143210892345531602761804021946418731205495419229966343708480722679662415086916004384270763163648, 2824013958708217496949108842204627863351353911851577524683401930862693830361198499905873920995229996970897865498283996578123296865878390947626553088486946106430796091482716120572632072492703527723757359478834530365734911]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tab (j a b : ℕ) : ℕ := tabL.getD ((j * 3 + a) * 3 + b) 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- bitmask (over the 2187 states) of the neighbours of s: AND of the per-column-pair masks -/
def mask (s : ℕ) : ℕ := ((List.range 6).map fun j => tab j (dig s j) (dig s (j + 1))).foldl (· &&& ·) (2 ^ N - 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def adjC : List (List (List ℕ)) := [[[0, 1, 2, 4, 5, 8, 13, 14, 17, 26, 40, 41, 44, 53, 80, 121, 122, 125, 134, 161, 242, 364, 365, 368, 377, 404, 485, 728, 1093, 1094, 1097, 1106, 1133, 1214, 1457, 2186], [1, 2, 5, 14, 41, 122, 365, 1094], [2], [3, 4, 5, 8, 17, 44, 125, 368, 1097], [5], [], [6, 7, 8], [], [], [9, 10, 11, 13, 14, 17, 26, 53, 134, 377, 1106], [10, 11, 14], [11], [17], [], [], [], [], [], [18, 19, 20, 22, 23, 26], [19, 20, 23], [20], [], [], [], [], [], [], [27, 28, 29, 31, 32, 35, 40, 41, 44, 53, 80, 161, 404, 1133], [28, 29, 32, 41], [29], [30, 31, 32, 35, 44], [32], [], [33, 34, 35], [], [], [53], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [54, 55, 56, 58, 59, 62, 67, 68, 71, 80], [55, 56, 59, 68], [56], [57, 58, 59, 62, 71], [59], [], [60, 61, 62], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[81, 82, 83, 85, 86, 89, 94, 95, 98, 107, 121, 122, 125, 134, 161, 242, 485, 1214], [82, 83, 86, 95, 122], [83], [84, 85, 86, 89, 98, 125], [86], [], [87, 88, 89], [], [], [90, 91, 92, 94, 95, 98, 107, 134], [91, 92, 95], [92], [98], [], [], [], [], [], [99, 100, 101, 103, 104, 107], [100, 101, 104], [101], [], [], [], [], [], [], [161], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[162, 163, 164, 166, 167, 170, 175, 176, 179, 188, 202, 203, 206, 215, 242], [163, 164, 167, 176, 203], [164], [165, 166, 167, 170, 179, 206], [167], [], [168, 169, 170], [], [], [171, 172, 173, 175, 176, 179, 188, 215], [172, 173, 176], [173], [179], [], [], [], [], [], [180, 181, 182, 184, 185, 188], [181, 182, 185], [182], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[243, 244, 245, 247, 248, 251, 256, 257, 260, 269, 283, 284, 287, 296, 323, 364, 365, 368, 377, 404, 485, 728, 1457], [244, 245, 248, 257, 284, 365], [245], [246, 247, 248, 251, 260, 287, 368], [248], [], [249, 250, 251], [], [], [252, 253, 254, 256, 257, 260, 269, 296, 377], [253, 254, 257], [254], [260], [], [], [], [], [], [261, 262, 263, 265, 266, 269], [262, 263, 266], [263], [], [], [], [], [], [], [270, 271, 272, 274, 275, 278, 283, 284, 287, 296, 323, 404], [271, 272, 275, 284], [272], [273, 274, 275, 278, 287], [275], [], [276, 277, 278], [], [], [296], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [297, 298, 299, 301, 302, 305, 310, 311, 314, 323], [298, 299, 302, 311], [299], [300, 301, 302, 305, 314], [302], [], [303, 304, 305], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[485], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[486, 487, 488, 490, 491, 494, 499, 500, 503, 512, 526, 527, 530, 539, 566, 607, 608, 611, 620, 647, 728], [487, 488, 491, 500, 527, 608], [488], [489, 490, 491, 494, 503, 530, 611], [491], [], [492, 493, 494], [], [], [495, 496, 497, 499, 500, 503, 512, 539, 620], [496, 497, 500], [497], [503], [], [], [], [], [], [504, 505, 506, 508, 509, 512], [505, 506, 509], [506], [], [], [], [], [], [], [513, 514, 515, 517, 518, 521, 526, 527, 530, 539, 566, 647], [514, 515, 518, 527], [515], [516, 517, 518, 521, 530], [518], [], [519, 520, 521], [], [], [539], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [540, 541, 542, 544, 545, 548, 553, 554, 557, 566], [541, 542, 545, 554], [542], [543, 544, 545, 548, 557], [545], [], [546, 547, 548], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[0, 1, 2, 4, 5, 8, 13, 14, 17, 26, 40, 41, 44, 53, 80, 121, 122, 125, 134, 161, 242, 364, 365, 368, 377, 404, 485, 728, 729, 730, 731, 733, 734, 737, 742, 743, 746, 755, 769, 770, 773, 782, 809, 850, 851, 854, 863, 890, 971, 1093, 1094, 1097, 1106, 1133, 1214, 1457, 2186], [1, 2, 5, 14, 41, 122, 365, 730, 731, 734, 743, 770, 851, 1094], [2, 731], [3, 4, 5, 8, 17, 44, 125, 368, 732, 733, 734, 737, 746, 773, 854, 1097], [5, 734], [], [6, 7, 8, 735, 736, 737], [], [], [9, 10, 11, 13, 14, 17, 26, 53, 134, 377, 738, 739, 740, 742, 743, 746, 755, 782, 863, 1106], [10, 11, 14, 739, 740, 743], [11, 740], [17, 746], [], [], [], [], [], [18, 19, 20, 22, 23, 26, 747, 748, 749, 751, 752, 755], [19, 20, 23, 748, 749, 752], [20, 749], [], [], [], [], [], [], [27, 28, 29, 31, 32, 35, 40, 41, 44, 53, 80, 161, 404, 756, 757, 758, 760, 761, 764, 769, 770, 773, 782, 809, 890, 1133], [28, 29, 32, 41, 757, 758, 761, 770], [29, 758], [30, 31, 32, 35, 44, 759, 760, 761, 764, 773], [32, 761], [], [33, 34, 35, 762, 763, 764], [], [], [53, 782], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [54, 55, 56, 58, 59, 62, 67, 68, 71, 80, 783, 784, 785, 787, 788, 791, 796, 797, 800, 809], [55, 56, 59, 68, 784, 785, 788, 797], [56, 785], [57, 58, 59, 62, 71, 786, 787, 788, 791, 800], [59, 788], [], [60, 61, 62, 789, 790, 791], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[81, 82, 83, 85, 86, 89, 94, 95, 98, 107, 121, 122, 125, 134, 161, 242, 485, 810, 811, 812, 814, 815, 818, 823, 824, 827, 836, 850, 851, 854, 863, 890, 971, 1214], [82, 83, 86, 95, 122, 811, 812, 815, 824, 851], [83, 812], [84, 85, 86, 89, 98, 125, 813, 814, 815, 818, 827, 854], [86, 815], [], [87, 88, 89, 816, 817, 818], [], [], [90, 91, 92, 94, 95, 98, 107, 134, 819, 820, 821, 823, 824, 827, 836, 863], [91, 92, 95, 820, 821, 824], [92, 821], [98, 827], [], [], [], [], [], [99, 100, 101, 103, 104, 107, 828, 829, 830, 832, 833, 836], [100, 101, 104, 829, 830, 833], [101, 830], [], [], [], [], [], [], [161, 890], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[162, 163, 164, 166, 167, 170, 175, 176, 179, 188, 202, 203, 206, 215, 242, 891, 892, 893, 895, 896, 899, 904, 905, 908, 917, 931, 932, 935, 944, 971], [163, 164, 167, 176, 203, 892, 893, 896, 905, 932], [164, 893], [165, 166, 167, 170, 179, 206, 894, 895, 896, 899, 908, 935], [167, 896], [], [168, 169, 170, 897, 898, 899], [], [], [171, 172, 173, 175, 176, 179, 188, 215, 900, 901, 902, 904, 905, 908, 917, 944], [172, 173, 176, 901, 902, 905], [173, 902], [179, 908], [], [], [], [], [], [180, 181, 182, 184, 185, 188, 909, 910, 911, 913, 914, 917], [181, 182, 185, 910, 911, 914], [182, 911], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[0, 1, 2, 4, 5, 8, 13, 14, 17, 26, 40, 41, 44, 53, 80, 121, 122, 125, 134, 161, 242, 243, 244, 245, 247, 248, 251, 256, 257, 260, 269, 283, 284, 287, 296, 323, 364, 365, 368, 377, 404, 485, 728, 1457], [1, 2, 5, 14, 41, 122, 244, 245, 248, 257, 284, 365], [2, 245], [3, 4, 5, 8, 17, 44, 125, 246, 247, 248, 251, 260, 287, 368], [5, 248], [], [6, 7, 8, 249, 250, 251], [], [], [9, 10, 11, 13, 14, 17, 26, 53, 134, 252, 253, 254, 256, 257, 260, 269, 296, 377], [10, 11, 14, 253, 254, 257], [11, 254], [17, 260], [], [], [], [], [], [18, 19, 20, 22, 23, 26, 261, 262, 263, 265, 266, 269], [19, 20, 23, 262, 263, 266], [20, 263], [], [], [], [], [], [], [27, 28, 29, 31, 32, 35, 40, 41, 44, 53, 80, 161, 270, 271, 272, 274, 275, 278, 283, 284, 287, 296, 323, 404], [28, 29, 32, 41, 271, 272, 275, 284], [29, 272], [30, 31, 32, 35, 44, 273, 274, 275, 278, 287], [32, 275], [], [33, 34, 35, 276, 277, 278], [], [], [53, 296], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [54, 55, 56, 58, 59, 62, 67, 68, 71, 80, 297, 298, 299, 301, 302, 305, 310, 311, 314, 323], [55, 56, 59, 68, 298, 299, 302, 311], [56, 299], [57, 58, 59, 62, 71, 300, 301, 302, 305, 314], [59, 302], [], [60, 61, 62, 303, 304, 305], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[0, 1, 2, 4, 5, 8, 13, 14, 17, 26, 40, 41, 44, 53, 80, 81, 82, 83, 85, 86, 89, 94, 95, 98, 107, 121, 122, 125, 134, 161, 242, 485], [1, 2, 5, 14, 41, 82, 83, 86, 95, 122], [2, 83], [3, 4, 5, 8, 17, 44, 84, 85, 86, 89, 98, 125], [5, 86], [], [6, 7, 8, 87, 88, 89], [], [], [9, 10, 11, 13, 14, 17, 26, 53, 90, 91, 92, 94, 95, 98, 107, 134], [10, 11, 14, 91, 92, 95], [11, 92], [17, 98], [], [], [], [], [], [18, 19, 20, 22, 23, 26, 99, 100, 101, 103, 104, 107], [19, 20, 23, 100, 101, 104], [20, 101], [], [], [], [], [], [], [0, 1, 2, 4, 5, 8, 13, 14, 17, 26, 27, 28, 29, 31, 32, 35, 40, 41, 44, 53, 80, 161], [1, 2, 5, 14, 28, 29, 32, 41], [2, 29], [3, 4, 5, 8, 17, 30, 31, 32, 35, 44], [5, 32], [], [6, 7, 8, 33, 34, 35], [], [], [0, 1, 2, 4, 5, 8, 9, 10, 11, 13, 14, 17, 26, 53], [1, 2, 5, 10, 11, 14], [2, 11], [0, 1, 2, 3, 4, 5, 8, 17], [0, 1, 2, 5], [2], [6, 7, 8], [], [], [18, 19, 20, 22, 23, 26], [19, 20, 23], [20], [], [], [], [], [], [], [54, 55, 56, 58, 59, 62, 67, 68, 71, 80], [55, 56, 59, 68], [56], [57, 58, 59, 62, 71], [59], [], [60, 61, 62], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[162, 163, 164, 166, 167, 170, 175, 176, 179, 188, 202, 203, 206, 215, 242], [163, 164, 167, 176, 203], [164], [165, 166, 167, 170, 179, 206], [167], [], [168, 169, 170], [], [], [171, 172, 173, 175, 176, 179, 188, 215], [172, 173, 176], [173], [179], [], [], [], [], [], [180, 181, 182, 184, 185, 188], [181, 182, 185], [182], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[486, 487, 488, 490, 491, 494, 499, 500, 503, 512, 526, 527, 530, 539, 566, 607, 608, 611, 620, 647, 728], [487, 488, 491, 500, 527, 608], [488], [489, 490, 491, 494, 503, 530, 611], [491], [], [492, 493, 494], [], [], [495, 496, 497, 499, 500, 503, 512, 539, 620], [496, 497, 500], [497], [503], [], [], [], [], [], [504, 505, 506, 508, 509, 512], [505, 506, 509], [506], [], [], [], [], [], [], [513, 514, 515, 517, 518, 521, 526, 527, 530, 539, 566, 647], [514, 515, 518, 527], [515], [516, 517, 518, 521, 530], [518], [], [519, 520, 521], [], [], [539], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [540, 541, 542, 544, 545, 548, 553, 554, 557, 566], [541, 542, 545, 554], [542], [543, 544, 545, 548, 557], [545], [], [546, 547, 548], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[0, 1, 2, 4, 5, 8, 13, 14, 17, 26, 40, 41, 44, 53, 80, 121, 122, 125, 134, 161, 242, 364, 365, 368, 377, 404, 485, 728, 729, 730, 731, 733, 734, 737, 742, 743, 746, 755, 769, 770, 773, 782, 809, 850, 851, 854, 863, 890, 971, 1093, 1094, 1097, 1106, 1133, 1214, 1457, 1458, 1459, 1460, 1462, 1463, 1466, 1471, 1472, 1475, 1484, 1498, 1499, 1502, 1511, 1538, 1579, 1580, 1583, 1592, 1619, 1700, 1822, 1823, 1826, 1835, 1862, 1943, 2186], [1, 2, 5, 14, 41, 122, 365, 730, 731, 734, 743, 770, 851, 1094, 1459, 1460, 1463, 1472, 1499, 1580, 1823], [2, 731, 1460], [3, 4, 5, 8, 17, 44, 125, 368, 732, 733, 734, 737, 746, 773, 854, 1097, 1461, 1462, 1463, 1466, 1475, 1502, 1583, 1826], [5, 734, 1463], [], [6, 7, 8, 735, 736, 737, 1464, 1465, 1466], [], [], [9, 10, 11, 13, 14, 17, 26, 53, 134, 377, 738, 739, 740, 742, 743, 746, 755, 782, 863, 1106, 1467, 1468, 1469, 1471, 1472, 1475, 1484, 1511, 1592, 1835], [10, 11, 14, 739, 740, 743, 1468, 1469, 1472], [11, 740, 1469], [17, 746, 1475], [], [], [], [], [], [18, 19, 20, 22, 23, 26, 747, 748, 749, 751, 752, 755, 1476, 1477, 1478, 1480, 1481, 1484], [19, 20, 23, 748, 749, 752, 1477, 1478, 1481], [20, 749, 1478], [], [], [], [], [], [], [27, 28, 29, 31, 32, 35, 40, 41, 44, 53, 80, 161, 404, 756, 757, 758, 760, 761, 764, 769, 770, 773, 782, 809, 890, 1133, 1485, 1486, 1487, 1489, 1490, 1493, 1498, 1499, 1502, 1511, 1538, 1619, 1862], [28, 29, 32, 41, 757, 758, 761, 770, 1486, 1487, 1490, 1499], [29, 758, 1487], [30, 31, 32, 35, 44, 759, 760, 761, 764, 773, 1488, 1489, 1490, 1493, 1502], [32, 761, 1490], [], [33, 34, 35, 762, 763, 764, 1491, 1492, 1493], [], [], [53, 782, 1511], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [54, 55, 56, 58, 59, 62, 67, 68, 71, 80, 783, 784, 785, 787, 788, 791, 796, 797, 800, 809, 1512, 1513, 1514, 1516, 1517, 1520, 1525, 1526, 1529, 1538], [55, 56, 59, 68, 784, 785, 788, 797, 1513, 1514, 1517, 1526], [56, 785, 1514], [57, 58, 59, 62, 71, 786, 787, 788, 791, 800, 1515, 1516, 1517, 1520, 1529], [59, 788, 1517], [], [60, 61, 62, 789, 790, 791, 1518, 1519, 1520], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[81, 82, 83, 85, 86, 89, 94, 95, 98, 107, 121, 122, 125, 134, 161, 242, 485, 810, 811, 812, 814, 815, 818, 823, 824, 827, 836, 850, 851, 854, 863, 890, 971, 1214, 1539, 1540, 1541, 1543, 1544, 1547, 1552, 1553, 1556, 1565, 1579, 1580, 1583, 1592, 1619, 1700, 1943], [82, 83, 86, 95, 122, 811, 812, 815, 824, 851, 1540, 1541, 1544, 1553, 1580], [83, 812, 1541], [84, 85, 86, 89, 98, 125, 813, 814, 815, 818, 827, 854, 1542, 1543, 1544, 1547, 1556, 1583], [86, 815, 1544], [], [87, 88, 89, 816, 817, 818, 1545, 1546, 1547], [], [], [90, 91, 92, 94, 95, 98, 107, 134, 819, 820, 821, 823, 824, 827, 836, 863, 1548, 1549, 1550, 1552, 1553, 1556, 1565, 1592], [91, 92, 95, 820, 821, 824, 1549, 1550, 1553], [92, 821, 1550], [98, 827, 1556], [], [], [], [], [], [99, 100, 101, 103, 104, 107, 828, 829, 830, 832, 833, 836, 1557, 1558, 1559, 1561, 1562, 1565], [100, 101, 104, 829, 830, 833, 1558, 1559, 1562], [101, 830, 1559], [], [], [], [], [], [], [161, 890, 1619], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[162, 163, 164, 166, 167, 170, 175, 176, 179, 188, 202, 203, 206, 215, 242, 891, 892, 893, 895, 896, 899, 904, 905, 908, 917, 931, 932, 935, 944, 971, 1620, 1621, 1622, 1624, 1625, 1628, 1633, 1634, 1637, 1646, 1660, 1661, 1664, 1673, 1700], [163, 164, 167, 176, 203, 892, 893, 896, 905, 932, 1621, 1622, 1625, 1634, 1661], [164, 893, 1622], [165, 166, 167, 170, 179, 206, 894, 895, 896, 899, 908, 935, 1623, 1624, 1625, 1628, 1637, 1664], [167, 896, 1625], [], [168, 169, 170, 897, 898, 899, 1626, 1627, 1628], [], [], [171, 172, 173, 175, 176, 179, 188, 215, 900, 901, 902, 904, 905, 908, 917, 944, 1629, 1630, 1631, 1633, 1634, 1637, 1646, 1673], [172, 173, 176, 901, 902, 905, 1630, 1631, 1634], [173, 902, 1631], [179, 908, 1637], [], [], [], [], [], [180, 181, 182, 184, 185, 188, 909, 910, 911, 913, 914, 917, 1638, 1639, 1640, 1642, 1643, 1646], [181, 182, 185, 910, 911, 914, 1639, 1640, 1643], [182, 911, 1640], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[0, 1, 2, 4, 5, 8, 13, 14, 17, 26, 40, 41, 44, 53, 80, 121, 122, 125, 134, 161, 242, 243, 244, 245, 247, 248, 251, 256, 257, 260, 269, 283, 284, 287, 296, 323, 364, 365, 368, 377, 404, 485, 728, 729, 730, 731, 733, 734, 737, 742, 743, 746, 755, 769, 770, 773, 782, 809, 850, 851, 854, 863, 890, 971, 972, 973, 974, 976, 977, 980, 985, 986, 989, 998, 1012, 1013, 1016, 1025, 1052, 1093, 1094, 1097, 1106, 1133, 1214, 1457], [1, 2, 5, 14, 41, 122, 244, 245, 248, 257, 284, 365, 730, 731, 734, 743, 770, 851, 973, 974, 977, 986, 1013, 1094], [2, 245, 731, 974], [3, 4, 5, 8, 17, 44, 125, 246, 247, 248, 251, 260, 287, 368, 732, 733, 734, 737, 746, 773, 854, 975, 976, 977, 980, 989, 1016, 1097], [5, 248, 734, 977], [], [6, 7, 8, 249, 250, 251, 735, 736, 737, 978, 979, 980], [], [], [9, 10, 11, 13, 14, 17, 26, 53, 134, 252, 253, 254, 256, 257, 260, 269, 296, 377, 738, 739, 740, 742, 743, 746, 755, 782, 863, 981, 982, 983, 985, 986, 989, 998, 1025, 1106], [10, 11, 14, 253, 254, 257, 739, 740, 743, 982, 983, 986], [11, 254, 740, 983], [17, 260, 746, 989], [], [], [], [], [], [18, 19, 20, 22, 23, 26, 261, 262, 263, 265, 266, 269, 747, 748, 749, 751, 752, 755, 990, 991, 992, 994, 995, 998], [19, 20, 23, 262, 263, 266, 748, 749, 752, 991, 992, 995], [20, 263, 749, 992], [], [], [], [], [], [], [27, 28, 29, 31, 32, 35, 40, 41, 44, 53, 80, 161, 270, 271, 272, 274, 275, 278, 283, 284, 287, 296, 323, 404, 756, 757, 758, 760, 761, 764, 769, 770, 773, 782, 809, 890, 999, 1000, 1001, 1003, 1004, 1007, 1012, 1013, 1016, 1025, 1052, 1133], [28, 29, 32, 41, 271, 272, 275, 284, 757, 758, 761, 770, 1000, 1001, 1004, 1013], [29, 272, 758, 1001], [30, 31, 32, 35, 44, 273, 274, 275, 278, 287, 759, 760, 761, 764, 773, 1002, 1003, 1004, 1007, 1016], [32, 275, 761, 1004], [], [33, 34, 35, 276, 277, 278, 762, 763, 764, 1005, 1006, 1007], [], [], [53, 296, 782, 1025], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [54, 55, 56, 58, 59, 62, 67, 68, 71, 80, 297, 298, 299, 301, 302, 305, 310, 311, 314, 323, 783, 784, 785, 787, 788, 791, 796, 797, 800, 809, 1026, 1027, 1028, 1030, 1031, 1034, 1039, 1040, 1043, 1052], [55, 56, 59, 68, 298, 299, 302, 311, 784, 785, 788, 797, 1027, 1028, 1031, 1040], [56, 299, 785, 1028], [57, 58, 59, 62, 71, 300, 301, 302, 305, 314, 786, 787, 788, 791, 800, 1029, 1030, 1031, 1034, 1043], [59, 302, 788, 1031], [], [60, 61, 62, 303, 304, 305, 789, 790, 791, 1032, 1033, 1034], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[0, 1, 2, 4, 5, 8, 13, 14, 17, 26, 40, 41, 44, 53, 80, 81, 82, 83, 85, 86, 89, 94, 95, 98, 107, 121, 122, 125, 134, 161, 242, 485, 729, 730, 731, 733, 734, 737, 742, 743, 746, 755, 769, 770, 773, 782, 809, 810, 811, 812, 814, 815, 818, 823, 824, 827, 836, 850, 851, 854, 863, 890, 971, 1214], [1, 2, 5, 14, 41, 82, 83, 86, 95, 122, 730, 731, 734, 743, 770, 811, 812, 815, 824, 851], [2, 83, 731, 812], [3, 4, 5, 8, 17, 44, 84, 85, 86, 89, 98, 125, 732, 733, 734, 737, 746, 773, 813, 814, 815, 818, 827, 854], [5, 86, 734, 815], [], [6, 7, 8, 87, 88, 89, 735, 736, 737, 816, 817, 818], [], [], [9, 10, 11, 13, 14, 17, 26, 53, 90, 91, 92, 94, 95, 98, 107, 134, 738, 739, 740, 742, 743, 746, 755, 782, 819, 820, 821, 823, 824, 827, 836, 863], [10, 11, 14, 91, 92, 95, 739, 740, 743, 820, 821, 824], [11, 92, 740, 821], [17, 98, 746, 827], [], [], [], [], [], [18, 19, 20, 22, 23, 26, 99, 100, 101, 103, 104, 107, 747, 748, 749, 751, 752, 755, 828, 829, 830, 832, 833, 836], [19, 20, 23, 100, 101, 104, 748, 749, 752, 829, 830, 833], [20, 101, 749, 830], [], [], [], [], [], [], [0, 1, 2, 4, 5, 8, 13, 14, 17, 26, 27, 28, 29, 31, 32, 35, 40, 41, 44, 53, 80, 161, 729, 730, 731, 733, 734, 737, 742, 743, 746, 755, 756, 757, 758, 760, 761, 764, 769, 770, 773, 782, 809, 890], [1, 2, 5, 14, 28, 29, 32, 41, 730, 731, 734, 743, 757, 758, 761, 770], [2, 29, 731, 758], [3, 4, 5, 8, 17, 30, 31, 32, 35, 44, 732, 733, 734, 737, 746, 759, 760, 761, 764, 773], [5, 32, 734, 761], [], [6, 7, 8, 33, 34, 35, 735, 736, 737, 762, 763, 764], [], [], [0, 1, 2, 4, 5, 8, 9, 10, 11, 13, 14, 17, 26, 53, 729, 730, 731, 733, 734, 737, 738, 739, 740, 742, 743, 746, 755, 782], [1, 2, 5, 10, 11, 14, 730, 731, 734, 739, 740, 743], [2, 11, 731, 740], [0, 1, 2, 3, 4, 5, 8, 17, 729, 730, 731, 732, 733, 734, 737, 746], [0, 1, 2, 5, 729, 730, 731, 734], [2, 731], [6, 7, 8, 735, 736, 737], [], [], [18, 19, 20, 22, 23, 26, 747, 748, 749, 751, 752, 755], [19, 20, 23, 748, 749, 752], [20, 749], [], [], [], [], [], [], [54, 55, 56, 58, 59, 62, 67, 68, 71, 80, 783, 784, 785, 787, 788, 791, 796, 797, 800, 809], [55, 56, 59, 68, 784, 785, 788, 797], [56, 785], [57, 58, 59, 62, 71, 786, 787, 788, 791, 800], [59, 788], [], [60, 61, 62, 789, 790, 791], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[162, 163, 164, 166, 167, 170, 175, 176, 179, 188, 202, 203, 206, 215, 242, 891, 892, 893, 895, 896, 899, 904, 905, 908, 917, 931, 932, 935, 944, 971], [163, 164, 167, 176, 203, 892, 893, 896, 905, 932], [164, 893], [165, 166, 167, 170, 179, 206, 894, 895, 896, 899, 908, 935], [167, 896], [], [168, 169, 170, 897, 898, 899], [], [], [171, 172, 173, 175, 176, 179, 188, 215, 900, 901, 902, 904, 905, 908, 917, 944], [172, 173, 176, 901, 902, 905], [173, 902], [179, 908], [], [], [], [], [], [180, 181, 182, 184, 185, 188, 909, 910, 911, 913, 914, 917], [181, 182, 185, 910, 911, 914], [182, 911], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[0, 1, 2, 4, 5, 8, 13, 14, 17, 26, 40, 41, 44, 53, 80, 121, 122, 125, 134, 161, 242, 243, 244, 245, 247, 248, 251, 256, 257, 260, 269, 283, 284, 287, 296, 323, 364, 365, 368, 377, 404, 485, 486, 487, 488, 490, 491, 494, 499, 500, 503, 512, 526, 527, 530, 539, 566, 607, 608, 611, 620, 647, 728], [1, 2, 5, 14, 41, 122, 244, 245, 248, 257, 284, 365, 487, 488, 491, 500, 527, 608], [2, 245, 488], [3, 4, 5, 8, 17, 44, 125, 246, 247, 248, 251, 260, 287, 368, 489, 490, 491, 494, 503, 530, 611], [5, 248, 491], [], [6, 7, 8, 249, 250, 251, 492, 493, 494], [], [], [9, 10, 11, 13, 14, 17, 26, 53, 134, 252, 253, 254, 256, 257, 260, 269, 296, 377, 495, 496, 497, 499, 500, 503, 512, 539, 620], [10, 11, 14, 253, 254, 257, 496, 497, 500], [11, 254, 497], [17, 260, 503], [], [], [], [], [], [18, 19, 20, 22, 23, 26, 261, 262, 263, 265, 266, 269, 504, 505, 506, 508, 509, 512], [19, 20, 23, 262, 263, 266, 505, 506, 509], [20, 263, 506], [], [], [], [], [], [], [27, 28, 29, 31, 32, 35, 40, 41, 44, 53, 80, 161, 270, 271, 272, 274, 275, 278, 283, 284, 287, 296, 323, 404, 513, 514, 515, 517, 518, 521, 526, 527, 530, 539, 566, 647], [28, 29, 32, 41, 271, 272, 275, 284, 514, 515, 518, 527], [29, 272, 515], [30, 31, 32, 35, 44, 273, 274, 275, 278, 287, 516, 517, 518, 521, 530], [32, 275, 518], [], [33, 34, 35, 276, 277, 278, 519, 520, 521], [], [], [53, 296, 539], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [54, 55, 56, 58, 59, 62, 67, 68, 71, 80, 297, 298, 299, 301, 302, 305, 310, 311, 314, 323, 540, 541, 542, 544, 545, 548, 553, 554, 557, 566], [55, 56, 59, 68, 298, 299, 302, 311, 541, 542, 545, 554], [56, 299, 542], [57, 58, 59, 62, 71, 300, 301, 302, 305, 314, 543, 544, 545, 548, 557], [59, 302, 545], [], [60, 61, 62, 303, 304, 305, 546, 547, 548], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[0, 1, 2, 4, 5, 8, 13, 14, 17, 26, 40, 41, 44, 53, 80, 81, 82, 83, 85, 86, 89, 94, 95, 98, 107, 121, 122, 125, 134, 161, 242, 243, 244, 245, 247, 248, 251, 256, 257, 260, 269, 283, 284, 287, 296, 323, 324, 325, 326, 328, 329, 332, 337, 338, 341, 350, 364, 365, 368, 377, 404, 485], [1, 2, 5, 14, 41, 82, 83, 86, 95, 122, 244, 245, 248, 257, 284, 325, 326, 329, 338, 365], [2, 83, 245, 326], [3, 4, 5, 8, 17, 44, 84, 85, 86, 89, 98, 125, 246, 247, 248, 251, 260, 287, 327, 328, 329, 332, 341, 368], [5, 86, 248, 329], [], [6, 7, 8, 87, 88, 89, 249, 250, 251, 330, 331, 332], [], [], [9, 10, 11, 13, 14, 17, 26, 53, 90, 91, 92, 94, 95, 98, 107, 134, 252, 253, 254, 256, 257, 260, 269, 296, 333, 334, 335, 337, 338, 341, 350, 377], [10, 11, 14, 91, 92, 95, 253, 254, 257, 334, 335, 338], [11, 92, 254, 335], [17, 98, 260, 341], [], [], [], [], [], [18, 19, 20, 22, 23, 26, 99, 100, 101, 103, 104, 107, 261, 262, 263, 265, 266, 269, 342, 343, 344, 346, 347, 350], [19, 20, 23, 100, 101, 104, 262, 263, 266, 343, 344, 347], [20, 101, 263, 344], [], [], [], [], [], [], [0, 1, 2, 4, 5, 8, 13, 14, 17, 26, 27, 28, 29, 31, 32, 35, 40, 41, 44, 53, 80, 161, 243, 244, 245, 247, 248, 251, 256, 257, 260, 269, 270, 271, 272, 274, 275, 278, 283, 284, 287, 296, 323, 404], [1, 2, 5, 14, 28, 29, 32, 41, 244, 245, 248, 257, 271, 272, 275, 284], [2, 29, 245, 272], [3, 4, 5, 8, 17, 30, 31, 32, 35, 44, 246, 247, 248, 251, 260, 273, 274, 275, 278, 287], [5, 32, 248, 275], [], [6, 7, 8, 33, 34, 35, 249, 250, 251, 276, 277, 278], [], [], [0, 1, 2, 4, 5, 8, 9, 10, 11, 13, 14, 17, 26, 53, 243, 244, 245, 247, 248, 251, 252, 253, 254, 256, 257, 260, 269, 296], [1, 2, 5, 10, 11, 14, 244, 245, 248, 253, 254, 257], [2, 11, 245, 254], [0, 1, 2, 3, 4, 5, 8, 17, 243, 244, 245, 246, 247, 248, 251, 260], [0, 1, 2, 5, 243, 244, 245, 248], [2, 245], [6, 7, 8, 249, 250, 251], [], [], [18, 19, 20, 22, 23, 26, 261, 262, 263, 265, 266, 269], [19, 20, 23, 262, 263, 266], [20, 263], [], [], [], [], [], [], [54, 55, 56, 58, 59, 62, 67, 68, 71, 80, 297, 298, 299, 301, 302, 305, 310, 311, 314, 323], [55, 56, 59, 68, 298, 299, 302, 311], [56, 299], [57, 58, 59, 62, 71, 300, 301, 302, 305, 314], [59, 302], [], [60, 61, 62, 303, 304, 305], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[0, 1, 2, 4, 5, 8, 13, 14, 17, 26, 40, 41, 44, 53, 80, 81, 82, 83, 85, 86, 89, 94, 95, 98, 107, 121, 122, 125, 134, 161, 162, 163, 164, 166, 167, 170, 175, 176, 179, 188, 202, 203, 206, 215, 242], [1, 2, 5, 14, 41, 82, 83, 86, 95, 122, 163, 164, 167, 176, 203], [2, 83, 164], [3, 4, 5, 8, 17, 44, 84, 85, 86, 89, 98, 125, 165, 166, 167, 170, 179, 206], [5, 86, 167], [], [6, 7, 8, 87, 88, 89, 168, 169, 170], [], [], [9, 10, 11, 13, 14, 17, 26, 53, 90, 91, 92, 94, 95, 98, 107, 134, 171, 172, 173, 175, 176, 179, 188, 215], [10, 11, 14, 91, 92, 95, 172, 173, 176], [11, 92, 173], [17, 98, 179], [], [], [], [], [], [18, 19, 20, 22, 23, 26, 99, 100, 101, 103, 104, 107, 180, 181, 182, 184, 185, 188], [19, 20, 23, 100, 101, 104, 181, 182, 185], [20, 101, 182], [], [], [], [], [], [], [0, 1, 2, 4, 5, 8, 13, 14, 17, 26, 27, 28, 29, 31, 32, 35, 40, 41, 44, 53, 80, 81, 82, 83, 85, 86, 89, 94, 95, 98, 107, 108, 109, 110, 112, 113, 116, 121, 122, 125, 134, 161], [1, 2, 5, 14, 28, 29, 32, 41, 82, 83, 86, 95, 109, 110, 113, 122], [2, 29, 83, 110], [3, 4, 5, 8, 17, 30, 31, 32, 35, 44, 84, 85, 86, 89, 98, 111, 112, 113, 116, 125], [5, 32, 86, 113], [], [6, 7, 8, 33, 34, 35, 87, 88, 89, 114, 115, 116], [], [], [0, 1, 2, 4, 5, 8, 9, 10, 11, 13, 14, 17, 26, 53, 81, 82, 83, 85, 86, 89, 90, 91, 92, 94, 95, 98, 107, 134], [1, 2, 5, 10, 11, 14, 82, 83, 86, 91, 92, 95], [2, 11, 83, 92], [0, 1, 2, 3, 4, 5, 8, 17, 81, 82, 83, 84, 85, 86, 89, 98], [0, 1, 2, 5, 81, 82, 83, 86], [2, 83], [6, 7, 8, 87, 88, 89], [], [], [18, 19, 20, 22, 23, 26, 99, 100, 101, 103, 104, 107], [19, 20, 23, 100, 101, 104], [20, 101], [], [], [], [], [], [], [0, 1, 2, 4, 5, 8, 13, 14, 17, 26, 27, 28, 29, 31, 32, 35, 40, 41, 44, 53, 54, 55, 56, 58, 59, 62, 67, 68, 71, 80], [1, 2, 5, 14, 28, 29, 32, 41, 55, 56, 59, 68], [2, 29, 56], [3, 4, 5, 8, 17, 30, 31, 32, 35, 44, 57, 58, 59, 62, 71], [5, 32, 59], [], [6, 7, 8, 33, 34, 35, 60, 61, 62], [], [], [0, 1, 2, 4, 5, 8, 9, 10, 11, 13, 14, 17, 26, 27, 28, 29, 31, 32, 35, 36, 37, 38, 40, 41, 44, 53], [1, 2, 5, 10, 11, 14, 28, 29, 32, 37, 38, 41], [2, 11, 29, 38], [0, 1, 2, 3, 4, 5, 8, 17, 27, 28, 29, 30, 31, 32, 35, 44], [0, 1, 2, 5, 27, 28, 29, 32], [2, 29], [6, 7, 8, 33, 34, 35], [], [], [0, 1, 2, 4, 5, 8, 9, 10, 11, 13, 14, 17, 18, 19, 20, 22, 23, 26], [1, 2, 5, 10, 11, 14, 19, 20, 23], [2, 11, 20], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 17], [0, 1, 2, 5, 9, 10, 11, 14], [2, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 5], [0, 1, 2]]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
abbrev adjLit : List (List ℕ) := adjC.flatten

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def Tt : ℕ := 345324209700564493121497
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem T_ok : ∀ a < 3, ∀ b < 3, ∀ c < 3, ∀ d < 3,
    (Tt.testBit (((a * 3 + b) * 3 + c) * 3 + d) = true ↔ loc a b c d) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tabF (j a b : ℕ) : ℕ := ((List.range N).filter (fun t => Tt.testBit (((a * 3 + b) * 3 + dig t j) * 3 + dig t (j + 1)))).foldl (fun m x => m ||| 2 ^ x) 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tabL_eq : ∀ j < 6, ∀ a < 3, ∀ b < 3, tab j a b = tabF j a b := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tab_ok : ∀ j < 6, ∀ a < 3, ∀ b < 3, ∀ t < N,
    ((tab j a b).testBit t = true ↔ loc a b (dig t j) (dig t (j + 1))) := by
  intro j hj a ha b hb t ht
  rw [tabL_eq j hj a ha b hb]
  unfold tabF
  rw [testBit_foldl_lor]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_filter, List.mem_range, decide_eq_true_eq]
  rw [← T_ok a ha b hb (dig t j) (Nat.mod_lt _ (by norm_num)) (dig t (j + 1)) (Nat.mod_lt _ (by norm_num))]
  simp [ht]


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem RN_iff (s t : Fin N) :
    RN s t ↔ ∀ j < 6, loc (dig s j) (dig s (j + 1)) (dig t j) (dig t (j + 1)) := by
  constructor
  · intro h j hj
    exact h ⟨j, hj⟩
  · intro h j
    exact h j.1 j.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hR : ∀ s t : Fin N, RN s t ↔ (mask s).testBit t = true := by
  intro s t
  rw [RN_iff]
  unfold mask
  rw [testBit_foldl_land]
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rw [Nat.testBit_two_pow_sub_one]
  simp only [decide_eq_true_eq, t.2, true_and]
  apply forall_congr'; intro j; apply forall_congr'; intro hj
  exact (tab_ok j hj _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) t t.2).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hAdj : AdjOK N RN adjLit :=
  adjOK_of_chk _ RN mask adjLit hR (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a_eq (n : ℕ) : a n = ∑ s, V RN n s := by
  rw [aeq n]
  rw [Nat.card_congr (chainEquiv e0 (R' := RN) (fun a b => by simp [RN]) n), Nat.card_eq_fintype_card, cardChain]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def Dg : ℕ := 86
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hDg : ∀ l ∈ adjLit, l.length ≤ Dg := by
  intro l hl
  revert l
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hKb : Dg ^ 11 < 2 ^ 128 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hlenA : adjLit.length = N := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a_iter (n : ℕ) : a n = (iterL adjLit N n).sum := by
  rw [a_eq, sum_V_eq _ RN adjLit hAdj]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cpf : ℕ → ℕ := fun j => [0, 0, 0, 0, 2, 0, 14, 0, 0, 13, 0, 1].getD j 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cnf : ℕ → ℕ := fun j => [0, 0, 0, 0, 0, 9, 0, 5, 10, 0, 6, 0].getD j 0


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chkv : (comb N cpf (fun j => unpackN N (iterP adjLit N j)) (List.range (11 + 1)) =
    comb N cnf (fun j => unpackN N (iterP adjLit N j)) (List.range (11 + 1))) ∧
    ∀ i ∈ List.range (10 + 1), (unpackN N (iterP adjLit N i)).sum = [2187, 4699, 9786, 15830, 27738, 46023, 79226, 135959, 240780, 434193, 804400].getD i 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cc : ℕ → ℤ := fun j => (cpf j : ℤ) - cnf j

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hrec (k : ℕ) : (a (k + 11) : ℤ) = (-2 : ℤ) * a (k + 4) + (9 : ℤ) * a (k + 5) + (-14 : ℤ) * a (k + 6) + (5 : ℤ) * a (k + 7) + (10 : ℤ) * a (k + 8) + (-13 : ℤ) * a (k + 9) + (6 : ℤ) * a (k + 10) := by
  have h := rec_total RN 11 cc (h0_of_chkP _ RN adjLit hAdj Dg hDg (by decide +kernel) 11 hKb 11 (by omega) cpf cnf chkv.1) k
  have e0 : cc 0 = 0 := by simp [cc, cpf, cnf]
  have e1 : cc 1 = 0 := by simp [cc, cpf, cnf]
  have e2 : cc 2 = 0 := by simp [cc, cpf, cnf]
  have e3 : cc 3 = 0 := by simp [cc, cpf, cnf]
  have e4 : cc 4 = 2 := by simp [cc, cpf, cnf]
  have e5 : cc 5 = -9 := by simp [cc, cpf, cnf]
  have e6 : cc 6 = 14 := by simp [cc, cpf, cnf]
  have e7 : cc 7 = -5 := by simp [cc, cpf, cnf]
  have e8 : cc 8 = -10 := by simp [cc, cpf, cnf]
  have e9 : cc 9 = 13 := by simp [cc, cpf, cnf]
  have e10 : cc 10 = -6 := by simp [cc, cpf, cnf]
  have e11 : cc 11 = 1 := by simp [cc, cpf, cnf]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] at h
  simp only [a_eq]
  push_cast
  simp only [Nat.add_zero, zero_mul, zero_add] at h ⊢
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v1 : a 1 = 4699 := by
  rw [a_iter, ← unpack_iterP adjLit N Dg hlenA hDg (by decide +kernel) 11 hKb 1 (by omega)]
  exact (chkv.2 1 (by simp)).trans (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v2 : a 2 = 9786 := by
  rw [a_iter, ← unpack_iterP adjLit N Dg hlenA hDg (by decide +kernel) 11 hKb 2 (by omega)]
  exact (chkv.2 2 (by simp)).trans (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v3 : a 3 = 15830 := by
  rw [a_iter, ← unpack_iterP adjLit N Dg hlenA hDg (by decide +kernel) 11 hKb 3 (by omega)]
  exact (chkv.2 3 (by simp)).trans (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v4 : a 4 = 27738 := by
  rw [a_iter, ← unpack_iterP adjLit N Dg hlenA hDg (by decide +kernel) 11 hKb 4 (by omega)]
  exact (chkv.2 4 (by simp)).trans (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v5 : a 5 = 46023 := by
  rw [a_iter, ← unpack_iterP adjLit N Dg hlenA hDg (by decide +kernel) 11 hKb 5 (by omega)]
  exact (chkv.2 5 (by simp)).trans (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v6 : a 6 = 79226 := by
  rw [a_iter, ← unpack_iterP adjLit N Dg hlenA hDg (by decide +kernel) 11 hKb 6 (by omega)]
  exact (chkv.2 6 (by simp)).trans (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v7 : a 7 = 135959 := by
  rw [a_iter, ← unpack_iterP adjLit N Dg hlenA hDg (by decide +kernel) 11 hKb 7 (by omega)]
  exact (chkv.2 7 (by simp)).trans (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v8 : a 8 = 240780 := by
  rw [a_iter, ← unpack_iterP adjLit N Dg hlenA hDg (by decide +kernel) 11 hKb 8 (by omega)]
  exact (chkv.2 8 (by simp)).trans (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v9 : a 9 = 434193 := by
  rw [a_iter, ← unpack_iterP adjLit N Dg hlenA hDg (by decide +kernel) 11 hKb 9 (by omega)]
  exact (chkv.2 9 (by simp)).trans (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v10 : a 10 = 804400 := by
  rw [a_iter, ← unpack_iterP adjLit N Dg hlenA hDg (by decide +kernel) 11 hKb 10 (by omega)]
  exact (chkv.2 10 (by simp)).trans (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed (n : ℕ) (hn : 4 ≤ n) : (a n : ℚ) = (9 * (3271 + 441 * (-1 : ℚ) ^ n + 441 * (2 : ℚ) ^ (1 + n)) + 15178 * (n : ℚ) + 4111 * (n : ℚ) ^ 2 + 578 * (n : ℚ) ^ 3 + 35 * (n : ℚ) ^ 4) / 12 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ 10
    · interval_cases n
      · rw [v4]; norm_num
      · rw [v5]; norm_num
      · rw [v6]; norm_num
      · rw [v7]; norm_num
      · rw [v8]; norm_num
      · rw [v9]; norm_num
      · rw [v10]; norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
      have r : (a (k + 11) : ℚ) = (-2 : ℚ) * a (k + 4) + (9 : ℚ) * a (k + 5) + (-14 : ℚ) * a (k + 6) + (5 : ℚ) * a (k + 7) + (10 : ℚ) * a (k + 8) + (-13 : ℚ) * a (k + 9) + (6 : ℚ) * a (k + 10) := by exact_mod_cast hrec k
      have i4 := ih (k + 4) (by omega) (by omega)
      have i5 := ih (k + 5) (by omega) (by omega)
      have i6 := ih (k + 6) (by omega) (by omega)
      have i7 := ih (k + 7) (by omega) (by omega)
      have i8 := ih (k + 8) (by omega) (by omega)
      have i9 := ih (k + 9) (by omega) (by omega)
      have i10 := ih (k + 10) (by omega) (by omega)
      rw [r, i4, i5, i6, i7, i8, i9, i10]
      push_cast
      ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  unfold G
  apply gf_gen _ 7 10 (fun j => [(1 : ℚ), (-6 : ℚ), (13 : ℚ), (-10 : ℚ), (-5 : ℚ), (14 : ℚ), (-9 : ℚ), (2 : ℚ)].getD j 0) (fun j => [(0 : ℚ), (4699 : ℚ), (-18408 : ℚ), (18201 : ℚ), (12986 : ℚ), (-35970 : ℚ), (22238 : ℚ), (-2915 : ℚ), (-1012 : ℚ), (39 : ℚ), (2 : ℚ)].getD j 0)
  · simp [Finset.sum_range_succ, map_ofNat PowerSeries.C]
    ring
  · simp [Finset.sum_range_succ, map_ofNat PowerSeries.C]
    ring
  · norm_num
  · intro n hn
    simp only [List.getD_eq_getElem?_getD]
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp_all
  · intro n
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    · simp [Finset.sum_range_succ]
    · simp [Finset.sum_range_succ, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;> norm_num
    · simp [Finset.sum_range_succ, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;> norm_num
    · simp [Finset.sum_range_succ, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;> norm_num
    · simp [Finset.sum_range_succ, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;> norm_num
    · simp [Finset.sum_range_succ, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;> norm_num
    · simp [Finset.sum_range_succ, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;> norm_num
    · simp [Finset.sum_range_succ, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;> norm_num
    · simp [Finset.sum_range_succ, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;> norm_num
    · simp [Finset.sum_range_succ, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;> norm_num
    · simp [Finset.sum_range_succ, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;> norm_num
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      have c0 := closed (k + 11) (by omega)
      have c1 := closed (k + 10) (by omega)
      have c2 := closed (k + 9) (by omega)
      have c3 := closed (k + 8) (by omega)
      have c4 := closed (k + 7) (by omega)
      have c5 := closed (k + 6) (by omega)
      have c6 := closed (k + 5) (by omega)
      have c7 := closed (k + 4) (by omega)
      simp [c0, c1, c2, c3, c4, c5, c6, c7]
      ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem recS (n : ℕ) (hn : 11 ≤ n) : (a n : ℤ) = 6 * (a (n - 1) : ℤ) - 13 * (a (n - 2) : ℤ) + 10 * (a (n - 3) : ℤ) + 5 * (a (n - 4) : ℤ) - 14 * (a (n - 5) : ℤ) + 9 * (a (n - 6) : ℤ) - 2 * (a (n - 7) : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
  have e1 : k + 11 - 1 = k + 10 := by omega
  have e2 : k + 11 - 2 = k + 9 := by omega
  have e3 : k + 11 - 3 = k + 8 := by omega
  have e4 : k + 11 - 4 = k + 7 := by omega
  have e5 : k + 11 - 5 = k + 6 := by omega
  have e6 : k + 11 - 6 = k + 5 := by omega
  have e7 : k + 11 - 7 = k + 4 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7]
  have h : (a (k + 11) : ℚ) = 6 * (a (k + 10) : ℚ) - 13 * (a (k + 9) : ℚ) + 10 * (a (k + 8) : ℚ) + 5 * (a (k + 7) : ℚ) - 14 * (a (k + 6) : ℚ) + 9 * (a (k + 5) : ℚ) - 2 * (a (k + 4) : ℚ) := by
    rw [closed (k + 11) (by omega), closed (k + 10) (by omega), closed (k + 9) (by omega), closed (k + 8) (by omega), closed (k + 7) (by omega), closed (k + 6) (by omega), closed (k + 5) (by omega), closed (k + 4) (by omega)]
    push_cast
    ring_nf
  exact_mod_cast h

end OMA.S_oeis_a251135

theorem OMA.solution : type_of% @OMA.S_oeis_a251135.main := ⟨OMA.S_oeis_a251135.recS, OMA.S_oeis_a251135.gf, OMA.S_oeis_a251135.closed⟩
