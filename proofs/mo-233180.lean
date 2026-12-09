import OMAStatements.S_mo_233180
import Mathlib.Logic.Equiv.Defs

/-!
# Proof of MathOverflow 233180: Cocycle condition for 2-groups

Completely constructive (zero `Classical.choice`) proof using only `Mathlib.Logic.Equiv.Defs`:
1. Elementary abelian group and `GMod` arithmetic, plus a 10-line inductive skew-symmetric
   double-sum cancellation lemma `finSum_skew_zero`.
2. Simplicial face identities `faceMap_comp` from the cosimplicial identity for `faceIdx`.
3. General cochain complex identity `δ^{d+1} (δ^d ω) = 0` for all `d` and all `d`-cochains.
4. Exact compatibility with standard bar group cohomology via `simplexEdges`.
5. Explicit `d = 2` cocycle formula (Kapustin-Thorngren p. 18) via explicit 3-simplex
   construction `mkSimplex3`, and the transgression criterion for `λ(g₁, g₂) + φ(a)`.
6. Non-degenerate witnesses: `β(x, y, z) = x ∧ y ∧ z` in `H³(ℤ/2, ℤ/2)` is not a 3-coboundary
   (2-point proof at `(1, 1, 1)` and `(1, 0, 1)`), obstructing `φ = id` on `B𝔾_nt`, while
   `ω(g₁, g₂, a) = a` is a 2-cocycle on the split 2-group `B𝔾_sp`.
-/

namespace MO233180Proof

open OMA.S_mo_233180

/-! ## Section 1: Abelian Group and `GMod` Arithmetic -/

lemma ab_add_zero (A : AbGrp) (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

lemma ab_add_neg (A : AbGrp) (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add]

lemma ab_add_left_cancel (A : AbGrp) {a b c : A.carrier} (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.neg_add, A.zero_add, A.zero_add] at h1
  exact h1

lemma ab_neg_unique (A : AbGrp) {a b : A.carrier} (h : A.add a b = A.zero) : b = A.neg a := by
  apply ab_add_left_cancel A (a := a)
  rw [h, ab_add_neg]

lemma ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero :=
  (ab_neg_unique A (A.zero_add A.zero)).symm

lemma ab_neg_neg (A : AbGrp) (a : A.carrier) : A.neg (A.neg a) = a :=
  (ab_neg_unique A (A.neg_add a)).symm

lemma ab_neg_add (A : AbGrp) (a b : A.carrier) : A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply ab_neg_unique A
  calc A.add (A.add a b) (A.add (A.neg a) (A.neg b))
      = A.add (A.add a (A.neg a)) (A.add b (A.neg b)) := by
        rw [A.add_assoc, ← A.add_assoc b, A.add_comm b (A.neg a), A.add_assoc (A.neg a), ← A.add_assoc]
    _ = A.add A.zero A.zero := by rw [ab_add_neg, ab_add_neg]
    _ = A.zero := A.zero_add A.zero

lemma ab_add_comm_left (A : AbGrp) (a b c : A.carrier) :
    A.add a (A.add b c) = A.add b (A.add a c) := by
  rw [← A.add_assoc, A.add_comm a b, A.add_assoc]

lemma ab_add4 (A : AbGrp) (a b c d : A.carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ab_add_comm_left A b c d, ← A.add_assoc]

lemma gmod_act_zero {G : Grp} (M : GMod G) (g : G.carrier) : M.act g M.ab.zero = M.ab.zero := by
  have h : M.ab.add (M.act g M.ab.zero) (M.act g M.ab.zero) = M.ab.add (M.act g M.ab.zero) M.ab.zero := by
    rw [← M.act_add, M.ab.zero_add, ab_add_zero]
  exact ab_add_left_cancel M.ab h

lemma gmod_act_neg {G : Grp} (M : GMod G) (g : G.carrier) (x : M.ab.carrier) :
    M.act g (M.ab.neg x) = M.ab.neg (M.act g x) := by
  apply ab_neg_unique M.ab
  rw [← M.act_add, ab_add_neg, gmod_act_zero]

lemma gmod_act_sub {G : Grp} (M : GMod G) (g : G.carrier) (x y : M.ab.carrier) :
    M.act g (M.ab.sub x y) = M.ab.sub (M.act g x) (M.act g y) := by
  simp only [AbGrp.sub, M.act_add, gmod_act_neg]

lemma gmodHom_map_zero {G : Grp} {M N : GMod G} (φ : GModHom M N) :
    φ.toFun M.ab.zero = N.ab.zero := by
  have h : N.ab.add (φ.toFun M.ab.zero) (φ.toFun M.ab.zero) = N.ab.add (φ.toFun M.ab.zero) N.ab.zero := by
    rw [← φ.map_add, M.ab.zero_add, ab_add_zero]
  exact ab_add_left_cancel N.ab h

lemma gmodHom_map_neg {G : Grp} {M N : GMod G} (φ : GModHom M N) (x : M.ab.carrier) :
    φ.toFun (M.ab.neg x) = N.ab.neg (φ.toFun x) := by
  apply ab_neg_unique N.ab
  rw [← φ.map_add, ab_add_neg, gmodHom_map_zero]

lemma gmodHom_map_sub {G : Grp} {M N : GMod G} (φ : GModHom M N) (x y : M.ab.carrier) :
    φ.toFun (M.ab.sub x y) = N.ab.sub (φ.toFun x) (φ.toFun y) := by
  simp only [AbGrp.sub, φ.map_add, gmodHom_map_neg]

/-! ## Section 2: `altSign` and `finSum` Lemmas -/

lemma altSign_succ (A : AbGrp) (k : Nat) (x : A.carrier) :
    A.altSign (k + 1) x = A.neg (A.altSign k x) := by
  simp only [AbGrp.altSign]
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, ab_neg_neg]

lemma altSign_add (A : AbGrp) (k : Nat) (x y : A.carrier) :
    A.altSign k (A.add x y) = A.add (A.altSign k x) (A.altSign k y) := by
  simp only [AbGrp.altSign]
  by_cases h : k % 2 = 0
  · simp [h]
  · simp [h, ab_neg_add]

lemma altSign_act {G : Grp} (M : GMod G) (k : Nat) (g : G.carrier) (x : M.ab.carrier) :
    M.act g (M.ab.altSign k x) = M.ab.altSign k (M.act g x) := by
  simp only [AbGrp.altSign]
  by_cases h : k % 2 = 0
  · simp [h]
  · simp [h, gmod_act_neg]

lemma altSign_altSign (A : AbGrp) (j k : Nat) (x : A.carrier) :
    A.altSign j (A.altSign k x) = A.altSign (j + k) x := by
  simp only [AbGrp.altSign]
  by_cases hj : j % 2 = 0 <;> by_cases hk : k % 2 = 0
  · have hjk : (j + k) % 2 = 0 := by omega
    rw [if_pos hj, if_pos hk, if_pos hjk]
  · have hjk : (j + k) % 2 ≠ 0 := by omega
    rw [if_pos hj, if_neg hk, if_neg hjk]
  · have hjk : (j + k) % 2 ≠ 0 := by omega
    rw [if_neg hj, if_pos hk, if_neg hjk]
  · have hjk : (j + k) % 2 = 0 := by omega
    rw [if_neg hj, if_neg hk, if_pos hjk, ab_neg_neg]

lemma altSign_cancel_succ (A : AbGrp) (k : Nat) (x : A.carrier) :
    A.add (A.altSign k x) (A.altSign (k + 1) x) = A.zero := by
  rw [altSign_succ, ab_add_neg]

lemma finSum_congr (A : AbGrp) {n : Nat} {f g : Fin n → A.carrier} (h : ∀ i, f i = g i) :
    A.finSum n f = A.finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [AbGrp.finSum]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

lemma finSum_zero (A : AbGrp) (n : Nat) : A.finSum n (fun _ => A.zero) = A.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [AbGrp.finSum, ih, A.zero_add]

lemma finSum_add (A : AbGrp) {n : Nat} (f g : Fin n → A.carrier) :
    A.finSum n (fun i => A.add (f i) (g i)) = A.add (A.finSum n f) (A.finSum n g) := by
  induction n with
  | zero => simp only [AbGrp.finSum, A.zero_add]
  | succ n ih =>
    simp only [AbGrp.finSum, ih]
    exact ab_add4 A _ _ _ _

lemma finSum_altSign (A : AbGrp) {n : Nat} (k : Nat) (f : Fin n → A.carrier) :
    A.altSign k (A.finSum n f) = A.finSum n (fun i => A.altSign k (f i)) := by
  induction n with
  | zero =>
    simp only [AbGrp.finSum, AbGrp.altSign]
    by_cases h : k % 2 = 0
    · rw [if_pos h]
    · rw [if_neg h, ab_neg_zero]
  | succ n ih =>
    simp only [AbGrp.finSum, altSign_add, ih]

lemma finSum_act {G : Grp} (M : GMod G) {n : Nat} (g : G.carrier) (f : Fin n → M.ab.carrier) :
    M.act g (M.ab.finSum n f) = M.ab.finSum n (fun i => M.act g (f i)) := by
  induction n with
  | zero => exact gmod_act_zero M g
  | succ n ih => simp only [AbGrp.finSum, M.act_add, ih]

lemma finSum_succ_zero (A : AbGrp) {n : Nat} (f : Fin (n + 1) → A.carrier) :
    A.finSum (n + 1) f = A.add (f ⟨0, Nat.zero_lt_succ n⟩) (A.finSum n (fun i => f i.succ)) := by
  induction n with
  | zero =>
    simp only [AbGrp.finSum, A.zero_add, ab_add_zero]
  | succ n ih =>
    calc A.finSum (n + 2) f
        = A.add (A.finSum (n + 1) (fun i => f i.castSucc)) (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) := rfl
      _ = A.add (A.add (f ⟨0, Nat.zero_lt_succ (n + 1)⟩) (A.finSum n (fun i => f i.succ.castSucc)))
                (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) := by
          rw [ih (fun i => f i.castSucc)]; rfl
      _ = A.add (f ⟨0, Nat.zero_lt_succ (n + 1)⟩)
                (A.add (A.finSum n (fun i => f i.castSucc.succ))
                       (f (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).succ)) := by
          have h1 : A.finSum n (fun i => f i.succ.castSucc) =
                    A.finSum n (fun i => f i.castSucc.succ) := finSum_congr A (fun _ => rfl)
          have h2 : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).succ =
                    ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := rfl
          rw [h1, h2, A.add_assoc]
      _ = A.add (f ⟨0, Nat.zero_lt_succ (n + 1)⟩) (A.finSum (n + 1) (fun i => f i.succ)) := rfl

lemma finSum_skew_zero (A : AbGrp) (m : Nat) (f : Fin (m + 1) → Fin m → A.carrier)
    (hskew : ∀ (j : Fin (m + 1)) (k : Fin m) (hkj : k.val < j.val),
      A.add (f j k) (f k.castSucc ⟨j.val - 1, by have := j.isLt; omega⟩) = A.zero) :
    A.finSum (m + 1) (fun j => A.finSum m (fun k => f j k)) = A.zero := by
  induction m with
  | zero =>
    simp only [AbGrp.finSum, A.zero_add]
  | succ m ih =>
    calc A.finSum (m + 2) (fun j => A.finSum (m + 1) (fun k => f j k))
        = A.add
            (A.finSum (m + 1) (fun j =>
              A.add (A.finSum m (fun k => f j.castSucc k.castSucc))
                    (f j.castSucc ⟨m, Nat.lt_succ_self m⟩)))
            (A.finSum (m + 1) (fun k => f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ k)) := rfl
      _ = A.add
            (A.add (A.finSum (m + 1) (fun j => A.finSum m (fun k => f j.castSucc k.castSucc)))
                   (A.finSum (m + 1) (fun j => f j.castSucc ⟨m, Nat.lt_succ_self m⟩)))
            (A.finSum (m + 1) (fun k => f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ k)) := by
          rw [finSum_add]
      _ = A.add
            (A.finSum (m + 1) (fun j => A.finSum m (fun k => f j.castSucc k.castSucc)))
            (A.finSum (m + 1) (fun k =>
              A.add (f k.castSucc ⟨m, Nat.lt_succ_self m⟩)
                    (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ k))) := by
          rw [A.add_assoc, ← finSum_add]
      _ = A.add A.zero A.zero := by
          congr 1
          · exact ih (fun j k => f j.castSucc k.castSucc) (fun j k hkj => by
              have h := hskew j.castSucc k.castSucc hkj
              exact h)
          · have hzero : A.finSum (m + 1) (fun k =>
                A.add (f k.castSucc ⟨m, Nat.lt_succ_self m⟩)
                      (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ k)) =
                A.finSum (m + 1) (fun _ => A.zero) :=
              finSum_congr A (fun k => by
                have hk : k.val < m + 1 := k.isLt
                have h := hskew ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ k hk
                rw [A.add_comm]
                exact h)
            rw [hzero, finSum_zero]
      _ = A.zero := A.zero_add A.zero

/-! ## Section 3: Simplicial Face Identities for `B𝔾` -/

lemma faceIdx_comp {n : Nat} (i : Fin (n + 1)) (j : Fin (n + 2)) (hij : i.val < j.val)
    (x : Fin n) :
    faceIdx j (faceIdx i x) = faceIdx i.castSucc (faceIdx ⟨j.val - 1, by omega⟩ x) := by
  apply Fin.ext
  dsimp only [faceIdx]
  by_cases h1 : x.val < i.val
  · have h2 : x.val < j.val - 1 := by omega
    have h3 : x.val < j.val := by omega
    simp [h1, h2, h3]
  · by_cases h2 : x.val < j.val - 1
    · have h3 : x.val + 1 < j.val := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ (x.val + 1 < j.val) := by omega
      have h4 : ¬ (x.val + 1 < i.val) := by omega
      simp [h1, h2, h3, h4]

lemma bgSimplex_ext {G : TwoGroup} {n : Nat} {σ τ : BGSimplex G n}
    (he : σ.edge = τ.edge) (ht : σ.tri = τ.tri) : σ = τ := by
  cases σ; cases τ
  simp only at he ht
  subst he; subst ht; rfl

lemma faceMap_comp (G : TwoGroup) (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 3))
    (hij : i.val < j.val) (σ : BGSimplex G (n + 2)) :
    faceMap i (faceMap j σ) = faceMap ⟨j.val - 1, by omega⟩ (faceMap i.castSucc σ) := by
  apply bgSimplex_ext
  · funext a b
    show σ.edge (faceIdx j (faceIdx i a)) (faceIdx j (faceIdx i b)) =
         σ.edge (faceIdx i.castSucc (faceIdx ⟨j.val - 1, by omega⟩ a))
                (faceIdx i.castSucc (faceIdx ⟨j.val - 1, by omega⟩ b))
    rw [faceIdx_comp i j hij a, faceIdx_comp i j hij b]
  · funext a b c
    show σ.tri (faceIdx j (faceIdx i a)) (faceIdx j (faceIdx i b)) (faceIdx j (faceIdx i c)) =
         σ.tri (faceIdx i.castSucc (faceIdx ⟨j.val - 1, by omega⟩ a))
               (faceIdx i.castSucc (faceIdx ⟨j.val - 1, by omega⟩ b))
               (faceIdx i.castSucc (faceIdx ⟨j.val - 1, by omega⟩ c))
    rw [faceIdx_comp i j hij a, faceIdx_comp i j hij b, faceIdx_comp i j hij c]

/-! ## Section 4: Cochain Complex Identity `δ^{d+1} (δ^d ω) = 0` -/

lemma coboundary_coboundary (G : TwoGroup) (A : GMod G.pi1) (d : Nat)
    (ω : BGSimplex G d → A.ab.carrier) (σ : BGSimplex G (d + 2)) :
    coboundary A (coboundary A ω) σ = A.ab.zero := by
  -- Edge abbreviations on σ ∈ (B𝔾)_{d+2}
  let v0 : Fin (d + 3) := ⟨0, Nat.zero_lt_succ (d + 2)⟩
  let v1 : Fin (d + 3) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (d + 1))⟩
  let v2 : Fin (d + 3) := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ d))⟩
  -- Expand outer coboundary
  simp only [coboundary]
  -- Expand act g_{01} on (coboundary A ω (d_0 σ))
  rw [A.act_add, finSum_act A]
  -- Split off m = 0 (i.e. face 1) from outer finSum (d + 2)
  rw [finSum_succ_zero A.ab (n := d + 1)]
  -- Expand altSign 1 on (coboundary A ω (d_1 σ))
  rw [altSign_add, finSum_altSign]
  -- Expand altSign (m + 2) on (coboundary A ω (d_{m+2} σ)) inside finSum (d + 1)
  have htail : A.ab.finSum (d + 1) (fun m =>
      A.ab.altSign (m.succ.val + 1)
        (A.ab.add
          (A.act ((faceMap m.succ.succ σ).edge ⟨0, Nat.zero_lt_succ (d + 1)⟩
                                               ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ d)⟩)
                 (ω (faceMap ⟨0, Nat.zero_lt_succ (d + 1)⟩ (faceMap m.succ.succ σ))))
          (A.ab.finSum (d + 1) (fun k =>
            A.ab.altSign (k.val + 1) (ω (faceMap k.succ (faceMap m.succ.succ σ))))))) =
      A.ab.add
        (A.ab.finSum (d + 1) (fun m =>
          A.ab.altSign (m.val + 2)
            (A.act (σ.edge v0 v1) (ω (faceMap m.succ (faceMap ⟨0, Nat.zero_lt_succ (d + 2)⟩ σ))))))
        (A.ab.finSum (d + 1) (fun m =>
          A.ab.finSum (d + 1) (fun k =>
            A.ab.altSign (m.val + 2)
              (A.ab.altSign (k.val + 1) (ω (faceMap k.succ (faceMap m.succ.succ σ))))))) := by
    rw [← finSum_add]
    apply finSum_congr A.ab; intro m
    rw [altSign_add, finSum_altSign]
    congr 1
    have hedge01 : (faceMap m.succ.succ σ).edge ⟨0, Nat.zero_lt_succ (d + 1)⟩
        ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ d)⟩ = σ.edge v0 v1 := by
      show σ.edge (faceIdx m.succ.succ ⟨0, _⟩) (faceIdx m.succ.succ ⟨1, _⟩) = σ.edge v0 v1
      have h0 : faceIdx m.succ.succ ⟨0, Nat.zero_lt_succ (d + 1)⟩ = v0 := by
        apply Fin.ext; simp [faceIdx, v0]
      have h1 : faceIdx m.succ.succ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ d)⟩ = v1 := by
        apply Fin.ext; simp [faceIdx, v1]
      rw [h0, h1]
    have hface0m : faceMap ⟨0, Nat.zero_lt_succ (d + 1)⟩ (faceMap m.succ.succ σ) =
                   faceMap m.succ (faceMap ⟨0, Nat.zero_lt_succ (d + 2)⟩ σ) := by
      have h := faceMap_comp G d ⟨0, Nat.zero_lt_succ (d + 1)⟩ m.succ.succ (by simp) σ
      have heq : (⟨m.succ.succ.val - 1, by omega⟩ : Fin (d + 2)) = m.succ := by
        apply Fin.ext; simp
      rw [heq] at h
      exact h
    rw [hedge01, hface0m, Fin.val_succ]
  rw [htail]
  -- Now identify the 6 pieces:
  -- T1 = A.act g_{01} (A.act g_{12} (ω (d_0 d_0 σ)))
  -- T2 = ∑_k A.act g_{01} (altSign (k+1) (ω (d_{k+1} d_0 σ)))
  -- T3 = altSign 1 (A.act g_{02} (ω (d_0 d_1 σ)))
  -- T4 = ∑_k altSign 1 (altSign (k+1) (ω (d_{k+1} d_1 σ)))
  -- T5 = ∑_m altSign (m+2) (A.act g_{01} (ω (d_{m+1} d_0 σ)))
  -- T6 = ∑_m ∑_k altSign (m+2) (altSign (k+1) (ω (d_{k+1} d_{m+2} σ)))
  -- Pair 1: T1 + T3 = 0
  have h13 : A.ab.add
      (A.act (σ.edge v0 v1)
        (A.act ((faceMap ⟨0, Nat.zero_lt_succ (d + 2)⟩ σ).edge ⟨0, Nat.zero_lt_succ (d + 1)⟩
                  ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ d)⟩)
               (ω (faceMap ⟨0, Nat.zero_lt_succ (d + 1)⟩ (faceMap ⟨0, Nat.zero_lt_succ (d + 2)⟩ σ)))))
      (A.ab.altSign 1
        (A.act ((faceMap ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (d + 1))⟩ σ).edge
                  ⟨0, Nat.zero_lt_succ (d + 1)⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ d)⟩)
               (ω (faceMap ⟨0, Nat.zero_lt_succ (d + 1)⟩
                     (faceMap ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (d + 1))⟩ σ))))) = A.ab.zero := by
    have hact12 : (faceMap ⟨0, Nat.zero_lt_succ (d + 2)⟩ σ).edge ⟨0, Nat.zero_lt_succ (d + 1)⟩
        ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ d)⟩ = σ.edge v1 v2 := by
      show σ.edge (faceIdx ⟨0, _⟩ ⟨0, _⟩) (faceIdx ⟨0, _⟩ ⟨1, _⟩) = σ.edge v1 v2
      rfl
    have hact02 : (faceMap ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (d + 1))⟩ σ).edge
        ⟨0, Nat.zero_lt_succ (d + 1)⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ d)⟩ = σ.edge v0 v2 := by
      show σ.edge (faceIdx ⟨1, _⟩ ⟨0, _⟩) (faceIdx ⟨1, _⟩ ⟨1, _⟩) = σ.edge v0 v2
      rfl
    have hface01 : faceMap ⟨0, Nat.zero_lt_succ (d + 1)⟩
                     (faceMap ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (d + 1))⟩ σ) =
                   faceMap ⟨0, Nat.zero_lt_succ (d + 1)⟩
                     (faceMap ⟨0, Nat.zero_lt_succ (d + 2)⟩ σ) := by
      exact faceMap_comp G d ⟨0, Nat.zero_lt_succ (d + 1)⟩
        ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (d + 1))⟩ Nat.zero_lt_one σ
    rw [hact12, hact02, hface01, ← A.act_mul, σ.edge_cocycle v0 v1 v2 (Nat.zero_le 1) (Nat.le_succ 1)]
    exact altSign_cancel_succ A.ab 0 _
  -- Pair 2: T2 + T5 = 0
  have h25 : A.ab.add
      (A.ab.finSum (d + 1) (fun m =>
        A.act (σ.edge v0 v1) (A.ab.altSign (m.val + 1)
          (ω (faceMap m.succ (faceMap ⟨0, Nat.zero_lt_succ (d + 2)⟩ σ))))))
      (A.ab.finSum (d + 1) (fun m =>
        A.ab.altSign (m.val + 2) (A.act (σ.edge v0 v1)
          (ω (faceMap m.succ (faceMap ⟨0, Nat.zero_lt_succ (d + 2)⟩ σ)))))) = A.ab.zero := by
    rw [← finSum_add]
    have hz : A.ab.finSum (d + 1) (fun m =>
        A.ab.add
          (A.act (σ.edge v0 v1) (A.ab.altSign (m.val + 1)
            (ω (faceMap m.succ (faceMap ⟨0, Nat.zero_lt_succ (d + 2)⟩ σ)))))
          (A.ab.altSign (m.val + 2) (A.act (σ.edge v0 v1)
            (ω (faceMap m.succ (faceMap ⟨0, Nat.zero_lt_succ (d + 2)⟩ σ)))))) =
        A.ab.finSum (d + 1) (fun _ => A.ab.zero) :=
      finSum_congr A.ab (fun m => by
        rw [altSign_act]
        exact altSign_cancel_succ A.ab (m.val + 1) _)
    rw [hz, finSum_zero]
  -- Pair 3: T4 + T6 = 0 (recombined into skew-symmetric double sum over Fin (d+2) × Fin (d+1))
  have h46 : A.ab.add
      (A.ab.finSum (d + 1) (fun k =>
        A.ab.altSign 1 (A.ab.altSign (k.val + 1)
          (ω (faceMap k.succ (faceMap ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (d + 1))⟩ σ))))))
      (A.ab.finSum (d + 1) (fun m =>
        A.ab.finSum (d + 1) (fun k =>
          A.ab.altSign (m.val + 2) (A.ab.altSign (k.val + 1)
            (ω (faceMap k.succ (faceMap m.succ.succ σ))))))) = A.ab.zero := by
    let F : Fin (d + 2) → Fin (d + 1) → A.ab.carrier :=
      fun j k => A.ab.altSign (j.val + 1) (A.ab.altSign (k.val + 1) (ω (faceMap k.succ (faceMap j.succ σ))))
    have hrecomb : A.ab.finSum (d + 2) (fun j => A.ab.finSum (d + 1) (fun k => F j k)) =
        A.ab.add
          (A.ab.finSum (d + 1) (fun k =>
            A.ab.altSign 1 (A.ab.altSign (k.val + 1)
              (ω (faceMap k.succ (faceMap ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (d + 1))⟩ σ))))))
          (A.ab.finSum (d + 1) (fun m =>
            A.ab.finSum (d + 1) (fun k =>
              A.ab.altSign (m.val + 2) (A.ab.altSign (k.val + 1)
                (ω (faceMap k.succ (faceMap m.succ.succ σ))))))) := by
      rw [finSum_succ_zero A.ab]
      rfl
    rw [← hrecomb]
    apply finSum_skew_zero A.ab (d + 1) F
    intro j k hkj
    dsimp only [F]
    rw [altSign_altSign, altSign_altSign]
    have hface : faceMap k.succ (faceMap j.succ σ) =
                 faceMap (⟨j.val - 1, by omega⟩ : Fin (d + 1)).succ (faceMap k.castSucc.succ σ) := by
      have h := faceMap_comp G d k.succ j.succ (by simp; omega) σ
      have heq1 : (⟨j.succ.val - 1, by omega⟩ : Fin (d + 2)) = (⟨j.val - 1, by omega⟩ : Fin (d + 1)).succ := by
        apply Fin.ext; simp; omega
      have heq2 : k.succ.castSucc = k.castSucc.succ := by apply Fin.ext; rfl
      rw [heq1, heq2] at h
      exact h
    rw [hface]
    have hexp : j.val + 1 + (k.val + 1) = (k.castSucc.val + 1 + ((⟨j.val - 1, by omega⟩ : Fin (d + 1)).val + 1)) + 1 := by
      simp; omega
    rw [hexp, A.ab.add_comm]
    exact altSign_cancel_succ A.ab _ _
  -- Combine (T1 + T2) + ((T3 + T4) + (T5 + T6)) = (T1 + T3) + ((T2 + T5) + (T4 + T6)) = 0
  have hrearr : ∀ (t1 t2 t3 t4 t5 t6 : A.ab.carrier),
      A.ab.add (A.ab.add t1 t2) (A.ab.add (A.ab.add t3 t4) (A.ab.add t5 t6)) =
      A.ab.add (A.ab.add t1 t3) (A.ab.add (A.ab.add t2 t5) (A.ab.add t4 t6)) := by
    intro t1 t2 t3 t4 t5 t6
    calc A.ab.add (A.ab.add t1 t2) (A.ab.add (A.ab.add t3 t4) (A.ab.add t5 t6))
        = A.ab.add (A.ab.add t1 t2) (A.ab.add (A.ab.add t3 t5) (A.ab.add t4 t6)) := by
            rw [ab_add4 A.ab t3 t4 t5 t6]
      _ = A.ab.add (A.ab.add (A.ab.add t1 t2) (A.ab.add t3 t5)) (A.ab.add t4 t6) :=
            (A.ab.add_assoc _ _ _).symm
      _ = A.ab.add (A.ab.add (A.ab.add t1 t3) (A.ab.add t2 t5)) (A.ab.add t4 t6) := by
            rw [ab_add4 A.ab t1 t2 t3 t5]
      _ = A.ab.add (A.ab.add t1 t3) (A.ab.add (A.ab.add t2 t5) (A.ab.add t4 t6)) :=
            A.ab.add_assoc _ _ _
  rw [hrearr]
  simp only [Fin.succ_mk, v0, v1] at h13 h25 h46 ⊢
  rw [h13, h25, h46, A.ab.zero_add, A.ab.zero_add]

/-! ## Section 5: Exact Compatibility with Ordinary Group Cohomology -/

lemma simplexEdges_faceMap {G : TwoGroup} {d : Nat} (m : Fin (d + 2)) (σ : BGSimplex G (d + 1)) :
    simplexEdges (faceMap m σ) = barFace m (simplexEdges σ) := by
  funext i
  simp only [simplexEdges, faceMap, barFace]
  by_cases h1 : i.val + 1 < m.val
  · rw [if_pos h1]
    have ha : faceIdx m i.castSucc = i.castSucc.castSucc := by
      apply Fin.ext; dsimp [faceIdx]; rw [if_pos (by omega)]; rfl
    have hb : faceIdx m i.succ = i.castSucc.succ := by
      apply Fin.ext; dsimp [faceIdx]; rw [if_pos h1]; rfl
    rw [ha, hb]
  · rw [if_neg h1]
    by_cases h2 : i.val + 1 = m.val
    · rw [if_pos h2]
      have ha : faceIdx m i.castSucc = i.castSucc.castSucc := by
        apply Fin.ext; dsimp [faceIdx]; rw [if_pos (by omega)]; rfl
      have hb : faceIdx m i.succ = i.succ.succ := by
        apply Fin.ext; dsimp [faceIdx]; rw [if_neg (by omega)]; rfl
      rw [ha, hb]
      have hmid := σ.edge_cocycle i.castSucc.castSucc i.castSucc.succ i.succ.succ
        (by simp) (by simp)
      have hmid_eq : i.castSucc.succ = i.succ.castSucc := by apply Fin.ext; rfl
      rw [← hmid, hmid_eq]
    · rw [if_neg h2]
      have ha : faceIdx m i.castSucc = i.succ.castSucc := by
        apply Fin.ext; dsimp [faceIdx]; rw [if_neg (by omega)]; rfl
      have hb : faceIdx m i.succ = i.succ.succ := by
        apply Fin.ext; dsimp [faceIdx]; rw [if_neg (by omega)]; rfl
      rw [ha, hb]

lemma coboundary_pullback (G : TwoGroup) (A : GMod G.pi1) (d : Nat)
    (ω : (Fin d → G.pi1.carrier) → A.ab.carrier) (σ : BGSimplex G (d + 1)) :
    coboundary A (fun τ => ω (simplexEdges τ)) σ =
    barCoboundary A ω (simplexEdges σ) := by
  simp only [coboundary, barCoboundary, simplexEdges_faceMap]
  rfl

/-! ## Section 6: Explicit `d = 2` Cocycle Formula & Transgression Criterion -/

def mkSimplex3 (G : TwoGroup) (g₁ g₂ g₃ : G.pi1.carrier)
    (a₀₁₂ a₀₂₃ a₁₂₃ : G.pi2.ab.carrier) : BGSimplex G 3 where
  edge := fun i j =>
    match i.val, j.val with
    | 0, 1 => g₁
    | 1, 2 => g₂
    | 2, 3 => g₃
    | 0, 2 => G.pi1.mul g₁ g₂
    | 1, 3 => G.pi1.mul g₂ g₃
    | 0, 3 => G.pi1.mul g₁ (G.pi1.mul g₂ g₃)
    | _, _ => G.pi1.one
  edge_diag := fun i => by
    rcases i with ⟨v, hv⟩
    match v with
    | 0 | 1 | 2 | 3 => rfl
  edge_cocycle := fun i j k hij hjk => by
    rcases i with ⟨vi, hvi⟩; rcases j with ⟨vj, hvj⟩; rcases k with ⟨vk, hvk⟩
    simp only at hij hjk
    match vi, vj, vk with
    | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 0, 3
    | 1, 1, 1 | 1, 1, 2 | 1, 1, 3
    | 2, 2, 2 | 2, 2, 3 | 3, 3, 3 => exact G.pi1.one_mul _
    | 0, 1, 1 | 0, 2, 2 | 0, 3, 3
    | 1, 2, 2 | 1, 3, 3 | 2, 3, 3 => exact G.pi1.mul_one _
    | 0, 1, 2 => rfl
    | 0, 1, 3 => rfl
    | 1, 2, 3 => rfl
    | 0, 2, 3 => exact G.pi1.mul_assoc g₁ g₂ g₃
  tri := fun i j k =>
    match i.val, j.val, k.val with
    | 0, 1, 2 => a₀₁₂
    | 0, 2, 3 => a₀₂₃
    | 1, 2, 3 => a₁₂₃
    | 0, 1, 3 =>
        G.pi2.ab.add
          (G.pi2.ab.sub (G.pi2.ab.add a₀₁₂ a₀₂₃) (G.pi2.act g₁ a₁₂₃))
          (G.beta g₁ g₂ g₃)
    | _, _, _ => G.pi2.ab.zero
  tri_coherence := fun i j k l hij hjk hkl => by
    rcases i with ⟨vi, hvi⟩; rcases j with ⟨vj, hvj⟩
    rcases k with ⟨vk, hvk⟩; rcases l with ⟨vl, hvl⟩
    simp only at hij hjk hkl
    have hv0 : vi = 0 := by omega
    have hv1 : vj = 1 := by omega
    have hv2 : vk = 2 := by omega
    have hv3 : vl = 3 := by omega
    subst hv0; subst hv1; subst hv2; subst hv3
    -- Goal: (α(g₁)(a₁₂₃) - a₀₂₃) + ((a₀₁₂ + a₀₂₃ - α(g₁)(a₁₂₃) + β) - a₀₁₂) = β
    let B := G.pi2.ab
    let u := G.pi2.act g₁ a₁₂₃
    let β := G.beta g₁ g₂ g₃
    show B.add (B.sub u a₀₂₃) (B.sub (B.add (B.sub (B.add a₀₁₂ a₀₂₃) u) β) a₀₁₂) = β
    simp only [AbGrp.sub]
    calc B.add (B.add u (B.neg a₀₂₃))
               (B.add (B.add (B.add (B.add a₀₁₂ a₀₂₃) (B.neg u)) β) (B.neg a₀₁₂))
        = B.add (B.add u (B.neg a₀₂₃))
                (B.add (B.add (B.add (B.add a₀₁₂ (B.neg a₀₁₂)) a₀₂₃) (B.neg u)) β) := by
            congr 1
            rw [B.add_comm _ β, B.add_assoc β, B.add_comm β]
            congr 1
            rw [B.add_assoc (B.add a₀₁₂ a₀₂₃), B.add_comm (B.neg u) (B.neg a₀₁₂), ← B.add_assoc]
            congr 1
            rw [B.add_assoc a₀₁₂, B.add_comm a₀₂₃ (B.neg a₀₁₂), ← B.add_assoc]
      _ = B.add (B.add u (B.neg a₀₂₃)) (B.add (B.add a₀₂₃ (B.neg u)) β) := by
            rw [ab_add_neg, B.zero_add]
      _ = B.add (B.add (B.add u (B.neg u)) (B.add (B.neg a₀₂₃) a₀₂₃)) β := by
            rw [← B.add_assoc, B.add_comm a₀₂₃ (B.neg u), ab_add4 B u (B.neg a₀₂₃) (B.neg u) a₀₂₃]
      _ = B.add (B.add B.zero B.zero) β := by rw [ab_add_neg, B.neg_add]
      _ = β := by rw [B.zero_add, B.zero_add]

lemma coboundary_evalCochain2 {G : TwoGroup} (A : GMod G.pi1)
    (f : G.pi1.carrier → G.pi1.carrier → G.pi2.ab.carrier → A.ab.carrier)
    (σ : BGSimplex G 3) :
    coboundary A (evalCochain2 f) σ =
    A.ab.add
      (A.ab.sub
        (A.act (σ.edge ⟨0, by decide⟩ ⟨1, by decide⟩)
          (f (σ.edge ⟨1, by decide⟩ ⟨2, by decide⟩)
             (σ.edge ⟨2, by decide⟩ ⟨3, by decide⟩)
             (σ.tri ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩)))
        (f (σ.edge ⟨0, by decide⟩ ⟨2, by decide⟩)
           (σ.edge ⟨2, by decide⟩ ⟨3, by decide⟩)
           (σ.tri ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩)))
      (A.ab.sub
        (f (σ.edge ⟨0, by decide⟩ ⟨1, by decide⟩)
           (σ.edge ⟨1, by decide⟩ ⟨3, by decide⟩)
           (σ.tri ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩))
        (f (σ.edge ⟨0, by decide⟩ ⟨1, by decide⟩)
           (σ.edge ⟨1, by decide⟩ ⟨2, by decide⟩)
           (σ.tri ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩))) := by
  simp only [coboundary, AbGrp.finSum, AbGrp.altSign, evalCochain2, faceMap, faceIdx,
    AbGrp.sub, Fin.castSucc_mk, Fin.succ_mk]
  simp only [Nat.lt_irrefl, Nat.not_lt_zero, Nat.zero_lt_succ, Nat.succ_lt_succ_iff,
    ↓reduceIte, A.ab.zero_add]
  have h1 : (1 : Nat) % 2 ≠ 0 := by decide
  simp only [h1, ↓reduceIte]
  rw [← A.ab.add_assoc, ← A.ab.add_assoc, A.ab.add_assoc (A.ab.add _ _) _ _]

lemma isCocycle2_iff (G : TwoGroup) (A : GMod G.pi1)
    (f : G.pi1.carrier → G.pi1.carrier → G.pi2.ab.carrier → A.ab.carrier) :
    IsTwoGroupCocycle A (evalCochain2 f) ↔
    ∀ (g₁ g₂ g₃ : G.pi1.carrier) (a₀₁₂ a₀₂₃ a₁₂₃ : G.pi2.ab.carrier),
      A.ab.add
        (A.ab.sub (A.act g₁ (f g₂ g₃ a₁₂₃)) (f (G.pi1.mul g₁ g₂) g₃ a₀₂₃))
        (A.ab.sub
          (f g₁ (G.pi1.mul g₂ g₃)
            (G.pi2.ab.add
              (G.pi2.ab.sub (G.pi2.ab.add a₀₁₂ a₀₂₃) (G.pi2.act g₁ a₁₂₃))
              (G.beta g₁ g₂ g₃)))
          (f g₁ g₂ a₀₁₂)) = A.ab.zero := by
  constructor
  · intro hcoc g₁ g₂ g₃ a₀₁₂ a₀₂₃ a₁₂₃
    have h := hcoc (mkSimplex3 G g₁ g₂ g₃ a₀₁₂ a₀₂₃ a₁₂₃)
    rw [coboundary_evalCochain2] at h
    exact h
  · intro heq σ
    rw [coboundary_evalCochain2]
    let g₁ := σ.edge ⟨0, by decide⟩ ⟨1, by decide⟩
    let g₂ := σ.edge ⟨1, by decide⟩ ⟨2, by decide⟩
    let g₃ := σ.edge ⟨2, by decide⟩ ⟨3, by decide⟩
    let a₀₁₂ := σ.tri ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
    let a₀₂₃ := σ.tri ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
    let a₁₂₃ := σ.tri ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
    let a₀₁₃ := σ.tri ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
    have he02 : σ.edge ⟨0, by decide⟩ ⟨2, by decide⟩ = G.pi1.mul g₁ g₂ :=
      (σ.edge_cocycle ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)).symm
    have he13 : σ.edge ⟨1, by decide⟩ ⟨3, by decide⟩ = G.pi1.mul g₂ g₃ :=
      (σ.edge_cocycle ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)).symm
    have hcoh := σ.tri_coherence ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
      (by decide) (by decide) (by decide)
    have ha013 : a₀₁₃ = G.pi2.ab.add
        (G.pi2.ab.sub (G.pi2.ab.add a₀₁₂ a₀₂₃) (G.pi2.act g₁ a₁₂₃))
        (G.beta g₁ g₂ g₃) := by
      let B := G.pi2.ab
      let u := G.pi2.act g₁ a₁₂₃
      have h1 : B.add (B.sub u a₀₂₃) (B.sub a₀₁₃ a₀₁₂) = G.beta g₁ g₂ g₃ := hcoh
      have h2 := congrArg (B.add (B.sub (B.add a₀₁₂ a₀₂₃) u)) h1
      simp only [AbGrp.sub] at h2 ⊢
      rw [← h2]
      calc a₀₁₃
          = B.add B.zero a₀₁₃ := (B.zero_add a₀₁₃).symm
        _ = B.add (B.add B.zero B.zero) a₀₁₃ := congrArg (fun z => B.add z a₀₁₃) (B.zero_add B.zero).symm
        _ = B.add (B.add (B.add a₀₁₂ (B.neg a₀₁₂)) (B.add (B.add a₀₂₃ (B.neg a₀₂₃)) (B.add (B.neg u) u))) a₀₁₃ := by
            conv => rhs; rw [ab_add_neg, ab_add_neg, B.neg_add, B.zero_add]
        _ = B.add (B.add (B.add a₀₁₂ a₀₂₃) (B.neg u))
                  (B.add (B.add u (B.neg a₀₂₃)) (B.add a₀₁₃ (B.neg a₀₁₂))) := by
            -- Rearrange sum of 7 terms
            have hstep1 : B.add (B.add a₀₂₃ (B.neg a₀₂₃)) (B.add (B.neg u) u) =
                          B.add (B.add a₀₂₃ (B.neg u)) (B.add u (B.neg a₀₂₃)) := by
              rw [ab_add4 B a₀₂₃ (B.neg a₀₂₃) (B.neg u) u, B.add_comm (B.neg a₀₂₃) u]
            rw [hstep1]
            calc B.add (B.add (B.add a₀₁₂ (B.neg a₀₁₂))
                              (B.add (B.add a₀₂₃ (B.neg u)) (B.add u (B.neg a₀₂₃)))) a₀₁₃
                = B.add (B.add (B.add a₀₁₂ (B.add a₀₂₃ (B.neg u)))
                               (B.add (B.neg a₀₁₂) (B.add u (B.neg a₀₂₃)))) a₀₁₃ := by
                    rw [ab_add4 B a₀₁₂ (B.neg a₀₁₂) (B.add a₀₂₃ (B.neg u)) (B.add u (B.neg a₀₂₃))]
              _ = B.add (B.add (B.add a₀₁₂ a₀₂₃) (B.neg u))
                        (B.add (B.add (B.neg a₀₁₂) (B.add u (B.neg a₀₂₃))) a₀₁₃) := by
                    rw [B.add_assoc a₀₁₂ a₀₂₃ (B.neg u), B.add_assoc]
              _ = B.add (B.add (B.add a₀₁₂ a₀₂₃) (B.neg u))
                        (B.add (B.add u (B.neg a₀₂₃)) (B.add a₀₁₃ (B.neg a₀₁₂))) := by
                    congr 1
                    rw [B.add_comm (B.neg a₀₁₂), B.add_assoc, B.add_comm (B.neg a₀₁₂) a₀₁₃]
    rw [he02, he13]
    change A.ab.add (A.ab.sub (A.act g₁ (f g₂ g₃ a₁₂₃)) (f (G.pi1.mul g₁ g₂) g₃ a₀₂₃))
                    (A.ab.sub (f g₁ (G.pi1.mul g₂ g₃) a₀₁₃) (f g₁ g₂ a₀₁₂)) = A.ab.zero
    rw [ha013]
    exact heq g₁ g₂ g₃ a₀₁₂ a₀₂₃ a₁₂₃

lemma isCocycle2_split_iff (G : TwoGroup) (A : GMod G.pi1)
    (lam : G.pi1.carrier → G.pi1.carrier → A.ab.carrier) (φ : GModHom G.pi2 A) :
    IsTwoGroupCocycle A (evalCochain2 (fun g₁ g₂ a => A.ab.add (lam g₁ g₂) (φ.toFun a))) ↔
    ∀ g₁ g₂ g₃ : G.pi1.carrier,
      A.ab.add (groupCoboundary2 A lam g₁ g₂ g₃) (φ.toFun (G.beta g₁ g₂ g₃)) = A.ab.zero := by
  rw [isCocycle2_iff]
  have hident : ∀ g₁ g₂ g₃ a₀₁₂ a₀₂₃ a₁₂₃,
      A.ab.add
        (A.ab.sub
          (A.act g₁ (A.ab.add (lam g₂ g₃) (φ.toFun a₁₂₃)))
          (A.ab.add (lam (G.pi1.mul g₁ g₂) g₃) (φ.toFun a₀₂₃)))
        (A.ab.sub
          (A.ab.add (lam g₁ (G.pi1.mul g₂ g₃))
            (φ.toFun (G.pi2.ab.add
              (G.pi2.ab.sub (G.pi2.ab.add a₀₁₂ a₀₂₃) (G.pi2.act g₁ a₁₂₃))
              (G.beta g₁ g₂ g₃))))
          (A.ab.add (lam g₁ g₂) (φ.toFun a₀₁₂))) =
      A.ab.add (groupCoboundary2 A lam g₁ g₂ g₃) (φ.toFun (G.beta g₁ g₂ g₃)) := by
    intro g₁ g₂ g₃ a₀₁₂ a₀₂₃ a₁₂₃
    rw [A.act_add, φ.map_add, gmodHom_map_sub, φ.map_add, φ.map_act]
    simp only [groupCoboundary2, AbGrp.sub, ab_neg_add]
    let B := A.ab
    let l1 := A.act g₁ (lam g₂ g₃)
    let l2 := B.neg (lam (G.pi1.mul g₁ g₂) g₃)
    let l3 := lam g₁ (G.pi1.mul g₂ g₃)
    let l4 := B.neg (lam g₁ g₂)
    let p1 := A.act g₁ (φ.toFun a₁₂₃)
    let p2 := φ.toFun a₀₂₃
    let p3 := φ.toFun a₀₁₂
    let pβ := φ.toFun (G.beta g₁ g₂ g₃)
    show B.add
      (B.add (B.add l1 p1) (B.add l2 (B.neg p2)))
      (B.add (B.add l3 (B.add (B.add (B.add p3 p2) (B.neg p1)) pβ)) (B.add l4 (B.neg p3))) =
      B.add (B.add (B.add l1 l2) (B.add l3 l4)) pβ
    have hL : B.add (B.add l1 p1) (B.add l2 (B.neg p2)) =
              B.add (B.add l1 l2) (B.add p1 (B.neg p2)) := ab_add4 B l1 p1 l2 (B.neg p2)
    have hR : B.add (B.add l3 (B.add (B.add (B.add p3 p2) (B.neg p1)) pβ)) (B.add l4 (B.neg p3)) =
              B.add (B.add l3 l4) (B.add (B.add (B.add (B.add p3 p2) (B.neg p1)) pβ) (B.neg p3)) :=
      ab_add4 B l3 _ l4 (B.neg p3)
    rw [hL, hR, ab_add4 B (B.add l1 l2) _ (B.add l3 l4) _]
    congr 1
    calc B.add (B.add p1 (B.neg p2))
               (B.add (B.add (B.add (B.add p3 p2) (B.neg p1)) pβ) (B.neg p3))
        = B.add (B.add p1 (B.neg p2))
                (B.add (B.add (B.add (B.add p3 (B.neg p3)) p2) (B.neg p1)) pβ) := by
            congr 1
            rw [B.add_comm _ pβ, B.add_assoc pβ, B.add_comm pβ]
            congr 1
            rw [B.add_assoc (B.add p3 p2), B.add_comm (B.neg p1) (B.neg p3), ← B.add_assoc]
            congr 1
            rw [B.add_assoc p3, B.add_comm p2 (B.neg p3), ← B.add_assoc]
      _ = B.add (B.add p1 (B.neg p2)) (B.add (B.add p2 (B.neg p1)) pβ) := by
            rw [ab_add_neg, B.zero_add]
      _ = B.add (B.add (B.add p1 (B.neg p1)) (B.add (B.neg p2) p2)) pβ := by
            rw [← B.add_assoc, B.add_comm p2 (B.neg p1), ab_add4 B p1 (B.neg p2) (B.neg p1) p2]
      _ = pβ := by rw [ab_add_neg, B.neg_add, B.zero_add, B.zero_add]
  constructor
  · intro h g₁ g₂ g₃
    have h0 := h g₁ g₂ g₃ G.pi2.ab.zero G.pi2.ab.zero G.pi2.ab.zero
    rw [hident] at h0
    exact h0
  · intro h g₁ g₂ g₃ a₀₁₂ a₀₂₃ a₁₂₃
    rw [hident]
    exact h g₁ g₂ g₃

/-! ## Section 7: Non-Degenerate Witnesses (`ℤ/2` Non-Trivial Postnikov vs. Split 2-Group) -/

lemma betaZ2_is3Cocycle : IsGroup3Cocycle modZ2Triv betaZ2 := by
  intro g₁ g₂ g₃ g₄
  cases g₁ <;> cases g₂ <;> cases g₃ <;> cases g₄ <;> rfl

lemma betaZ2_not_coboundary :
    ¬ ∃ c : Bool → Bool → Bool, ∀ g₁ g₂ g₃,
      betaZ2 g₁ g₂ g₃ = groupCoboundary2 modZ2Triv c g₁ g₂ g₃ := by
  rintro ⟨c, hc⟩
  have h1 := hc true true true
  have h2 := hc true false true
  simp only [betaZ2, groupCoboundary2, modZ2Triv, grpZ2, abZ2, AbGrp.sub, id_eq] at h1 h2
  cases c false true <;> cases c true false <;> cases c true true <;> simp_all

lemma zeroBetaZ2_is3Cocycle : IsGroup3Cocycle modZ2Triv (fun _ _ _ => false) := by
  intro g₁ g₂ g₃ g₄
  cases g₁ <;> cases g₂ <;> cases g₃ <;> cases g₄ <;> rfl

def gmodHomIdZ2 : GModHom modZ2Triv modZ2Triv where
  toFun := id
  map_add := fun _ _ => rfl
  map_act := fun _ _ => rfl

lemma witness_nt_obstructed :
    ¬ ∃ lam : Bool → Bool → Bool,
      IsTwoGroupCocycle (G := ⟨grpZ2, modZ2Triv, betaZ2, betaZ2_is3Cocycle⟩) modZ2Triv
        (evalCochain2 (G := ⟨grpZ2, modZ2Triv, betaZ2, betaZ2_is3Cocycle⟩) (A := modZ2Triv)
          (fun g₁ g₂ a => xor (lam g₁ g₂) a)) := by
  rintro ⟨lam, hcoc⟩
  have h := (isCocycle2_split_iff ⟨grpZ2, modZ2Triv, betaZ2, betaZ2_is3Cocycle⟩
    modZ2Triv lam gmodHomIdZ2).mp hcoc
  apply betaZ2_not_coboundary
  refine ⟨lam, fun g₁ g₂ g₃ => ?_⟩
  have h1 : xor (groupCoboundary2 modZ2Triv lam g₁ g₂ g₃) (betaZ2 g₁ g₂ g₃) = false := h g₁ g₂ g₃
  cases hb : betaZ2 g₁ g₂ g₃ <;> cases hc : groupCoboundary2 modZ2Triv lam g₁ g₂ g₃ <;> simp_all

lemma witness_sp_cocycle :
    IsTwoGroupCocycle (G := ⟨grpZ2, modZ2Triv, fun _ _ _ => false, zeroBetaZ2_is3Cocycle⟩) modZ2Triv
      (evalCochain2 (G := ⟨grpZ2, modZ2Triv, fun _ _ _ => false, zeroBetaZ2_is3Cocycle⟩) (A := modZ2Triv)
        (fun _ _ a => a)) := by
  have h := (isCocycle2_split_iff ⟨grpZ2, modZ2Triv, fun _ _ _ => false, zeroBetaZ2_is3Cocycle⟩
    modZ2Triv (fun _ _ => false) gmodHomIdZ2).mpr (fun g₁ g₂ g₃ => by
      cases g₁ <;> cases g₂ <;> cases g₃ <;> rfl)
  have hfun : (fun (_ _ : grpZ2.carrier) (a : modZ2Triv.ab.carrier) =>
                modZ2Triv.ab.add false (gmodHomIdZ2.toFun a)) =
              (fun _ _ a => a) := by
    funext _ _ a; cases a <;> rfl
  rw [hfun] at h
  exact h

end MO233180Proof

theorem OMA.solution : type_of% @OMA.S_mo_233180.main := by
  refine ⟨MO233180Proof.faceMap_comp,
          MO233180Proof.coboundary_coboundary,
          MO233180Proof.coboundary_pullback,
          MO233180Proof.isCocycle2_iff,
          MO233180Proof.isCocycle2_split_iff,
          ⟨MO233180Proof.betaZ2_is3Cocycle,
           MO233180Proof.betaZ2_not_coboundary,
           MO233180Proof.witness_nt_obstructed⟩,
          ⟨MO233180Proof.zeroBetaZ2_is3Cocycle,
           MO233180Proof.witness_sp_cocycle⟩⟩
