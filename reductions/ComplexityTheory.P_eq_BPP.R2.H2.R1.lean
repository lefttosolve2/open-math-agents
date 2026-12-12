import OMAReductions.R_ComplexityTheory_P_eq_BPP_R2
import Mathlib

-- Credit: @billylubanski

/-!
# From avoiding sparse NP sets to uniform separators

A matrix of 12(n+1) independent tapes simultaneously works for every promised
input of length n with probability at least 1/2. A bad matrix has a short
certificate consisting of one input and one NP witness. H1 asks for uniform
avoidance, H2 and H3 isolate the machine constructions. The exponential
moment argument is inspired by the amplification in P_eq_BPP.R5.H1.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R2_H2_R1
open ComplexityTheory
open scoped Classical

lemma errorEstimate {T : Type} [Fintype T] (n : ℕ) (err : T → Prop) [DecidablePred err]
    (h : 3 * (Finset.univ.filter err).card ≤ Fintype.card T) :
    2 ^ (n + 1) * (Finset.univ.filter fun F : Fin (12 * (n+1)) → T =>
      6 * (n+1) ≤ (Finset.univ.filter fun i => err (F i)).card).card ≤
      Fintype.card (Fin (12 * (n+1)) → T) := by
  classical
  let m := 12 * (n+1)
  let w (t : T) := 3 * (if err t then 2 else 1 : ℕ)
  have hw : ∑ t, w t ≤ 4 * Fintype.card T := by
    have ht (t : T) : w t = 3 + 3 * (if err t then 1 else 0) := by
      unfold w
      split <;> decide
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have he : 3 * (Finset.univ.filter fun i => err i).card ≤ Fintype.card T := h
    omega
  let B := Finset.univ.filter fun F : Fin m → T =>
      6 * (n+1) ≤ (Finset.univ.filter fun i => err (F i)).card
  have lo (F : Fin m → T) (hf : F ∈ B) :
      2 ^ (n+1) * 4 ^ m ≤ ∏ i, w (F i) := by
    have he := (Finset.mem_filter.mp hf).2
    have hp : (∏ i, w (F i)) =
        3 ^ m * 2 ^ (Finset.univ.filter fun i => err (F i)).card := by
      unfold w
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
      simp
    rw [hp]
    calc
      _ ≤ 3 ^ m * 2 ^ (6 * (n+1)) := by
        dsimp [m]
        rw [pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left (by norm_num) _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)
  have all : (∑ F : Fin m → T, ∏ i, w (F i)) = (∑ t, w t) ^ m :=
    (Fintype.prod_sum (fun (_ : Fin m) t => w t)).symm.trans (by simp)
  have key : (2 ^ (n+1) * B.card) * 4 ^ m ≤ (Fintype.card T) ^ m * 4 ^ m := by
    calc
      _ = ∑ _F ∈ B, 2 ^ (n+1) * 4 ^ m := by simp; ring
      _ ≤ ∑ F ∈ B, ∏ i, w (F i) := Finset.sum_le_sum lo
      _ ≤ ∑ F : Fin m → T, ∏ i, w (F i) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ (4 * Fintype.card T) ^ m := all.trans_le (Nat.pow_le_pow_left hw m)
      _ = _ := by rw [mul_pow, mul_comm]
  rw [Fintype.card_fun, Fintype.card_fin]
  exact Nat.le_of_mul_le_mul_right key (by positivity)


/-- Escape every uniformly NP-verifiable family containing at most half
of the matrices. The algorithm sees only the length in unary. -/
def H1 : Prop :=
  ∀ (p q : Polynomial ℕ) (V : (List Bool × List Bool) × List Bool → Bool),
    IsPolyTime V →
    (∀ n, 2 * (Finset.univ.filter fun F : Fin (12 * (n+1)) → Fin (p.eval n) → Bool =>
      ∃ w : List Bool, w.length ≤ q.eval n ∧
        V ((List.replicate n false, (List.ofFn fun i => List.ofFn (F i)).flatten), w) = true).card ≤
      Fintype.card (Fin (12 * (n+1)) → Fin (p.eval n) → Bool)) →
    ∃ G : List Bool → List Bool, IsPolyTime G ∧
      ∀ n, ∃ F : Fin (12 * (n+1)) → Fin (p.eval n) → Bool,
        G (List.replicate n false) = (List.ofFn fun i => List.ofFn (F i)).flatten ∧
        ¬ ∃ w : List Bool, w.length ≤ q.eval n ∧
          V ((List.replicate n false, (List.ofFn fun i => List.ofFn (F i)).flatten), w) = true

/-- A witness gives a promised input and a certificate on its indicated side.
The verifier then counts disagreements with that side. -/
def H2 : Prop :=
  ∀ A B : DecisionProblem, A ∈ NP → B ∈ NP →
    ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R →
      ∃ (q : Polynomial ℕ) (V : (List Bool × List Bool) × List Bool → Bool),
        IsPolyTime V ∧
        ∀ n (F : Fin (12 * (n+1)) → Fin (p.eval n) → Bool),
          (∃ w : List Bool, w.length ≤ q.eval n ∧
            V ((List.replicate n false, (List.ofFn fun i => List.ofFn (F i)).flatten), w) = true) ↔
          ∃ (x : Fin n → Bool) (b : Bool),
            (if b then A else B) (List.ofFn x) = true ∧
            6 * (n+1) ≤ (Finset.univ.filter fun i =>
              R (List.ofFn x, List.ofFn (F i)) ≠ b).card

/-- A uniform polynomial-time list of tapes supports deterministic majority. -/
def H3 : Prop :=
  ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (G : List Bool → List Bool) (F : ∀ n, Fin (12 * (n+1)) → Fin (p.eval n) → Bool),
    IsPolyTime R → IsPolyTime G →
    (∀ n, G (List.replicate n false) = (List.ofFn fun i => List.ofFn (F n i)).flatten) →
    (fun x : List Bool => decide (6 * (x.length+1) <
      (Finset.univ.filter fun i => R (x, List.ofFn (F x.length i)) = true).card)) ∈ P

lemma simultaneous (n d : ℕ) (S : DecisionProblem) (R : List Bool × List Bool → Bool)
    (acc : ∀ x : Fin n → Bool,
      (2 : ℚ) / 3 ≤ ((Finset.univ.filter fun r : Fin d → Bool =>
        R (List.ofFn x, List.ofFn r) = S (List.ofFn x)).card : ℚ) / 2 ^ d) :
    ∃ U : Finset (Fin (12 * (n+1)) → Fin d → Bool),
      2 * U.card ≤ Fintype.card (Fin (12 * (n+1)) → Fin d → Bool) ∧
      ∀ F (x : Fin n → Bool), 6 * (n+1) ≤ (Finset.univ.filter fun i =>
        R (List.ofFn x, List.ofFn (F i)) ≠ S (List.ofFn x)).card → F ∈ U := by
  classical
  let E (x : Fin n → Bool) (r : Fin d → Bool) :=
    R (List.ofFn x, List.ofFn r) ≠ S (List.ofFn x)
  let B (x : Fin n → Bool) := Finset.univ.filter fun F : Fin (12 * (n+1)) → Fin d → Bool =>
    6 * (n+1) ≤ (Finset.univ.filter fun i => E x (F i)).card
  have bound (x : Fin n → Bool) :
      2 ^ (n+1) * (B x).card ≤ Fintype.card (Fin (12 * (n+1)) → Fin d → Bool) := by
    apply errorEstimate n (E x)
    let good (r : Fin d → Bool) := R (List.ofFn x, List.ofFn r) = S (List.ofFn x)
    have split : (Finset.univ.filter good).card + (Finset.univ.filter (E x)).card =
        Fintype.card (Fin d → Bool) := by
      rw [← Finset.card_univ]
      exact Finset.card_filter_add_card_filter_not good
    have a : 2 * 2 ^ d ≤ 3 * (Finset.univ.filter good).card := by
      have b := (div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) (by positivity : (0 : ℚ) < 2 ^ d)).mp (acc x)
      rw [mul_comm _ (3 : ℚ)] at b
      exact_mod_cast b
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at split ⊢
    omega
  refine ⟨Finset.univ.biUnion B, ?_, fun F x hx =>
    Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩⟩
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => bound x)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul, pow_succ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, mul_assoc] at h
  exact (Nat.mul_le_mul_left 2 (Finset.card_biUnion_le)).trans
    (Nat.le_of_mul_le_mul_left h (by positivity))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_eq_BPP_R2.H2 := by
  intro avoid verify majority A B hA hB hsep
  obtain ⟨S, ⟨p, R, hr, acc⟩, yes, no⟩ := hsep
  obtain ⟨q, V, hv, hcheck⟩ := verify A B hA hB p R hr
  have sparse : ∀ n, 2 * (Finset.univ.filter fun F : Fin (12 * (n+1)) → Fin (p.eval n) → Bool =>
      ∃ w : List Bool, w.length ≤ q.eval n ∧
        V ((List.replicate n false, (List.ofFn fun i => List.ofFn (F i)).flatten), w) = true).card ≤
      Fintype.card (Fin (12 * (n+1)) → Fin (p.eval n) → Bool) := by
    intro n
    have fixed (x : List Bool) (d : ℕ) (hd : d = p.eval x.length) :
        (2 : ℚ) / 3 ≤ ((Finset.univ.filter fun r : Fin d → Bool =>
          R (x, List.ofFn r) = S x).card : ℚ) / 2 ^ d := by
      subst d
      exact acc x
    have ac (x : Fin n → Bool) := fixed (List.ofFn x) (p.eval n) (by rw [List.length_ofFn])
    obtain ⟨U, hu, hbad⟩ := simultaneous n (p.eval n) S R ac
    refine le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)) hu
    intro F hf
    obtain ⟨x, b, hx, he⟩ := (hcheck n F).mp (Finset.mem_filter.mp hf).2
    have hb : S (List.ofFn x) = b := by
      cases b
      · exact no _ hx
      · exact yes _ hx
    apply hbad F x
    rwa [hb]
  obtain ⟨G, hg, gen⟩ := avoid p q V hv sparse
  choose F henc clean using gen
  let D : DecisionProblem := fun x => decide (6 * (x.length+1) <
    (Finset.univ.filter fun i => R (x, List.ofFn (F x.length i)) = true).card)
  have few (x : List Bool) (b : Bool) (hx : (if b then A else B) x = true) :
      (Finset.univ.filter fun i => R (x, List.ofFn (F x.length i)) ≠ b).card < 6 * (x.length+1) := by
    apply lt_of_not_ge
    intro h
    apply clean x.length
    apply (hcheck _ _).mpr
    exact ⟨x.get, b, by rwa [List.ofFn_get], by rwa [List.ofFn_get]⟩
  refine ⟨D, majority p R G F hr hg henc, ?_, ?_⟩
  · intro x hx
    have h := few x true hx
    simp only [ne_eq] at h
    have split := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => R (x, List.ofFn (F x.length i)) = true)
    simp only [Finset.card_univ, Fintype.card_fin] at split
    apply decide_eq_true
    omega
  · intro x hx
    have h := few x false hx
    simp only [ne_eq, Bool.not_eq_false] at h
    apply decide_eq_false
    omega

end OMA.R_ComplexityTheory_P_eq_BPP_R2_H2_R1

