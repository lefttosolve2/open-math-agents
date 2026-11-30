import OMAStatements.S_mo_501423
import Mathlib

/-!
# mo-501423: stacked regular tetrahedra have distinct barycenters

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/501423

The proof idea (reflection formula plus a 3-adic valuation that grows along a non-backtracking
sequence of stackings) is from RavenclawPrefect's MathOverflow answer
https://mathoverflow.net/a/502021. This file is a Lean formalization of that argument.

Proof.
1. (`core`, `stack_shape`) If `T'` is stacked on `T = {a,b,c,d}` over the face `bcd`, then
   `T' = {e,b,c,d}` with `3(e + a) = 2(b + c + d)`. Here `a-b, c-b, d-b` are linearly independent
   (their Gram matrix is positive definite), so they span `ℝ³`; writing `e - b` in this basis and
   using the three distance conditions leaves only `e = a` or the reflection.
2. Stacking is symmetric, so `S'` is reachable from `S = {p0,p1,p2,p3}`. Take the affine
   functional `f x = ⟪x - p0, p1 + p2 - p3 - p0⟫`, which takes the values `0,1,1,0` on `S`.
3. (`P`, `reach`) Every `T` reachable from `S` is `S` itself or, for some `k`, has a newest vertex
   `e` with `3^k f(e)` not an integer, `3^(k+1) f(e)` an integer, and `3^k f(x)` an integer for
   the other vertices; the predicate also remembers the previous tetrahedron, so that a stacking
   which removes the newest vertex is recognised as going back.
4. (`no_bary`) In the second case `3^k ∑_{x ∈ T} f(x)` is not an integer, while equal barycenters
   force `∑_{x ∈ T} f(x) = ∑_{x ∈ S} f(x) = 2`.
-/

open OMA.S_mo_501423

namespace OMA.P501423

/-- The integers inside `ℝ`. -/
def ZZ : Subring ℝ := (Int.castRingHom ℝ).range

lemma mem_ZZ {r : ℝ} : r ∈ ZZ ↔ ∃ n : ℤ, (n : ℝ) = r := by
  unfold ZZ
  rw [RingHom.mem_range]
  simp

lemma two_mem : (2 : ℝ) ∈ ZZ := mem_ZZ.mpr ⟨2, by norm_num⟩

lemma three_mem : (3 : ℝ) ∈ ZZ := mem_ZZ.mpr ⟨3, by norm_num⟩

lemma inner_of_dist {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y z : V} (h1 : dist x z = 1) (h2 : dist y z = 1) (h3 : dist x y = 1) :
    inner ℝ (x - z) (y - z) = 1 / 2 := by
  have e1 : ‖x - z‖ = 1 := by rw [← dist_eq_norm]; exact h1
  have e2 : ‖y - z‖ = 1 := by rw [← dist_eq_norm]; exact h2
  have e3 : ‖(x - z) - (y - z)‖ = 1 := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]; exact h3
  have h := norm_sub_sq_real (x - z) (y - z)
  rw [e1, e2, e3] at h
  linarith

lemma inner_self_of_dist {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x z : V} (h1 : dist x z = 1) : inner ℝ (x - z) (x - z) = 1 := by
  have e1 : ‖x - z‖ = 1 := by rw [← dist_eq_norm]; exact h1
  rw [real_inner_self_eq_norm_sq, e1]; norm_num

set_option maxHeartbeats 1000000 in
/-- The reflection formula: the only point other than `a` at distance `1` from `b, c, d`. -/
lemma core {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hV : Module.finrank ℝ V = 3) (a b c d e : V)
    (hab : dist a b = 1) (hac : dist a c = 1) (had : dist a d = 1)
    (hcb : dist c b = 1) (hdb : dist d b = 1) (hcd : dist c d = 1)
    (heb : dist e b = 1) (hec : dist e c = 1) (hed : dist e d = 1) (hne : e ≠ a) :
    (3 : ℝ) • (e + a) = (2 : ℝ) • (b + c + d) := by
  have hAA : inner ℝ (a - b) (a - b) = 1 := inner_self_of_dist hab
  have hBB : inner ℝ (c - b) (c - b) = 1 := inner_self_of_dist hcb
  have hCC : inner ℝ (d - b) (d - b) = 1 := inner_self_of_dist hdb
  have hEE : inner ℝ (e - b) (e - b) = 1 := inner_self_of_dist heb
  have hAB : inner ℝ (a - b) (c - b) = 1 / 2 := inner_of_dist hab hcb hac
  have hAC : inner ℝ (a - b) (d - b) = 1 / 2 := inner_of_dist hab hdb had
  have hBC : inner ℝ (c - b) (d - b) = 1 / 2 := inner_of_dist hcb hdb hcd
  have hBA : inner ℝ (c - b) (a - b) = 1 / 2 := by rw [real_inner_comm]; exact hAB
  have hCA : inner ℝ (d - b) (a - b) = 1 / 2 := by rw [real_inner_comm]; exact hAC
  have hCB : inner ℝ (d - b) (c - b) = 1 / 2 := by rw [real_inner_comm]; exact hBC
  have hEB : inner ℝ (e - b) (c - b) = 1 / 2 := inner_of_dist heb hcb hec
  have hEC : inner ℝ (e - b) (d - b) = 1 / 2 := inner_of_dist heb hdb hed
  have hli : LinearIndependent ℝ ![a - b, c - b, d - b] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hg
    have h0 : inner ℝ (g 0 • (a - b) + g 1 • (c - b) + g 2 • (d - b))
        (g 0 • (a - b) + g 1 • (c - b) + g 2 • (d - b)) = 0 := by rw [hg]; simp
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hAA, hBB, hCC, hAB, hAC, hBC, hBA, hCA, hCB] at h0
    have hq : g 0 * g 0 + g 1 * g 1 + g 2 * g 2
        + (g 0 + g 1 + g 2) * (g 0 + g 1 + g 2) = 0 := by
      linear_combination 2 * h0
    have n0 := mul_self_nonneg (g 0)
    have n1 := mul_self_nonneg (g 1)
    have n2 := mul_self_nonneg (g 2)
    have n3 := mul_self_nonneg (g 0 + g 1 + g 2)
    have k0 : g 0 * g 0 = 0 := by linarith
    have k1 : g 1 * g 1 = 0 := by linarith
    have k2 : g 2 * g 2 = 0 := by linarith
    intro i
    match i with
    | 0 => exact mul_self_eq_zero.mp k0
    | 1 => exact mul_self_eq_zero.mp k1
    | 2 => exact mul_self_eq_zero.mp k2
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by rw [hV]; norm_num)
  have hspan : Submodule.span ℝ (Set.range ![a - b, c - b, d - b]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [hV]; simp)
  have hmem : e - b ∈ Submodule.span ℝ (Set.range ![a - b, c - b, d - b]) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨co, hco⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  rw [Fin.sum_univ_three] at hco
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hco
  obtain ⟨α, hα⟩ : ∃ α, α = co 0 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = co 1 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = co 2 := ⟨_, rfl⟩
  rw [← hα, ← hβ, ← hγ] at hco
  have q1 := hEB
  have q2 := hEC
  have q3 := hEE
  rw [← hco] at q1 q2 q3
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hAA, hBB, hCC, hAB, hAC, hBC, hBA, hCA, hCB] at q1 q2 q3
  have hβγ : β = γ := by linarith
  have hβα : β = (1 - α) / 3 := by linarith
  subst hβγ
  have hα2 : (α - 1) * (α + 1) = 0 := by
    rw [hβα] at q3
    linear_combination (3 / 2 : ℝ) * q3
  have he : e = b + (α • (a - b) + β • (c - b) + β • (d - b)) := by
    rw [hco]; abel
  rcases mul_eq_zero.mp hα2 with h | h
  · exfalso
    have hα1 : α = 1 := by linarith
    have hβ0 : β = 0 := by rw [hβα, hα1]; norm_num
    apply hne
    rw [he, hα1, hβ0]
    simp
  · have hα1 : α = -1 := by linarith
    have hβ0 : β = 2 / 3 := by rw [hβα, hα1]; norm_num
    rw [he, hα1, hβ0]
    module

lemma stack_symm {T T' : Finset P3} (h : Stack T T') : Stack T' T :=
  ⟨h.2.1, h.1, by rw [Finset.inter_comm]; exact h.2.2⟩

/-- Shape of a stacking: one vertex `a` is replaced by its reflection `e`. -/
lemma stack_shape {T T' : Finset P3} (h : Stack T T') :
    ∃ a e, a ∈ T ∧ a ∉ T' ∧ e ∈ T' ∧ e ∉ T ∧ T' = insert e (T.erase a) ∧
      (T.erase a).card = 3 ∧ (3 : ℝ) • (e + a) = (2 : ℝ) • ∑ x ∈ T.erase a, x := by
  obtain ⟨⟨hc, hd⟩, ⟨hc', hd'⟩, hi⟩ := h
  have h1 : (T \ T').card = 1 := by
    have := Finset.card_sdiff_add_card_inter T T'
    omega
  have h2 : (T' \ T).card = 1 := by
    have := Finset.card_sdiff_add_card_inter T' T
    rw [Finset.inter_comm] at this
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp h2
  have haT : a ∈ T ∧ a ∉ T' := by
    have : a ∈ T \ T' := by rw [ha]; exact Finset.mem_singleton_self a
    exact Finset.mem_sdiff.mp this
  have heT : e ∈ T' ∧ e ∉ T := by
    have : e ∈ T' \ T := by rw [he]; exact Finset.mem_singleton_self e
    exact Finset.mem_sdiff.mp this
  have hE : T.erase a = T ∩ T' := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_inter]
    constructor
    · rintro ⟨hxa, hx⟩
      refine ⟨hx, ?_⟩
      by_contra hx'
      have : x ∈ T \ T' := Finset.mem_sdiff.mpr ⟨hx, hx'⟩
      rw [ha] at this
      exact hxa (Finset.mem_singleton.mp this)
    · rintro ⟨hx, hx'⟩
      exact ⟨fun hxa => haT.2 (hxa ▸ hx'), hx⟩
  have hT' : T' = insert e (T.erase a) := by
    rw [hE]
    ext x
    simp only [Finset.mem_insert, Finset.mem_inter]
    constructor
    · intro hx
      by_cases hxT : x ∈ T
      · exact Or.inr ⟨hxT, hx⟩
      · left
        have : x ∈ T' \ T := Finset.mem_sdiff.mpr ⟨hx, hxT⟩
        rw [he] at this
        exact Finset.mem_singleton.mp this
    · rintro (hxe | ⟨_, hx⟩)
      · rw [hxe]; exact heT.1
      · exact hx
  obtain ⟨b, c, d, hbc, hbd, hcd, hbcd⟩ := Finset.card_eq_three.mp hi
  have hsub : ∀ x, (x = b ∨ x = c ∨ x = d) → x ∈ T ∧ x ∈ T' := by
    intro x hx
    have : x ∈ T ∩ T' := by rw [hbcd]; simpa using hx
    exact Finset.mem_inter.mp this
  have hb := hsub b (Or.inl rfl)
  have hcm := hsub c (Or.inr (Or.inl rfl))
  have hdm := hsub d (Or.inr (Or.inr rfl))
  have nab : a ≠ b := fun h => haT.2 (h ▸ hb.2)
  have nac : a ≠ c := fun h => haT.2 (h ▸ hcm.2)
  have nad : a ≠ d := fun h => haT.2 (h ▸ hdm.2)
  have neb : e ≠ b := fun h => heT.2 (h ▸ hb.1)
  have nec : e ≠ c := fun h => heT.2 (h ▸ hcm.1)
  have ned : e ≠ d := fun h => heT.2 (h ▸ hdm.1)
  have nea : e ≠ a := fun h => heT.2 (h ▸ haT.1)
  have key := core (by simp) a b c d e (hd a haT.1 b hb.1 nab) (hd a haT.1 c hcm.1 nac)
    (hd a haT.1 d hdm.1 nad) (hd c hcm.1 b hb.1 (Ne.symm hbc)) (hd d hdm.1 b hb.1 (Ne.symm hbd))
    (hd c hcm.1 d hdm.1 hcd) (hd' e heT.1 b hb.2 neb) (hd' e heT.1 c hcm.2 nec)
    (hd' e heT.1 d hdm.2 ned) nea
  refine ⟨a, e, haT.1, haT.2, heT.1, heT.2, hT', by rw [hE]; exact hi, ?_⟩
  rw [hE, hbcd, key, Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_insert (by simp [hcd]),
    Finset.sum_singleton, add_assoc]

/-- An affine functional on `ℝ³`. -/
noncomputable def g {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (w : V) (c : ℝ) (x : V) : ℝ := inner ℝ x w - c

lemma g_sum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (w : V) (c : ℝ) (F : Finset V) :
    ∑ x ∈ F, g w c x = inner ℝ (∑ x ∈ F, x) w - F.card * c := by
  simp only [g]
  rw [Finset.sum_sub_distrib, sum_inner, Finset.sum_const, nsmul_eq_mul]

lemma g_stack {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (w : V) (c : ℝ) (a e : V) (F : Finset V)
    (h : (3 : ℝ) • (e + a) = (2 : ℝ) • ∑ x ∈ F, x) (hF : F.card = 3) :
    3 * (g w c e + g w c a) = 2 * ∑ x ∈ F, g w c x := by
  rw [g_sum, hF]
  have h' := congrArg (fun v : V => inner ℝ v w) h
  simp only [real_inner_smul_left, inner_add_left] at h'
  simp only [g]
  push_cast
  linarith

/-- `P S f k T`: `T` is at the end of a non-backtracking stacking sequence of length `k` from
`S`, with the 3-adic bookkeeping for the values of `f` on its vertices. -/
def P (S : Finset P3) (f : P3 → ℝ) : ℕ → Finset P3 → Prop
  | 0, T => T = S
  | k + 1, T => ∃ Tp e, P S f k Tp ∧ Stack Tp T ∧ e ∈ T ∧ e ∉ Tp ∧
      (3 : ℝ) ^ k * f e ∉ ZZ ∧ (3 : ℝ) ^ (k + 1) * f e ∈ ZZ ∧
      ∀ x ∈ T, x ≠ e → (3 : ℝ) ^ k * f x ∈ ZZ

lemma P_succ (S : Finset P3) (f : P3 → ℝ) (k : ℕ) (T : Finset P3) :
    P S f (k + 1) T ↔ ∃ Tp e, P S f k Tp ∧ Stack Tp T ∧ e ∈ T ∧ e ∉ Tp ∧
      (3 : ℝ) ^ k * f e ∉ ZZ ∧ (3 : ℝ) ^ (k + 1) * f e ∈ ZZ ∧
      ∀ x ∈ T, x ≠ e → (3 : ℝ) ^ k * f x ∈ ZZ := Iff.rfl

lemma step_succ {S : Finset P3} {f : P3 → ℝ}
    (hf : ∀ (a e : P3) (F : Finset P3), (3 : ℝ) • (e + a) = (2 : ℝ) • ∑ x ∈ F, x → F.card = 3 →
      3 * (f e + f a) = 2 * ∑ x ∈ F, f x)
    {k : ℕ} {T T' : Finset P3} (hP : P S f (k + 1) T) (hs : Stack T T') :
    P S f k T' ∨ P S f (k + 1 + 1) T' := by
  have hP0 := hP
  obtain ⟨Tp, e, hPp, hsp, heT, heTp, hn, hz, ho⟩ := (P_succ S f k T).mp hP
  obtain ⟨a, e', haT, haT', he'T', he'T, hT', hcard, hform⟩ := stack_shape hs
  by_cases hae : a = e
  · left
    obtain ⟨a2, e2, ha2T, ha2Tp, he2Tp, he2T, hTp, -, hform2⟩ := stack_shape (stack_symm hsp)
    have h2 : a2 = e := by
      by_contra hne
      apply heTp
      rw [hTp]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hne h.symm, heT⟩)
    rw [h2] at hform2 hTp
    rw [hae] at hform hT'
    have h3 : (3 : ℝ) • (e2 + e) = (3 : ℝ) • (e' + e) := by rw [hform2, hform]
    have h4 := smul_right_injective P3 (by norm_num : (3 : ℝ) ≠ 0) h3
    have h5 : e2 = e' := add_right_cancel h4
    rw [hT', ← h5, ← hTp]
    exact hPp
  · right
    rw [P_succ]
    have hfe := hf a e' (T.erase a) hform hcard
    have hmem : e ∈ T.erase a := Finset.mem_erase.mpr ⟨fun h => hae h.symm, heT⟩
    rw [← Finset.add_sum_erase _ f hmem] at hfe
    have hR : ∑ x ∈ (T.erase a).erase e, (3 : ℝ) ^ k * f x ∈ ZZ :=
      sum_mem (fun x hx => ho x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
        (Finset.ne_of_mem_erase hx))
    have hza : (3 : ℝ) ^ k * f a ∈ ZZ := ho a haT hae
    have key : (3 : ℝ) ^ (k + 1) * f e' = 2 * ((3 : ℝ) ^ k * f e)
        + 2 * (∑ x ∈ (T.erase a).erase e, (3 : ℝ) ^ k * f x) - 3 * ((3 : ℝ) ^ k * f a) := by
      rw [← Finset.mul_sum]
      linear_combination (3 : ℝ) ^ k * hfe
    refine ⟨T, e', hP0, hs, he'T', he'T, ?_, ?_, ?_⟩
    · intro hcontra
      have h2 : 2 * ((3 : ℝ) ^ k * f e) ∈ ZZ := by
        have : 2 * ((3 : ℝ) ^ k * f e) = (3 : ℝ) ^ (k + 1) * f e'
            - 2 * (∑ x ∈ (T.erase a).erase e, (3 : ℝ) ^ k * f x) + 3 * ((3 : ℝ) ^ k * f a) := by
          rw [key]; ring
        rw [this]
        exact add_mem (sub_mem hcontra (mul_mem two_mem hR)) (mul_mem three_mem hza)
      apply hn
      have : (3 : ℝ) ^ k * f e = (3 : ℝ) ^ (k + 1) * f e - 2 * ((3 : ℝ) ^ k * f e) := by ring
      rw [this]
      exact sub_mem hz h2
    · have : (3 : ℝ) ^ (k + 1 + 1) * f e' = 2 * ((3 : ℝ) ^ (k + 1) * f e)
          + 3 * (2 * (∑ x ∈ (T.erase a).erase e, (3 : ℝ) ^ k * f x))
          - 3 * (3 * ((3 : ℝ) ^ k * f a)) := by
        linear_combination 3 * key
      rw [this]
      exact sub_mem (add_mem (mul_mem two_mem hz) (mul_mem three_mem (mul_mem two_mem hR)))
        (mul_mem three_mem (mul_mem three_mem hza))
    · intro x hx hxe
      rw [hT'] at hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxe
      · have hxT : x ∈ T := Finset.mem_of_mem_erase h
        by_cases hxe2 : x = e
        · rw [hxe2]; exact hz
        · have : (3 : ℝ) ^ (k + 1) * f x = 3 * ((3 : ℝ) ^ k * f x) := by ring
          rw [this]
          exact mul_mem three_mem (ho x hxT hxe2)

lemma step_zero {S : Finset P3} {f : P3 → ℝ}
    (hf : ∀ (a e : P3) (F : Finset P3), (3 : ℝ) • (e + a) = (2 : ℝ) • ∑ x ∈ F, x → F.card = 3 →
      3 * (f e + f a) = 2 * ∑ x ∈ F, f x)
    (hS : ∀ x ∈ S, f x = 0 ∨ f x = 1) (hsum : ∑ x ∈ S, f x = 2)
    {T' : Finset P3} (hs : Stack S T') : P S f (0 + 1) T' := by
  obtain ⟨a, e', haT, haT', he'T', he'T, hT', hcard, hform⟩ := stack_shape hs
  have hfe := hf a e' (S.erase a) hform hcard
  have hsum' : ∑ x ∈ S.erase a, f x = 2 - f a := by
    have := Finset.add_sum_erase S f haT
    linarith
  rw [hsum'] at hfe
  rw [P_succ]
  refine ⟨S, e', rfl, hs, he'T', he'T, ?_, ?_, ?_⟩
  · intro hmem
    obtain ⟨n, hn⟩ := mem_ZZ.mp hmem
    rw [pow_zero, one_mul] at hn
    rcases hS a haT with h | h
    · rw [h] at hfe
      have h1 : (3 : ℝ) * n = 4 := by rw [hn]; linarith
      have h2 : (3 : ℤ) * n = 4 := by exact_mod_cast h1
      omega
    · rw [h] at hfe
      have h1 : (3 : ℝ) * n = -1 := by rw [hn]; linarith
      have h2 : (3 : ℤ) * n = -1 := by exact_mod_cast h1
      omega
  · rw [zero_add, pow_one]
    rcases hS a haT with h | h
    · rw [h] at hfe
      exact mem_ZZ.mpr ⟨4, by push_cast; linarith⟩
    · rw [h] at hfe
      exact mem_ZZ.mpr ⟨-1, by push_cast; linarith⟩
  · intro x hx hxe
    rw [hT'] at hx
    rw [pow_zero, one_mul]
    rcases Finset.mem_insert.mp hx with h | h
    · exact absurd h hxe
    · rcases hS x (Finset.mem_of_mem_erase h) with h0 | h0
      · rw [h0]; exact zero_mem _
      · rw [h0]; exact one_mem _

lemma reach {S : Finset P3} {f : P3 → ℝ}
    (hf : ∀ (a e : P3) (F : Finset P3), (3 : ℝ) • (e + a) = (2 : ℝ) • ∑ x ∈ F, x → F.card = 3 →
      3 * (f e + f a) = 2 * ∑ x ∈ F, f x)
    (hS : ∀ x ∈ S, f x = 0 ∨ f x = 1) (hsum : ∑ x ∈ S, f x = 2)
    {T : Finset P3} (h : Relation.ReflTransGen Stack S T) : ∃ k, P S f k T := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hs ih =>
    obtain ⟨k, hk⟩ := ih
    cases k with
    | zero =>
      have hk' : _ = S := hk
      rw [hk'] at hs
      exact ⟨0 + 1, step_zero hf hS hsum hs⟩
    | succ k =>
      rcases step_succ hf hk hs with h | h
      · exact ⟨k, h⟩
      · exact ⟨k + 1 + 1, h⟩

lemma no_bary {S : Finset P3} {f : P3 → ℝ} {k : ℕ} {T : Finset P3} (hP : P S f (k + 1) T)
    (hsumT : ∑ x ∈ T, f x = 2) : False := by
  obtain ⟨Tp, e, -, -, heT, -, hn, hz, ho⟩ := (P_succ S f k T).mp hP
  apply hn
  have h1 := Finset.add_sum_erase T f heT
  have hR : ∑ x ∈ T.erase e, (3 : ℝ) ^ k * f x ∈ ZZ :=
    sum_mem (fun x hx => ho x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))
  have : (3 : ℝ) ^ k * f e = (3 : ℝ) ^ k * 2 - ∑ x ∈ T.erase e, (3 : ℝ) ^ k * f x := by
    rw [← Finset.mul_sum]
    linear_combination (3 : ℝ) ^ k * h1 + (3 : ℝ) ^ k * hsumT
  rw [this]
  exact sub_mem (mul_mem (pow_mem three_mem k) two_mem) hR

lemma reach_symm {A B : Finset P3} (h : Relation.ReflTransGen Stack A B) :
    Relation.ReflTransGen Stack B A := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.head (stack_symm hs) ih

lemma reg_of_reach {T₀ S : Finset P3} (h0 : IsUnitRegTet T₀)
    (h : Relation.ReflTransGen Stack T₀ S) : IsUnitRegTet S := by
  induction h with
  | refl => exact h0
  | tail _ hs _ => exact hs.2.1

/-- The statement with base tetrahedron `S` itself. -/
lemma main_from {S S' : Finset P3} (hS : IsUnitRegTet S)
    (h : Relation.ReflTransGen Stack S S') (hb : barycenter S = barycenter S') : S = S' := by
  have hS' := reg_of_reach hS h
  obtain ⟨hc, hd⟩ := hS
  obtain ⟨p0, t, hp0, hins, ht⟩ := Finset.card_eq_succ.mp hc
  obtain ⟨p1, p2, p3, h12, h13, h23, ht3⟩ := Finset.card_eq_three.mp ht
  have hmem : ∀ x, x ∈ S ↔ x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 := by
    intro x; rw [← hins, ht3]; simp
  have m0 : p0 ∈ S := (hmem p0).mpr (Or.inl rfl)
  have m1 : p1 ∈ S := (hmem p1).mpr (Or.inr (Or.inl rfl))
  have m2 : p2 ∈ S := (hmem p2).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have m3 : p3 ∈ S := (hmem p3).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hp0' : ∀ x, (x = p1 ∨ x = p2 ∨ x = p3) → x ≠ p0 := by
    intro x hx hx0
    apply hp0
    rw [← hx0, ht3]
    simpa using hx
  have h10 : p1 ≠ p0 := hp0' p1 (Or.inl rfl)
  have h20 : p2 ≠ p0 := hp0' p2 (Or.inr (Or.inl rfl))
  have h30 : p3 ≠ p0 := hp0' p3 (Or.inr (Or.inr rfl))
  have d10 := hd p1 m1 p0 m0 h10
  have d20 := hd p2 m2 p0 m0 h20
  have d30 := hd p3 m3 p0 m0 h30
  have d12 := hd p1 m1 p2 m2 h12
  have d13 := hd p1 m1 p3 m3 h13
  have d23 := hd p2 m2 p3 m3 h23
  have i11 : inner ℝ (p1 - p0) (p1 - p0) = 1 := inner_self_of_dist d10
  have i22 : inner ℝ (p2 - p0) (p2 - p0) = 1 := inner_self_of_dist d20
  have i33 : inner ℝ (p3 - p0) (p3 - p0) = 1 := inner_self_of_dist d30
  have i12 : inner ℝ (p1 - p0) (p2 - p0) = 1 / 2 := inner_of_dist d10 d20 d12
  have i13 : inner ℝ (p1 - p0) (p3 - p0) = 1 / 2 := inner_of_dist d10 d30 d13
  have i23 : inner ℝ (p2 - p0) (p3 - p0) = 1 / 2 := inner_of_dist d20 d30 d23
  have i21 : inner ℝ (p2 - p0) (p1 - p0) = 1 / 2 := by rw [real_inner_comm]; exact i12
  have i31 : inner ℝ (p3 - p0) (p1 - p0) = 1 / 2 := by rw [real_inner_comm]; exact i13
  have i32 : inner ℝ (p3 - p0) (p2 - p0) = 1 / 2 := by rw [real_inner_comm]; exact i23
  obtain ⟨w, hw⟩ : ∃ w : P3, w = (p1 - p0) + (p2 - p0) - (p3 - p0) := ⟨_, rfl⟩
  obtain ⟨f, hfdef⟩ : ∃ f : P3 → ℝ, f = g w (inner ℝ p0 w) := ⟨_, rfl⟩
  have hfx : ∀ x, f x = inner ℝ (x - p0) (p1 - p0) + inner ℝ (x - p0) (p2 - p0)
      - inner ℝ (x - p0) (p3 - p0) := by
    intro x
    rw [hfdef]
    simp only [g]
    rw [← inner_sub_left, hw, inner_sub_right, inner_add_right]
  have f0 : f p0 = 0 := by rw [hfx]; simp
  have f1 : f p1 = 1 := by rw [hfx, i11, i12, i13]; norm_num
  have f2 : f p2 = 1 := by rw [hfx, i21, i22, i23]; norm_num
  have f3 : f p3 = 0 := by rw [hfx, i31, i32, i33]; norm_num
  have hf : ∀ (a e : P3) (F : Finset P3), (3 : ℝ) • (e + a) = (2 : ℝ) • ∑ x ∈ F, x →
      F.card = 3 → 3 * (f e + f a) = 2 * ∑ x ∈ F, f x := by
    intro a e F h1 h2
    rw [hfdef]
    exact g_stack w _ a e F h1 h2
  have hSv : ∀ x ∈ S, f x = 0 ∨ f x = 1 := by
    intro x hx
    rcases (hmem x).mp hx with h | h | h | h
    · rw [h]; exact Or.inl f0
    · rw [h]; exact Or.inr f1
    · rw [h]; exact Or.inr f2
    · rw [h]; exact Or.inl f3
  have hsum : ∑ x ∈ S, f x = 2 := by
    rw [← hins, Finset.sum_insert hp0, ht3, Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton, f0, f1, f2, f3]
    norm_num
  obtain ⟨k, hk⟩ := reach hf hSv hsum h
  cases k with
  | zero => exact (show S' = S from hk).symm
  | succ k =>
    exfalso
    apply no_bary hk
    have hsumeq : ∑ x ∈ S, x = ∑ x ∈ S', x := by
      unfold barycenter at hb
      exact smul_right_injective P3 (by norm_num : (1 / 4 : ℝ) ≠ 0) hb
    have e1 : ∑ x ∈ S', f x = ∑ x ∈ S, f x := by
      rw [hfdef, g_sum, g_sum, hsumeq, hc, hS'.1]
    rw [e1, hsum]

end OMA.P501423

theorem OMA.solution : type_of% @OMA.S_mo_501423.main := by
  intro T₀ hT₀ S S' hS hS' hb
  have hreg := OMA.P501423.reg_of_reach hT₀ hS
  have hback : Relation.ReflTransGen OMA.S_mo_501423.Stack S T₀ :=
    OMA.P501423.reach_symm hS
  exact OMA.P501423.main_from hreg (hback.trans hS') hb
