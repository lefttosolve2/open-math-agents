import OMAStatements.S_mo_281382
import Mathlib

/-!
# Proof of mo-281382

Verifies all seven exact lattice-point counts on the Schinzel circles by
clearing denominators in `ℚ` to bound `x, y ∈ [-N, N]` (`N ≤ 24`), identifying
`pts` with a duplicate-free computed `List (ℤ × ℤ)` (`circleList`), and evaluating
the resulting list lengths via `decide +kernel`.
-/

namespace OMA.P_mo_281382

open OMA.S_mo_281382

private def rng (N : ℕ) : List ℤ :=
  (List.range (2 * N + 1)).map fun i : ℕ => (i : ℤ) - N

private lemma rng_nodup (N : ℕ) : (rng N).Nodup := by
  unfold rng
  refine List.Nodup.map ?_ List.nodup_range
  intro i j h
  dsimp only at h
  omega

private lemma mem_rng_iff {N : ℕ} {t : ℤ} :
    t ∈ rng N ↔ -(N : ℤ) ≤ t ∧ t ≤ (N : ℤ) := by
  unfold rng
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨(t + N).toNat, List.mem_range.mpr (by omega), by omega⟩

private def circleList (a b r2 d : ℤ) (N : ℕ) : List (ℤ × ℤ) :=
  (rng N).flatMap fun x =>
    (rng N).filterMap fun y =>
      if (d * x - a) ^ 2 + (d * y - b) ^ 2 = r2 then some (x, y) else none

private lemma circleList_nodup (a b r2 d : ℤ) (N : ℕ) :
    (circleList a b r2 d N).Nodup := by
  unfold circleList
  rw [List.nodup_flatMap]
  constructor
  · intro x _
    have hinj : Function.Injective (fun y : ℤ => (x, y)) := fun _ _ h => (Prod.ext_iff.mp h).2
    have hmap :
        ((rng N).filterMap fun y =>
          if (d * x - a) ^ 2 + (d * y - b) ^ 2 = r2 then some (x, y) else none) =
        ((rng N).filter fun y =>
          decide ((d * x - a) ^ 2 + (d * y - b) ^ 2 = r2)).map (fun y => (x, y)) := by
      induction rng N with
      | nil => rfl
      | cons y ys ih =>
          by_cases h : (d * x - a) ^ 2 + (d * y - b) ^ 2 = r2
          · simp [h, ih]
          · simp [h, ih]
    rw [hmap]
    exact ((rng_nodup N).filter _).map hinj
  · refine List.Pairwise.imp ?_ (rng_nodup N)
    intro x₁ x₂ hne z hz₁ hz₂
    rw [List.mem_filterMap] at hz₁ hz₂
    rcases hz₁ with ⟨y₁, _, hy₁⟩
    rcases hz₂ with ⟨y₂, _, hy₂⟩
    by_cases h₁ : (d * x₁ - a) ^ 2 + (d * y₁ - b) ^ 2 = r2
    · rw [if_pos h₁] at hy₁
      obtain h1eq := Option.some.inj hy₁
      by_cases h₂ : (d * x₂ - a) ^ 2 + (d * y₂ - b) ^ 2 = r2
      · rw [if_pos h₂] at hy₂
        obtain h2eq := Option.some.inj hy₂
        have hx : x₁ = x₂ := (Prod.ext_iff.mp (h1eq.trans h2eq.symm)).1
        exact hne hx
      · rw [if_neg h₂] at hy₂
        simp at hy₂
    · rw [if_neg h₁] at hy₁
      simp at hy₁

private lemma mem_circleList_iff {a b r2 d : ℤ} {N : ℕ} {p : ℤ × ℤ} :
    p ∈ circleList a b r2 d N ↔
      -(N : ℤ) ≤ p.1 ∧ p.1 ≤ (N : ℤ) ∧ -(N : ℤ) ≤ p.2 ∧ p.2 ≤ (N : ℤ) ∧
        (d * p.1 - a) ^ 2 + (d * p.2 - b) ^ 2 = r2 := by
  unfold circleList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hp⟩
    rw [List.mem_filterMap] at hp
    rcases hp with ⟨y, hy, hxy⟩
    by_cases heq : (d * x - a) ^ 2 + (d * y - b) ^ 2 = r2
    · rw [if_pos heq] at hxy
      obtain rfl := Option.some.inj hxy
      rcases mem_rng_iff.mp hx with ⟨hx1, hx2⟩
      rcases mem_rng_iff.mp hy with ⟨hy1, hy2⟩
      exact ⟨hx1, hx2, hy1, hy2, heq⟩
    · rw [if_neg heq] at hxy
      simp at hxy
  · rintro ⟨hx1, hx2, hy1, hy2, heq⟩
    refine ⟨p.1, mem_rng_iff.mpr ⟨hx1, hx2⟩, List.mem_filterMap.mpr ?_⟩
    refine ⟨p.2, mem_rng_iff.mpr ⟨hy1, hy2⟩, ?_⟩
    simp [heq]

private lemma ncard_of_circle {cx cy r2 : ℚ} {a b r2z d : ℤ} {N k : ℕ}
    (_hd : (d : ℚ) ≠ 0)
    (heq : ∀ p : ℤ × ℤ,
      (((p.1 : ℚ) - cx) ^ 2 + ((p.2 : ℚ) - cy) ^ 2 = r2) ↔
        (d * p.1 - a) ^ 2 + (d * p.2 - b) ^ 2 = r2z)
    (hbound : ∀ p : ℤ × ℤ,
      (d * p.1 - a) ^ 2 + (d * p.2 - b) ^ 2 = r2z →
        -(N : ℤ) ≤ p.1 ∧ p.1 ≤ (N : ℤ) ∧ -(N : ℤ) ≤ p.2 ∧ p.2 ≤ (N : ℤ))
    (hlen : (circleList a b r2z d N).length = k) :
    (pts (cx, cy) r2).ncard = k := by
  classical
  let L := circleList a b r2z d N
  have hset : pts (cx, cy) r2 = (L.toFinset : Set (ℤ × ℤ)) := by
    ext p
    simp only [pts, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, L, mem_circleList_iff,
      heq p]
    constructor
    · intro h
      rcases hbound p h with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, h4, h⟩
    · rintro ⟨_, _, _, _, h⟩
      exact h
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup (circleList_nodup a b r2z d N),
    hlen]

private lemma len1 : (circleList 1 1 2 2 2).length = 4 := by decide
private lemma len2 : (circleList 1 1 1250 6 6).length = 5 := by decide
private lemma len3 : (circleList 1 0 25 2 3).length = 6 := by decide
private lemma len4 : (circleList 9 5 276250 22 24).length = 7 := by decide +kernel
private lemma len5 : (circleList 1 1 10 2 2).length = 8 := by decide
private lemma len6 : (circleList 1 1 8450 6 15).length = 9 := by decide +kernel
private lemma len7 : (circleList 1 0 625 2 13).length = 10 := by decide +kernel

private lemma axis_bound {d a r2z x : ℤ} {N : ℕ}
    (hx : (d * x - a) ^ 2 ≤ r2z) (hd : 0 ≤ d)
    (hlo_neg : d * (-(N : ℤ) - 1) - a ≤ 0) (hlo_sq : r2z < (d * (-(N : ℤ) - 1) - a) ^ 2)
    (hhi_pos : 0 ≤ d * ((N : ℤ) + 1) - a) (hhi_sq : r2z < (d * ((N : ℤ) + 1) - a) ^ 2) :
    -(N : ℤ) ≤ x ∧ x ≤ (N : ℤ) := by
  constructor
  · by_contra hlt
    have hle : x ≤ -(N : ℤ) - 1 := by omega
    have hdiff : d * x - a ≤ d * (-(N : ℤ) - 1) - a := by nlinarith
    nlinarith
  · by_contra hlt
    have hge : (N : ℤ) + 1 ≤ x := by omega
    have hdiff : d * ((N : ℤ) + 1) - a ≤ d * x - a := by nlinarith
    nlinarith

private lemma pair_bound {d a b r2z : ℤ} {N : ℕ} {p : ℤ × ℤ}
    (h : (d * p.1 - a) ^ 2 + (d * p.2 - b) ^ 2 = r2z) (hd : 0 ≤ d)
    (ha_neg : d * (-(N : ℤ) - 1) - a ≤ 0) (ha_lo : r2z < (d * (-(N : ℤ) - 1) - a) ^ 2)
    (ha_pos : 0 ≤ d * ((N : ℤ) + 1) - a) (ha_hi : r2z < (d * ((N : ℤ) + 1) - a) ^ 2)
    (hb_neg : d * (-(N : ℤ) - 1) - b ≤ 0) (hb_lo : r2z < (d * (-(N : ℤ) - 1) - b) ^ 2)
    (hb_pos : 0 ≤ d * ((N : ℤ) + 1) - b) (hb_hi : r2z < (d * ((N : ℤ) + 1) - b) ^ 2) :
    -(N : ℤ) ≤ p.1 ∧ p.1 ≤ (N : ℤ) ∧ -(N : ℤ) ≤ p.2 ∧ p.2 ≤ (N : ℤ) := by
  have h1 : (d * p.1 - a) ^ 2 ≤ r2z := by
    have := sq_nonneg (d * p.2 - b)
    linarith
  have h2 : (d * p.2 - b) ^ 2 ≤ r2z := by
    have := sq_nonneg (d * p.1 - a)
    linarith
  have hx := axis_bound h1 hd ha_neg ha_lo ha_pos ha_hi
  have hy := axis_bound h2 hd hb_neg hb_lo hb_pos hb_hi
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

theorem main_proof :
    (pts (1/2, 1/2) (1/2)).ncard = 4 ∧
    (pts (1/6, 1/6) (625/18)).ncard = 5 ∧
    (pts (1/2, 0) (25/4)).ncard = 6 ∧
    (pts (9/22, 5/22) (138125/242)).ncard = 7 ∧
    (pts (1/2, 1/2) (5/2)).ncard = 8 ∧
    (pts (1/6, 1/6) (4225/18)).ncard = 9 ∧
    (pts (1/2, 0) (625/4)).ncard = 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ncard_of_circle (by norm_num) (fun p => ?_) (fun p h => ?_) len1
    · constructor <;> intro h
      · have hq : ((2 * p.1 - 1 : ℤ) : ℚ) ^ 2 + ((2 * p.2 - 1 : ℤ) : ℚ) ^ 2 = (2 : ℤ) := by
          push_cast; linarith
        exact_mod_cast hq
      · have hq : (((2 * p.1 - 1) ^ 2 + (2 * p.2 - 1) ^ 2 : ℤ) : ℚ) = (2 : ℚ) := by
          exact_mod_cast h
        push_cast at hq; linarith
    · exact pair_bound h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine ncard_of_circle (by norm_num) (fun p => ?_) (fun p h => ?_) len2
    · constructor <;> intro h
      · have hq : ((6 * p.1 - 1 : ℤ) : ℚ) ^ 2 + ((6 * p.2 - 1 : ℤ) : ℚ) ^ 2 = (1250 : ℤ) := by
          push_cast; linarith
        exact_mod_cast hq
      · have hq : (((6 * p.1 - 1) ^ 2 + (6 * p.2 - 1) ^ 2 : ℤ) : ℚ) = (1250 : ℚ) := by
          exact_mod_cast h
        push_cast at hq; linarith
    · exact pair_bound h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine ncard_of_circle (by norm_num) (fun p => ?_) (fun p h => ?_) len3
    · constructor <;> intro h
      · have hq : ((2 * p.1 - 1 : ℤ) : ℚ) ^ 2 + ((2 * p.2 - 0 : ℤ) : ℚ) ^ 2 = (25 : ℤ) := by
          push_cast; linarith
        exact_mod_cast hq
      · have hq : (((2 * p.1 - 1) ^ 2 + (2 * p.2 - 0) ^ 2 : ℤ) : ℚ) = (25 : ℚ) := by
          exact_mod_cast h
        push_cast at hq; linarith
    · exact pair_bound h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine ncard_of_circle (by norm_num) (fun p => ?_) (fun p h => ?_) len4
    · constructor <;> intro h
      · have hq : ((22 * p.1 - 9 : ℤ) : ℚ) ^ 2 + ((22 * p.2 - 5 : ℤ) : ℚ) ^ 2 = (276250 : ℤ) := by
          push_cast; linarith
        exact_mod_cast hq
      · have hq : (((22 * p.1 - 9) ^ 2 + (22 * p.2 - 5) ^ 2 : ℤ) : ℚ) = (276250 : ℚ) := by
          exact_mod_cast h
        push_cast at hq; linarith
    · exact pair_bound h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine ncard_of_circle (by norm_num) (fun p => ?_) (fun p h => ?_) len5
    · constructor <;> intro h
      · have hq : ((2 * p.1 - 1 : ℤ) : ℚ) ^ 2 + ((2 * p.2 - 1 : ℤ) : ℚ) ^ 2 = (10 : ℤ) := by
          push_cast; linarith
        exact_mod_cast hq
      · have hq : (((2 * p.1 - 1) ^ 2 + (2 * p.2 - 1) ^ 2 : ℤ) : ℚ) = (10 : ℚ) := by
          exact_mod_cast h
        push_cast at hq; linarith
    · exact pair_bound h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine ncard_of_circle (by norm_num) (fun p => ?_) (fun p h => ?_) len6
    · constructor <;> intro h
      · have hq : ((6 * p.1 - 1 : ℤ) : ℚ) ^ 2 + ((6 * p.2 - 1 : ℤ) : ℚ) ^ 2 = (8450 : ℤ) := by
          push_cast; linarith
        exact_mod_cast hq
      · have hq : (((6 * p.1 - 1) ^ 2 + (6 * p.2 - 1) ^ 2 : ℤ) : ℚ) = (8450 : ℚ) := by
          exact_mod_cast h
        push_cast at hq; linarith
    · exact pair_bound h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine ncard_of_circle (by norm_num) (fun p => ?_) (fun p h => ?_) len7
    · constructor <;> intro h
      · have hq : ((2 * p.1 - 1 : ℤ) : ℚ) ^ 2 + ((2 * p.2 - 0 : ℤ) : ℚ) ^ 2 = (625 : ℤ) := by
          push_cast; linarith
        exact_mod_cast hq
      · have hq : (((2 * p.1 - 1) ^ 2 + (2 * p.2 - 0) ^ 2 : ℤ) : ℚ) = (625 : ℚ) := by
          exact_mod_cast h
        push_cast at hq; linarith
    · exact pair_bound h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end OMA.P_mo_281382

theorem OMA.solution : type_of% @OMA.S_mo_281382.main := OMA.P_mo_281382.main_proof
