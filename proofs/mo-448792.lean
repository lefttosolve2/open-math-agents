import OMAStatements.S_mo_448792
import Mathlib
namespace OMA.S_mo_448792
def L : List GF9 := [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]
def chkN (a b c d : GF9) : Bool :=
  !(points.all fun p => decide ((mob a b c d)^[6] p = p)) ||
  (points.all fun p => decide ((mob a b c d)^[2] p = p)) ||
  (points.all fun p => decide ((mob a b c d)^[3] p = p))
lemma memL (x : GF9) : x ∈ L := by revert x; decide
set_option maxHeartbeats 4000000 in
lemma c00 : ∀ b ∈ L, ∀ d ∈ L, chkN (0,0) b (1,0) d = true := by decide +kernel
set_option maxHeartbeats 4000000 in
lemma c01 : ∀ b ∈ L, ∀ d ∈ L, chkN (0,1) b (1,0) d = true := by decide +kernel
set_option maxHeartbeats 4000000 in
lemma c02 : ∀ b ∈ L, ∀ d ∈ L, chkN (0,2) b (1,0) d = true := by decide +kernel
set_option maxHeartbeats 4000000 in
lemma c10 : ∀ b ∈ L, ∀ d ∈ L, chkN (1,0) b (1,0) d = true := by decide +kernel
set_option maxHeartbeats 4000000 in
lemma c11 : ∀ b ∈ L, ∀ d ∈ L, chkN (1,1) b (1,0) d = true := by decide +kernel
set_option maxHeartbeats 4000000 in
lemma c12 : ∀ b ∈ L, ∀ d ∈ L, chkN (1,2) b (1,0) d = true := by decide +kernel
set_option maxHeartbeats 4000000 in
lemma c20 : ∀ b ∈ L, ∀ d ∈ L, chkN (2,0) b (1,0) d = true := by decide +kernel
set_option maxHeartbeats 4000000 in
lemma c21 : ∀ b ∈ L, ∀ d ∈ L, chkN (2,1) b (1,0) d = true := by decide +kernel
set_option maxHeartbeats 4000000 in
lemma c22 : ∀ b ∈ L, ∀ d ∈ L, chkN (2,2) b (1,0) d = true := by decide +kernel
set_option maxHeartbeats 4000000 in
lemma cz : ∀ a ∈ L, ∀ b ∈ L, chkN a b (0,0) (1,0) = true := by decide +kernel
lemma cnA (a b d : GF9) (hb : b ∈ L) (hd : d ∈ L) : chkN a b (1,0) d = true := by
  obtain ⟨a1,a2⟩ := a
  fin_cases a1 <;> fin_cases a2 <;> first
    | exact c00 b hb d hd
    | exact c01 b hb d hd
    | exact c02 b hb d hd
    | exact c10 b hb d hd
    | exact c11 b hb d hd
    | exact c12 b hb d hd
    | exact c20 b hb d hd
    | exact c21 b hb d hd
    | exact c22 b hb d hd

lemma h0 : ∀ k c : GF9, k ≠ 0 → (mul9 k c = 0 ↔ c = 0) := by decide +kernel
lemma hinv : ∀ k c : GF9, inv9 (mul9 k c) = mul9 (inv9 k) (inv9 c) := by decide +kernel
lemma key4 : ∀ k x y : GF9, k ≠ 0 → mul9 (mul9 k x) (mul9 (inv9 k) y) = mul9 x y := by
  decide +kernel
lemma lin (k c z d : GF9) : mul9 (mul9 k c) z + mul9 k d = mul9 k (mul9 c z + d) := by
  simp only [mul9, Prod.ext_iff, Prod.fst_add, Prod.snd_add]; constructor <;> ring
lemma invc : ∀ c : GF9, c ≠ 0 → mul9 (inv9 c) c = (1,0) := by decide +kernel
lemma invnz : ∀ c : GF9, c ≠ 0 → inv9 c ≠ 0 := by decide +kernel
lemma mul0 : ∀ k : GF9, mul9 k 0 = (0,0) := by decide +kernel
lemma det0 : ∀ a b : GF9, mul9 a 0 - mul9 b 0 = 0 := by decide +kernel

lemma scale (k a b c d : GF9) (hk : k ≠ 0) :
    mob (mul9 k a) (mul9 k b) (mul9 k c) (mul9 k d) = mob a b c d := by
  funext z
  cases z with
  | none =>
    simp only [mob, h0 k c hk, hinv, key4 k a _ hk]
  | some z =>
    simp only [mob, lin, h0 k _ hk, hinv, key4 k _ _ hk]

lemma red (a b c d : GF9) (hd : mul9 a d - mul9 b c ≠ 0) :
    ∃ a' b' c' d', mob a b c d = mob a' b' c' d' ∧ chkN a' b' c' d' = true := by
  by_cases hc : c = 0
  · subst hc
    have hd0 : d ≠ 0 := by rintro rfl; exact hd (det0 a b)
    refine ⟨mul9 (inv9 d) a, mul9 (inv9 d) b, (0,0), (1,0), ?_, cz _ (memL _) _ (memL _)⟩
    rw [← scale (inv9 d) a b 0 d (invnz d hd0), mul0, invc d hd0]
  · refine ⟨mul9 (inv9 c) a, mul9 (inv9 c) b, (1,0), mul9 (inv9 c) d, ?_,
      cnA _ _ _ (memL _) (memL _)⟩
    rw [← scale (inv9 c) a b c d (invnz c hc), invc c hc]

lemma per_spec (f : Option GF9 → Option GF9) (p : Option GF9) (n : ℕ)
    (h : period f p = n) (hn : n ≠ 0) : f^[n] p = p := by
  unfold period at h
  cases hf : ((List.range 10).map (· + 1)).find? (fun n => decide (f^[n] p = p)) with
  | none => rw [hf] at h; simp at h; omega
  | some m =>
    rw [hf] at h; simp at h; subst h
    have := List.find?_some hf
    simpa using this

lemma per6 (f : Option GF9 → Option GF9) (p : Option GF9)
    (h : period f p = 6) : f^[2] p ≠ p ∧ f^[3] p ≠ p := by
  have hl : (List.range 10).map (· + 1) = [1,2,3,4,5,6,7,8,9,10] := rfl
  unfold period at h; rw [hl] at h
  simp only [List.find?_cons] at h
  constructor
  · intro e
    by_cases h1 : f p = p <;> simp [h1, e] at h
  · intro e
    by_cases h1 : f p = p <;> by_cases h2 : f (f p) = p <;>
      simp [h1, h2, e] at h
end OMA.S_mo_448792
open OMA.S_mo_448792 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_448792.main := by
  refine ⟨by unfold HasType136; decide +kernel, ?_⟩
  intro a b c d hd hp
  obtain ⟨a', b', c', d', he, key⟩ := red a b c d hd
  rw [he] at hp
  set f := mob a' b' c' d' with hf
  have h6 : ∀ p ∈ points, f^[6] p = p := by
    intro p hp'
    have hm : period f p ∈ [1,3,3,3,6,6,6,6,6,6] := hp.subset (List.mem_map_of_mem hp')
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h | h | h
    all_goals
      have := per_spec f p _ h (by norm_num)
      first
        | exact this
        | exact (Function.IsPeriodicPt.mul_const this 6 : Function.IsPeriodicPt f (1*6) p)
        | exact (Function.IsPeriodicPt.mul_const this 2 : Function.IsPeriodicPt f (3*2) p)
  have hx : ∃ p ∈ points, period f p = 6 := by
    have : (6:ℕ) ∈ points.map (period f) := hp.symm.subset (by simp)
    simpa using this
  obtain ⟨p, hpm, hp6⟩ := hx
  have ⟨n2, n3⟩ := per6 f p hp6
  simp only [chkN, ← hf, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, decide_eq_true_eq] at key
  rcases key with ((k | k) | k)
  · simp only [List.all_eq_false] at k
    obtain ⟨q, hq, hq'⟩ := k
    exact absurd (h6 q hq) (by simpa using hq')
  · exact n2 (k p hpm)
  · exact n3 (k p hpm)
