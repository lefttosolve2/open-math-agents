import OMAReductions.R_oeis_a388425_R1_H2_R2
import Mathlib

-- Step oeis-a388425.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a388425.R1.H2.R2
-- Credit: @nunukim; uses ParallelA388425.periodic_digit_count from reductions/oeis-a388425.R1.lean (@jh005479-sudo).
-- Count the ternary {0,2}-words of length 10j divisible by 11 by tracking all residues mod 11:
-- a block of five digits maps (C 0, C r) = (A, B) to (2A + 30B, 3A + 29B).

namespace OMA.A388425H1

noncomputable def W : ℕ → Finset ℕ :=
  @Nat.rec (fun _ => Finset ℕ) {0} (fun k s => s ∪ s.image (fun j => 2*3^k+j))

lemma W_succ (k : ℕ) : W (k+1) = W k ∪ (W k).image (fun j => 2*3^k+j) := rfl

lemma W_lt : ∀ k, ∀ w ∈ W k, w < 3^k
  | 0, w, h => by
    have : w = 0 := by simpa [W] using h
    omega
  | k+1, w, h => by
    rw [W_succ, Finset.mem_union, Finset.mem_image] at h
    rw [pow_succ]
    rcases h with h | ⟨j, hj, rfl⟩
    · have := W_lt k w h; omega
    · have := W_lt k j hj; omega

noncomputable def C (k r : ℕ) : ℕ := ((W k).filter (fun w => w % 11 = r)).card

lemma C_succ (k r : ℕ) (hr : r < 11) :
    C (k+1) r = C k r + C k ((r + (11 - (2*3^k) % 11)) % 11) := by
  unfold C
  rw [W_succ, Finset.filter_union, Finset.card_union_of_disjoint, Finset.filter_image,
    Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  · congr 2
    exact Finset.filter_congr (fun w _ => by omega)
  · rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_filter, Finset.mem_image] at hb
    obtain ⟨⟨j, _, rfl⟩, _⟩ := hb
    have := W_lt k _ (Finset.mem_filter.1 ha).1
    omega

def sh (i : ℕ) : ℕ := [9, 5, 4, 1, 3].getD i 0

def n : ℕ → ℕ → ℕ
  | 0, r => if r = 0 then 1 else 0
  | i+1, r => n i r + n i ((r + sh i) % 11)

lemma lin (f : ℕ → ℕ → ℕ) (A B : ℕ)
    (hf : ∀ i r, i < 5 → r < 11 → f (i+1) r = f i r + f i ((r + sh i) % 11))
    (h0 : f 0 0 = A) (hB : ∀ r, 1 ≤ r → r < 11 → f 0 r = B) :
    ∀ i r, i ≤ 5 → r < 11 → f i r + B * n i r = B * 2^i + A * n i r
  | 0, r, _, hr => by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp [n, h0]; ring
    · simp [n, hB r h hr, show r ≠ 0 by omega]
  | i+1, r, hi, hr => by
    have h1 := lin f A B hf h0 hB i r (by omega) hr
    have h2 := lin f A B hf h0 hB i ((r + sh i) % 11) (by omega) (Nat.mod_lt _ (by norm_num))
    rw [hf i r (by omega) hr, n, pow_succ]
    linear_combination h1 + h2

lemma n5 : n 5 0 = 2 ∧ ∀ r < 11, 1 ≤ r → n 5 r = 3 := by decide

lemma block (k A B : ℕ) (hk : 3^k % 11 = 1) (h0 : C k 0 = A)
    (hB : ∀ r, 1 ≤ r → r < 11 → C k r = B) :
    3^(k+5) % 11 = 1 ∧ C (k+5) 0 = 2*A + 30*B ∧ ∀ r, 1 ≤ r → r < 11 → C (k+5) r = 3*A + 29*B := by
  have e1 : 3^(k+1) = 3^k*3 := pow_succ _ _
  have e2 : 3^(k+2) = 3^(k+1)*3 := pow_succ _ _
  have e3 : 3^(k+3) = 3^(k+2)*3 := pow_succ _ _
  have e4 : 3^(k+4) = 3^(k+3)*3 := pow_succ _ _
  have e5 : 3^(k+5) = 3^(k+4)*3 := pow_succ _ _
  have hf : ∀ i r, i < 5 → r < 11 →
      C (k+(i+1)) r = C (k+i) r + C (k+i) ((r + sh i) % 11) := by
    intro i r hi hr
    rw [← add_assoc, C_succ _ r hr]
    congr 2
    interval_cases i <;> simp only [sh, List.getD_cons_zero, List.getD_cons_succ, add_zero] <;> omega
  have key := lin (fun i r => C (k+i) r) A B hf h0 hB 5
  refine ⟨by omega, ?_, fun r h1 hr => ?_⟩
  · have := key 0 le_rfl (by norm_num)
    rw [n5.1] at this
    norm_num at this
    omega
  · have := key r le_rfl hr
    rw [n5.2 r hr h1] at this
    norm_num at this
    omega

lemma inv : ∀ j : ℕ, ∃ B, 11*B + 1 = 32^(2*j) ∧ 3^(10*j) % 11 = 1 ∧ C (10*j) 0 = B + 1 ∧
    ∀ r, 1 ≤ r → r < 11 → C (10*j) r = B
  | 0 => ⟨0, by norm_num, by norm_num, by simp [C, W, Finset.filter_singleton], fun r h1 _ => by
      simp only [C, W, Nat.mul_zero]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw
      have : w = 0 := by simpa using hw
      omega⟩
  | j+1 => by
    obtain ⟨B, hB, hk, h0, hr⟩ := inv j
    obtain ⟨hk1, a1, b1⟩ := block (10*j) (B+1) B hk h0 hr
    obtain ⟨hk2, a2, b2⟩ := block (10*j+5) _ _ hk1 a1 b1
    have e : 10*(j+1) = 10*j+5+5 := by ring
    have e' : 32^(2*(j+1)) = 32^(2*j) * 1024 := by rw [Nat.mul_succ, pow_add]; norm_num
    refine ⟨1024*B + 93, by omega, by rw [e]; exact hk2, by rw [e, a2]; ring, fun r h1 h11 => ?_⟩
    rw [e, b2 r h1 h11]; ring

theorem main : ∀ j : ℕ, 1 ≤ j →
    OMA.S_oeis_a388425.A368558 (((3:ℕ)^(10*j) - 1)/11) = (32^(2*j) - 1)/11 + 1 := by
  intro j hj
  obtain ⟨B, hB, hk, h0, -⟩ := inv j
  have hbig : 3^10 ≤ 3^(10*j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at hbig
  have h := ParallelA388425.periodic_digit_count (10*j) (((3:ℕ)^(10*j) - 1)/11) 11 (by omega)
    (by omega) (by omega)
  rw [h, show (32^(2*j) - 1)/11 + 1 = B + 1 by omega, ← h0]
  refine Finset.card_bij (fun i _ => i * 11) (fun i hi => ?_) (fun a _ b _ h => by omega)
    (fun w hw => ?_)
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.2, Nat.mul_mod_left _ _⟩
  · rw [Finset.mem_filter] at hw
    have := W_lt _ w hw.1
    exact ⟨w / 11, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
      by rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hw.2)]; exact hw.1⟩,
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hw.2)⟩

end OMA.A388425H1

theorem OMA.solution : OMA.R_oeis_a388425_R1_H2_R2.H1 := OMA.A388425H1.main
