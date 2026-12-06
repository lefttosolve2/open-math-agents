import FormalConjectures.GreensOpenProblems.«14»
import Mathlib.Combinatorics.HalesJewett

open Set

namespace OMA.G14

private lemma nonempty (k r : ℕ) : (Green14.mixedMonoAPGuaranteeSet k r).Nonempty := by
  classical
  let m := max k r
  obtain ⟨ι, hιF, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin m) (Fin 2)
  letI := hιF
  let N := Fintype.card ι * (m - 1) + 1
  let wp (v : ι → Fin m) : Icc 1 N := ⟨1 + ∑ i, (v i : ℕ), by
    have := (Finset.sum_le_sum fun i _ => Nat.le_pred_of_lt (v i).isLt).trans_eq (by simp : (∑ _ : ι, (m - 1)) = Fintype.card ι * (m - 1))
    dsimp [N]; constructor <;> omega⟩
  refine ⟨N, fun c => ?_⟩
  obtain ⟨line, col, mono⟩ := hι (c ∘ wp)
  let d := ∑ i, if line.idxFun i = none then 1 else 0
  let b := ∑ i, ((line.idxFun i).map Fin.val).getD 0
  have pos : 0 < d := let ⟨i, hi⟩ := line.proper; Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ _, by simp [hi]⟩
  have lin (x : Fin m) : ∑ i, (line x i : ℕ) = b + x.1 * d := by
    dsimp only [b, d]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by cases h : line.idxFun i <;> simp [Combinatorics.Line.coe_apply, h]
  have build q (hq : q ≤ m) : ∃ s : Finset (Icc 1 N), ({(z : ℕ) | z ∈ s}).IsAPOfLength q ∧ ∀ z ∈ s, c z = col := by
    let pt (i : Fin q) := wp (line (Fin.castLE hq i))
    let val (i : Fin q) := 1 + b + i.1 * d
    have hval i : (pt i : ℕ) = val i := by change 1 + ∑ j, (line (Fin.castLE hq i) j : ℕ) = _; rw [lin]; simp [val, Nat.add_assoc]
    have hinj : Function.Injective val := fun i j h => Fin.ext (Nat.eq_of_mul_eq_mul_right pos (by simpa [val] using h))
    have es : ({(z : ℕ) | z ∈ Finset.univ.image pt} : Set ℕ) = range val := by ext z; simp [← hval]
    refine ⟨Finset.univ.image pt, ⟨1 + b, d, ?_, ?_⟩, fun z hz => let ⟨i, _, h⟩ := Finset.mem_image.1 hz; h ▸ mono _⟩
    · rw [es, ENat.card_coe_set_eq, ← image_univ, hinj.encard_image]; simp
    · rw [es]; ext z; exact ⟨fun ⟨i, h⟩ => ⟨i.1, by exact_mod_cast i.2, by simpa [val] using h⟩,
        fun ⟨i, hi, h⟩ => ⟨⟨i, by exact_mod_cast hi⟩, by simpa [val] using h⟩⟩
  fin_cases col
  · exact .inl (build k (le_max_left ..))
  · exact .inr (build r (le_max_right ..))

private def starts (m d : ℕ) : ℕ → ℕ
  | 0 => m
  | j + 1 => starts m d j &&& (m >>> ((j + 1) * d))

private lemma start_bit {m d a j : ℕ} (h : ∀ i ≤ j, m.testBit (a + i * d) = true) :
    (starts m d j).testBit a = true := by
  induction j with
  | zero => simpa [starts] using h 0 le_rfl
  | succ j ih =>
    simp only [starts, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    exact ⟨ih fun i hi => h i (by omega), by simpa [Nat.add_comm] using h (j + 1) le_rfl⟩

private def clear (k m : ℕ) : Bool :=
  (List.range (414 / (k - 1))).all fun d => starts m (d + 1) (k - 1) == 0

private def red : ℕ := 0x40050a00020400302080688000100005800402028800010000080040344000080160c002510000200003000802814000100
private def blue : ℕ := (2 ^ 415 - 1) ^^^ red
private def col (i : ℕ) : Fin 2 := if red.testBit i then 0 else 1

private lemma excl {M k mask : ℕ} {c : Fin 2} (hM : M ≤ 415) (hk : 2 ≤ k) (hc : clear k mask = true)
    (hmask : ∀ i < M, col i = c → mask.testBit i = true) :
    ¬ ∃ s : Finset (Icc 1 M), ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, col (x.1 - 1) = c := by
  rintro ⟨s, ⟨a, d, hlen, hset⟩, hmono⟩
  have hmem (i : ℕ) (hi : i < k) : ∃ x ∈ s, (x : ℕ) = a + i * d := by
    have : a + i * d ∈ {(x : ℕ) | x ∈ s} := hset.symm ▸ ⟨i, by exact_mod_cast hi, by simp⟩
    exact this
  obtain ⟨x0, -, hx0⟩ := hmem 0 (by omega)
  obtain ⟨x1, -, hx1⟩ := hmem (k - 1) (by omega)
  have ha1 : 1 ≤ a := by have := x0.2.1; omega
  have hlast : a + (k - 1) * d ≤ M := by have := x1.2.2; omega
  have hd : 0 < d := by
    by_contra! h
    have hsub : {(x : ℕ) | x ∈ s} ⊆ {a} := by rw [hset]; rintro _ ⟨i, _, rfl⟩; simp [show d = 0 by omega]
    have := Set.encard_le_encard hsub; rw [← ENat.card_coe_set_eq, hlen, Set.encard_singleton] at this; norm_cast at this; omega
  have hle : d ≤ 414 / (k - 1) := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; omega)
  have hz := List.all_eq_true.1 hc (d - 1) (List.mem_range.2 (by omega))
  simp only [beq_iff_eq, Nat.sub_add_cancel hd] at hz
  have hbit := start_bit (m := mask) (d := d) (a := a - 1) (j := k - 1) fun i hi => by
    obtain ⟨x, hxs, hx⟩ := hmem i (by omega)
    have := Nat.mul_le_mul_right d hi
    exact hmask (a - 1 + i * d) (by omega) (by rw [show a - 1 + i * d = x.1 - 1 by omega]; exact hmono x hxs)
  simp [hz] at hbit

end OMA.G14

open OMA.G14 in
theorem OMA.solution : type_of% @Green14.W_3_21_lower := by
  refine le_csInf (nonempty 3 21) fun M hM => by_contra fun h => ?_
  have hM' : M ≤ 415 := by omega
  rcases hM (fun x => col (x.1 - 1)) with hr | hb
  · exact excl (mask := red) hM' (by decide) (by decide +kernel) (fun i _ hi => by simp [col] at hi; exact hi) hr
  · exact excl (mask := blue) hM' (by decide) (by decide +kernel) (fun i hi hc => by
      dsimp [blue]; rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true (hi.trans_le hM')]
      simp [col] at hc; simp [hc]) hb
