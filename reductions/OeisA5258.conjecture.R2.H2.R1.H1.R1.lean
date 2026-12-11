import OMAReductions.R_OeisA5258_conjecture_R2_H2_R1
import Mathlib.Data.Nat.BitIndices
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/- A binary degree obstruction from the widths of exposed Newton faces. -/

open Polynomial

namespace OMA.R_OeisA5258_conjecture_R2_H2_R1_H1_R1

private def weight (F : ℚ[X]) (B i : ℕ) : ℤ :=
  (B : ℤ) * padicValRat 2 (F.coeff i) - i

/-- The leftmost and rightmost supported exponents of minimum weight at slope `1/B`. -/
private def Face (F : ℚ[X]) (B l r : ℕ) : Prop :=
  l ≤ r ∧ F.coeff l ≠ 0 ∧ F.coeff r ≠ 0 ∧ weight F B l = weight F B r ∧
    ∀ i, F.coeff i ≠ 0 → weight F B l ≤ weight F B i ∧
      (weight F B i = weight F B l → l ≤ i ∧ i ≤ r)

private noncomputable def series (n : ℕ) (a : ℕ → ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n+1), C (a k : ℚ) * X^k

private theorem face_exists (F : ℚ[X]) (B : ℕ) (hF : F ≠ 0) :
    ∃ l r, Face F B l r := by
  classical
  let S := F.support.image (weight F B)
  have hS : S.Nonempty := (support_nonempty.mpr hF).image _
  let m := S.min' hS
  let T := F.support.filter (fun i => weight F B i = m)
  have hT : T.Nonempty := by
    obtain ⟨i, hi, ei⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, ei⟩⟩
  let l := T.min' hT
  let r := T.max' hT
  have hl := Finset.mem_filter.mp (Finset.min'_mem T hT)
  have hr := Finset.mem_filter.mp (Finset.max'_mem T hT)
  refine ⟨l, r, Finset.le_max' _ _ (Finset.min'_mem T hT), mem_support_iff.mp hl.1,
    mem_support_iff.mp hr.1, hl.2.trans hr.2.symm, ?_⟩
  intro i hi
  rw [hl.2]
  refine ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ (mem_support_iff.mpr hi)), ?_⟩
  intro e
  have hiT : i ∈ T := Finset.mem_filter.mpr ⟨mem_support_iff.mpr hi, e⟩
  exact ⟨Finset.min'_le _ _ hiT, Finset.le_max' _ _ hiT⟩

private theorem Face.endpoints {F B l r s t} (h : Face F B l r) (h' : Face F B s t) :
    l = s ∧ r = t := by
  obtain ⟨_, hl, hr, eq, low⟩ := h
  obtain ⟨_, hs, ht, eq', low'⟩ := h'
  have same := le_antisymm (low s hs).1 (low' l hl).1
  exact ⟨le_antisymm ((low s hs).2 same.symm).1 ((low' l hl).2 same).1,
    le_antisymm ((low' r hr).2 (eq.symm.trans same)).2 ((low t ht).2 (eq'.symm.trans same.symm)).2⟩

private theorem Face.dvd_width {F B l r} (h : Face F B l r) : B ∣ r-l := by
  obtain ⟨hle, _, _, eq, _⟩ := h
  unfold weight at eq
  apply Int.natCast_dvd_natCast.mp
  refine ⟨padicValRat 2 (F.coeff r) - padicValRat 2 (F.coeff l), ?_⟩
  rw [Int.natCast_sub hle, mul_sub]
  linarith

private theorem Face.ordered {F B C l r s t} (hc : B < C)
    (h : Face F B l r) (h' : Face F C s t) : t ≤ l := by
  obtain ⟨_, hl, _, _, low⟩ := h
  obtain ⟨_, _, ht, eq, low'⟩ := h'
  have a := (low t ht).1
  have b := (low' l hl).1
  rw [eq] at b
  unfold weight at a b
  by_contra! contra
  have dt : (0 : ℤ) < (t : ℤ) - l := by exact sub_pos.mpr (by exact_mod_cast contra)
  let d := padicValRat 2 (F.coeff t) - padicValRat 2 (F.coeff l)
  have A : (t : ℤ) - l ≤ B * d := by
    dsimp [d]
    rw [mul_sub]
    linarith
  have Z : (C : ℤ) * d ≤ (t : ℤ) - l := by
    dsimp [d]
    rw [mul_sub]
    linarith
  have dp : 0 < d := by
    by_contra! hd
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg B) hd)) (dt.trans_le A)
  exact (not_lt_of_ge (Z.trans A)) (mul_lt_mul_of_pos_right (by exact_mod_cast hc) dp)

private theorem Face.bounds {F B l r} (h : Face F B l r) : l ≤ r ∧ r ≤ F.natDegree :=
  ⟨h.1, le_natDegree_of_ne_zero h.2.2.1⟩

private theorem sum_width_le (L : List ℕ) (l r : ℕ → ℕ) (D : ℕ)
    (sorted : L.Pairwise (· < ·)) (bounds : ∀ e ∈ L, l e ≤ r e ∧ r e ≤ D)
    (ordered : ∀ e ∈ L, ∀ f ∈ L, e < f → r f ≤ l e) :
    (L.map (fun e => r e-l e)).sum ≤ D := by
  induction L generalizing D with
  | nil => simp
  | cons e L ih =>
    rw [List.pairwise_cons] at sorted
    have tail := ih (l e) sorted.2
      (fun f hf => ⟨(bounds f (List.mem_cons_of_mem _ hf)).1,
        ordered e (by simp) f (List.mem_cons_of_mem _ hf) (sorted.1 f hf)⟩)
      (fun f hf j hj => ordered f (List.mem_cons_of_mem _ hf) j (List.mem_cons_of_mem _ hj))
    obtain ⟨he, hr⟩ := bounds e (by simp)
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem binary_widths (L : List ℕ) (w : ℕ → ℕ)
    (h : ∀ e ∈ L, w e = 0 ∨ w e = 2^e) :
    (L.map w).sum = ((L.filter (fun e => decide (w e = 2^e))).map (fun e => 2^e)).sum := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    specialize ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    obtain hz | hp := h e (by simp)
    · have ne : w e ≠ 2^e := by rw [hz]; positivity
      have skip : ¬ decide (w e = 2^e) = true := by simpa using ne
      rw [List.filter_cons, if_neg skip]
      simpa [hz] using ih
    · simp [hp, ih]

private theorem sum_add_terms (L : List ℕ) (f g : ℕ → ℕ) :
    (L.map f).sum + (L.map g).sum = (L.map (fun e => f e + g e)).sum := by
  induction L with
  | nil => rfl
  | cons e L ih => simp only [List.map_cons, List.sum_cons] at *; omega

private theorem series_coeff {n : ℕ} {a : ℕ → ℕ} {k : ℕ} (hk : k ≤ n) :
    (series n a).coeff k = (a k : ℚ) := by
  unfold series
  classical
  rw [finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

private theorem series_degree (n : ℕ) (a : ℕ → ℕ) (ha : ∀ k ≤ n, 0 < a k) :
    (series n a).natDegree = n := by
  apply le_antisymm
  · unfold series
    exact natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hk; omega)
  · exact le_natDegree_of_ne_zero (by rw [series_coeff (le_refl n)]; exact_mod_cast (ha n le_rfl).ne')

/-- At every positive reciprocal integer slope, the two extremal exponents add under multiplication. -/
def H1 : Prop :=
  ∀ (F G : ℚ[X]) (B : ℕ) (l r s t : ℕ), 0 < B →
    Face F B l r → Face G B s t → Face (F * G) B (l+s) (r+t)

/-- At a slope associated to a set bit, the coefficient bounds expose that binary segment. -/
def H2 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℕ), (∀ k ≤ n, 0 < a k) →
    (∀ e h m : ℕ, n = 2 ^ (e + 1) * h + m → 2 ^ e ≤ m → m < 2 * 2 ^ e →
      let A := 2 ^ (e + 1) * h
      let B := 2 ^ e
      let s := (Nat.digits 2 h).sum
      (a A).factorization 2 = s ∧ (a (A+B)).factorization 2 = s+1 ∧
        ∀ t : ℕ, 0 < t → t < B → B * s + t < B * (a (A+t)).factorization 2) →
    ∀ e ∈ n.bitIndices,
      let A := 2 ^ (e+1) * (n / 2 ^ (e+1))
      Face (series n a) (2^e) A (A+2^e)

theorem main : H1 → H2 → OMA.R_OeisA5258_conjecture_R2_H2_R1.H1 := by
  classical
  intro product faces n a ha hsv G hG
  change G ∣ series n a at hG
  obtain ⟨K, factored⟩ := hG
  have hnz : series n a ≠ 0 := by
    intro e
    have ce := series_coeff (n := n) (a := a) (k := n) le_rfl
    rw [e, coeff_zero] at ce
    exact (ha n le_rfl).ne' (by exact_mod_cast ce.symm)
  have gne : G ≠ 0 := fun e => hnz (by simp [factored, e])
  have kne : K ≠ 0 := fun e => hnz (by simp [factored, e])
  choose l r fl using fun e : ℕ => face_exists G (2^e) gne
  choose s t fr using fun e : ℕ => face_exists K (2^e) kne
  let w (e : ℕ) := r e - l e
  let v (e : ℕ) := t e - s e
  let L := n.bitIndices
  have ls : L.Pairwise (· < ·) := Nat.bitIndices_sorted.pairwise
  have widths (e : ℕ) (he : e ∈ L) : w e + v e = 2^e := by
    obtain ⟨left, right⟩ := (factored ▸ faces n a ha hsv e he).endpoints
      (product G K _ _ _ _ _ (by positivity) (fl e) (fr e))
    have hg := (fl e).1
    have hk := (fr e).1
    dsimp [w, v]
    omega
  have ws : (L.map w).sum ≤ G.natDegree := by
    exact sum_width_le L l r _ ls (fun e _ => (fl e).bounds) (fun e _ f _ ef =>
      (fl e).ordered (pow_lt_pow_right₀ (by decide) ef) (fl f))
  have vs : (L.map v).sum ≤ K.natDegree := by
    exact sum_width_le L s t _ ls (fun e _ => (fr e).bounds) (fun e _ f _ ef =>
      (fr e).ordered (pow_lt_pow_right₀ (by decide) ef) (fr f))
  have degreeSum : G.natDegree + K.natDegree = n := by
    rw [← natDegree_mul gne kne, ← factored, series_degree n a ha]
  have total : (L.map w).sum + (L.map v).sum = n := by
    rw [sum_add_terms, List.map_congr_left widths]
    exact Nat.sum_map_two_pow_bitIndices _
  have deg : (L.map w).sum = G.natDegree := by omega
  have w01 (e : ℕ) (he : e ∈ L) : w e = 0 ∨ w e = 2^e := by
    obtain ⟨m, hm⟩ := (fl e).dvd_width
    have hwle : w e ≤ 2^e := by have := widths e he; omega
    change w e = 2^e * m at hm
    by_cases hz : m = 0
    · left; simp [hm, hz]
    · right
      apply le_antisymm hwle
      rw [hm]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz)
  have sortedFiltered : (L.filter (fun e => decide (w e = 2^e))).SortedLT :=
    List.sortedLT_iff_pairwise.mpr (ls.filter _)
  have bits : G.natDegree.bitIndices = L.filter (fun e => decide (w e = 2^e)) := by
    rw [← deg, binary_widths L w w01, Nat.bitIndices_sum_map_two_pow sortedFiltered]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land]
  by_cases hi : G.natDegree.testBit i
  · have mem : i ∈ G.natDegree.bitIndices := Nat.mem_bitIndices.mpr hi
    rw [bits] at mem
    have bitn : n.testBit i := Nat.mem_bitIndices.mp (List.mem_of_mem_filter mem)
    simp [hi, bitn]
  · simp [hi]

end OMA.R_OeisA5258_conjecture_R2_H2_R1_H1_R1
