import OMAStatements.S_mo_143065

namespace OMA.X_mo_143065

open OMA.S_mo_143065 QuadraticAlgebra

abbrev QO := QuadraticAlgebra ℚ (-3) 1

instance : Fact (∀ t : ℚ, t ^ 2 ≠ (-3 : ℚ) + 1 * t) :=
  ⟨fun t ht => by nlinarith only [ht, sq_nonneg (2 * t - 1)]⟩

def toRational : O →+* QO where
  toFun z := ⟨z.re, z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by
    ext <;> simp [re_mul, im_mul]

lemma toRational_injective : Function.Injective toRational := by
  intro x y h
  ext
  · exact Rat.intCast_injective (congrArg QuadraticAlgebra.re h)
  · exact Rat.intCast_injective (congrArg QuadraticAlgebra.im h)

lemma domainO : IsDomain O := toRational_injective.isDomain toRational

lemma norm_coords {R : Type*} [CommRing R] (z : QuadraticAlgebra R (-3) 1) :
    norm z = z.re ^ 2 + z.re * z.im + 3 * z.im ^ 2 := by
  rw [norm_def]
  ring

lemma toRational_norm (z : O) : norm (toRational z) = (N z : ℚ) := by
  unfold N
  rw [norm_coords, norm_coords]
  push_cast
  rfl

lemma norm_bound_coords (z : O) :
    11 * z.re ^ 2 ≤ 12 * N z ∧ 11 * z.im ^ 2 ≤ 4 * N z := by
  unfold N
  rw [norm_coords]
  exact ⟨by nlinarith only [sq_nonneg (z.re + 6 * z.im)],
    by nlinarith only [sq_nonneg (2 * z.re + z.im)]⟩

lemma norm_properties (z : O) : 0 ≤ N z ∧ (N z = 0 ↔ z = 0) := by
  obtain ⟨hR, hI⟩ := norm_bound_coords z
  refine ⟨by nlinarith only [hI, sq_nonneg z.im], ?_⟩
  constructor
  · intro h
    have hR0 : z.re ^ 2 = 0 := by nlinarith only [hR, h, sq_nonneg z.re]
    have hI0 : z.im ^ 2 = 0 := by nlinarith only [hI, h, sq_nonneg z.im]
    exact QuadraticAlgebra.ext (sq_eq_zero_iff.mp hR0) (sq_eq_zero_iff.mp hI0)
  · rintro rfl
    exact norm_zero

lemma nearest_interval (t : ℚ) :
    -(1 / 2 : ℚ) ≤ t - ⌊t + 1 / 2⌋ ∧ t - ⌊t + 1 / 2⌋ ≤ 1 / 2 := by
  exact ⟨by linarith only [Int.floor_le (t + 1 / 2)],
    by linarith only [Int.lt_floor_add_one (t + 1 / 2)]⟩

lemma division (a b : O) (hb : b ≠ 0) : ∃ q r : O, a = q * b + r ∧ N r < N b := by
  let z := toRational a / toRational b
  let j := ⌊z.im + 1 / 2⌋
  let i := ⌊(z.re + (z.im - j) / 2) + 1 / 2⌋
  let q : O := ⟨i, j⟩
  let r := a - q * b
  have hbQ : toRational b ≠ 0 := fun h => hb (toRational_injective (h.trans (map_zero _).symm))
  have hr : toRational r = (z - toRational q) * toRational b := by
    dsimp only [r, z]
    rw [map_sub, map_mul, sub_mul, div_mul_cancel₀ _ hbQ]
  have hI := nearest_interval z.im
  have hR := nearest_interval (z.re + (z.im - j) / 2)
  have hI' : (z.im - j) ^ 2 ≤ (1 / 2 : ℚ) ^ 2 :=
    sq_le_sq' hI.1 hI.2
  have hR' : (z.re + (z.im - j) / 2 - i) ^ 2 ≤ (1 / 2 : ℚ) ^ 2 :=
    sq_le_sq' hR.1 hR.2
  have hnorm : norm (z - toRational q) < 1 := by
    rw [norm_coords]
    change (z.re - (i : ℚ)) ^ 2 + (z.re - i) * (z.im - j) + 3 * (z.im - j) ^ 2 < 1
    nlinarith only [hI', hR']
  have hpos : (0 : ℤ) < N b :=
    lt_of_le_of_ne (norm_properties b).1 (fun h => hb ((norm_properties b).2.mp h.symm))
  have hrNorm : (N r : ℚ) = norm (z - toRational q) * (N b : ℚ) := by
    rw [← toRational_norm r, hr, map_mul, toRational_norm]
  refine ⟨q, r, by dsimp [r]; ring, ?_⟩
  have hcast : (N r : ℚ) < (N b : ℚ) := by
    rw [hrNorm]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hnorm (by exact_mod_cast hpos)
  exact_mod_cast hcast

lemma bounded_remainder {r b : O} (hr : N r < N b) (hb : N b ≤ 27) :
    -5 ≤ r.re ∧ r.re ≤ 5 ∧ -3 ≤ r.im ∧ r.im ≤ 3 := by
  obtain ⟨hR, hI⟩ := norm_bound_coords r
  have hn : N r ≤ 26 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! h
    have h' : r.re ≤ -6 := by omega
    nlinarith only [hR, hn, h', sq_nonneg (r.re + 6)]
  · by_contra! h
    have h' : 6 ≤ r.re := by omega
    nlinarith only [hR, hn, h', sq_nonneg (r.re - 6)]
  · by_contra! h
    have h' : r.im ≤ -4 := by omega
    nlinarith only [hI, hn, h', sq_nonneg (r.im + 4)]
  · by_contra! h
    have h' : 4 ≤ r.im := by omega
    nlinarith only [hI, hn, h', sq_nonneg (r.im - 4)]

def remainderTest (a b r : O) : Prop :=
  N r < N b ∧ N b ∣ ((a - r) * star b).re ∧ N b ∣ ((a - r) * star b).im

instance (a b r : O) : Decidable (remainderTest a b r) := by unfold remainderTest; infer_instance

lemma remainder_iff_test (a b r : O) : IsRem a b r ↔ remainderTest a b r := by
  let D := algebraMap ℤ O (N b)
  have hD : b * star b = D := (algebraMap_norm_eq_mul_star b).symm
  constructor
  · rintro ⟨⟨q, hq⟩, hlt⟩
    have hf : (a - r) * star b = D * q := by
      rw [hq, add_sub_cancel_right, mul_assoc, hD, mul_comm]
    refine ⟨hlt, ?_, ?_⟩
    · refine ⟨q.re, ?_⟩
      rw [hf]
      simp [D]
    · refine ⟨q.im, ?_⟩
      rw [hf]
      simp [D]
  · rintro ⟨hle, ⟨x, hx⟩, ⟨y, hy⟩⟩
    let q : O := ⟨x, y⟩
    have hQ : (a - r) * star b = D * q := by
      ext
      · simpa [D, q] using hx
      · simpa [D, q] using hy
    have he := congrArg (fun z : O => z * b) hQ
    have hD' : star b * b = D := (mul_comm _ _).trans hD
    simp only [mul_assoc, hD'] at he
    have hDn : D ≠ 0 := by
      intro hd
      have hN : N b = 0 := by simpa [D] using congrArg QuadraticAlgebra.re hd
      have := (norm_properties r).1
      omega
    let _ : IsDomain O := domainO
    have hd : a - r = q * b :=
      mul_left_cancel₀ hDn (by simpa only [mul_comm (a - r) D] using he)
    exact ⟨⟨q, sub_eq_iff_eq_add.mp hd⟩, hle⟩

def boxPoints : List O :=
  (List.range 11).flatMap fun (i : ℕ) => (List.range 7).map fun (j : ℕ) => ⟨(i : ℤ) - 5, (j : ℤ) - 3⟩

lemma mem_box {r : O} (h : -5 ≤ r.re ∧ r.re ≤ 5 ∧ -3 ≤ r.im ∧ r.im ≤ 3) :
    r ∈ boxPoints := by
  rcases h with ⟨hx₁, hx₂, hy₁, hy₂⟩
  unfold boxPoints
  have hi : (r.re + 5).toNat < 11 := by omega
  have hj : (r.im + 3).toNat < 7 := by omega
  refine List.mem_flatMap.mpr ⟨(r.re + 5).toNat, List.mem_range.mpr hi, ?_⟩
  refine List.mem_map.mpr ⟨(r.im + 3).toNat, List.mem_range.mpr hj, ?_⟩
  apply QuadraticAlgebra.ext
  · change ((r.re + 5).toNat : ℤ) - 5 = r.re
    omega
  · change ((r.im + 3).toNat : ℤ) - 3 = r.im
    omega

def remainders (a b : O) : List O := boxPoints.filter (fun r => decide (remainderTest a b r))

lemma mem_remainders {a b r : O} (hb : N b ≤ 27) : r ∈ remainders a b ↔ IsRem a b r := by
  rw [remainder_iff_test]
  simp only [remainders, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun hr => ⟨mem_box (bounded_remainder hr.1 hb), hr⟩⟩

def moves (greedy : Bool) (a b : O) : List O :=
  let rs := remainders a b
  if greedy then rs.filter (fun r => rs.all (fun s => decide (N r ≤ N s))) else rs

lemma mem_moves {g : Bool} {a b r : O} (hb : N b ≤ 27) :
    r ∈ moves g a b ↔
      IsRem a b r ∧ (g = true → ∀ r' : O, IsRem a b r' → N r ≤ N r') := by
  cases g <;> simp [moves, mem_remainders hb, List.all_eq_true]

def lengths (g : Bool) : ℕ → O → O → List ℕ
  | 0, _, _ => []
  | fuel + 1, a, b =>
    (moves g a b).flatMap fun r => if r = 0 then [1] else (lengths g fuel b r).map Nat.succ

lemma lengths_sound {g : Bool} {fuel k : ℕ} {a b : O} (hb : N b ≤ 27)
    (h : k ∈ lengths g fuel a b) : Chain g a b k := by
  induction fuel generalizing a b k with
  | zero => simp [lengths] at h
  | succ fuel ih =>
    rw [lengths, List.mem_flatMap] at h
    obtain ⟨r, hr, hk⟩ := h
    obtain ⟨hm, hg⟩ := (mem_moves hb).mp hr
    by_cases hzero : r = 0
    · subst r
      simp at hk
      subst k
      exact Chain.last hm
    · rw [if_neg hzero, List.mem_map] at hk
      obtain ⟨k', hk', rfl⟩ := hk
      exact Chain.step hm hzero hg (ih (hm.2.le.trans hb) hk')

lemma lengths_complete {g : Bool} {k : ℕ} {a b : O} (h : Chain g a b k) :
    ∀ {fuel : ℕ}, k ≤ fuel → N b ≤ 27 → k ∈ lengths g fuel a b := by
  induction h with
  | last h =>
    intro fuel hf hb
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [lengths, List.mem_flatMap]
      refine ⟨0, (mem_moves hb).mpr ⟨h, fun _ r' _ => ?_⟩, by simp⟩
      rw [show N 0 = 0 from norm_zero]
      exact (norm_properties r').1
  | step h hn hg hc ih =>
    intro fuel hf hb
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [lengths, List.mem_flatMap]
      refine ⟨_, (mem_moves hb).mpr ⟨h, hg⟩, ?_⟩
      rw [if_neg hn]
      exact List.mem_map.mpr ⟨_, ih (by omega) (h.2.le.trans hb), rfl⟩

lemma chain_le_norm {g : Bool} {k : ℕ} {a b : O} (h : Chain g a b k) : (k : ℤ) ≤ N b := by
  induction h with
  | last h =>
    have hb := h.2
    rw [show N 0 = 0 from norm_zero] at hb
    omega
  | step h _ _ _ ih =>
    have hb := h.2
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma all_lengths : (lengths false 27 A B).toFinset = {5, 6, 7, 8} := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma greedy_lengths : (lengths true 27 A B).toFinset = {6} := by decide

end OMA.X_mo_143065

open OMA.S_mo_143065 OMA.X_mo_143065

theorem OMA.solution : type_of% @OMA.S_mo_143065.main := by
  have hb : N B ≤ 27 := by decide
  refine ⟨domainO, norm_properties, division, lengths_sound (fuel := 27) hb ?_, ?_, lengths_sound (fuel := 27) hb ?_, ?_⟩
  · rw [← List.mem_toFinset, all_lengths]
    decide
  · intro k hk
    have hK : ∀ g, Chain g A B k → k ≤ 27 := fun g h => by
      have hN := chain_le_norm h
      omega
    have hm := lengths_complete hk (hK false hk) hb
    rw [← List.mem_toFinset, all_lengths] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  · rw [← List.mem_toFinset, greedy_lengths]
    decide
  · intro k hk
    have hN := chain_le_norm hk
    have hm := lengths_complete hk (show k ≤ 27 by omega) hb
    rw [← List.mem_toFinset, greedy_lengths] at hm
    exact Finset.mem_singleton.mp hm
