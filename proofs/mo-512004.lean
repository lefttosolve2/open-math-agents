import OMAStatements.S_mo_512004
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

open OMA.S_mo_512004

namespace OMA.P_mo_512004

abbrev PS := PowerSeries
def pack (f : FPS2) : PS (PS ℚ) :=
  PowerSeries.mk fun i => PowerSeries.mk fun j => f (i, j)

@[simp] lemma coeff_pack (f : FPS2) (i j : ℕ) :
    PowerSeries.coeff j (PowerSeries.coeff i (pack f)) = f (i, j) := by
  simp [pack]

lemma pack_inj : Function.Injective pack := by
  intro f g h
  funext ⟨i, j⟩
  simpa only [coeff_pack] using
    congrArg (fun p => PowerSeries.coeff j (PowerSeries.coeff i p)) h

open PowerSeries Finset in
@[simp] lemma pack_mul (f g : FPS2) : pack (fpsMul f g) = pack f * pack g := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  simp only [coeff_pack, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    map_sum, fpsMul]

open PowerSeries in
@[simp] lemma pack_add (f g : FPS2) : pack (fpsAdd f g) = pack f + pack g := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  simp [fpsAdd]

open PowerSeries in
@[simp] lemma pack_monom (a b : ℕ) :
    pack (fpsMonom a b) = C ((X : PS ℚ) ^ b) * X ^ a := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  rw [coeff_pack, coeff_C_mul_X_pow]
  by_cases hi : i = a <;> simp [fpsMonom, hi, coeff_X_pow]

@[simp] lemma pack_one : pack fpsOne = 1 := by
  change pack (fpsMonom 0 0) = 1
  simp

open PowerSeries in
lemma shift (a b : ℕ) (f : FPS2) (i j : ℕ) :
    fpsMul (fpsMonom a b) f (i, j) =
      if a ≤ i ∧ b ≤ j then f (i - a, j - b) else 0 := by
  rw [← coeff_pack (fpsMul (fpsMonom a b) f), pack_mul, pack_monom, mul_assoc,
    coeff_C_mul, coeff_X_pow_mul']
  by_cases hi : a ≤ i <;> by_cases hj : b ≤ j <;> simp [hi, hj, coeff_X_pow_mul']

open PowerSeries in
lemma minor (n r s u v : ℕ) (hr : r ≤ n) (hs : s ≤ n) (hu : u ≤ n)
    (hv : v ≤ n) (h : r + s = u + v) :
    fpsMul (veroneseGen n r) (veroneseGen n s) =
      fpsMul (veroneseGen n u) (veroneseGen n v) := by
  apply pack_inj
  have he : (n - r) + (n - s) = (n - u) + (n - v) := by omega
  simp only [veroneseGen, pack_mul, pack_monom]
  have merge (a b c d : ℕ) :
      (C ((X : PS ℚ) ^ b) * X ^ a) * (C ((X : PS ℚ) ^ d) * X ^ c) =
        C ((X : PS ℚ) ^ (b + d)) * X ^ (a + c) := by
    rw [mul_mul_mul_comm, ← map_mul, ← pow_add, ← pow_add]
  rw [merge, merge, he, h]

lemma mul_zero_at (f g : FPS2) (i j : ℕ)
    (h : ∀ a b : ℕ, a ≤ i → b ≤ j → f (a, b) = 0 ∨ g (i-a, j-b) = 0) :
    fpsMul f g (i, j) = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  rcases h a b (by simpa using ha) (by simpa using hb) with h | h <;> simp [h]

lemma low (n : ℕ) {f : FPS2} (hf : InMaxIdeal n f) {i j : ℕ} (h : i + j < n) :
    f (i, j) = 0 := by
  by_cases hz : i + j = 0
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hz
    exact hf.2
  · exact hf.1 i j fun hd => (not_le_of_gt h) (Nat.le_of_dvd (by omega) hd)

lemma genIdeal (n r : ℕ) (hn : 1 ≤ n) (hr : r ≤ n) :
    InMaxIdeal n (veroneseGen n r) := by
  have he : n - r + r = n := by omega
  constructor
  · intro i j h
    by_cases hp : i = n - r ∧ j = r
    · rcases hp with ⟨rfl, rfl⟩
      exact (h (by rw [he])).elim
    · simp [veroneseGen, fpsMonom, hp]
  · have : ¬ (0 = n - r ∧ 0 = r) := by omega
    simp [veroneseGen, fpsMonom, this]

lemma decomp (n : ℕ) (hn : 1 ≤ n) (f : FPS2) (hf : InVeroneseRing n f)
    (hl : ∀ i j : ℕ, i + j < 2 * n → f (i, j) = 0) :
    ∃ h0 hn' : FPS2, InMaxIdeal n h0 ∧ InMaxIdeal n hn' ∧
      f = fpsAdd (fpsMul (veroneseGen n 0) h0) (fpsMul (veroneseGen n n) hn') := by
  refine ⟨fun p => f (p.1 + n, p.2),
    fun p => if p.1 < n then f (p.1, p.2 + n) else 0, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i j h
    exact hf _ _ fun hd => h ((Nat.dvd_add_iff_right (dvd_refl n)).mpr
      (by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hd : n ∣ n + (i + j)))
  · simpa using hl n 0 (by omega)
  · intro i j h
    simp only [Prod.fst, Prod.snd]
    split_ifs
    · exact hf _ _ fun hd => h ((Nat.dvd_add_iff_right (dvd_refl n)).mpr
        (by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hd : n ∣ n + (i + j)))
    · rfl
  · simpa [show 0 < n by omega] using hl 0 n (by omega)
  · funext ⟨i, j⟩
    simp only [fpsAdd, veroneseGen, Nat.sub_zero, Nat.sub_self, shift, Nat.zero_le,
      true_and, and_true, Prod.fst, Prod.snd]
    by_cases hi : n ≤ i
    · simp [hi, Nat.not_lt.mpr hi, Nat.sub_add_cancel hi]
    · by_cases hj : n ≤ j
      · simp [hi, hj, Nat.lt_of_not_ge hi, Nat.sub_add_cancel hj]
      · simpa [hi, hj] using hl i j (by omega)

lemma sq_iff (n : ℕ) (hn : 1 ≤ n) (f : FPS2) (hf : InVeroneseRing n f) :
    InMaxIdealSq n f ↔ ∀ i j : ℕ, i + j < 2 * n → f (i, j) = 0 := by
  constructor
  · rintro ⟨k, g, h, hg, hh, rfl⟩ i j hij
    apply Finset.sum_eq_zero
    intro t _
    apply mul_zero_at
    intro a b ha hb
    by_cases hab : a + b < n
    · exact Or.inl (low n (hg t) hab)
    · exact Or.inr (low n (hh t) (by omega))
  · intro hl
    obtain ⟨g, h, hg, hh, he⟩ := decomp n hn f hf hl
    refine ⟨2, ![veroneseGen n 0, veroneseGen n n], ![g, h], ?_, ?_, ?_⟩
    · intro t
      fin_cases t
      · exact genIdeal n 0 hn (Nat.zero_le n)
      · exact genIdeal n n hn le_rfl
    · intro t
      fin_cases t
      · exact hg
      · exact hh
    · rw [he]
      funext p
      simp [Fin.sum_univ_two, fpsAdd]

lemma kernelN (n : ℕ) (hn : 1 ≤ n) (f : FPS2) (hf : InMaxIdeal n f) :
    degNMap n f = (fun _ => 0) ↔ InMaxIdealSq n f := by
  rw [sq_iff n hn f hf.1]
  constructor
  · intro hz i j h
    by_cases hd : n ∣ i + j
    · obtain ⟨k, hk⟩ := hd
      have hk' : k < 2 := by
        by_contra! hh
        have := Nat.mul_le_mul_left n hh
        omega
      have hk'' : k = 0 ∨ k = 1 := by omega
      rcases hk'' with rfl | rfl
      · have : i = 0 ∧ j = 0 := by simp at hk; omega
        rcases this with ⟨rfl, rfl⟩
        exact hf.2
      · have hij : i + j = n := by simpa using hk
        have hr : n - j = i := by omega
        simpa [degNMap, hr] using congrFun hz (⟨j, by omega⟩ : Fin (n + 1))
    · exact hf.1 _ _ hd
  · intro h
    funext r
    have := r.isLt
    exact h _ _ (by omega)

lemma sectionN (n : ℕ) (hn : 1 ≤ n) (v : Fin (n + 1) → ℚ) :
    InMaxIdeal n (degNSection n v) ∧ degNMap n (degNSection n v) = v := by
  have hm (r : Fin (n + 1)) := genIdeal n r hn (by omega : r.val ≤ n)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j h
    exact Finset.sum_eq_zero fun r _ => by simp [fpsSmul, (hm r).1 i j h]
  · exact Finset.sum_eq_zero fun r _ => by simp [fpsSmul, (hm r).2]
  · funext r
    unfold degNMap degNSection
    rw [Finset.sum_eq_single r]
    · simp [fpsSmul, veroneseGen, fpsMonom]
    · intro s _ h
      have hne : r.val ≠ s.val := fun he => h (Fin.ext he.symm)
      simp [fpsSmul, veroneseGen, fpsMonom, hne]
    · simp

end OMA.P_mo_512004

open OMA.P_mo_512004

theorem OMA.solution : type_of% @OMA.S_mo_512004.main := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, minor, minor 2 0 2 1 1 (by decide)
    (by decide) (by decide) (by decide) rfl, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨?_, ?_, ?_⟩
    · intro m a ha
      have he := Nat.sub_add_cancel ha
      simp [chartToExp, expToChart, he, Nat.mul_div_cancel _ (by omega : 0 < n)]
    · intro i j hd
      have he := Nat.div_mul_cancel hd
      simp [chartToExp, expToChart, he]
    · intro m
      refine ⟨fun r => Nat.sub_add_cancel (by omega), ?_⟩
      intro i j h
      refine ⟨⟨j, by omega⟩, ⟨by dsimp; omega, rfl⟩, ?_⟩
      intro r hr
      exact Fin.ext hr.2
  · intro f g h
    apply pack_inj
    simp [mul_assoc]
  · intro f g
    apply pack_inj
    simp [mul_comm]
  · intro f
    apply pack_inj
    simp
  · intro f g h
    apply pack_inj
    simp [mul_add]
  · intro n
    refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
    · intro i j h
      simp [fpsOne] at *
      exact fun hi hj => h (by simp [hi, hj])
    · intro f g hf hg
      refine ⟨fun i j h => by simp [fpsAdd, hf i j h, hg i j h],
        fun i j h => by simp [fpsNeg, hf i j h], ?_⟩
      intro i j hij
      apply mul_zero_at
      intro a b ha hb
      by_cases hab : n ∣ a + b
      · refine Or.inr (hg (i - a) (j - b) fun hd => hij ?_)
        have he : (a + b) + ((i - a) + (j - b)) = i + j := by omega
        rw [← he]
        exact dvd_add hab hd
      · exact Or.inl (hf _ _ hab)
  · intro f i j h
    exact (h (one_dvd _)).elim
  · intro n hn f hf
    exact ⟨sq_iff n hn f hf, decomp n hn f hf⟩
  · intro n hn
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, sectionN n hn, fun f => kernelN n hn f, by omega⟩
  · intro n k hn hk
    have := Nat.le_mul_of_pos_right k (by omega : 0 < n)
    omega
